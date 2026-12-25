//! `memo fn` (section 3). The parser makes three functions of one: `best` makes the memo and calls `best$memo`, which looks the
//! answer up and else calls `best$work`, the function as it was written. Inside `best$work` the checker sends a call of `best` to
//! `best$memo`, with the memo that is there (`checker/memo.rs`).

use crate::ast::{Arg, Block, Expr, ExprKind, Function, Param, TypeName, UnOp};
use crate::error::{Error, Result};

/// The argument that hands the memo on.
pub const MEMO: &str = "$memo";
const LOOK: &str = "$memo";
const WORK: &str = "$work";

/// A name without the sign of one of the two functions behind it.
pub fn written(name: &str) -> String {
    let mut text = name.to_string();
    for mark in [LOOK, WORK] {
        while let Some(at) = text.find(mark) {
            let digits = text[at + mark.len()..].chars().take_while(char::is_ascii_digit).count();
            text.replace_range(at..at + mark.len() + digits, "");
        }
    }
    text
}

fn type_of(name: &str, borrowed: bool, args: Vec<TypeName>, line: usize) -> TypeName {
    TypeName { name: name.to_string(), borrowed, mutable: false, args, size: None, line }
}

/// Is this argument a borrow? Then it is no part of the key.
fn lent(param: &Param) -> bool {
    param.ty.borrowed || param.ty.name.starts_with('&')
}

fn refused(param: &Param) -> Result<()> {
    if param.ty.mutable {
        let message = format!("a `memo fn` cannot take the `&mut` argument `{}`: the change would not happen when the answer is known already", param.name);
        return Err(Error::new(param.line, "memo-argument", message));
    }
    if param.many {
        return Err(Error::not_supported(param.line, "a `T...` argument of a `memo fn` is"));
    }
    Ok(())
}

/// The three functions. `number` keeps their names apart from those of other versions.
pub fn split(function: Function, number: usize) -> Result<Vec<Function>> {
    let line = function.line;
    function.params.iter().try_for_each(refused)?;
    if function.generics.iter().any(|generic| generic.const_ty.is_some()) {
        return Err(Error::not_supported(line, "a `const` argument of a `memo fn` is"));
    }
    let Some(ret) = function.ret.clone().filter(|ret| ret.name != "#infer" && ret.name != "void") else {
        let message = "a `memo fn` remembers what it gives, so write the type of that, as in `-> i32`";
        return Err(Error::new(line, "memo-result", message));
    };
    if ret.borrowed {
        return Err(Error::not_supported(line, "a `memo fn` that gives a borrow is"));
    }
    let new = |kind: ExprKind| Expr::new(kind, line);
    let name = |text: &str| new(ExprKind::Name(text.to_string()));
    let borrow = |value: Expr| new(ExprKind::Unary(UnOp::Borrow, Box::new(value)));
    let clone = |text: &str| new(ExprKind::Method { target: Box::new(name(text)), path: vec!["clone".to_string()], marked: false, args: Vec::new(), opens: false });
    let short = |sign: &str| format!("{}{sign}{number}", function.name);
    let (look_name, work_name) = (short(LOOK), short(WORK));
    let panics = function.panics;
    let first = usize::from(function.params.first().is_some_and(|param| param.name == "self"));
    // The arguments of a call of the other function: each one as it is, and the memo after `self`.
    let pass = |memo: Expr, copied: bool| -> Vec<Arg> {
        let mut args: Vec<Arg> = function.params.iter().map(|param| Arg { name: Some(param.name.clone()), value: if copied && !lent(param) { clone(&param.name) } else { name(&param.name) } }).collect();
        args.insert(first, Arg { name: Some(MEMO.to_string()), value: memo });
        args
    };
    let call = |to: &str, args: Vec<Arg>| new(ExprKind::Call { name: format!("glob.{to}"), marked: panics, args, opens: false, fills: Vec::new() });
    let keys: Vec<&Param> = function.params.iter().filter(|param| !lent(param)).collect();
    let key = |copied: bool| {
        let mut parts: Vec<Expr> = keys.iter().map(|param| if copied { clone(&param.name) } else { name(&param.name) }).collect();
        match parts.len() {
            0 => new(ExprKind::Int(0)),
            1 => parts.remove(0),
            _ => new(ExprKind::Tuple(parts)),
        }
    };
    let key_type = match &keys[..] {
        [] => type_of("i32", false, Vec::new(), line),
        [one] => one.ty.clone(),
        _ => type_of("(", false, keys.iter().map(|param| param.ty.clone()).collect(), line),
    };
    let body = |text: &str, holes: Vec<Expr>| -> Block {
        let tokens = crate::lexer::lex_own_at(text, line).unwrap_or_default();
        let mut made = crate::parser::parse(tokens).0.functions.remove(0).body;
        let mut holes: Vec<Option<Expr>> = holes.into_iter().map(Some).collect();
        made.walk_mut(&mut |part| {
            if let ExprKind::Name(word) = &part.kind {
                if let Some(hole) = word.strip_prefix("$hole").and_then(|at| at.parse::<usize>().ok()).and_then(|at| holes[at].take()) {
                    *part = hole;
                    return false;
                }
            }
            true
        });
        made
    };
    let memo = Param { ty: type_of("CMemo", true, vec![key_type, ret], line), ..Param::plain(MEMO, line) };
    let with_memo = |params: &[Param]| {
        let mut params: Vec<Param> = params.iter().map(|param| Param { default: None, ..param.clone() }).collect();
        params.insert(first, memo.clone());
        params
    };
    let start = Function { body: body("fn x() { var $made = CMemo(); $hole0 }", vec![call(&look_name, pass(borrow(name("$made")), false))]), ..function.clone() };
    let look = Function {
        body: body("fn x() { if var Some($found) = $memo.find($hole0) { return $found; } var $answer = $hole1; $memo.keep($hole2, &$answer); $answer }", vec![borrow(key(true)), call(&work_name, pass(name(MEMO), true)), key(false)]),
        // A call of `best` inside may leave out an argument that has a default.
        params: with_memo(&function.params).into_iter().map(|param| Param { default: function.params.iter().find(|old| old.name == param.name).and_then(|old| old.default.clone()), ..param }).collect(),
        name: look_name.clone(),
        key: look_name.clone(),
        ..function.clone()
    };
    let work = Function { params: with_memo(&function.params), name: work_name.clone(), key: work_name, memo: Some(look_name), ..function.clone() };
    Ok(vec![start, look, work])
}
