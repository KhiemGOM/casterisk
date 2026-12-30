//! The mark `~` and second names for methods (spec section 5, "The mark `~`"). Both are settled right after parsing.
//!
//! `fn sort~ => default;` in a class that has `fn sort(&mut self, ..)`: the twin works on a copy and gives it back. It takes the
//! same arguments, and there is one for each version of `sort`.
//! `syn sorted = sort~;` in a class or a block: `sorted` is a second name for `sort~`, for every version.

use crate::ast::{Alias, AliasTarget, Arg, Block, Expr, ExprKind, Function, MemberSyn, Prim, Program, Stmt, Ty, TypeName};
use crate::error::Error;

pub fn add(program: &mut Program, errors: &mut Vec<Error>) {
    defaults(program, errors);
    checks(program, errors);
    second_names(program, errors);
}

fn std_line(line: usize) -> bool {
    crate::mode::std_line(line)
}

/// The class around a function, and the name of the function from there: `Deck` and `sort.by_key~`.
fn owner(program: &Program, function: &Function) -> Option<(String, String)> {
    let class = (1..=function.scope.len()).rev().map(|count| function.scope[..count].join(".")).find(|path| {
        program.structs.iter().any(|decl| decl.name == *path) || program.unions.iter().any(|decl| decl.name == *path)
    });
    // A block of a built-in type has no declaration: its methods take `self`.
    let class = class.or_else(|| function.scope.first().filter(|_| function.params.first().is_some_and(|param| param.name == "self")).cloned())?;
    let name = function.name.strip_prefix(&format!("{class}."))?.to_string();
    Some((class, name))
}

fn defaults(program: &mut Program, errors: &mut Vec<Error>) {
    let mut at = 0;
    while at < program.functions.len() {
        let function = &program.functions[at];
        let deleted = matches!(&function.body.tail, Some(tail) if matches!(&tail.kind, ExprKind::Name(marker) if marker == "#delete"));
        if !function.default_body || deleted || !function.name.ends_with('~') {
            at += 1;
            continue;
        }
        let twin = program.functions.remove(at);
        match made(program, &twin) {
            Ok(all) => {
                for function in all {
                    program.functions.insert(at, function);
                    at += 1;
                }
            }
            Err(error) => {
                program.broken.push(twin.name.clone());
                errors.push(error);
            }
        }
    }
}

/// The twins of `fn sort~ => default;`: one for each version of `sort`.
fn made(program: &Program, twin: &Function) -> Result<Vec<Function>, Error> {
    let line = twin.line;
    let fail = |why: String| Error::new(line, "no-default", format!("{why}; write the body: `fn {}(&self, ..) -> Self {{ .. }}`", twin.name.rsplit('.').next().unwrap_or(&twin.name)));
    let Some((class, name)) = owner(program, twin) else {
        return Err(Error::new(line, "wrong-kind", "the mark `~` is for a method of a class: the version that gives a new value".to_string()));
    };
    let short = class.rsplit('.').next().unwrap_or(&class);
    let plain = name.trim_end_matches('~');
    let mark = if twin.panics { "!" } else { "" };
    let wanted = twin.name.trim_end_matches('~');
    let partners: Vec<&Function> = program.functions.iter().filter(|other| other.name == wanted && other.panics == twin.panics && std_line(other.line) == std_line(line)).collect();
    if partners.is_empty() {
        return Err(fail(format!("`{short}` has no `fn {plain}{mark}` that `{name}` could call on a copy")));
    }
    // What a class gets by itself is a copy of a `struct` or a union, never of a class.
    if let Some(decl) = program.structs.iter().find(|decl| decl.name == class && decl.class) {
        let clones = |name: &str| name == "Copy" || name == "Clone";
        let written = program.functions.iter().any(|other| other.name == format!("{class}.clone"));
        let in_block = || program.impls.iter().any(|block| clones(&block.trait_name) && crate::files::levels(&block.scope, &block.ty).any(|full| full == class));
        if !written && !decl.native && !decl.traits.iter().any(|(name, _)| clones(name)) && !in_block() {
            return Err(fail(format!("`{short}` cannot be cloned, and `{name}` works on a copy (`fn clone => default;` gives it one)")));
        }
    }
    let mut all = Vec::new();
    for partner in partners {
        if !partner.params.first().is_some_and(|param| param.name == "self" && param.ty.borrowed && param.ty.mutable) {
            return Err(fail(format!("`{plain}{mark}` does not take `&mut self`, so it changes nothing")));
        }
        if partner.ret.as_ref().is_some_and(|ret| ret.name != "void") {
            return Err(fail(format!("`{plain}{mark}` gives a value too, and `{name}` could give only one of the two")));
        }
        let expr = |kind: ExprKind| Expr::new(kind, line);
        let own = || Box::new(expr(ExprKind::Name("$twin".to_string())));
        let copy = expr(ExprKind::Method { target: Box::new(expr(ExprKind::Name("self".to_string()))), path: vec!["clone".to_string()], marked: false, args: Vec::new(), opens: false });
        let args = partner.params.iter().skip(1).map(|param| Arg { name: None, value: expr(ExprKind::Name(param.name.clone())) }).collect();
        let work = expr(ExprKind::Method { target: own(), path: plain.split('.').map(str::to_string).collect(), marked: twin.panics, args, opens: false });
        let take = Stmt::Let { mutable: true, constant: false, name: "$twin".to_string(), ty: None, init: copy, line, var_ty: Ty::Prim(Prim::Void) };
        let mut function = partner.clone();
        function.name = twin.name.clone();
        function.key = twin.name.clone();
        function.line = line;
        function.public = twin.public;
        function.prot = twin.prot;
        function.open = twin.open;
        function.over = twin.over;
        function.cond = twin.cond.clone();
        function.params[0].ty.mutable = false;
        function.ret = Some(TypeName { name: "Self".to_string(), borrowed: false, mutable: false, args: Vec::new(), size: None, line });
        function.body = Block { stmts: vec![take, Stmt::Expr { expr: work, must_be_void: false }], tail: Some(own()), line, level: None };
        all.push(function);
    }
    Ok(all)
}

/// A function with the mark looks at its value and gives a new one.
fn checks(program: &Program, errors: &mut Vec<Error>) {
    let in_traits = program.traits.iter().flat_map(|decl| decl.functions.iter());
    for function in program.functions.iter().chain(in_traits).filter(|function| function.name.ends_with('~') && !function.default_body) {
        let name = function.name.rsplit('.').next().unwrap_or(&function.name);
        let looks = function.params.first().is_some_and(|param| param.name == "self" && !param.ty.mutable);
        let gives = function.ret.as_ref().is_some_and(|ret| ret.name != "void");
        if !looks || !gives {
            let message = format!("the mark `~` says that a method leaves its value alone and gives a new one, so it is `fn {name}(&self, ..) -> Self`");
            errors.push(Error::new(function.line, "wrong-kind", message));
        }
    }
}

fn second_names(program: &mut Program, errors: &mut Vec<Error>) {
    for MemberSyn { scope: place, real, alias, line, public, prot } in std::mem::take(&mut program.member_syns) {
        let scope = place.join(".");
        let (from, to) = (format!("{scope}.{real}"), format!("{scope}.{alias}"));
        let found: Vec<Function> = program.functions.iter().filter(|function| function.name == from && std_line(function.line) == std_line(line)).cloned().collect();
        let short = scope.rsplit('.').next().unwrap_or(&scope);
        if found.is_empty() {
            // It may be a type or a `cat`, and then it is what the same line is in a `cat`.
            if !real.contains(['~', '!', '?']) && real != "self" && crate::ast::Prim::from_name(&alias).is_none() {
                let target = AliasTarget::Path(real.split('.').map(str::to_string).collect());
                program.aliases.push(Alias { target, name: Some(alias), line, scope: place, public, prot, params: Vec::new() });
            } else if !program.broken.contains(&from) {
                errors.push(Error::new(line, "unknown-name", format!("`{short}` has no method `{real}` that `{alias}` could be a second name for")));
            }
            continue;
        }
        if program.functions.iter().any(|function| function.name == to && std_line(function.line) == std_line(line)) {
            errors.push(Error::new(line, "name-taken", format!("`{short}` already has a method called `{alias}`")));
            continue;
        }
        for mut function in found {
            function.name = to.clone();
            function.key = to.clone();
            function.public |= public;
            function.prot |= prot && !function.public;
            program.functions.push(function);
        }
    }
}
