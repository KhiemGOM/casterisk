//! The built-in calls that are written with a type: `read<T>()`, `cast<T>(x)`, `x.as<T>()` and the others.
//! The parser knows one shape for all of them: a name, `<types>`, then `(`. This file knows the names.

use crate::ast::*;
use crate::error::{Error, Result};

/// One built-in call with a written type.
pub struct Written {
    /// The name, with its dots.
    pub path: &'static str,
    /// It can stand alone: `cast<T>(x)`.
    pub alone: bool,
    /// It can come after a value: `x.cast<T>()`.
    pub after_value: bool,
    /// It can have the mark: `cast!<T>(x)`.
    pub mark: bool,
    /// After a value it takes nothing, so only `()` can follow.
    pub empty_after_value: bool,
}

pub const WRITTEN: &[Written] = &[
    Written { path: "as", alone: true, after_value: true, mark: false, empty_after_value: true },
    Written { path: "cast", alone: true, after_value: true, mark: true, empty_after_value: true },
];

/// The built-in call that the last names of `path` spell, and how many names it takes. `whole` says that the
/// names are all there is: no value stands before them.
pub fn find(path: &[String], whole: bool) -> Option<(&'static Written, usize)> {
    let last = path.last()?;
    let marked = last.ends_with('!');
    WRITTEN.iter().find_map(|entry| {
        let parts: Vec<&str> = entry.path.split('.').collect();
        if parts.len() > path.len() || (marked && !entry.mark) {
            return None;
        }
        let tail = &path[path.len() - parts.len()..];
        let same = tail.iter().zip(&parts).enumerate().all(|(at, (have, want))| if at + 1 == parts.len() { have.trim_end_matches('!') == *want } else { have == want });
        let alone = whole && parts.len() == path.len();
        (same && if alone { entry.alone } else { entry.after_value }).then_some((entry, parts.len()))
    })
}

/// The type between `<` and `>`, and how `as` names it.
pub struct WrittenType {
    pub ty: TypeName,
    /// The type in one word, for the function that a class writes with `fn as<T>`.
    pub target: String,
    /// The type is one plain name.
    pub plain: bool,
}

/// Builds the node of a built-in call. `value` is what stands before the name, if anything does.
pub fn written(entry: &Written, value: Option<Expr>, marked: bool, written: WrittenType, mut args: Vec<Arg>, named: bool, line: usize) -> Result<Expr> {
    let WrittenType { ty, target, plain } = written;
    let alone = value.is_none();
    let value = match value {
        Some(value) => value,
        None => {
            if named || args.len() != 1 {
                return Err(Error::new(line, "wrong-argument-count", format!("`{}<T>(x)` takes one value", entry.path)));
            }
            args.remove(0).value
        }
    };
    let kind = if entry.path == "cast" {
        ExprKind::CheckedCast { value: Box::new(value), to: ty, marked }
    } else if alone || !plain {
        // `as<T>(x)` is `x as T`, and so is `x.as<&[i32]>()`.
        ExprKind::Cast(Box::new(value), ty)
    } else {
        ExprKind::Method { target: Box::new(value), path: vec![format!("op_as_{target}")], marked: false, args: Vec::new(), opens: false }
    };
    Ok(Expr::new(kind, line))
}

/// A call that the language builds in by name, with no written type: `Some(x)`, `Ok(x)`, `Err(e)`,
/// `print.error(..)`, `x.bit.and(y)`, `read.line()`. `None` means it is an ordinary call. The arguments are taken
/// only when the call is built in.
pub fn call(callee: &Expr, args: &mut Vec<Arg>, named: bool, line: usize) -> Result<Option<Expr>> {
    let kind = match &callee.kind {
        ExprKind::Name(name) if matches!(name.as_str(), "Some" | "Ok" | "Err") => {
            if named {
                return Err(Error::not_supported(line, "named arguments are"));
            }
            // `Ok()` and `Some()`: success with nothing inside (section 3).
            if args.is_empty() && name != "Err" {
                let unit = Box::new(Expr::new(ExprKind::Unit, line));
                if name == "Some" { ExprKind::Some(unit) } else { ExprKind::Ok(unit) }
            } else {
                if args.len() != 1 {
                    let message = format!("`{name}` takes 1, but got {}", args.len());
                    return Err(Error::new(line, "wrong-argument-count", message));
                }
                let inner = Box::new(args.remove(0).value);
                match name.as_str() {
                    "Some" => ExprKind::Some(inner),
                    "Ok" => ExprKind::Ok(inner),
                    _ => ExprKind::Err(inner),
                }
            }
        }
        // `print.error(...)` goes to stderr (section 10).
        ExprKind::Dot(inner, op) if matches!(&inner.kind, ExprKind::Name(name) if name == "print") && op.trim_end_matches('!') == "error" => {
            ExprKind::Call { name: "print.error".to_string(), marked: op.ends_with('!'), args: std::mem::take(args), opens: false, fills: Vec::new() }
        }
        _ => return Ok(None),
    };
    Ok(Some(Expr::new(kind, callee.line)))
}
