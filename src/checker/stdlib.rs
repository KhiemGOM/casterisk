//! What a program does with `std` that no line of std text can say: a part of it that does not exist, a file read while
//! compiling, and what can go to another thread.

use super::*;

/// Parts of `std` that the docs name and nothing builds (library.md: "`net` waits; the web is far away").
const STD_LATER: &[&str] = &["net"];

/// The mistake in an `import std.x...` when no part is called `x`.
pub(super) fn no_part(path: &[String], line: usize) -> Error {
    match path.get(1) {
        Some(part) if STD_LATER.contains(&part.as_str()) => Error::not_supported(line, &format!("`std.{part}` is")),
        _ => {
            let parts: Vec<String> = crate::stdc::TEXT_PARTS.iter().map(|part| format!("`std.{part}`")).collect();
            let message = format!("`std` has no part called `{}`; the parts are {}", path[1..].join("."), parts.join(", "));
            Error::new(line, "unknown-name", message)
        }
    }
}

// -- Writing piece by piece, and a file read while compiling (LB13b, library.md section 8, spec section 10) ----

impl Checker {
    /// `file.embed("level.txt")`: the file next to the C* file, read while compiling. The path becomes absolute here, so the
    /// writer can give it to `include_str!`.
    pub(super) fn file_argument(&mut self, name: &str, value: &mut Expr) -> Result<()> {
        let ExprKind::Str(text) = &value.kind else {
            let message = format!("the path of `{name}` must be a text literal, because the file is read while compiling");
            return Err(Error::new(value.line, "not-const", message));
        };
        let folder = crate::files::folder(value.line).unwrap_or(&self.folder);
        let full = folder.join(text);
        // A library reads nothing of the program that uses it, or of the computer. The text of the path is asked first, and then a link.
        if let Some(library) = crate::files::library_folder(value.line) {
            let depth = folder.strip_prefix(library).map_or(0, |below| below.components().count());
            let elsewhere = || matches!((library.canonicalize(), full.canonicalize()), (Ok(library), Ok(file)) if !file.starts_with(&library));
            if crate::files::leaves(depth, text) || elsewhere() {
                let message = format!("`{name}` cannot read `{text}`, because it is outside the folder of this library");
                return Err(Error::new(value.line, "no-file", message));
            }
        }
        // The name of a device, such as `NUL`, can be read here and not by `rustc`.
        let why = match std::fs::read_to_string(&full) {
            Ok(_) if full.is_file() => None,
            Ok(_) => Some("it is not a file".to_string()),
            Err(error) => Some(error.to_string()),
        };
        if let Some(why) = why {
            let message = format!("`{name}` cannot read `{text}` next to this file: {why}");
            return Err(Error::new(value.line, "no-file", message));
        }
        let full = std::path::absolute(&full).unwrap_or(full);
        value.kind = ExprKind::Str(full.to_string_lossy().into_owned());
        Ok(())
    }

    /// `print(a, b, to: &mut out)` is `out.write("..")` with the text that `print` makes: the trait `Writer` of std, or a class
    /// that wrote the method. `values` are checked already.
    pub(super) fn print_to(&mut self, expr: &mut Expr, line: usize) -> Result<Ty> {
        let ExprKind::Call { args, .. } = &mut expr.kind else { unreachable!("a `print`") };
        let at = args.iter().position(|arg| arg.name.as_deref() == Some("to")).expect("the caller found it");
        let mut to = args.remove(at).value;
        let values = std::mem::take(args);
        let snapshot = self.snapshot();
        self.place_ok = true;
        let found = self.expr(&mut to.clone(), None);
        let described = found.as_ref().map(|ty| self.types.describe(*ty)).unwrap_or_default();
        let borrow = matches!(found.as_ref().ok().and_then(|ty| self.types.parts(*ty)), Some((Head::RefMut, _)));
        self.restore(snapshot);
        found?;
        let to_line = to.line;
        let wrong = move || {
            let message = format!("`to:` takes a writer as `&mut`: a `str`, or a class with `fn write(&mut self, text: &str)`; this is {described}");
            Error::new(to_line, "type-mismatch", message)
        };
        if !borrow {
            return Err(wrong());
        }
        if let ExprKind::Unary(UnOp::BorrowMut, inner) = to.kind {
            to = *inner;
        }
        let mut text = Expr::new(ExprKind::Call { name: "print.text".to_string(), marked: false, args: values, opens: false, fills: Vec::new() }, line);
        (text.ty, text.kept) = (REF_STR, true);
        let args = vec![Arg { name: None, value: text }];
        expr.kind = ExprKind::Method { target: Box::new(to), path: vec!["write".to_string()], marked: false, args, opens: false };
        let ty = self.expr(expr, None).map_err(|error| match error.code {
            "no-method" | "not-supported" | "type-mismatch" | "wrong-argument-count" | "missing-trait" | "no-match" => wrong(),
            _ => error,
        })?;
        if self.kind(ty) != K::Void { Err(wrong()) } else { Ok(ty) }
    }
}

// -- What can go to another thread (`Send`), and what two threads can use at once (`Sync`) -------------------

impl Checker {
    /// What in this type keeps it on its thread, if anything does. `sent`: it goes to another thread for good (Rust's `Send` and
    /// `'static`). If not, two threads use it at once (`Sync`), and a borrow is fine.
    pub(super) fn stays_here(&self, ty: Ty, sent: bool) -> Option<String> {
        Some(match self.lacks(ty, if sent { Ask::Send } else { Ask::Sync })? {
            Lack::Borrow => "a borrow".to_string(),
            Lack::Held(what) => what.to_string(),
            Lack::Fn => "a function".to_string(),
            Lack::Lazy(_) => "a lazy list".to_string(),
            Lack::Any(_) => "an `any`".to_string(),
            Lack::Param(id) => format!("a `{}` that is not known to have `{}`", self.types.params[id].name, if sent { "Send" } else { "Sync" }),
            Lack::Class(id) => format!("a `{}`", self.types.structs[id].name.rsplit('.').next().unwrap_or_default()),
            Lack::Plain => self.types.describe(ty),
        })
    }

    /// A whole number or a `bool`: what an `Atomic` holds.
    pub(super) fn atomic(&self, ty: Ty) -> bool {
        match self.kind(ty) {
            K::Int | K::Bool => true,
            K::Con(Head::Param(id)) => self.types.params[id].atom,
            _ => false,
        }
    }

    /// The function that a thread runs: what it takes along must be able to go there.
    pub(super) fn crosses(&mut self, value: &Expr, sent: bool) -> Result<()> {
        let line = value.line;
        let mut carried: Vec<(Ty, usize)> = Vec::new();
        match &value.kind {
            ExprKind::Lambda { captures, .. } => {
                if !sent {
                    carried.extend(std::mem::take(&mut self.last_lambda_used).into_iter().map(|ty| (ty, line)));
                }
                carried.extend(captures.iter().flatten().map(|capture| (capture.value.ty, capture.line)));
            }
            ExprKind::FnName(_) => {}
            // An argument that goes on to a thread has it in its type, so whoever gave it was asked.
            _ if sent && matches!(self.types.parts(value.ty), Some((Head::Fn { sent: true, .. }, _))) => {}
            _ if sent && !self.is_kept_fn(value.ty) => {
                let message = "a thread keeps its function, so it must own what it uses, but this one only borrows; give a lambda with a list, as in `fn(; name) => ...`";
                return Err(Error::new(line, "not-owned", message));
            }
            _ => return Err(Error::not_supported(line, "giving a thread a function from a field, a list or a call is")),
        }
        for (ty, at) in carried {
            if let Some(what) = self.stays_here(ty, sent) {
                let why = if sent { "which cannot go to another thread" } else { "and two threads cannot use that at once" };
                let message = format!("this thread uses {}, which holds {what}, {why}", self.types.describe(ty));
                return Err(Error::new(at, "missing-trait", message));
            }
        }
        Ok(())
    }
}
