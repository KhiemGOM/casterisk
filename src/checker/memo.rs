//! The rules of a `memo fn` (section 3). `memo.rs` makes the functions.

use super::*;
use crate::memo::MEMO;

impl Checker {
    /// A `memo fn` with a wrong header is left out, so that the functions made of it give no errors of their own.
    pub(super) fn memo_headers(&mut self, program: &mut Program) {
        let mut wrong: Vec<(usize, String)> = Vec::new();
        for function in program.functions.iter().filter(|function| function.memo.is_some()) {
            if let Err(error) = self.memo_header(function) {
                self.errors.push(error);
                let name = crate::memo::written(&function.name);
                self.poisoned_items.insert(name.clone());
                wrong.push((function.line, name));
            }
        }
        program.functions.retain(|function| wrong.is_empty() || !wrong.contains(&(function.line, crate::memo::written(&function.name))));
    }

    /// What a `memo fn` takes must be able to be a key, and its answer must be able to be copied.
    fn memo_header(&self, function: &Function) -> Result<()> {
        let sig = &self.fns[&function.key];
        for (param, ty) in function.params.iter().zip(&sig.params).filter(|(param, _)| param.name != MEMO) {
            if matches!(self.types.parts(*ty), Some((Head::Ref, _))) || matches!(self.kind(*ty), K::RefStr | K::RefAscii) {
                continue;
            }
            if self.holds_borrow(*ty) {
                return Err(Error::not_supported(param.line, &format!("the argument `{}` of a `memo fn`, which holds a borrow and is no borrow itself, is", param.name)));
            }
            if !self.can(*ty, Ask::Key) || !self.can(*ty, Ask::Clone) {
                let message = format!("a `memo fn` finds its answers by its arguments, so each one must be able to be a key of a `Map`, and `{}` is {}; a borrow is no part of the key", param.name, self.types.describe(*ty));
                return Err(Error::new(param.line, "missing-trait", message));
            }
        }
        if self.holds_borrow(sig.ret) {
            return Err(Error::not_supported(function.line, "a `memo fn` that gives a borrow is"));
        }
        if !self.can(sig.ret, Ask::Clone) {
            let message = format!("a `memo fn` gives the same answer again, so it must be able to be copied or cloned, and {} cannot be", self.types.describe(sig.ret));
            return Err(Error::new(function.line, "missing-trait", message));
        }
        Ok(())
    }

    /// Inside a `memo fn`, a call of itself looks for the answer first. Its borrows must be the ones that this call got, because
    /// they are no part of the key.
    pub(super) fn memo_call(&mut self, name: &mut String, args: &mut Vec<Arg>, slots: &[usize], line: usize) -> Result<()> {
        let Some((of, look)) = &self.memo else { return Ok(()) };
        if name.strip_prefix("glob.") != Some(of.as_str()) {
            return Ok(());
        }
        let sig = &self.fns[of];
        for (arg, slot) in args.iter().zip(slots) {
            if !matches!(self.types.parts(sig.params[*slot]), Some((Head::Ref, _))) && !matches!(self.kind(sig.params[*slot]), K::RefStr | K::RefAscii) {
                continue;
            }
            let wanted = &sig.names[*slot];
            let mut value = &arg.value;
            // `&*items` is `items`.
            while let ExprKind::Unary(UnOp::Borrow, inner) = &value.kind {
                let ExprKind::Unary(UnOp::Deref, inner) = &inner.kind else { break };
                value = inner;
            }
            let same = matches!(&value.kind, ExprKind::Name(name) if name == wanted && self.lookup(name).is_some_and(|local| self.param_ids.contains(&local.id)));
            if !same {
                let message = format!("`{wanted}` is a borrow, so it is no part of the key of this `memo fn`; when the function calls itself, it passes `{wanted}` on unchanged (a place in it can be a number, such as `i: usize`)");
                return Err(Error::new(arg.value.line, "memo-argument", message));
            }
        }
        let first = usize::from(sig.names.first().is_some_and(|first| first == "self"));
        *name = format!("glob.{look}");
        let memo = self.lookup(MEMO).expect("the argument of the work function");
        args.insert(first, Arg { name: Some(MEMO.to_string()), value: Expr::typed(ExprKind::Name(MEMO.to_string()), line, memo.ty) });
        Ok(())
    }

    /// It may only compute: what it prints or reads would not happen every time.
    pub(super) fn memo_output(&mut self, program: &Program) {
        let works: Vec<&Function> = program.functions.iter().filter(|function| function.memo.is_some()).collect();
        if works.is_empty() {
            return;
        }
        let functions: HashMap<&str, &Function> = program.functions.iter().map(|function| (function.key.as_str(), function)).collect();
        for work in works {
            let mut seen = HashSet::from([work.key.clone()]);
            // Each function with the line in the `memo fn` that led to it.
            let mut todo = vec![(work.key.clone(), None)];
            let mut found: Option<(usize, String)> = None;
            while let (Some((key, from)), None) = (todo.pop(), &found) {
                let Some(function) = functions.get(key.as_str()) else { continue };
                function.body.walk(&mut |part| {
                    if let ExprKind::Call { name, .. } | ExprKind::FnName(name) = &part.kind {
                        let name = name.strip_prefix("glob.").unwrap_or(name);
                        let line = from.unwrap_or(part.line);
                        let reads = functions.get(name).is_some_and(|called| called.native && crate::mode::std_line(called.line) && name.starts_with("read."));
                        // `print.text` only makes a text.
                        if matches!(name, "print" | "print.error") || reads {
                            found.get_or_insert((line, if reads { "reads" } else { "prints" }.to_string()));
                        } else if seen.insert(name.to_string()) {
                            todo.push((name.to_string(), Some(line)));
                        }
                    }
                    true
                });
            }
            if let Some((line, what)) = found {
                let message = format!("`{}` is a `memo fn`, so it may only compute, and this {what}; that would not happen every time", work.name);
                self.errors.push(Error::new(line, "memo-output", message));
            }
        }
    }
}
