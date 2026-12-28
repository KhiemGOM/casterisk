//! The call of a method that std declares in a block for `$Iter<T>`: everything that can be looped over
//! (`src/std/core_blocks.cst`). The Rust of each line is in `src/native.rs`.

use super::methods::Receiver;
use super::*;

impl Checker {
    /// `nums.count()`, `nums.fold.all(0, f)` and the others. `item` is what a loop gives. The line of std is chosen by it.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn loop_line_call(
        &mut self,
        target: &Expr,
        receiver: Receiver,
        item: Ty,
        full: &str,
        marked: bool,
        args: &mut [crate::ast::Arg],
        given: &[String],
        opens: &mut bool,
        line: usize,
        iter_ok: bool,
    ) -> Result<Ty> {
        if matches!(receiver, Receiver::List(_, elem) if self.types.is_unbound_any(elem)) {
            let message = "the type of the items is not known yet here; say it with a type, such as `mut v: Vec<i32> = Vec[];`";
            return Err(Error::new(line, "type-unknown", message));
        }
        self.loop_can(full, target, receiver, line)?;
        let sigs = self.loop_lines(full);
        let blocks: Vec<Ty> = sigs.iter().map(|sig| self.types.parts(sig.params[0]).map(|(_, parts)| parts[0]).expect("a loop")).collect();
        let meant = self.types.lines_for(&blocks, item, false);
        // A line for a trait of C* is for a type that can have it. The built-in types without it are named by the message.
        let traits = |this: &Self, block: Ty| match this.types.parts(this.peel(block).0) {
            Some((Head::Param(id), _)) => this.types.params[id].bounds.iter().map(|(name, _)| name.clone()).collect::<Vec<String>>(),
            _ => Vec::new(),
        };
        let own = self.peel(item).0;
        let can_have = matches!(self.types.parts(own), Some((Head::Struct(_) | Head::Union(_) | Head::Param(_), _)));
        let last = meant.last().copied().filter(|at| can_have || traits(self, blocks[*at]).iter().all(|name| self.traits_of(own).iter().any(|(have, _)| have == name)));
        let Some(last) = last else {
            let mut takes: Vec<String> = Vec::new();
            for block in &blocks {
                let named: Vec<String> = traits(self, *block).iter().map(|name| format!("`{}`", name)).collect();
                let label = match self.types.line_label(*block).as_str() {
                    _ if !named.is_empty() => format!("types with {}", named.join(" and ")),
                    "Integer" => "whole numbers".to_string(),
                    "Float" => "decimals".to_string(),
                    "T" if blocks.len() > 1 => continue,
                    other if matches!(self.types.parts(self.peel(*block).0), Some((Head::Param(id), _)) if self.types.params[id].copy) => format!("items of the type `{other}` that can be copied"),
                    other => format!("items of the type `{other}`"),
                };
                if !takes.contains(&label) {
                    takes.push(label);
                }
            }
            let message = format!("`{full}` is for {}, but the items are {}", takes.join(" or "), self.types.describe(item));
            return Err(Error::new(line, "type-mismatch", message));
        };
        let item = if self.types.reads_number(blocks[last]) { self.plain_number(item) } else { item };
        let view = self.types.con(Head::Iter, vec![item]);
        let kept = |this: &mut Self, at: usize| {
            let mut sig = sigs[at].clone();
            for (param, name) in sig.params.iter_mut().zip(&sig.names) {
                if let Some((Head::Fn { panics, mutable, .. }, parts)) = this.types.parts(*param) {
                    if crate::native::needs(&format!("$Iter.{full}"), &format!("kept_{name}")) {
                        *param = this.types.con(Head::Fn { panics, mutable, owned: true, lent: false, sent: false }, parts);
                    }
                }
            }
            sig
        };
        // Lines for the same items differ in their arguments: the first one that takes them.
        if meant.len() > 1 {
            self.settle_args(args)?;
        }
        for at in &meant[..meant.len() - 1] {
            let sig = kept(self, *at);
            let (snapshot, saved, before) = (self.snapshot(), args.to_vec(), *opens);
            if let Ok(ty) = self.list_sig_call(sig, view, full, marked, args, given, opens, line, iter_ok) {
                return Ok(ty);
            }
            self.restore(snapshot);
            args.clone_from_slice(&saved);
            *opens = before;
        }
        let sig = kept(self, last);
        self.list_sig_call(sig, view, full, marked, args, given, opens, line, iter_ok).map_err(|error| {
            if meant.len() == 1 || error.code != "type-mismatch" {
                return error;
            }
            // Say every form of the argument that differs, not only the one of the last line.
            let forms = (1..sigs[last].params.len()).map(|place| {
                let mut each: Vec<String> = meant.iter().filter_map(|at| sigs[*at].params.get(place)).map(|ty| self.types.describe(*ty)).collect();
                each.dedup();
                each
            });
            match forms.into_iter().find(|each| each.len() > 1) {
                Some(each) => Error::new(error.line, "type-mismatch", format!("`{full}` takes {} here, and this is none of them", each.join(" or "))),
                None => error,
            }
        })
    }

    /// What the Rust of a line needs from the loop: `v_back` walks it from the back, `v_again` starts it again.
    pub(super) fn loop_can(&self, full: &str, target: &Expr, receiver: Receiver, line: usize) -> Result<()> {
        let key = format!("$Iter.{full}");
        // Both ask for the items by position, and what a variable holds must be able to give them.
        let places = self.types.through_places(full, target);
        let by_position = "`map`, `step`, `take`, `skip` and `rev` keep the position of every item, and other lazy lists do not know it; collect the list first";
        if crate::native::needs(&key, "v_back") && matches!(receiver, Receiver::Iter(_)) && !self.types.walks_back(target).2 && !places {
            return Err(Error::new(line, "no-method", format!("`{full}()` works on text, a list and a range with an end; {by_position}")));
        }
        // `v_held`: a value that holds its items. A lazy list gives them already.
        if crate::native::needs(&key, "v_held") && matches!(receiver, Receiver::Iter(_)) {
            return Err(Error::new(line, "no-method", format!("this is a lazy list already, so it has no `{full}`")));
        }
        // `v_kept`: only a lazy list has it, because a list would start again each time.
        if (crate::native::needs(&key, "v_kept") || crate::native::needs(&key, "v_it.peekable()")) && !matches!(receiver, Receiver::Iter(_)) {
            let message = format!("{} has no `{full}`; take a lazy list first, such as `mut it = list.iter();`", self.types.describe(target.ty));
            return Err(Error::new(line, "no-method", message));
        }
        if crate::native::needs(&key, "v_peek") && !matches!(target.kind, ExprKind::Name(_)) {
            return Err(Self::not_peekable(full, line));
        }
        if crate::native::needs(&key, "at_it") && !self.types.by_position(target) {
            return Err(Error::new(line, "no-method", format!("`{full}` works on a list and a range with an end; {by_position}")));
        }
        if places || crate::native::needs(&key, "at_it") {
            if let Some(kept) = crate::types::Types::loops_in(target) {
                kept.walk();
            }
        }
        if crate::native::needs(&key, "v_again") && self.cannot_restart(target) {
            let message = format!("`{full}()` needs a lazy list that can start again, so one after a `mut fn`, from `read` or behind `&mut` is not supported yet; collect it first");
            return Err(Error::new(line, "not-supported", message));
        }
        // What cannot be copied as a loop gives its items again from a list of them.
        if crate::native::needs(&key, "v_again") && !self.types.starts_again(target) {
            let item = match receiver {
                Receiver::Iter(item) => item,
                _ => return Ok(()),
            };
            if !self.types.copyable(item) && self.lacks(item, Ask::Clone).is_some() {
                let message = format!("`{full}()` gives the items again, and {} has no `clone`, so it is", self.types.describe(item));
                return Err(Error::not_supported(line, &message));
            }
        }
        Ok(())
    }

    /// A lazy list made with a `mut fn`, or one that reads, cannot be started again.
    fn cannot_restart(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Method { target, args, .. } => {
                args.iter().any(|arg| self.is_mut_fn(&arg.value) || self.cannot_restart(&arg.value)) || self.cannot_restart(target)
            }
            // `(&mut it).cycle()`: what was taken from `it` is gone.
            ExprKind::Unary(crate::ast::UnOp::BorrowMut, _) => true,
            ExprKind::RangeIter(inner) => matches!(self.types.parts(inner.ty), Some((Head::RefMut, _))),
            _ => false,
        }
    }

    /// A `mut fn`: a lambda written so, or a value of that type.
    fn is_mut_fn(&self, expr: &Expr) -> bool {
        matches!(&expr.kind, ExprKind::Lambda { mutable: true, .. })
            || matches!(self.types.parts(expr.ty), Some((Head::Fn { mutable: true, .. }, _)))
    }

}

impl Checker {
    /// `it.next()`, `it.peek()` and `it.any?(f)` on a lazy list that is kept: a line of `$Iter` with `&mut self` changes it, so it
    /// needs `mut` (LB4a). `None` for a value that is used up here.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lazy_place_method(&mut self, target: &mut Expr, full: &str, marked: bool, args: &mut [crate::ast::Arg], given: &[String], opens: &mut bool, line: usize) -> Result<Option<Ty>> {
        let key = format!("$Iter.{full}");
        if !self.loop_changes.contains(&key) || !Self::kept_place(target) {
            return Ok(None);
        }
        let Some(ty) = self.peek_type(target) else { return Ok(None) };
        let item = match self.types.parts(self.peel(ty).0) {
            // What a range has itself, such as `has?`, only looks at it.
            Some((Head::Range | Head::RangeFrom, _)) if self.has_built_in(ty, full) => return Ok(None),
            Some((Head::Iter | Head::DynIter | Head::Range | Head::RangeFrom, parts)) => parts[0],
            // `P impl Iterator<T>`: its items.
            Some((Head::Param(id), _)) if self.types.params[id].iter_item.is_some() => self.types.params[id].iter_item.expect("checked"),
            _ => return Ok(None),
        };
        // `peek()`, `peek.&mut()` and `next.where(f)` need a lazy list made with `peekable()` (LB4b).
        if crate::native::needs(&key, "v_peek") {
            let peekable = match &target.kind {
                ExprKind::Name(name) => self.lookup(name).is_some_and(|local| self.peekable_locals.contains(&local.id)),
                _ => false,
            };
            if !peekable {
                return Err(Self::not_peekable(full, line));
            }
        }
        let place = self.place(target, line)?;
        if !place.data_mutable {
            return Err(place.not_mutable(line));
        }
        // A kept range is walked through `&mut`, so what is taken from it is gone.
        let (whole, borrowed) = self.peel(place.ty);
        if matches!(self.types.parts(whole), Some((Head::Range | Head::RangeFrom, _))) {
            let through = if borrowed == Some(true) { place.ty } else { self.types.con(Head::RefMut, vec![place.ty]) };
            let mut range = std::mem::replace(target, Expr::new(ExprKind::Unit, line));
            range.ty = place.ty;
            let range = Expr::typed(ExprKind::Unary(crate::ast::UnOp::BorrowMut, Box::new(range)), line, through);
            *target = Expr::typed(ExprKind::RangeIter(Box::new(range)), line, self.types.con(Head::Iter, vec![item]));
        }
        self.loop_line_call(target, Receiver::Iter(item), item, full, marked, args, given, opens, line, false).map(Some)
    }

    /// `it = list.take(2);`: the variable holds one type of Rust, so the new lazy list must be made in the same way.
    pub(super) fn new_loop(&self, target: &mut Expr, value: &Expr) -> Result<()> {
        let ExprKind::Name(name) = &target.kind else { return Ok(()) };
        let Some(kept) = self.lookup(name).and_then(|local| self.lazy_locals.get(&local.id)).cloned() else { return Ok(()) };
        if self.types.loop_shape(value) != kept.shape {
            return Err(Error::not_supported(value.line, "giving a variable a lazy list that is made in another way than its first one is"));
        }
        if let Some(other) = Types::loops_in(value) {
            if kept.walked.get() {
                other.walk();
            } else if !std::rc::Rc::ptr_eq(other, &kept) {
                kept.from.borrow_mut().push(other.clone());
            }
        }
        target.kept_loop = Some(kept);
        Ok(())
    }

    /// A place that keeps a lazy list: a variable, a field, an item, or what a borrow points at.
    pub(super) fn kept_place(target: &Expr) -> bool {
        matches!(target.kind, ExprKind::Name(_) | ExprKind::Field(..) | ExprKind::Dot(..) | ExprKind::Index(..) | ExprKind::IndexMany(..) | ExprKind::Unary(crate::ast::UnOp::Deref, _))
    }

    fn not_peekable(full: &str, line: usize) -> Error {
        let message = format!("`{full}` needs a lazy list made with `peekable()`, such as `mut it = list.iter().peekable();`");
        Error::new(line, "no-method", message)
    }

}
