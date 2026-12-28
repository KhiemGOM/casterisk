//! Methods on lists from `docs/library.md`, section 2. The writer (`writer.rs`, `line_call`) has the Rust.

use super::methods::Receiver;
use super::*;

impl Checker {
    /// The lines that std has for `full` in the blocks for `[T]` and then those for `Vec<T>` (`src/std/core_blocks.cst`), and
    /// whether only a `Vec` has it.
    pub(super) fn list_lines(&self, full: &str) -> Vec<(Sig, bool)> {
        let of = |owner: &str| {
            let key = format!("{owner}.{full}");
            let keys = self.versions.get(&key).filter(|_| crate::native::has(&key)).cloned().unwrap_or_default();
            keys.iter().map(|key| self.fns[key].clone()).collect::<Vec<Sig>>()
        };
        let (every, vec) = (of("["), of("Vec"));
        every.into_iter().map(|sig| (sig, false)).chain(vec.into_iter().map(|sig| (sig, true))).collect()
    }

    /// The first of those lines. Lines of one name have the same mark and the same kind of `self`.
    pub(super) fn list_sig(&self, full: &str) -> Option<(Sig, bool)> {
        self.list_lines(full).into_iter().next()
    }

    /// Does every method of this name in std text change its value? Then `grid[i].push(x)` reaches the item to change it.
    pub(super) fn always_changes(&self, full: &str) -> bool {
        let owners = ["[", "Vec", "$Iter", "Option", "Result"].iter().copied().chain(crate::native::TEXT_TYPES.iter().copied());
        let keys: Vec<&String> = owners.filter_map(|owner| self.versions.get(&format!("{owner}.{full}"))).flatten().collect();
        !keys.is_empty() && keys.iter().all(|key| self.fns[*key].params.first().is_some_and(|first| matches!(self.types.parts(*first), Some((Head::RefMut, _)))))
    }

    /// The same for `base[i].full(..)`, where `base` is a class with `[]`: the item may be of a class itself.
    pub(super) fn item_changes(&mut self, slot: &Expr, full: &str) -> bool {
        let base = match &slot.kind {
            ExprKind::Index(base, _) | ExprKind::IndexMany(base, _) => base,
            _ => return false,
        };
        let found = self.peek_type(base).map(|ty| self.peel(ty).0).and_then(|ty| self.types.parts(ty));
        if let Some((Head::Struct(id), args)) = found {
            let gives = self.versions.get(&format!("{}.op_index", self.types.structs[id].name)).map(|keys| self.peel(self.fns[&keys[0]].ret).0);
            let item = gives.map(|ty| match self.types.parts(ty) {
                Some((Head::Param(param), _)) => self.types.structs[id].params.iter().position(|own| *own == param).and_then(|at| args.get(at).copied()).unwrap_or(ty),
                _ => ty,
            });
            if let Some((head, parts)) = item.and_then(|ty| self.types.parts(self.peel(ty).0)) {
                let owner = match head {
                    Head::Struct(item) => Some(self.types.structs[item].name.clone()),
                    _ => self.native_name(head, parts.len()),
                };
                if let Some(keys) = owner.and_then(|owner| self.versions.get(&format!("{owner}.{full}"))) {
                    return keys.iter().all(|key| self.needs_place(&self.fns[key]));
                }
            }
        }
        self.always_changes(full)
    }

    /// The line that this call means: the first one whose items fit the list, and whose arguments are ranges where the call
    /// gives a range (`get(1..3)`) and no range where it does not (`get(1)`).
    fn list_line(&mut self, full: &str, inner: Ty, args: &[crate::ast::Arg], line: usize) -> Result<Sig> {
        let mut lines: Vec<Sig> = self.list_lines(full).into_iter().map(|(sig, _)| sig).collect();
        if lines.len() > 1 {
            let last = lines[lines.len() - 1].clone();
            let mut takes: Vec<String> = lines.iter().map(|sig| self.types.describe(self.peel(sig.params[0]).0)).collect();
            lines.retain(|sig| self.fits_shape(self.peel(sig.params[0]).0, inner, &sig.generics, &mut std::collections::HashMap::new()));
            if lines.is_empty() {
                takes.dedup();
                let message = format!("`{full}` is for {}, but this is {}", takes.join(" or "), self.types.describe(inner));
                return Err(Error::new(line, "type-mismatch", message));
            }
            let ranges: Vec<bool> = args.iter().map(|arg| self.is_range(&arg.value)).collect();
            lines.retain(|sig| ranges.iter().zip(&sig.params[1..]).all(|(range, wanted)| *range == self.types.takes_range(*wanted)));
            if lines.is_empty() {
                return Ok(last);
            }
        }
        // Two lines that differ in `T` and `&T`: the call gives an item, or a borrow of one.
        if lines.len() > 1 && args.len() + 1 == lines[0].params.len() {
            let elem = self.types.parts(inner).filter(|(head, _)| matches!(head, Head::Vec | Head::Array(_) | Head::Slice)).map(|(_, parts)| parts[0]);
            let item_is_borrow = elem.is_some_and(|elem| matches!(self.types.parts(elem), Some((Head::Ref, _))) || matches!(self.kind(elem), K::RefStr | K::RefAscii));
            let gives: Vec<bool> = args.iter().map(|arg| !item_is_borrow && self.is_borrow_value(&arg.value)).collect();
            let fits = |sig: &Sig| gives.iter().zip(&sig.params[1..]).all(|(lent, wanted)| *lent == matches!(self.types.parts(*wanted), Some((Head::Ref, _))));
            if let Some(at) = lines.iter().position(fits) {
                return Ok(lines.swap_remove(at));
            }
        }
        Ok(lines.swap_remove(0))
    }

    /// Items that are given as values of their own, from a list that is only borrowed, are copied.
    pub(super) fn copies_items(&mut self, elem: Ty, full: &str, line: usize) -> Result<()> {
        if let Some(class) = self.lacks(elem, Ask::Clone).and_then(|lack| self.lack_name(&lack)) {
            let message = format!("`{full}` copies the items of a borrowed list, and `{class}` has no `clone`");
            return Err(Error::new(line, "missing-trait", message));
        }
        self.cloned(elem, line).map(|_| ())
    }

    /// The line that std gives `full` for everything that can be looped over, in the block `$Iter<T>`.
    pub(super) fn loop_sig(&self, full: &str) -> Option<Sig> {
        let key = format!("$Iter.{full}");
        self.fns.get(&key).filter(|_| crate::native::has(&key)).cloned()
    }

    /// All the lines of that name, in the order of the text.
    pub(super) fn loop_lines(&self, full: &str) -> Vec<Sig> {
        self.versions.get(&format!("$Iter.{full}")).map(|keys| keys.iter().map(|key| self.fns[key].clone()).collect()).unwrap_or_default()
    }

    /// The line of that name for a loop that gives this item.
    pub(super) fn loop_key(&self, full: &str, item: Ty) -> Option<std::rc::Rc<str>> {
        let sigs = self.loop_lines(full);
        let blocks: Vec<Ty> = sigs.iter().map(|sig| self.types.parts(sig.params[0]).map(|(_, parts)| parts[0]).expect("a loop")).collect();
        self.types.lines_for(&blocks, item, false).first().map(|at| sigs[*at].key.as_str().into())
    }

    fn only_a_vec(&self, ty: Ty, full: &str, line: usize) -> Error {
        Error::new(line, "no-method", format!("{} has no `{full}`, because its length cannot change", self.types.describe(ty)))
    }

    /// A method that std declares with `&mut self` (`fill`, `clear`, `resize`): the list is a place that can change,
    /// and the call is typed from the signature. `None` when std has no such method, or the receiver is not a list.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn list_sig_place_method(
        &mut self,
        target: &mut Expr,
        full: &str,
        marked: bool,
        args: &mut [crate::ast::Arg],
        named: &[String],
        opens: &mut bool,
        line: usize,
        iter_ok: bool,
    ) -> Result<Option<Ty>> {
        let Some((first, vec_only)) = self.list_sig(full).filter(|(sig, _)| self.needs_place(sig)) else { return Ok(None) };
        // `map.clear()` belongs to the map code, so the type is looked at first.
        let list = |this: &Self, ty: Ty| matches!(this.types.parts(this.peel(ty).0), Some((Head::Vec | Head::Array(_) | Head::Slice, _)));
        match self.peek_type(target) {
            Some(ty) if target.kept && matches!(self.types.parts(ty), Some((Head::Iter, _))) => {
                self.kept_type(target, false)?;
                return Ok(None);
            }
            Some(ty) if !list(self, ty) => return Ok(None),
            // `1.cmp(2).reverse()`: another type has a line of this name, so the value is checked on a copy.
            None if self.other_block(full).is_some() => {
                let snapshot = self.snapshot();
                let other = self.expr(&mut target.clone(), None).is_ok_and(|ty| !list(self, ty));
                self.restore(snapshot);
                if other {
                    return Ok(None);
                }
            }
            _ => {}
        }
        let place = self.place(target, line)?;
        let (head, elem) = match self.receiver(place.ty, full, line) {
            Ok(Receiver::List(head, elem)) => (head, elem),
            Err(error) => return Err(error),
            Ok(_) => {
                return Err(Error::bug(line, &format!("`{full}` changes a list, and came to {}", self.types.describe(place.ty))));
            }
        };
        if vec_only && !matches!(head, Head::Vec) {
            return Err(self.only_a_vec(place.ty, full, line));
        }
        if !place.data_mutable {
            return Err(place.not_mutable(line));
        }
        if self.types.is_unbound_any(elem) && self.looks_at_item(first.ret) {
            let message = "the type of the items is not known yet here; say it with a type, such as `mut v: Vec<i32> = Vec[];`";
            return Err(Error::new(line, "type-unknown", message));
        }
        let inner = self.peel(place.ty).0;
        let sig = self.list_line(full, inner, args, line)?;
        self.list_sig_call(sig, inner, full, marked, args, named, opens, line, iter_ok).map(Some)
    }

    /// Does the line give a look at an item (`-> Option<&T>`)? A look is a copy or a borrow, which the type of the items decides.
    fn looks_at_item(&self, ty: Ty) -> bool {
        match self.types.parts(ty) {
            Some((Head::Ref, parts)) if matches!(self.types.parts(parts[0]), Some((Head::Param(_), _))) => true,
            Some((Head::RefMut, parts)) if matches!(self.types.parts(parts[0]), Some((Head::Param(_), _))) => true,
            Some((Head::Iter, parts)) if matches!(self.types.parts(parts[0]), Some((Head::Param(_), _))) => true,
            Some((_, parts)) => parts.iter().any(|part| self.looks_at_item(*part)),
            None => false,
        }
    }

    /// A method that std declares with `&self` (`repeat`): it only looks at the list.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn list_sig_method(&mut self, ty: Ty, full: &str, marked: bool, args: &mut [crate::ast::Arg], named: &[String], opens: &mut bool, line: usize, iter_ok: bool) -> Result<Option<Ty>> {
        let Some((sig, vec_only)) = self.list_sig(full).filter(|(sig, _)| !self.needs_place(sig)) else { return Ok(None) };
        let Ok(Receiver::List(head, elem)) = self.receiver(ty, full, line) else { return Ok(None) };
        if vec_only && !matches!(head, Head::Vec) {
            return Err(self.only_a_vec(ty, full, line));
        }
        if self.types.is_unbound_any(elem) && self.looks_at_item(sig.ret) {
            let message = "the type of the items is not known yet here; say it with a type, such as `mut v: Vec<i32> = Vec[];`";
            return Err(Error::new(line, "type-unknown", message));
        }
        let (inner, borrowed) = self.peel(ty);
        let sig = self.list_line(full, inner, args, line)?;
        // `self` and not `&self`: a borrowed list cannot be used up, so its items are copied.
        if (borrowed.is_some() || matches!(head, Head::Slice)) && !matches!(self.types.parts(sig.params[0]), Some((Head::Ref, _))) {
            self.copies_items(elem, full, line)?;
        }
        self.list_sig_call(sig, inner, full, marked, args, named, opens, line, iter_ok).map(Some)
    }

    #[allow(clippy::too_many_arguments)]
    /// `args` are the arguments by position, and `named` the names of the ones that the call gives by name. An argument
    /// with a default in the line is given by name or left out; the others go by position.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn list_sig_call(&mut self, sig: Sig, inner: Ty, full: &str, marked: bool, args: &mut [crate::ast::Arg], named: &[String], opens: &mut bool, line: usize, iter_ok: bool) -> Result<Ty> {
        let by_position = (1..sig.params.len()).filter(|at| !sig.defaults.get(*at).copied().unwrap_or(false)).count();
        if args.len() != by_position {
            let message = format!("`{full}` takes {by_position}, but got {}", args.len());
            return Err(Error::new(line, "wrong-argument-count", message));
        }
        if let Some(unknown) = named.iter().find(|name| !sig.names.contains(name)) {
            let message = format!("`{full}` has no argument called `{unknown}`");
            return Err(Error::new(line, "unknown-name", message));
        }
        let panics = sig.panics;
        if panics && !marked {
            return Err(Error::new(line, "wrong-mark", format!("`{full}` can panic, so call it as `{full}!(...)`")));
        }
        let result = self.union_call(sig, inner, full, args, line, true)?;
        if matches!(self.types.parts(result), Some((Head::Iter, _))) && !iter_ok {
            return Err(super::once::lazy_not_kept(full, line));
        }
        // `native fn pick.sure!(..)`: the method itself can panic, so its result is not opened.
        if panics {
            self.note_panic(line, &format!("`{full}!` panics when it cannot do its work"));
            return Ok(result);
        }
        self.list_mark(full, result, marked, opens, line)
    }

    /// `!` opens an `Option` or a `Result`, and can panic. Other methods cannot panic.
    fn list_mark(&mut self, full: &str, result: Ty, marked: bool, opens: &mut bool, line: usize) -> Result<Ty> {
        if !marked {
            return Ok(result);
        }
        match self.good_of(result) {
            // `!` opens an `Option`, a `Result` or a union with a good case (section 3).
            Some(good) => {
                *opens = true;
                self.note_panic(line, &format!("`{full}!` panics when it cannot do its work"));
                Ok(good)
            }
            _ => {
                let message = format!("`{full}` cannot panic, so call it as `{full}(...)`");
                Err(Error::new(line, "wrong-mark", message))
            }
        }
    }
}
