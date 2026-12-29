//! Methods on `Option` and `Result` from `docs/library.md`, section 4. Std text declares each one as a `native fn` in a
//! block (`src/std/core_blocks.cst`), and a call is typed from that signature here. The writer (`writer.rs`, `line_call`)
//! puts the Rust of `src/native.rs` at the call. `unwrap!()`, `unwrap.or`, `copy` and the others from the spec stay in `methods.rs`.

use super::methods::Want;
use super::*;
use std::collections::HashMap;

impl Checker {
    /// The blocks of std for a value of this type, the closest one first.
    fn built_in_blocks(&mut self, inner: Ty) -> Vec<&'static str> {
        let mut blocks = match self.types.parts(inner) {
            Some((Head::Optional, _)) => vec!["Option"],
            Some((Head::Result, _)) => vec!["Result"],
            Some((Head::FixedMap(_), _)) => vec!["$FixedMap"],
            Some((Head::Range, _)) => vec!["$Range"],
            Some((Head::RangeTo, _)) => vec!["$RangeTo"],
            Some((Head::RangeFrom, _)) => vec!["$RangeFrom"],
            None => match self.types.resolved(inner) {
                Ty::Prim(Prim::Ordering) => vec!["$Ordering"],
                Ty::Prim(Prim::StrPos) => vec!["$StrPos"],
                Ty::Prim(Prim::Utf8Error) => vec!["$Utf8Error"],
                _ => Vec::new(),
            },
            _ => Vec::new(),
        };
        // `Unwrap<T>`: a union with a `fn ^`, or a type argument with that bound.
        if self.trait_args_of(inner, "#Unwrap").is_some() {
            blocks.push("$Unwrap");
        }
        blocks
    }

    /// The lines of std that have this name for a value of this type, and the block that has them.
    fn built_in_lines(&mut self, inner: Ty, full: &str) -> Option<(&'static str, Vec<Sig>)> {
        // Most names are in no block, so that is asked first.
        if !crate::native::built_in_blocks().any(|block| self.versions.contains_key(&format!("{block}.{full}"))) {
            return None;
        }
        let blocks = self.built_in_blocks(inner);
        // `Option.default()` is called on the type, so it is no line for a value.
        blocks.into_iter().find_map(|block| {
            let lines: Vec<Sig> = self.versions.get(&format!("{block}.{full}"))?.iter().map(|key| self.fns[key].clone()).filter(|sig| sig.names.first().is_some_and(|name| name == "self")).collect();
            (!lines.is_empty()).then_some((block, lines))
        })
    }

    /// Does std have a line of this name for a value of this type?
    pub(super) fn has_built_in(&mut self, ty: Ty, full: &str) -> bool {
        let inner = self.peel(ty).0;
        self.built_in_lines(inner, full).is_some()
    }

    /// The line that a call with this many arguments means.
    pub(super) fn built_in_line(&mut self, ty: Ty, full: &str, args: usize) -> Option<(&'static str, Sig)> {
        let inner = self.peel(ty).0;
        let (block, mut lines) = self.built_in_lines(inner, full)?;
        let value = self.good_value(inner, block);
        let shapes: Vec<(Ty, usize)> = lines.iter().map(|sig| (sig.params[0], sig.params.len() - 1)).collect();
        Some((block, lines.swap_remove(self.types.value_line(&shapes, value, args))))
    }

    /// The type that `self` has in a line of this block: in `$Unwrap` it is the `Option` of the good value.
    fn good_value(&mut self, inner: Ty, block: &str) -> Ty {
        match self.trait_args_of(inner, "#Unwrap").filter(|_| block == "$Unwrap") {
            Some(held) => self.types.con(Head::Optional, vec![held[0]]),
            None => inner,
        }
    }

    /// The type of the value before the dot, when a line of a block that is not for this value has the name.
    pub(super) fn other_block(&self, full: &str) -> Option<String> {
        crate::native::built_in_blocks().find(|block| self.versions.contains_key(&format!("{block}.{full}"))).and_then(crate::native::built_in_block).map(|own| format!("`{own}`")).or_else(|| self.is_number_method(full).then(|| "numbers".to_string()))
    }

    /// The same, for a message about a value of this type. A range is a loop too, so there a method of loops is only not built.
    pub(super) fn only_for(&self, ty: Ty, full: &str) -> Option<String> {
        let range = matches!(self.types.parts(self.peel(ty).0), Some((Head::Range | Head::RangeFrom | Head::RangeTo | Head::RangeFull, _)));
        self.other_block(full).filter(|_| !range || self.loop_sig(full).is_none())
    }

    /// A method with `&mut self` changes the value, so it needs a place.
    pub(super) fn needs_place(&self, sig: &Sig) -> bool {
        sig.params.first().is_some_and(|first| matches!(self.types.parts(*first), Some((Head::RefMut, _))))
    }

    /// `take()`, `replace(x)`, `or_insert(x)`, `or_insert_with(f)` and `get.&mut()`: std declares them with `&mut self`, so
    /// the receiver is a place. `None` when the call is one of the methods of the same name on lists, text or a map entry.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn union_place_method(
        &mut self,
        target: &mut Expr,
        full: &str,
        marked: bool,
        args: &mut [crate::ast::Arg],
        opens: &mut bool,
        line: usize,
    ) -> Result<Option<Ty>> {
        // Only a value that has the line, also behind an `&mut`. `nums.take(3)`, `text.replace(a, b)` and the others stay with
        // their own code, so their type is looked at before anything is checked.
        let changes = |this: &Self, block: &str| this.versions.get(&format!("{block}.{full}")).is_some_and(|keys| this.needs_place(&this.fns[&keys[0]]));
        if !crate::native::built_in_blocks().any(|block| changes(self, block)) {
            return Ok(None);
        }
        let Some(ty) = self.peek_type(target) else { return Ok(None) };
        let Some((block, sig)) = self.built_in_line(ty, full, args.len()).filter(|(_, sig)| self.needs_place(sig)) else { return Ok(None) };
        if args.len() != sig.params.len() - 1 {
            let message = format!("`{full}` takes {}, but got {}", sig.params.len() - 1, args.len());
            return Err(Error::new(line, "wrong-argument-count", message));
        }
        let place = self.place(target, line)?;
        let (inner, _) = self.peel(place.ty);
        if !place.data_mutable {
            return Err(place.not_mutable(line));
        }
        let look = crate::native::has(&format!("{block}.{full}"));
        let result = self.union_call(sig, inner, full, args, line, look)?;
        self.union_mark(full, result, marked, opens, line).map(Some)
    }

    /// `some?()`, `map(f)`, `unwrap!("why")` and the other methods that look at the value or use it up: the call is typed
    /// from the signature in the block of std. `None` when the block has no such method.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn union_sig_method(&mut self, target: &mut Expr, ty: Ty, full: &str, marked: bool, args: &mut [crate::ast::Arg], opens: &mut bool, line: usize, iter_ok: bool) -> Result<Option<Ty>> {
        let (inner, borrowed) = self.peel(ty);
        let Some((block, sig)) = self.built_in_line(inner, full, args.len()) else { return Ok(None) };
        // A method that needs a place was looked at before this (`union_place_method`); this value is not a place.
        if self.needs_place(&sig) {
            return Ok(None);
        }
        if args.len() != sig.params.len() - 1 {
            let message = format!("`{full}` takes {}, but got {}", sig.params.len() - 1, args.len());
            return Err(Error::new(line, "wrong-argument-count", message));
        }
        // `self` and not `&self` uses the value up, so a borrow of something that cannot be copied is refused.
        let looks = self.peel(sig.params[0]).1.is_some();
        if borrowed.is_some() && !looks && !self.types.copyable(inner) {
            let message = format!("`{full}` on {}, which it would use up, is", self.types.describe(ty));
            return Err(Error::not_supported(line, &message));
        }
        let panics = sig.panics;
        let look = crate::native::has(&format!("{block}.{full}"));
        let value = self.good_value(inner, block);
        if block == "$Unwrap" && !matches!(self.types.parts(inner), Some((Head::Optional, _))) {
            // The good value, or nothing: the line gets that `Option`.
            let whole = std::mem::replace(target, Expr::new(ExprKind::Unit, line));
            *target = Expr::new(ExprKind::Method { target: Box::new(whole), path: vec!["#good".to_string()], marked: false, args: Vec::new(), opens: false }, line);
            target.ty = value;
        }
        let result = self.union_call(sig, value, full, args, line, look)?;
        if matches!(self.types.parts(result), Some((Head::Iter, _))) && !iter_ok {
            return Err(super::once::lazy_not_kept(full, line));
        }
        // `native fn unwrap!(..)`: the method itself can panic, so the call has the mark and the result is not opened.
        if panics {
            if !marked {
                return Err(Error::new(line, "missing-mark", format!("`{full}` can panic, write `{full}!(...)`")));
            }
            if matches!(args.first().map(|arg| &arg.value.kind), Some(ExprKind::Str(why)) if why.ends_with(crate::ast::INDEX_FROM_GET)) {
                self.note_panic(line, "indexing panics when the position or key is not there");
            } else {
                self.note_panic(line, &format!("`{full}!` panics when there is no good value"));
            }
            return Ok(Some(result));
        }
        self.union_mark(full, result, marked, opens, line).map(Some)
    }

    /// Checks the arguments of one call against a signature of a block, and gives the result type. The type arguments
    /// of the block come from the value (`inner`), those of the method itself (`zip<U>`) from the arguments.
    /// `look`: the method is a `native fn`, so an `&T` of the block is what looking at the value gives. In a function with a
    /// body an `&T` is a borrow, as it is written.
    pub(super) fn union_call(&mut self, sig: Sig, inner: Ty, full: &str, args: &mut [crate::ast::Arg], line: usize, look: bool) -> Result<Ty> {
        let gives = self.call_gives.take();
        let result = self.union_call_for(sig, inner, full, args, line, look, gives);
        // The next version of the method is tried with it, too.
        if result.is_err() {
            self.call_gives = gives;
        }
        result
    }

    #[allow(clippy::too_many_arguments)]
    fn union_call_for(&mut self, mut sig: Sig, inner: Ty, full: &str, args: &mut [crate::ast::Arg], line: usize, look: bool, gives: Option<Ty>) -> Result<Ty> {
        // The block can ask for a shape inside: `Option<Option<T>> { native fn flatten(self) -> Option<T>; }`.
        let pattern = self.peel(sig.params[0]).0;
        let mut known: HashMap<usize, Ty> = HashMap::new();
        if !self.fits_shape(pattern, inner, &sig.generics, &mut known) {
            let message = format!("`{full}` is for {}, but this is {}", self.types.describe(pattern), self.types.describe(inner));
            return Err(Error::new(line, "type-mismatch", message));
        }
        self.settle_shape(pattern, inner, line)?;
        // The value says what `T` (and `E`) are, so they are put in as they are; only the method's own ones are new.
        sig.generics.retain(|id| !known.contains_key(id));
        // What the block asks of its type arguments (`Option<T impl Copy> { .. }`) is checked for the types of the value.
        let mut asked: Vec<(usize, Ty)> = known.iter().map(|(id, ty)| (*id, *ty)).collect();
        asked.sort_by_key(|(id, _)| *id);
        for (param, ty) in asked {
            self.checks.push(Check::Bound { ty, param, line });
        }
        let params = sig.params.clone();
        // The items of a loop are looked at: a function of `filter` gets the item itself when it can be copied.
        let loops = matches!(self.types.parts(pattern), Some((Head::Iter, _)));
        if look {
            let mut filled = Vec::new();
            for param in &params {
                // `item: &T` of the line itself is a borrow that the caller writes.
                let borrow = loops && matches!(self.types.parts(*param), Some((Head::Ref, _)));
                let ty = if borrow { self.types.subst(*param, &known) } else { self.looking_subst(*param, &known, loops) };
                filled.push(if borrow { self.text_look(ty) } else { ty });
            }
            sig.params = filled;
            sig.ret = self.looking_subst(sig.ret, &known, loops);
        } else {
            sig.params = params.iter().map(|param| self.types.subst(*param, &known)).collect();
            sig.ret = self.types.subst(sig.ret, &known);
        }
        let sig = self.instantiate(sig, line);
        let key = sig.key.clone();
        // What the call must give is known before its arguments are checked, as for a call of a function.
        self.known_result(sig.ret, gives, line);
        for ((arg, wanted), written) in args.iter_mut().zip(&sig.params[1..]).zip(&params[1..]) {
            // A function type that the line writes is a function that the method calls. A `T` that turns out to be a
            // function is a value like any other (`steps.push(fn(x) => x * 2)` keeps it).
            let called = matches!(self.types.parts(*written), Some((Head::Fn { .. }, _)));
            match self.types.parts(*wanted) {
                // A function that the Rust of the line keeps (`kept_step` in its row): it must own what it uses.
                Some((Head::Fn { owned: true, .. }, _)) if called => self.argument(&mut arg.value, Want::Exactly(*wanted), &format!("the function given to `{full}`"))?,
                // `f: mut fn(T) -> U`: a `fn`, a `fn!` or a `mut fn` fits. The function gets the value itself.
                Some((Head::Fn { mutable, .. }, mut takes)) if called => {
                    let gives = takes.pop().expect("a function type has a result");
                    let first = takes.first().copied();
                    // `f: mut fn(T) -> impl $Iter<U>`: the function gives a list, and `U` is what is in it.
                    if let Some((Head::Iter, items)) = self.types.parts(gives) {
                        let list = self.types.new_var(Kind::Any);
                        self.next_lambda_lists = matches!(arg.value.kind, ExprKind::Lambda { .. });
                        let done = self.argument(&mut arg.value, Want::Func(takes, list, mutable), full);
                        self.next_lambda_lists = false;
                        done?;
                        let (inside, lent) = self.peel(list);
                        let have = match (self.types.parts(inside), lent) {
                            (Some((Head::Vec | Head::Array(_), have)), None) => have[0],
                            (Some((Head::Vec | Head::Array(_) | Head::Slice, have)), Some(false)) => self.ref_to(have[0]),
                            (Some((Head::Range | Head::RangeFrom, have)), _) => have[0],
                            _ => {
                                let message = format!("the function of `{full}` gives a list or a range, but this gives {}", self.types.describe(list));
                                return Err(Error::new(arg.value.line, "type-mismatch", message));
                            }
                        };
                        if let Some(given) = first {
                            self.gives_own(given, list, full, line)?;
                        }
                        self.unify(items[0], have, arg.value.line, "the items of that list")?;
                        continue;
                    }
                    self.argument(&mut arg.value, Want::Func(takes, gives, mutable), full)?;
                    if let Some(given) = first {
                        self.gives_own(given, gives, full, line)?;
                    }
                }
                // `other: impl $Iter<U>`: everything that can be looped over.
                Some((Head::Iter, items)) => {
                    let asked = self.types.parts(*written).map(|(_, parts)| parts[0]).expect("a loop");
                    if self.types.reads_number(asked) {
                        // `at: impl $Iter<N>` with `N impl Integer`: a list of numbers, and a borrowed number is read.
                        let item = self.types.new_var(Kind::Any);
                        self.argument(&mut arg.value, Want::Zip(item), full)?;
                        let item = self.plain_number(item);
                        let whole = self.types.line_label(asked) == "Integer";
                        if self.kind(item) != if whole { K::Int } else { K::Float } {
                            let numbers = if whole { "whole numbers" } else { "decimals" };
                            let message = format!("`{full}` takes {numbers} here, but these are {}", self.types.describe(item));
                            return Err(Error::new(arg.value.line, "type-mismatch", message));
                        }
                        self.unify(items[0], item, arg.value.line, "the items of that list")?;
                    } else {
                        self.argument(&mut arg.value, Want::Zip(items[0]), full)?;
                    }
                }
                // `items: [T]`: any list, as values of their own.
                Some((Head::Slice, items)) => self.argument(&mut arg.value, Want::ListOf(items[0]), full)?,
                _ => {
                    self.argument(&mut arg.value, Want::Exactly(*wanted), full)?;
                }
            }
        }
        let gives = self.own_types(sig.ret, line)?;
        self.line_chosen = Some((self.method_depth, key));
        Ok(gives)
    }

    /// `$Own<T>` in what a line gives, now that `T` is known: `str` for `&str`, `T` for `&T`, else the type itself.
    fn own_types(&mut self, ty: Ty, line: usize) -> Result<Ty> {
        let Some((head, parts)) = self.types.parts(ty) else { return Ok(ty) };
        if head == Head::Own {
            // `$Own<&&str>` is a `str`, too: a loop over a borrowed list of `&str` gives a `&&str`.
            let own = self.peel(parts[0]).0;
            if self.kind(own) == K::RefStr {
                return Ok(STR);
            }
            if !matches!(self.types.parts(parts[0]), Some((Head::Ref, _))) {
                return Ok(parts[0]);
            }
            // The value behind the borrow is cloned.
            self.cloned(own, line)?;
            return Ok(own);
        }
        // The type without a sign depends on the number, so a literal takes its usual type here.
        if head == Head::Unsigned {
            if let Some((Head::Param(id), _)) = self.types.parts(parts[0]) {
                return Ok(self.unsigned_param(id));
            }
            if self.kind(parts[0]) != K::Int {
                return Ok(parts[0]);
            }
            let prim = self.types.prim(parts[0]);
            self.unify(Ty::Prim(prim), parts[0], line, "the number")?;
            return Ok(Ty::Prim(super::numbers::unsigned_of(prim)));
        }
        if parts.is_empty() {
            return Ok(ty);
        }
        let new = parts.iter().map(|part| self.own_types(*part, line)).collect::<Result<Vec<Ty>>>()?;
        if new == parts {
            return Ok(ty);
        }
        // `Map<$Own<T>, i32>`: what the class asks of its type arguments is asked of the real type.
        if let Head::Struct(id) = head {
            for (param, ty) in self.types.structs[id].params.clone().into_iter().zip(&new) {
                if self.types.params[param].key && self.kind(*ty) != K::Any && !self.can(*ty, Ask::Key) {
                    let message = format!("{} cannot be a key, because it holds a decimal or something else without `==`", self.types.describe(*ty));
                    return Err(Error::new(line, "bad-key", message));
                }
                self.checks.push(Check::Bound { ty: *ty, param, line });
            }
        }
        Ok(self.types.con(head, new))
    }

    /// `$Unsigned<T>` for a type argument `T impl Integer`: a type argument of its own, made from `T`, that is a whole number too.
    /// A decimal, and a type that has no sign already, stay as they are.
    fn unsigned_param(&mut self, id: usize) -> Ty {
        let info = self.types.params[id].clone();
        if !info.int || info.unsigned_of.is_some() {
            return self.types.con(Head::Param(id), Vec::new());
        }
        let known = self.types.params.iter().position(|param| param.unsigned_of == Some(id));
        let at = known.unwrap_or_else(|| {
            let name = format!("{} without a sign", info.name);
            let made = crate::types::ParamInfo { name, rust: format!("<{} as CWhole>::Unsigned", info.rust), bounds: Vec::new(), bound_args: Vec::new(), marked_args: Vec::new(), unsigned_of: Some(id), ..info };
            self.types.params.push(made);
            self.types.params.len() - 1
        });
        self.types.con(Head::Param(at), Vec::new())
    }

    /// Does the value have the shape that the block asks for? The type arguments of the block get their types in `known`.
    fn borrowed_text(&self, ty: Ty) -> bool {
        matches!(self.types.parts(ty), Some((Head::Ref, parts)) if self.kind(parts[0]) == K::Str)
    }

    pub(super) fn fits_shape(&self, pattern: Ty, actual: Ty, generics: &[usize], known: &mut HashMap<usize, Ty>) -> bool {
        match self.types.parts(pattern) {
            // `&T` where `T` is a `str`: a borrowed text (the items of a `Set<str>`).
            None if self.kind(pattern) == K::RefStr && self.borrowed_text(actual) => true,
            Some((Head::Param(id), _)) if generics.contains(&id) => match known.get(&id) {
                Some(earlier) => *earlier == actual,
                None => {
                    known.insert(id, actual);
                    true
                }
            },
            // The item of a loop: a borrow, a list or a pair, as the block says.
            Some((Head::Iter, parts)) => match self.types.parts(actual) {
                Some((Head::Iter, have)) => match self.types.item_shape(parts[0], have[0], false) {
                    Some(found) => {
                        known.extend(found);
                        true
                    }
                    None => false,
                },
                _ => false,
            },
            // A block for a fixed map takes every size.
            Some((Head::FixedMap(_), parts)) => match self.types.parts(actual) {
                Some((Head::FixedMap(_), have)) => parts.iter().zip(&have).all(|(part, real)| self.fits_shape(*part, *real, generics, known)),
                _ => false,
            },
            // A block for `[T]` takes every list: a `Vec`, an array and a borrowed list.
            Some((Head::Slice, parts)) => match self.types.parts(actual) {
                Some((Head::Vec | Head::Array(_) | Head::Slice, have)) => self.fits_shape(parts[0], have[0], generics, known),
                _ => false,
            },
            Some((head, parts)) => match self.types.parts(actual) {
                Some((found, have)) if found == head && have.len() == parts.len() => parts.iter().zip(&have).all(|(part, real)| self.fits_shape(*part, *real, generics, known)),
                _ => false,
            },
            None => self.is_or_will_be(actual, pattern),
        }
    }

    /// `Option<i32> impl Named` and `Some(3).name()`: the number is an `i32` now.
    fn settle_shape(&mut self, pattern: Ty, actual: Ty, line: usize) -> Result<()> {
        match (self.types.parts(pattern), self.types.parts(actual)) {
            (Some((_, parts)), Some((_, have))) => parts.into_iter().zip(have).try_for_each(|(part, real)| self.settle_shape(part, real, line)),
            (None, None) if !matches!(self.types.resolved(actual), Ty::Prim(_)) && matches!(self.types.resolved(pattern), Ty::Prim(_)) => self.unify(pattern, actual, line, "this value").map(|_| ()),
            _ => Ok(()),
        }
    }

    /// Puts the types of the value in for the type arguments of the block. An `&T` of the block is what looking at the
    /// value gives (`looked_at`): a copy of what can be copied, an `&str` for text, else a borrow. `get.&` and `filter` use it.
    fn looking_subst(&mut self, ty: Ty, known: &HashMap<usize, Ty>, loops: bool) -> Ty {
        let Some((head, parts)) = self.types.parts(ty) else { return ty };
        if head == Head::Ref {
            if let Some((Head::Param(id), _)) = self.types.parts(parts[0]) {
                if let Some(actual) = known.get(&id).copied() {
                    return self.looked_at(actual);
                }
            }
        }
        if parts.is_empty() {
            return self.types.subst(ty, known);
        }
        // A function that the method calls gets what the line says: `fn(&T)` gets a borrow, as in Rust (text is an `&str`).
        if matches!(head, Head::Fn { .. }) && !loops {
            let filled: Vec<Ty> = parts.iter().map(|part| self.types.subst(*part, known)).collect();
            let new: Vec<Ty> = filled.into_iter().map(|part| self.text_look(part)).collect();
            return self.types.con(head, new);
        }
        let new: Vec<Ty> = parts.iter().map(|part| self.looking_subst(*part, known, loops)).collect();
        if new == parts { ty } else { self.types.con(head, new) }
    }

    /// `&str` is the borrow of a `str`: there is no `&` of an owned text.
    fn text_look(&self, ty: Ty) -> Ty {
        match self.types.parts(ty) {
            Some((Head::Ref, parts)) if self.kind(parts[0]) == K::Str => REF_STR,
            _ => ty,
        }
    }

    /// What `get.&()` gives for one part: an `&str` for text, a copy of what can be copied, else a borrow.
    fn looked_at(&mut self, part: Ty) -> Ty {
        if self.kind(part) == K::Str {
            REF_STR
        } else if self.types.copyable(part) {
            part
        } else {
            self.ref_to(part)
        }
    }

    /// `!` on a method that gives an `Option` opens it, and can panic. Other methods cannot panic.
    fn union_mark(&mut self, full: &str, result: Ty, marked: bool, opens: &mut bool, line: usize) -> Result<Ty> {
        if !marked {
            return Ok(result);
        }
        match self.good_of(result) {
            // `!` opens an `Option`, a `Result` or a union with a good case (section 3).
            Some(good) => {
                *opens = true;
                self.note_panic(line, &format!("`{full}!` panics when there is no good value"));
                Ok(good)
            }
            _ => {
                let message = format!("`{full}` cannot panic, so call it as `{full}(...)`");
                Err(Error::new(line, "wrong-mark", message))
            }
        }
    }

    /// The lambda of `map`, `and_then` or `map.err` gets the value itself, so it may not give back a borrow of it.
    fn gives_own(&self, given: Ty, gives: Ty, full: &str, line: usize) -> Result<()> {
        // An item that is a borrow itself (`&mut (K, V)`) may give a borrow of what it holds.
        if self.types.copyable(given) || self.has_borrow(given) || !self.has_borrow(gives) {
            return Ok(());
        }
        let message = format!(
            "a function given to `{full}` gets the value itself, so giving back a borrow of it, here {}, is not supported yet; use `get.&()` first",
            self.types.describe(gives)
        );
        Err(Error::new(line, "not-supported", message))
    }

    /// The type of a place, found without checking it: a variable, a field, an item. `None` for anything else.
    pub(super) fn peek_type(&self, expr: &Expr) -> Option<Ty> {
        let ty = self.peek_raw(expr)?;
        // Inside a function of a conditional block, a `T` found through a field is the widened `T` (step N6).
        if let Some((Head::Param(id), _)) = self.types.parts(ty) {
            if self.types.params[id].widened_from.is_none() {
                let widened = self.type_params.iter().rev().find_map(|map| {
                    map.values().copied().find(|found| matches!(self.types.parts(*found), Some((Head::Param(other), _)) if self.types.params[other].widened_from == Some(id)))
                });
                if let Some(found) = widened {
                    return Some(found);
                }
            }
        }
        Some(ty)
    }

    /// The type of a field in an object with these type arguments. Nothing for a field `&T` or `Box<T>` whose `T` is given: then only
    /// the full check knows the type.
    fn field_known(&self, field: Ty, params: &[usize], args: &[Ty]) -> Option<Ty> {
        if let Some((Head::Ref | Head::RefMut | Head::Box, parts)) = self.types.parts(field) {
            let at = params.iter().position(|param| matches!(self.types.parts(parts[0]), Some((Head::Param(id), _)) if id == *param));
            if at.and_then(|at| args.get(at)).is_some_and(|arg| !matches!(self.types.parts(*arg), Some((Head::Param(_), _)))) {
                return None;
            }
        }
        Some(self.types.arg_for(field, params, args))
    }

    /// An item of the list `list`. For a field `cells: Vec<T>` of a `Shelf<str>`, `peek_raw` gives the list as the class wrote it, so the
    /// item is still the `T` of the class: here it becomes `str`. A row of `[T; n; n]` stays as it is written, and its items come here again.
    /// None for a class with that `T` inside, as no new type is made here.
    fn item_of_field(&self, list: &Expr, item: Ty) -> Option<Ty> {
        let mut inside = Vec::new();
        self.params_in(item, &mut inside);
        if inside.is_empty() {
            return Some(item);
        }
        let mut at = list;
        while let ExprKind::Index(inner, _) = &at.kind {
            at = inner;
        }
        let (ExprKind::Dot(owner, _) | ExprKind::Field(owner, _)) = &at.kind else { return Some(item) };
        let Some((Head::Struct(id) | Head::AnyClass(id), args)) = self.types.parts(self.peel(self.peek_type(owner)?).0) else { return Some(item) };
        let params = &self.types.structs[id].params;
        if matches!(self.types.parts(item), Some((Head::Param(_), _))) {
            let given = self.types.arg_for(item, params, &args);
            return Some(if matches!(self.types.resolved(given), Ty::Var(_)) { item } else { given });
        }
        let own = args.iter().zip(params).all(|(arg, param)| matches!(self.types.parts(*arg), Some((Head::Param(same), _)) if same == *param));
        let class = matches!(self.types.parts(item), Some((Head::Struct(_) | Head::AnyClass(_), _)));
        let lost = class && !own && inside.iter().any(|id| params.contains(id));
        (!lost).then_some(item)
    }

    /// The type of the field `name` of the object `inner`.
    fn peek_field(&self, inner: &Expr, name: &str) -> Option<Ty> {
        let (Head::Struct(id), args) = self.types.parts(self.peel(self.peek_type(inner)?).0)? else { return None };
        let info = &self.types.structs[id];
        let at = info.fields.iter().position(|(field, _)| field == name)?;
        self.field_known(info.fields[at].1, &info.params, &args)
    }

    fn peek_raw(&self, expr: &Expr) -> Option<Ty> {
        if expr.kept {
            return Some(expr.ty);
        }
        match &expr.kind {
            ExprKind::Name(name) => self.lookup(name).map(|local| local.ty),
            // `a * b` on a type argument is a `T` again; its operators are bound calls (step N1).
            ExprKind::Binary(BinOp::Add | BinOp::Sub | BinOp::Mul, left, _) | ExprKind::Unary(UnOp::Neg, left) => {
                let ty = self.peel(self.peek_type(left)?).0;
                matches!(self.types.parts(ty), Some((Head::Param(_), _))).then_some(ty)
            }
            // A method of a type argument that gives `Self`, such as the operators, `T.zero()` and `T.one()` (step N7).
            ExprKind::Method { target, path, .. } => match (&target.kind, path.as_slice()) {
                (ExprKind::Name(type_name), [name]) if self.lookup(type_name).is_none() => {
                    let ty = self.type_params.iter().rev().find_map(|map| map.get(type_name).copied())?;
                    self.bound_gives_self(ty, name).then_some(ty)
                }
                (_, [name]) => {
                    let ty = self.peel(self.peek_type(target)?).0;
                    self.bound_gives_self(ty, name).then_some(ty)
                }
                _ => None,
            },
            // `.a` and `other.a`, a field by its name.
            // `.stats.hp`, a field in a `cat var`.
            ExprKind::Dot(inner, name) if matches!(&inner.kind, ExprKind::Dot(_, group) if self.group_names.contains(group)) => {
                let ExprKind::Dot(root, group) = &inner.kind else { unreachable!("just asked") };
                let joined = Expr::new(ExprKind::Dot(root.clone(), format!("{group}{}{name}", crate::own::GROUP)), expr.line);
                self.peek_raw(&joined).or_else(|| self.peek_field(inner, name))
            }
            ExprKind::Dot(inner, name) => self.peek_field(inner, name),
            // What a `Box` holds (step A).
            ExprKind::Unbox(inner) => match self.types.parts(self.peel(self.peek_type(inner)?).0) {
                Some((Head::Union(_), _)) => Some(expr.ty),
                Some((Head::Box, parts)) => self.item_of_field(inner, parts[0]),
                _ => None,
            },
            ExprKind::Field(inner, index) => match self.types.parts(self.peel(self.peek_type(inner)?).0) {
                Some((Head::Tuple, parts)) => parts.get(*index).copied(),
                Some((Head::Struct(id) | Head::AnyClass(id), args)) if *index >= STRUCT_FIELD => {
                    self.types.structs[id].fields.get(*index - STRUCT_FIELD).and_then(|(_, ty)| self.field_known(*ty, &self.types.structs[id].params, &args))
                }
                _ => None,
            },
            ExprKind::Index(inner, _) => match self.types.parts(self.peel(self.peek_type(inner)?).0) {
                Some((Head::Vec | Head::Array(_) | Head::Slice, parts)) => self.item_of_field(inner, parts[0]),
                _ => None,
            },
            ExprKind::Unary(UnOp::Deref, inner) => match self.types.parts(self.peek_type(inner)?) {
                // One `*` opens the borrow and the `Box` behind it, as the full check does.
                Some((Head::Ref | Head::RefMut | Head::Box, parts)) => match self.types.parts(parts[0]) {
                    Some((Head::Box, held)) if !matches!(self.types.parts(self.peek_type(inner)?), Some((Head::Box, _))) => self.item_of_field(inner, held[0]),
                    _ => self.item_of_field(inner, parts[0]),
                },
                _ => None,
            },
            _ => None,
        }
    }
}
