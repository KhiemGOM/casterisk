//! Methods on arrays, `Vec`, slices, `Map`, `Set`, `Grid` and `&ascii`. Only the ones in steps B and C of
//! slice 2 exist. The writer (`writer.rs`, `method`) has the Rust for each one.

use super::*;

/// What a method can be called on.
#[derive(Clone, Copy)]
pub(super) enum Receiver {
    /// An array, `Vec` or slice, and its item type.
    List(Head, Ty),
    Ascii,
    /// A lazy list, and the type of its items.
    Iter(Ty),
    /// Text (`str` or `&str`).
    Text,
}

/// The functions of the operators, without their `.capped` and `.wrapping` variants.
impl Checker {
    /// A block of the program gave this type the method, with a mistake that was told already.
    fn method_failed(&self, ty: Ty, name: &str) -> bool {
        self.trait_owner(self.peel(ty).0).is_some_and(|(owner, ..)| self.poisoned_items.contains(&format!("{owner}.{name}")))
    }

    /// `target.name(args)`. `path` has one name, or two for a variant such as `push.all`.
    /// `iter_ok` is true when this call is the list of a `for`, where `enumerate()` may stand.
    pub(super) fn method(
        &mut self,
        target: &mut Expr,
        path: &[String],
        marked: bool,
        args: &mut [Arg],
        opens: &mut bool,
        line: usize,
        iter_ok: bool,
    ) -> Result<Ty> {
        let gives = self.call_gives.take();
        let full = path.join(".");
        // The type that the call writes is for the line, not for a call inside the target.
        let written = self.given_types.take();
        // Named arguments of the library: `desc?` and `stable?` of `sort` (section 4). They come last.
        // An argument of a std line that has no default can be named too: it goes to its own place first.
        let line_sig = if args.iter().any(|arg| arg.name.is_some()) {
            // The value says which line is meant. It is checked on a copy when its type is not known without that.
            let count = args.len();
            let of = |this: &mut Self, ty: Ty| {
                if let Some(whole) = this.number_of(this.value_of(ty)) {
                    return this.number_line(&full, whole);
                }
                this.built_in_line(ty, &full, count).map(|(_, sig)| sig)
            };
            let found = match self.peek_type(target) {
                Some(ty) => of(self, ty),
                None if self.is_number_method(&full) || self.other_block(&full).is_some() => {
                    let snapshot = self.snapshot();
                    let found = self.expr(&mut target.clone(), None).ok().and_then(|ty| of(self, ty));
                    self.restore(snapshot);
                    found
                }
                None => None,
            };
            found.or_else(|| self.list_sig(&full).map(|(sig, _)| sig)).or_else(|| self.loop_sig(&full))
        } else {
            None
        };
        let needed: Vec<String> = line_sig.iter().flat_map(|sig| sig.names.iter().zip(&sig.defaults).skip(1).filter(|(_, default)| !**default).map(|(name, _)| name.clone())).collect();
        let mut positional = args.iter().take_while(|arg| arg.name.is_none()).count();
        while let Some(at) = needed.get(positional).and_then(|name| args[positional..].iter().position(|arg| arg.name.as_ref() == Some(name))) {
            args[positional..=positional + at].rotate_right(1);
            args[positional].name = None;
            positional += 1;
        }
        let (args, named) = args.split_at_mut(positional);
        // The names that this call gives, for a method that is a line of std text.
        let given: Vec<String> = named.iter().filter_map(|arg| arg.name.clone()).collect();
        if !named.is_empty() {
            // A line of std text says its own named arguments: the ones with a default, and their types.
            let from_line: Vec<(String, Ty)> = line_sig
                .iter()
                .flat_map(|sig| sig.names.iter().zip(&sig.params).zip(&sig.defaults).filter(|(_, default)| **default).map(|((name, ty), _)| (name.clone(), *ty)))
                .collect();
            if line_sig.is_none() {
                return Err(Error::bug(line, &format!("named arguments for `{full}`, which has no line in std")));
            }
            let allowed: Vec<&str> = from_line.iter().map(|(name, _)| name.as_str()).collect();
            let names: Vec<String> = named.iter().filter_map(|arg| arg.name.clone()).collect();
            for arg in named.iter_mut() {
                let wanted = arg.name.as_deref().expect("named");
                if let Some(at) = needed.iter().position(|name| name == wanted) {
                    if at < positional {
                        return Err(Error::new(arg.value.line, "name-taken", format!("the argument `{wanted}` of `{full}` is given twice")));
                    }
                    return Err(Error::new(line, "wrong-argument-count", format!("`{full}` needs the argument `{}` too", needed[positional])));
                }
                if !allowed.contains(&wanted) {
                    let all: Vec<&str> = needed.iter().map(String::as_str).chain(allowed.iter().copied()).collect();
                    let message = format!("`{full}` has no argument called `{wanted}`; it has {}", super::said_names(&all));
                    return Err(Error::new(arg.value.line, "unknown-name", message));
                }
                if names.iter().filter(|other| other.as_str() == wanted).count() > 1 {
                    let message = format!("the argument `{wanted}` of `{full}` is given twice");
                    return Err(Error::new(arg.value.line, "name-taken", message));
                }
                let ty = from_line.iter().find(|(name, _)| name == wanted).expect("asked above").1;
                let found = self.expr(&mut arg.value, Some(ty))?;
                self.unify(ty, found, arg.value.line, &format!("`{wanted}`"))?;
            }
        }
        // A kept `Range<T>` (spec issue 95): the methods run on the lazy list of its numbers.
        if let Some(ty) = self.peek_type(target) {
            // A kept `Iterator<T>` is a lazy list: its methods are the lazy ones (spec issue 114).
            if matches!(self.types.parts(self.peel(ty).0), Some((Head::DynIter, _))) && !self.loop_changes.contains(&format!("$Iter.{full}")) {
                let inner = std::mem::replace(target, Expr::new(ExprKind::Unit, line));
                *target = Expr::new(ExprKind::RangeIter(Box::new(inner)), line);
            }
            if let Some((head @ (Head::Range | Head::RangeFrom | Head::RangeTo | Head::RangeFull), _)) = self.types.parts(self.peel(ty).0) {
                // `r.inclusive.end?()` is a line of its own block.
                if !self.has_built_in(ty, &full) {
                    if matches!(head, Head::RangeTo | Head::RangeFull) {
                        let message = format!("a range with no start has no method `{full}`; it has no numbers to give");
                        return Err(Error::new(line, "type-mismatch", message));
                    }
                    // `r.next()` moves a kept range on (`lazy_place_method`).
                    if !self.loop_changes.contains(&format!("$Iter.{full}")) || !Self::kept_place(target) {
                        let inner = std::mem::replace(target, Expr::new(ExprKind::Unit, line));
                        *target = Expr::new(ExprKind::RangeIter(Box::new(inner)), line);
                    }
                }
            }
        }
        if full == "clone" {
            if marked {
                return Err(Error::new(line, "wrong-mark", "`clone` cannot panic, so call it as `clone()`"));
            }
            if !args.is_empty() {
                return Err(Error::new(line, "wrong-argument-count", format!("`clone` takes 0, but got {}", args.len())));
            }
            self.place_ok = true;
            let ty = self.expr(target, None)?;
            return self.cloned(ty, line);
        }
        // `mask.bit.set(i)`: a line for numbers that changes the number.
        self.call_gives = gives;
        if let Some(result) = self.number_place_method(target, &full, marked, args, &given, opens, line)? {
            return Ok(result);
        }
        // `take()`, `replace(x)`, `or_insert(x)` and `get.&mut()` on an `Option` (library.md section 4).
        if let Some(result) = self.union_place_method(target, &full, marked, args, opens, line)? {
            return Ok(result);
        }
        // `swap(i, j)`, `clear()` and the other methods that change a list (library.md section 2).
        if let Some(result) = self.list_sig_place_method(target, &full, marked, args, &given, opens, line, iter_ok)? {
            return Ok(result);
        }
        // The methods of an `Rng`, and `shuffle(&mut rng)` and the others on a list (LB10).
        // `it.next()` and `it.any?(f)` on a lazy list kept in a variable (LB4a).
        if let Some(result) = self.lazy_place_method(target, &full, marked, args, &given, opens, line)? {
            return Ok(result);
        }
        // The `Option` of the good value, which a line of `$Unwrap` gets (`union_sig_method` put it there).
        if full == "#good" {
            let ty = self.expr(target, None)?;
            let held = self.trait_args_of(ty, "#Unwrap").expect("it was asked before")[0];
            return Ok(self.types.con(Head::Optional, vec![held]));
        }
        let (receiver, receiver_ty) = {
            self.place_ok = true;
            // `(1..5).inclusive.end?()`: a range written in place has the methods of its type, as one in a variable has.
            // For every other method it is a lazy list of its numbers.
            let block = match target.kind {
                ExprKind::Range { .. } => Some("$Range"),
                ExprKind::OpenRange { from: Some(_), to: None, .. } => Some("$RangeFrom"),
                _ => None,
            };
            self.iter_ok = !block.is_some_and(|block| self.versions.contains_key(&format!("{block}.{full}")));
            // `"a,b".split(",")`: a text written in the program is borrowed, so its parts can be kept.
            let expected = match target.kind {
                ExprKind::Str(_) => Some(REF_STR),
                ExprKind::AsciiStr(_) => Some(REF_ASCII),
                _ => None,
            };
            let mut ty = self.expr(target, expected)?;
            // A kept `Iterator<T>` that comes out of a call or a field is a lazy list too (spec issue 114).
            // So is a range behind `&mut`: `(&mut r).take(2)`.
            let range = matches!(self.types.parts(self.peel(ty).0), Some((Head::Range | Head::RangeFrom, _))) && !self.has_built_in(ty, &full);
            if let (Some((Head::DynIter, parts)), _) | (Some((_, parts)), true) = (self.types.parts(self.peel(ty).0), range) {
                let item = parts[0];
                let inner = std::mem::replace(target, Expr::typed(ExprKind::Unit, line, ty));
                ty = self.types.con(Head::Iter, vec![item]);
                *target = Expr::typed(ExprKind::RangeIter(Box::new(inner)), line, ty);
            }
            // Your own iterator has the lazy methods (section 9). A method that its class wrote wins.
            if let Some((Head::Struct(id), _)) = self.types.parts(ty) {
                let own = format!("{}.{}", self.types.structs[id].name, full);
                if !self.versions.contains_key(&own) {
                    if let Some(item) = self.class_items(ty) {
                        ty = self.types.con(Head::Iter, vec![item]);
                        target.ty = ty;
                    }
                }
            }
            // `sorted()` on a lazy list collects the items by itself and sorts that `Vec` (section 9): its row says `@list`.
            if crate::native::needs(&format!("$Iter.{full}"), "@list") {
                let item = match self.receiver(ty, &full, line) {
                    Ok(receiver @ (Receiver::Iter(_) | Receiver::Text | Receiver::Ascii)) => self.item_of(receiver),
                    _ => None,
                };
                if let Some(item) = item {
                    let key = self.loop_key("collect", item);
                    let item = match self.types.parts(item) {
                        Some((Head::Ref, inner)) if matches!(self.kind(inner[0]), K::Int | K::Float | K::Bool) => inner[0],
                        _ => item,
                    };
                    ty = self.types.con(Head::Vec, vec![item]);
                    let lazy = std::mem::replace(target, Expr::new(ExprKind::Unit, line));
                    *target = Expr::typed(ExprKind::Method { target: Box::new(lazy), path: vec!["collect".to_string()], marked: false, args: Vec::new(), opens: false }, line, ty);
                    target.line_key = key;
                }
            }
            // A line with a type argument of its own, which only the call can say.
            if written.is_none() && crate::native::typed_line(path) == Some(path.len()) && self.is_number(self.value_of(ty)) {
                let message = format!("`{full}` needs the type that it gives; write it, such as `{full}<i32>()`");
                return Err(Error::new(line, "type-unknown", message));
            }
            self.given_types = written;
            self.call_gives = gives;
            // `x.abs()`, `x.rem.positive(m)` and the other number methods of `docs/library.md`.
            if self.number_of(self.value_of(ty)).is_some() && self.is_number_method(&full) {
                return self.number_method(target, ty, &full, marked, args, &given, opens, line);
            }
            self.mark_positions(target, ty, &full, args);
            // The lines of a block for this type: an `Option`, a union with a `fn ^`, a fixed map, an `Ordering` and the others.
            if let Some(result) = self.union_sig_method(target, ty, &full, marked, args, opens, line, iter_ok)? {
                return Ok(result);
            }
            // `repeat(n)`, `starts?(&part)` and `ends?(&part)` on a list (library.md section 2).
            if let Some(result) = self.list_sig_method(ty, &full, marked, args, &given, opens, line, iter_ok)? {
                return Ok(result);
            }
            // `map`, `filter`, `count` and the others that std says with a line in the block `$Iter<T>`.
            if self.loop_sig(&full).is_some() {
                if let Ok(receiver) = self.receiver(ty, &full, line) {
                    if let Some(item) = self.item_of(receiver) {
                        return self.loop_line_call(target, receiver, item, &full, marked, args, &given, opens, line, iter_ok);
                    }
                }
            }
            (self.receiver(ty, &full, line)?, ty)
        };
        // What only a list has, because it needs the positions (`find.binary`).
        if matches!(receiver, Receiver::Iter(_)) && self.list_sig(&full).is_some() {
            let message = format!("`{full}` is for a list, and this is {}; end it with `collect()` first", self.types.describe(receiver_ty));
            return Err(Error::new(line, "no-method", message));
        }
        if self.method_failed(receiver_ty, &full) {
            return Err(Error::poisoned(line));
        }
        let message = format!("{} has no method `{full}`{}", self.types.describe(receiver_ty), self.self_method_hint(receiver_ty, &full));
        // A line of std has the name, and it is for another type.
        if let Some(other) = self.only_for(receiver_ty, &full) {
            return Err(Error::new(line, "no-method", format!("{message}, it is for {other}")));
        }
        Err(Error::new(line, "no-method", message))
    }

    /// What `.clone()` gives (section 2): a copy, and on a borrow the owned thing.
    pub(super) fn cloned(&mut self, ty: Ty, line: usize) -> Result<Ty> {
        match self.lacks(ty, Ask::CloneCall).filter(|_| !self.is_fn(ty)) {
            // A stored function cannot be copied (B1).
            Some(Lack::Fn | Lack::Lazy(true)) => return Err(Error::not_supported(line, "cloning something that holds a stored function is")),
            Some(lack @ Lack::Param(_)) => {
                let message = format!("`{}` has no `clone`; it needs the bound `impl Clone`", self.lack_name(&lack).unwrap_or_default());
                return Err(Error::new(line, "no-method", message));
            }
            Some(Lack::Plain) => {
                let message = format!("{} has no `clone`, because a part of it is an `&mut`, and two of those to one place are not allowed", self.types.describe(ty));
                return Err(Error::new(line, "no-method", message));
            }
            Some(lack) => {
                let class = self.lack_name(&lack).unwrap_or_else(|| self.types.type_text(ty));
                if matches!(lack, Lack::Class(id) if !self.types.tree.ops[id].copy_generics.is_empty()) {
                    let message = format!("`{class}` has a `clone` only where its type arguments fit the bounds of the block that makes it `Copy`");
                    return Err(Error::new(line, "missing-trait", message));
                }
                return Err(Error::new(line, "no-method", format!("`{class}` has no `clone`; a class has only what is written (section 5)")));
            }
            None => {}
        }
        match self.kind(ty) {
            K::RefStr => return Ok(STR),
            K::RefAscii => return Ok(ASCII),
            K::Void | K::Never => return Err(Error::new(line, "type-mismatch", "this has no value to copy")),
            K::Any => {
                let message = "the type of this is not known yet here; say it with a type";
                return Err(Error::new(line, "type-unknown", message));
            }
            _ => {}
        }
        match self.types.parts(ty) {
            Some((Head::Fn { mutable: true, .. }, _)) => Err(Error::not_supported(line, "copying a `mut fn` is")),
            Some((Head::Iter, _)) => Err(Error::not_supported(line, "copying a lazy list is")),
            Some((Head::Ref | Head::RefMut, parts)) => match self.types.parts(parts[0]) {
                // The owned list of a part of a list, or of the `self` of a `Vec` block, is a `Vec`.
                Some((Head::Slice, items)) => Ok(self.types.con(Head::Vec, items)),
                _ => Ok(parts[0]),
            },
            _ => Ok(ty),
        }
    }

    /// Does the library have a method `name` for this type? Then `@` cannot give the type one more (section 3).
    /// It sees the same tables that `method` looks in first: numbers, `Option` and `Result`, and lazy lists.
    pub(super) fn library_method(&mut self, ty: Ty, name: &str) -> bool {
        if self.number_of(self.value_of(ty)).is_some() && (self.is_number_method(name) || crate::native::number_line(name)) {
            return true;
        }
        if self.has_built_in(ty, name) || self.known_rows(ty, name) {
            return true;
        }
        let list = matches!(self.types.parts(self.peel(ty).0), Some((Head::Vec | Head::Array(_) | Head::Slice, _)));
        if list && (crate::native::has(&format!("[.{name}")) || crate::native::has(&format!("Vec.{name}"))) {
            return true;
        }
        let Ok(receiver) = self.receiver(ty, name, 0) else { return false };
        if self.loop_sig(name).is_some() && self.item_of(receiver).is_some() {
            return true;
        }
        false
    }

    /// The rows of an `Option` or a `Result`. They are known before the text of std is read.
    fn known_rows(&self, ty: Ty, name: &str) -> bool {
        matches!(self.types.parts(self.peel(ty).0), Some((Head::Optional | Head::Result, _)))
            && ["Option", "Result", "$Unwrap"].iter().any(|block| crate::native::has(&format!("{block}.{name}")) || self.block_methods.contains(&format!("{block}.{name}")))
    }

    /// What kind of thing the receiver is. It may be behind a borrow.
    pub(super) fn receiver(&self, ty: Ty, name: &str, line: usize) -> Result<Receiver> {
        let (peeled, _) = self.peel(ty);
        match self.types.parts(peeled) {
            Some((head @ (Head::Vec | Head::Array(_) | Head::Slice), parts)) => return Ok(Receiver::List(head, parts[0])),
            Some((Head::FixedMap(_), _)) => {
                let message = format!("a fixed map has no method `{name}`; it has exactly the keys that are written; use `Map[...]` for a map that changes");
                return Err(Error::new(line, "no-method", message));
            }
            _ => {}
        }
        if matches!(self.kind(peeled), K::Ascii | K::RefAscii) {
            return Ok(Receiver::Ascii);
        }
        if let Some((Head::Iter, parts)) = self.types.parts(ty) {
            return Ok(Receiver::Iter(parts[0]));
        }
        if let Some((Head::Param(id), _)) = self.types.parts(peeled) {
            if let Some(item) = self.types.params[id].iter_item {
                return Ok(Receiver::Iter(item));
            }
        }
        if matches!(self.kind(peeled), K::Str | K::RefStr) {
            return Ok(Receiver::Text);
        }
        if name.starts_with("unwrap") && !matches!(self.kind(ty), K::Con(_) | K::Any) {
            let message = format!("this is already open ({}), so there is nothing to unwrap", self.types.describe(ty));
            return Err(Error::new(line, "no-method", message));
        }
        // `x.as<T>()` for a `T` that no `fn as<T>` was written for.
        if let Some(target) = name.strip_prefix("op_as_") {
            let message = format!("{} has no `as<{target}>`; a conversion is only what is written with `fn as<{target}>` (section 5)", self.types.describe(ty));
            return Err(Error::new(line, "no-method", message));
        }
        // A type that is declared, in the program or in std text, has only what is written.
        if matches!(self.types.parts(peeled), Some((Head::Struct(_) | Head::Union(_) | Head::AnyClass(_), _))) {
            if let Some(rest) = self.chain_after(peeled, name) {
                let message = format!("`{name}(..)` is the first part of a call such as `{name}(..).{rest}(..)`, it gives nothing by itself");
                return Err(Error::new(line, "no-method", message));
            }
            // The method is there, with a mistake that was told already.
            if let Some((Head::Struct(id) | Head::AnyClass(id), _)) = self.types.parts(peeled) {
                let mut at = Some(id);
                while let Some(id) = at {
                    if self.poisoned_items.contains(&format!("{}.{name}", self.types.structs[id].name)) {
                        return Err(Error::poisoned(line));
                    }
                    at = self.parent_of(id);
                }
            }
            return Err(Error::new(line, "no-method", format!("{} has no method `{name}`{}", self.types.describe(peeled), self.self_method_hint(ty, &name))));
        }
        if self.method_failed(ty, name) {
            return Err(Error::poisoned(line));
        }
        // A line of std has the name, and it is for another type.
        if let Some(other) = self.only_for(ty, name) {
            return Err(Error::new(line, "no-method", format!("{} has no method `{name}`, it is for {other}", self.types.describe(ty))));
        }
        let message = format!("{} has no method `{name}`{}", self.types.describe(ty), self.self_method_hint(ty, &name));
        Err(Error::new(line, "no-method", message))
    }

    pub(super) fn argument(&mut self, arg: &mut Expr, param: Want, name: &str) -> Result<()> {
        match param {
            Want::Exactly(ty) => {
                let mut found = self.expr(arg, Some(ty))?;
                if self.copy_borrow(arg, ty) {
                    found = arg.ty;
                }
                // A borrowed number stands for its value where the type is a number not decided yet (section 3).
                if matches!(self.kind(ty), K::Int | K::Float | K::Bool) {
                    found = self.open_number(arg, found);
                }
                self.unify(ty, found, arg.line, &format!("the argument of `{name}`"))?;
            }
            Want::Func(params, ret, mutable) => {
                // The widest kind that fits is asked for: `fn!`, and `mut fn!` when changing things outside is allowed.
                let mut parts = params;
                parts.push(ret);
                let wanted = self.types.con(Head::Fn { panics: true, mutable, owned: false, lent: false, sent: false }, parts);
                let found = self.expr(arg, Some(wanted))?;
                self.unify(wanted, found, arg.line, &format!("the function given to `{name}`"))?;
                self.passed_on(arg);
            }
            Want::Zip(other) => {
                self.place_ok = true;
                self.iter_ok = true;
                // `nums.zip(&set)`: a class with a `cat fn iter` gives its items here too (section 9).
                self.for_class_iter(arg);
                let found = self.expr(arg, None)?;
                let found = self.lazy_view(arg, found);
                let item = match self.receiver(found, name, arg.line) {
                    Ok(receiver @ (Receiver::List(..) | Receiver::Iter(_) | Receiver::Text | Receiver::Ascii)) => self.item_of(receiver).expect("a list has items"),
                    _ => {
                        let message = format!("`{name}` takes a list, but this is {}", self.types.describe(found));
                        return Err(Error::new(arg.line, "type-mismatch", message));
                    }
                };
                // The other items are owned, so an owned list is used up, as in a `for` (section 9, "What fits where").
                let item = match self.types.parts(found) {
                    Some((Head::Vec | Head::Array(_), parts)) if !matches!(self.kind(other), K::RefStr | K::RefAscii) && self.peel(other).1.is_none() => {
                        let line = arg.line;
                        let list = std::mem::replace(arg, Expr::new(ExprKind::Unit, line));
                        let view = self.types.con(Head::Iter, vec![parts[0]]);
                        *arg = Expr::typed(ExprKind::Method { target: Box::new(list), path: vec!["iter".to_string()], marked: false, args: Vec::new(), opens: false }, line, view);
                        arg.line_key = self.list_sig("iter").map(|(sig, _)| sig.key.as_str().into());
                        parts[0]
                    }
                    _ => item,
                };
                // A borrow of what can be copied stands in for the value (section 3, rule 6): `(1..3).equals(&[1, 2])`.
                let item = match self.types.parts(item) {
                    Some((Head::Ref, inner)) if self.types.copyable(inner[0]) && !self.types.is_unbound_any(other) && self.peel(other).1.is_none() => {
                        let line = arg.line;
                        let list = std::mem::replace(arg, Expr::new(ExprKind::Unit, line));
                        let target = Box::new(Expr { kept: true, ..list });
                        *arg = Expr::new(ExprKind::Method { target, path: vec!["copied".to_string()], marked: false, args: Vec::new(), opens: false }, line);
                        self.place_ok = true;
                        self.iter_ok = true;
                        self.expr(arg, None)?;
                        inner[0]
                    }
                    _ => item,
                };
                self.unify(other, item, arg.line, "the items of the other list")?;
            }
            Want::ListOf(elem) => {
                let slice = self.types.con(Head::Slice, vec![elem]);
                let borrows = matches!(self.kind(elem), K::RefStr | K::RefAscii) || matches!(self.types.parts(elem), Some((Head::Ref, _)));
                let found = self.as_list(arg, Some(slice), !borrows)?;
                let (inner, how) = self.peel(found);
                let Some((Head::Vec | Head::Array(_) | Head::Slice, parts)) = self.types.parts(inner) else {
                    let message = format!("`{name}` takes a list, but this is {}", self.types.describe(found));
                    return Err(Error::new(arg.line, "type-mismatch", message));
                };
                if how.is_none() && matches!(self.types.parts(inner), Some((Head::Slice, _))) {
                    return Err(Error::not_supported(arg.line, "a bare slice here is"));
                }
                self.unify(elem, parts[0], arg.line, "the items of both lists")?;
                if how.is_some() {
                    self.copies_items(elem, name, arg.line)?;
                }
            }
        }
        Ok(())
    }

    /// The items a lazy list gives: copies of copyable items, borrows of the others, `&str` for text.
    /// A place that takes many items takes what a `for` takes (section 9, "What fits where"). A list stays as it is. The items of a set,
    /// a range, text or a lazy list become a new list: with `own`, borrowed items are cloned for it, as those of a borrowed list are.
    pub(super) fn as_list(&mut self, arg: &mut Expr, expect: Option<Ty>, own: bool) -> Result<Ty> {
        self.place_ok = true;
        self.iter_ok = true;
        self.for_class_iter(arg);
        let found = self.expr(arg, expect)?;
        if matches!(self.types.parts(self.peel(found).0), Some((Head::Vec | Head::Array(_) | Head::Slice, _))) {
            return Ok(found);
        }
        // `map.flat` walks a range as it is.
        if !own && matches!(self.types.parts(self.peel(found).0), Some((Head::Range | Head::RangeFrom, _))) {
            return Ok(found);
        }
        let seen = self.lazy_view(arg, found);
        let Ok(receiver @ (Receiver::Iter(_) | Receiver::Text | Receiver::Ascii)) = self.receiver(seen, "collect", arg.line) else { return Ok(found) };
        let item = self.item_of(receiver).expect("a loop has items");
        let lent = matches!(self.kind(item), K::RefStr | K::RefAscii) || matches!(self.types.parts(item), Some((Head::Ref, _)));
        arg.kept = true;
        for name in if own && lent { &["cloned", "collect"][..] } else { &["collect"] } {
            let line = arg.line;
            let target = Box::new(std::mem::replace(arg, Expr::new(ExprKind::Unit, line)));
            *arg = Expr::new(ExprKind::Method { target, path: vec![name.to_string()], marked: false, args: Vec::new(), opens: false }, line);
        }
        self.expr(arg, None)
    }

    pub(super) fn item_of(&mut self, receiver: Receiver) -> Option<Ty> {
        match receiver {
            Receiver::Iter(item) => Some(item),
            Receiver::Ascii => Some(ACHAR),
            Receiver::Text => Some(CHAR),
            Receiver::List(_, elem) => Some(self.ref_to(elem)),
        }
    }

}

/// One argument of a method.
#[derive(Clone)]
pub(super) enum Want {
    /// A value of this type.
    Exactly(Ty),
    /// A list of these items: an array, a `Vec`, or a borrowed list.
    ListOf(Ty),
    /// A function with these arguments and this result. It may be a `fn` or a `fn!`, and also a `mut fn`
    /// when the flag is set.
    Func(Vec<Ty>, Ty, bool),
    /// The other list of `zip`. Its items become this type.
    Zip(Ty),
}
