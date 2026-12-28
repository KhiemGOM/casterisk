//! The call of a method that std declares in a block for numbers (`src/std/core.cst`). The table is from
//! spec section 2. The Rust of each line is in `src/native.rs`.

use super::*;

/// The unsigned type of the same size: what `abs.diff` gives.
pub(super) fn unsigned_of(prim: Prim) -> Prim {
    match prim {
        Prim::I8 => Prim::U8,
        Prim::I16 => Prim::U16,
        Prim::I32 => Prim::U32,
        Prim::I64 => Prim::U64,
        Prim::Isize => Prim::Usize,
        other => other,
    }
}

impl Checker {
    /// Is this a whole number (`Some(true)`) or a decimal (`Some(false)`)? A `T impl Integer` or `T impl Float` is one too.
    pub(super) fn number_of(&self, ty: Ty) -> Option<bool> {
        match self.kind(ty) {
            K::Int => Some(true),
            K::Float => Some(false),
            K::Con(Head::Param(id)) if self.types.params[id].int => Some(true),
            K::Con(Head::Param(id)) if self.types.params[id].float => Some(false),
            _ => None,
        }
    }

    /// The lines that std has for `full` in its blocks for numbers, in the order of the text.
    fn number_lines(&self, full: &str) -> Vec<Sig> {
        self.versions.get(&format!("$Num.{full}")).map(|keys| keys.iter().map(|key| self.fns[key].clone()).collect()).unwrap_or_default()
    }

    /// Does std have this method for numbers, or the method that it is a variant of (`div` of `div.capped`)?
    pub(super) fn is_number_method(&self, full: &str) -> bool {
        self.versions.contains_key(&format!("$Num.{}", full.split('.').next().unwrap_or(full))) || self.versions.contains_key(&format!("$Num.{full}"))
    }

    /// Is this line for whole numbers (`Some(true)`), for decimals (`Some(false)`), or for both?
    fn number_kind(&self, sig: &Sig) -> Option<bool> {
        match self.types.line_label(self.peel(sig.params[0]).0).as_str() {
            "Integer" => Some(true),
            "Float" => Some(false),
            _ => None,
        }
    }

    /// The line of `full` for this number: the one whose names a call can give.
    pub(super) fn number_line(&self, full: &str, whole: bool) -> Option<Sig> {
        self.number_lines(full).into_iter().find(|sig| self.number_kind(sig).is_none_or(|of| of == whole))
    }

    /// `x.abs()`, `x.rem.positive(m)`, `x.bit.not()`, `a.add.capped(b)` and the other lines of the blocks for numbers. `ty` is
    /// the type of `target`, which is already checked. `args` are those by position, and `given` the names of the others.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn number_method(
        &mut self,
        target: &mut Expr,
        ty: Ty,
        full: &str,
        marked: bool,
        args: &mut [crate::ast::Arg],
        given: &[String],
        opens: &mut bool,
        line: usize,
    ) -> Result<Ty> {
        let number = self.open_number(target, ty);
        let whole = self.number_of(number) == Some(true);
        let lines = self.number_lines(full);
        let mut meant: Vec<Sig> = lines.iter().filter(|sig| self.number_kind(sig).is_none_or(|of| of == whole)).cloned().collect();
        let Some(last) = meant.pop() else { return Err(self.no_number_line(full, number, lines.is_empty(), line)) };
        // The line divides: the call with `!` panics like `/` does, and a 0 that is written there is an error.
        let divisor = crate::native::divides_by(&format!("$Num.{full}")).filter(|_| marked).and_then(|name| last.names.iter().position(|own| own == name));
        let marked = marked && divisor.is_none();
        // Lines of one name for this number differ in their arguments (`power` of a decimal): the first one that takes them.
        let (mut result, several) = (None, !meant.is_empty());
        if several {
            self.settle_args(args)?;
        }
        for sig in meant {
            let (snapshot, saved) = (self.snapshot(), args.to_vec());
            if let Ok(ty) = self.list_sig_call(sig, number, full, marked, args, given, opens, line, false) {
                result = Some(ty);
                break;
            }
            self.restore(snapshot);
            args.clone_from_slice(&saved);
        }
        let result = match result {
            Some(ty) => ty,
            None => self.list_sig_call(last, number, full, marked, args, given, opens, line, false).map_err(|error| match error.code {
                "type-mismatch" if several => Error::new(error.line, "type-mismatch", format!("the argument of `{full}` fits none of its forms: {}", error.message)),
                _ => error,
            })?,
        };
        let Some(at) = divisor else { return Ok(result) };
        *opens = true;
        self.divisor(&args[at - 1].value, line, &format!("{full}!"))?;
        Ok(self.types.parts(result).map_or(result, |(_, parts)| parts[0]))
    }

    /// A line for numbers with `&mut self` (`bit.set`): the receiver is a place that can change. `None` for every other method.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn number_place_method(&mut self, target: &mut Expr, full: &str, marked: bool, args: &mut [crate::ast::Arg], given: &[String], opens: &mut bool, line: usize) -> Result<Option<Ty>> {
        if !self.number_lines(full).first().is_some_and(|sig| self.needs_place(sig)) {
            return Ok(None);
        }
        let snapshot = self.snapshot();
        self.place_ok = true;
        let found = self.expr(&mut target.clone(), None);
        let inner = found.map(|ty| self.peel(ty).0);
        let whole = inner.as_ref().ok().and_then(|ty| self.number_of(*ty));
        let wrong = match (&inner, whole) {
            (Ok(ty), Some(whole)) if self.number_line(full, whole).is_none() => Some(self.no_number_line(full, *ty, false, line)),
            _ => None,
        };
        self.restore(snapshot);
        inner?;
        if let Some(wrong) = wrong {
            return Err(wrong);
        }
        if whole.is_none() {
            return Ok(None);
        }
        let place = self.place(target, line).map_err(|error| match error.code {
            "not-supported" => Error::new(line, "not-mutable", format!("`{full}` changes a variable, and this is a value")),
            _ => error,
        })?;
        if !place.data_mutable {
            return Err(place.not_mutable(line));
        }
        let inner = self.peel(place.ty).0;
        self.number_method(target, inner, full, marked, args, given, opens, line).map(Some)
    }

    /// No line of `full` is for this kind of number, or there is no such line at all.
    fn no_number_line(&self, full: &str, number: Ty, unknown: bool, line: usize) -> Error {
        let what = self.types.describe(number);
        if unknown {
            return Error::new(line, "no-method", format!("{what} has no method `{full}`"));
        }
        let whole = self.number_of(number) == Some(true);
        let kind = |whole: bool| if whole { "whole numbers" } else { "decimals" };
        // A catalog such as `bit`, where every line is for the other kind.
        if let Some((catalog, _)) = full.split_once('.').filter(|(first, _)| !self.versions.contains_key(&format!("$Num.{first}"))) {
            let start = format!("$Num.{catalog}.");
            if self.versions.keys().filter(|name| name.starts_with(&start)).all(|name| self.number_lines(&name["$Num.".len()..]).iter().all(|sig| self.number_kind(sig) == Some(!whole))) {
                return Error::new(line, "type-mismatch", format!("the `{catalog}` catalog is for {}, but this is {what}", kind(!whole)));
            }
        }
        // `sqrt.floor()` beside `sqrt()`.
        let start = format!("$Num.{full}.");
        let mut near: Vec<&str> = self.versions.keys().filter(|name| name.starts_with(&start) && self.number_line(&name["$Num.".len()..], whole).is_some()).map(|name| &name["$Num.".len()..]).collect();
        near.sort_unstable();
        let hint = near.first().map(|name| format!("; `{name}` is for {}", kind(whole))).unwrap_or_default();
        Error::new(line, "no-method", format!("{what} has no method `{full}`, it is only for {}{hint}", kind(!whole)))
    }
}
