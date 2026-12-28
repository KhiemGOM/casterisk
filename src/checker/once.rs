//! A value is checked once, however deep it stands (docs/critic_fix_plan.md, F2). The value before a dot, on the left of an operator
//! or under a cast is checked for good before anything asks for its type. `Expr.kept` says so, and `peek_type` and `expr` answer
//! from the type in the tree from then on.

use super::*;

impl Checker {
    /// Checks the value in front for good. It gets no wanted type, as the dot, the operator and the cast give it none.
    pub(super) fn settle_front(&mut self, expr: &mut Expr) -> Result<()> {
        match &mut expr.kind {
            ExprKind::Method { target, .. } => self.settle_value(target, true),
            ExprKind::Binary(op, left, _) => {
                let compares = matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge);
                self.settle_value(left, compares)
            }
            ExprKind::Unary(UnOp::Neg | UnOp::Not, inner)
            | ExprKind::Cast(inner, _)
            | ExprKind::CheckedCast { value: inner, .. }
            | ExprKind::Dot(inner, _)
            | ExprKind::Field(inner, _)
            | ExprKind::Index(inner, _)
            | ExprKind::IndexMany(inner, _) => self.settle_value(inner, false),
            ExprKind::Unary(_, inner) | ExprKind::Assign { target: inner, .. } => self.settle_inside(inner),
            _ => Ok(()),
        }
    }

    pub(super) fn settle_value(&mut self, value: &mut Expr, iter_ok: bool) -> Result<()> {
        if value.kept || !takes_no_hint(&value.kind) && !matches!(value.kind, ExprKind::ClassLit { .. }) {
            return self.settle_inside(value);
        }
        self.place_ok = true;
        self.iter_ok = iter_ok;
        self.expr(value, None)?;
        value.kept = true;
        Ok(())
    }

    /// A place is not kept, because if it may be moved out of depends on where it stands. The value that it is a part of is.
    fn settle_inside(&mut self, place: &mut Expr) -> Result<()> {
        match &mut place.kind {
            _ if place.kept => Ok(()),
            ExprKind::Dot(inner, _)
            | ExprKind::Field(inner, _)
            | ExprKind::Index(inner, _)
            | ExprKind::IndexMany(inner, _)
            | ExprKind::Unbox(inner)
            | ExprKind::Unary(UnOp::Borrow | UnOp::BorrowMut | UnOp::Deref, inner) => self.settle_value(inner, false),
            _ => Ok(()),
        }
    }

    /// Before several versions are tried: an argument whose type comes only from itself is checked for good, so that no version
    /// checks it again. So are such values in a list, a tuple, an option or behind a `&`. The others are left as they are written.
    pub(super) fn settle_args(&mut self, args: &mut [Arg]) -> Result<()> {
        args.iter_mut().try_for_each(|arg| self.settle_arg(&mut arg.value))
    }

    fn settle_arg(&mut self, value: &mut Expr) -> Result<()> {
        match &mut value.kind {
            _ if value.kept => return Ok(()),
            ExprKind::VecLit(items) | ExprKind::ArrayLit(items) | ExprKind::Tuple(items) => return items.iter_mut().try_for_each(|item| self.settle_arg(item)),
            ExprKind::Some(inner) | ExprKind::Ok(inner) | ExprKind::Err(inner) | ExprKind::Unary(UnOp::Borrow, inner) => return self.settle_arg(inner),
            kind if !takes_no_hint(kind) => return Ok(()),
            _ => {}
        }
        // A function of the program gives its own type.
        if self.checked_once(value) {
            self.expr(value, None)?;
            value.kept = true;
            return Ok(());
        }
        let (snapshot, errors) = (self.snapshot(), self.errors.len());
        let mut trial = value.clone();
        match self.expr(&mut trial, None) {
            Ok(ty) if self.is_closed(ty) => {
                trial.kept = true;
                *value = trial;
            }
            // No version can mend this. Only a lambda and an open type may still get something from the place.
            Err(error) if error.code != "type-unknown" && !holds_lambda(value) => return Err(error),
            _ => {
                self.restore(snapshot);
                self.errors.truncate(errors);
            }
        }
        Ok(())
    }

    /// What the choice of a version depends on, for a call with a lambda: the call as it is written, and the types of the variables
    /// that it names. Without this, `f(fn() => f(fn() => ...))` asks for the inner call once per version of the outer one, and that
    /// doubles with every level. Nothing when a type is not known yet.
    pub(super) fn call_site(&self, name: &str, marked: bool, args: &[Arg], line: usize) -> Option<String> {
        if !args.iter().any(|arg| holds_lambda(&arg.value)) {
            return None;
        }
        let mut site = format!("{line} {name} {marked} {args:?}");
        let mut seen: Vec<&String> = self.scopes.iter().flat_map(|scope| scope.keys()).collect();
        seen.sort();
        seen.dedup();
        let named: Vec<&String> = seen.into_iter().filter(|name| site.contains(&format!("\"{name}\""))).collect();
        for name in named {
            if let Some(local) = self.lookup(name) {
                site.push_str(&format!(" {name} {} {}", local.mutable, self.type_site(local.ty)?));
            }
        }
        Some(site)
    }

    fn type_site(&self, ty: Ty) -> Option<String> {
        match self.types.parts(ty) {
            Some((head, parts)) => {
                let parts: Option<Vec<String>> = parts.iter().map(|part| self.type_site(*part)).collect();
                Some(format!("{head:?}({})", parts?.join(",")))
            }
            None => match self.types.resolved(ty) {
                Ty::Var(_) => None,
                plain => Some(format!("{plain:?}")),
            },
        }
    }

    /// Can each argument go to its place in this version, as far as its form says? This is asked before a version is tried,
    /// because each try checks the arguments that take something from their place again.
    pub(super) fn forms_fit(&self, name: &str, key: &str, args: &[Arg], line: usize) -> bool {
        let sig = &self.fns[key];
        let Ok(gathered) = self.gather(name, sig, args, &[], line) else { return false };
        let gathered = gathered.map(|(args, _)| args);
        let args = gathered.as_deref().unwrap_or(args);
        let Ok(slots) = Self::fill_arguments(name, sig, args, line) else { return false };
        args.iter().zip(slots).all(|(arg, at)| self.form_fits(&arg.value, sig.params[at]))
    }

    fn form_fits(&self, value: &Expr, param: Ty) -> bool {
        let param = self.types.resolved(param);
        // The types without parts: numbers, letters, text and the like.
        let plain = matches!(param, Ty::Prim(_));
        match &value.kind {
            _ if value.kept => true,
            // A lambda goes only to a function type with as many arguments, or to a type to be found out.
            ExprKind::Lambda { params, .. } => match self.types.parts(param) {
                Some((Head::Fn { .. }, parts)) => parts.len() == params.len() + 1,
                Some((Head::Param(_), _)) => true,
                Some(_) => false,
                None => !plain,
            },
            ExprKind::VecLit(_) | ExprKind::ArrayLit(_) | ExprKind::Tuple(_) | ExprKind::Some(_) | ExprKind::Ok(_) | ExprKind::Err(_) => !plain,
            ExprKind::If { then, otherwise: Some(otherwise), .. } => self.end_fits(then, param) && self.part_fits(otherwise, param),
            ExprKind::Block(block) => self.end_fits(block, param),
            _ => true,
        }
    }

    fn end_fits(&self, block: &Block, param: Ty) -> bool {
        block.tail.as_ref().is_none_or(|tail| self.part_fits(tail, param))
    }

    /// The same for the end of a branch, where a literal speaks too.
    fn part_fits(&self, value: &Expr, param: Ty) -> bool {
        let number = matches!(self.kind(param), K::Int | K::Float);
        let plain = matches!(self.types.resolved(param), Ty::Prim(_));
        match &value.kind {
            ExprKind::Int(_) | ExprKind::Float(_) => number || !plain,
            ExprKind::Str(_) | ExprKind::FStr(_) => !number,
            _ => self.form_fits(value, param),
        }
    }

    /// Is everything about this type known, and is it a value that a place can take as it is?
    pub(super) fn is_closed(&self, ty: Ty) -> bool {
        match self.types.parts(ty) {
            Some((Head::Iter | Head::DynIter | Head::Fn { .. }, _)) => false,
            Some((_, parts)) => parts.iter().all(|part| self.is_closed(*part)),
            None => !matches!(self.types.resolved(ty), Ty::Var(_) | VOID | Ty::Never),
        }
    }

    /// The type of a value that was checked for good. A lazy list may stand only where it is used up at once.
    pub(super) fn kept_type(&mut self, expr: &Expr, iter_ok: bool) -> Result<Ty> {
        if let (false, ExprKind::Method { path, .. }, Some((Head::Iter, _))) = (iter_ok, &expr.kind, self.types.parts(expr.ty)) {
            return Err(lazy_not_kept(&path.join("."), expr.line));
        }
        Ok(expr.ty)
    }
}

/// `var it = v.iter().map(f)`: a lazy list that would have to be kept.
pub(super) fn lazy_not_kept(full: &str, line: usize) -> Error {
    let message = format!("keeping the lazy list that `{full}` gives is not supported yet; end it with `collect()`, or loop over it");
    Error::new(line, "not-supported", message)
}

pub(super) fn holds_lambda(value: &Expr) -> bool {
    let mut found = false;
    value.walk(&mut |inner| {
        found |= matches!(inner.kind, ExprKind::Lambda { .. });
        !found
    });
    found
}

/// A value (no place) that takes nothing from the type that is wanted of it: a call, an operator, a cast and the like. A literal, a list,
/// a lambda and an `if` do take something from it.
fn takes_no_hint(kind: &ExprKind) -> bool {
    matches!(
        kind,
        ExprKind::Call { .. }
            | ExprKind::CallValue { .. }
            | ExprKind::CallField { .. }
            | ExprKind::Method { .. }
            | ExprKind::Binary(..)
            | ExprKind::Chain { .. }
            | ExprKind::Unary(UnOp::Neg | UnOp::Not, _)
            | ExprKind::Cast(..)
            | ExprKind::CheckedCast { .. }
            | ExprKind::Typed(..)
            | ExprKind::StructLit { .. }
            | ExprKind::HandUp(_)
            | ExprKind::FStr(_)
            | ExprKind::AFStr(_)
    )
}
