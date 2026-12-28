//! A plain name in a pattern (section 7): the value must equal what the name holds. It is the `==` of the program, so it works for
//! everything that has one, and a type without it gets the error of `==`.

use super::*;

impl Checker {
    /// The pattern `wanted`, for a value of the type `expected`: the value gets a hidden name, and `name == wanted` must be true. A number, a
    /// letter and a fixed text do not come here (`PatKind::Lit`), so that a `match` can still count them.
    pub(super) fn equal_pattern(&mut self, pat: &mut Pattern, wanted: Expr, expected: Ty) -> Result<()> {
        let line = pat.line;
        self.list_parts += 1;
        let part = format!("__same{}", self.list_parts);
        // `&&mut T` and `&T` are both looked at as a `&T`.
        let value = self.peel(expected).0;
        let seen = if matches!(self.kind(value), K::RefStr | K::RefAscii) { value } else { self.ref_to(value) };
        let local = self.local(seen, false);
        self.scopes.push(std::iter::once((part.clone(), local)).collect());
        let mut test = Expr::new(ExprKind::Binary(BinOp::Eq, Box::new(Expr::new(ExprKind::Name(part.clone()), line)), Box::new(wanted)), line);
        let done = self.expr(&mut test, Some(BOOL));
        self.scopes.pop();
        done?;
        pat.kind = PatKind::Equal(part, seen, Box::new(test));
        Ok(())
    }

    /// Is this a value that `PatKind::Lit` can hold? A constant that is worked out later is a call for now.
    pub(super) fn is_fixed(value: &ExprKind) -> bool {
        matches!(value, ExprKind::Int(_) | ExprKind::Char(_) | ExprKind::Bool(_) | ExprKind::Str(_) | ExprKind::AsciiStr(_) | ExprKind::Order(_))
    }

    /// `A | B` where both sides are compared: one test on one name.
    pub(super) fn joined_tests(alts: &[Pattern]) -> Option<PatKind> {
        let PatKind::Equal(slot, seen, first) = &alts.first()?.kind else { return None };
        let mut test = (**first).clone();
        for alt in &alts[1..] {
            let PatKind::Equal(_, _, other) = &alt.kind else { return None };
            let ExprKind::Binary(op, value, wanted) = &other.kind else { return None };
            let mut value = value.clone();
            rename(&mut value, slot);
            let other = Expr::typed(ExprKind::Binary(*op, value, wanted.clone()), other.line, BOOL);
            test = Expr::typed(ExprKind::Binary(BinOp::Or, Box::new(test), Box::new(other)), first.line, BOOL);
        }
        Some(PatKind::Equal(slot.clone(), *seen, Box::new(test)))
    }
}

/// The left side is the name of the value, maybe with a `*` in front.
fn rename(value: &mut Expr, slot: &str) {
    match &mut value.kind {
        ExprKind::Name(name) => *name = slot.to_string(),
        ExprKind::Unary(_, inner) => rename(inner, slot),
        _ => {}
    }
}
