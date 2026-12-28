//! Walking through the tree of a checked function to change it. `ast.rs` has the walk that only looks.

use crate::ast::{Block, Expr, ExprKind, FPart, Stmt};

impl Expr {
    /// As `Expr::walk`, for a visit that changes what it sees. The expression comes before what is inside it.
    pub fn walk_mut(&mut self, visit: &mut dyn FnMut(&mut Expr) -> bool) {
        if !visit(self) {
            return;
        }
        let block = |block: &mut Block, visit: &mut dyn FnMut(&mut Expr) -> bool| block.walk_mut(visit);
        match &mut self.kind {
            ExprKind::FStr(parts) | ExprKind::AFStr(parts) => {
                for part in parts {
                    if let FPart::Code(code) | FPart::Format(code, _) = part {
                        code.walk_mut(visit);
                    }
                }
            }
            ExprKind::Unary(_, inner) | ExprKind::Cast(inner, _) | ExprKind::Dot(inner, _)
            | ExprKind::Field(inner, _) | ExprKind::Upcast(inner, _) | ExprKind::Super(inner, _) | ExprKind::Unbox(inner) | ExprKind::AnyUp(inner) | ExprKind::DownCast { value: inner, .. } | ExprKind::Some(inner) | ExprKind::Ok(inner) | ExprKind::Err(inner)
            | ExprKind::HandUp(inner) | ExprKind::Discard(inner) | ExprKind::CheckedCast { value: inner, .. }
            | ExprKind::Typed(inner, _, _) => inner.walk_mut(visit),
            ExprKind::Fit(value, parts) => {
                value.walk_mut(visit);
                parts.iter_mut().for_each(|part| part.walk_mut(visit));
            }
            ExprKind::IndexMany(base, at) => {
                base.walk_mut(visit);
                at.iter_mut().for_each(|at| at.walk_mut(visit));
            }
            ExprKind::ClassLit { items, values, counts, .. } => {
                items.iter_mut().for_each(|item| item.walk_mut(visit));
                values.iter_mut().flatten().flatten().for_each(|value| value.walk_mut(visit));
                counts.iter_mut().flatten().for_each(|count| count.walk_mut(visit));
            }
            ExprKind::OpenRange { from, to, .. } => {
                if let Some(from) = from {
                    from.walk_mut(visit);
                }
                if let Some(to) = to {
                    to.walk_mut(visit);
                }
            }
            ExprKind::RangeIter(inner) | ExprKind::KeepIter(inner) | ExprKind::RangeField(inner, _) => inner.walk_mut(visit),
            ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) | ExprKind::Range { from: left, to: right, .. } => {
                left.walk_mut(visit);
                right.walk_mut(visit);
            }
            ExprKind::Assign { target, value, .. } => {
                target.walk_mut(visit);
                value.walk_mut(visit);
            }
            ExprKind::Call { args, .. } | ExprKind::CallValue { args, .. } => {
                args.iter_mut().for_each(|arg| arg.value.walk_mut(visit))
            }
            ExprKind::Lambda { body, captures, .. } => {
                for capture in captures.iter_mut().flatten() {
                    capture.value.walk_mut(visit);
                }
                block(body, visit)
            }
            ExprKind::Method { target, args, .. } => {
                target.walk_mut(visit);
                args.iter_mut().for_each(|arg| arg.value.walk_mut(visit));
            }
            ExprKind::Spread { value, .. } => value.walk_mut(visit),
            ExprKind::StructLit { fields, spread, .. } => {
                for field in fields {
                    field.value.walk_mut(visit);
                }
                if let Some(spread) = spread {
                    spread.walk_mut(visit);
                }
            }
            ExprKind::Chain { items, .. } => {
                for item in items {
                    item.walk_mut(visit);
                }
            }
            ExprKind::MapLit { keys, values, .. } => {
                for key in keys {
                    key.walk_mut(visit);
                }
                for value in values.iter_mut().flatten() {
                    value.walk_mut(visit);
                }
            }
            ExprKind::BoundStatic { args, first, .. } => {
                for (_, value) in first.iter_mut().flat_map(|first| first.written.iter_mut().chain(&mut first.defaults)) {
                    value.walk_mut(visit);
                }
                for arg in args {
                    arg.walk_mut(visit);
                }
            }
            ExprKind::BoundCall { target, args, .. } => {
                target.walk_mut(visit);
                for arg in args {
                    arg.walk_mut(visit);
                }
            }
            ExprKind::CaseLit { args: items, .. } | ExprKind::Tuple(items) | ExprKind::ArrayLit(items) | ExprKind::VecLit(items) => {
                items.iter_mut().for_each(|item| item.walk_mut(visit))
            }
            ExprKind::ArrayFill { value, len: other } | ExprKind::VecFill { value, count: other } => {
                value.walk_mut(visit);
                other.walk_mut(visit);
            }
            ExprKind::If { cond, then, otherwise } => {
                cond.walk_mut(visit);
                block(then, visit);
                if let Some(otherwise) = otherwise {
                    otherwise.walk_mut(visit);
                }
            }
            ExprKind::PatCond { value, .. } => value.walk_mut(visit),
            ExprKind::IfVar { value, then, otherwise, .. } => {
                value.walk_mut(visit);
                block(then, visit);
                if let Some(otherwise) = otherwise {
                    otherwise.walk_mut(visit);
                }
            }
            ExprKind::Block(inner) | ExprKind::Trust(inner) | ExprKind::Loop { body: inner, .. } => block(inner, visit),
            ExprKind::While { cond, body, .. } => {
                cond.walk_mut(visit);
                block(body, visit);
            }
            ExprKind::WhileVar { value, body, .. } => {
                value.walk_mut(visit);
                block(body, visit);
            }
            ExprKind::For { from, to, body, .. } => {
                from.walk_mut(visit);
                to.walk_mut(visit);
                block(body, visit);
            }
            ExprKind::ForEach { iter, body, .. } => {
                iter.walk_mut(visit);
                block(body, visit);
            }
            ExprKind::Match { scrutinee, arms } => {
                scrutinee.walk_mut(visit);
                for arm in arms {
                    if let Some(guard) = &mut arm.guard {
                        guard.walk_mut(visit);
                    }
                    arm.body.walk_mut(visit);
                }
            }
            ExprKind::Return(Some(value)) => value.walk_mut(visit),
            ExprKind::CallField { field, args, .. } => {
                field.walk_mut(visit);
                args.iter_mut().for_each(|arg| arg.value.walk_mut(visit));
            }
            _ => {}
        }
    }
}

impl Block {
    pub fn walk_mut(&mut self, visit: &mut dyn FnMut(&mut Expr) -> bool) {
        for stmt in &mut self.stmts {
            match stmt {
                Stmt::Let { init, .. } => init.walk_mut(visit),
                Stmt::LetPat { init, otherwise, .. } => {
                    init.walk_mut(visit);
                    if let Some(otherwise) = otherwise {
                        otherwise.walk_mut(visit);
                    }
                }
                Stmt::Expr { expr, .. } => expr.walk_mut(visit),
            }
        }
        if let Some(tail) = &mut self.tail {
            tail.walk_mut(visit);
        }
    }
}
