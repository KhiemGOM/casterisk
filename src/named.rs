//! What a piece of the program names. The order of the checks (`checker/order.rs`) and the code that a constant needs (`helper.rs`)
//! both ask here, before anything is checked. Each kind of expression says its names once, so a new kind cannot be forgotten.

use crate::ast::*;

/// One name, as it is written.
pub enum Named<'a> {
    /// `a.b.c`: the first part is looked up from here, the others follow it. A function, a value, a `cat` or a class.
    Path(String),
    /// A field or a method of a value whose type is not known yet.
    Member(&'a str),
    /// A type or a trait. It can hold a whole text, such as `Holder<i32>` or the size `(K * 2 - 1)`.
    Type(&'a str),
    /// An operator or an index: it can be a function of a class.
    Operator,
    /// A loop over items: it takes `iter` and `next` of a class.
    Items,
}

type See<'s> = &'s mut dyn FnMut(Named);

/// `a.b.c`, when it is only names.
pub fn dotted(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Name(name) => Some(name.clone()),
        ExprKind::Dot(inner, name) => dotted(inner).map(|front| format!("{front}.{name}")),
        _ => None,
    }
}

/// Everything that this expression names, also inside. A name that a line, an argument or a pattern around it makes is not told.
pub fn in_expr(expr: &Expr, see: See) {
    Walk::new(see).apart(expr);
}

/// The header of a function with its defaults, and its body. `class` has the type arguments of the class around it.
pub fn in_function(function: &Function, class: &[Generic], see: See) {
    see(Named::Path(function.name.clone()));
    function.scope.iter().for_each(|part| see(Named::Type(part)));
    function.chooses.iter().chain(&function.memo).for_each(|name| see(Named::Path(name.clone())));
    let mut walk = Walk::new(see);
    walk.generics(class);
    walk.generics(&function.generics);
    walk.generics(&function.cond);
    function.params.iter().for_each(|param| walk.ty(&param.ty));
    function.ret.iter().for_each(|ty| walk.ty(ty));
    walk.code(function);
}

/// The defaults and the body of a function, without its header.
pub fn in_code(function: &Function, see: See) {
    let mut walk = Walk::new(see);
    walk.generics(&function.generics);
    walk.code(function);
}

pub fn in_generics(generics: &[Generic], see: See) {
    Walk::new(see).generics(generics);
}

pub fn in_type(ty: &TypeName, see: See) {
    Walk::new(see).ty(ty);
}

pub fn in_struct(decl: &StructDecl, see: See) {
    decl.traits.iter().for_each(|(name, _)| see(Named::Type(name)));
    decl.parent.iter().for_each(|(name, _)| see(Named::Type(name)));
    decl.scope.iter().for_each(|part| see(Named::Type(part)));
    let mut walk = Walk::new(see);
    walk.generics(&decl.generics);
    decl.parent_args.iter().for_each(|ty| walk.ty(ty));
    for field in &decl.fields {
        walk.ty(&field.ty);
        field.default.iter().for_each(|value| walk.apart(value));
    }
}

pub fn in_union(decl: &UnionDecl, see: See) {
    decl.scope.iter().for_each(|part| see(Named::Type(part)));
    let mut walk = Walk::new(see);
    walk.generics(&decl.generics);
    for case in &decl.cases {
        case.fields.iter().for_each(|(_, ty)| walk.ty(ty));
        case.value.iter().for_each(|value| walk.apart(value));
    }
}

pub fn in_trait(decl: &TraitDecl, see: See) {
    decl.parents.iter().chain(&decl.scope).for_each(|name| see(Named::Type(name)));
    decl.param_bounds.iter().for_each(|(_, bound, _)| see(Named::Type(bound)));
    decl.functions.iter().for_each(|function| in_function(function, &[], see));
}

/// A name that something around makes, and which names it hides.
struct Hidden {
    name: String,
    /// A type argument or a `const`: it also stands in types, as the `N` of `[i32; N]`. A variable does not.
    in_types: bool,
}

/// Goes through code in the order in which it runs, and knows which names were made on the way.
struct Walk<'s> {
    hidden: Vec<Hidden>,
    see: See<'s>,
}

impl<'s> Walk<'s> {
    fn new(see: See<'s>) -> Walk<'s> {
        Walk { hidden: Vec::new(), see }
    }

    fn hide(&mut self, name: &str, in_types: bool) {
        self.hidden.push(Hidden { name: name.to_string(), in_types });
    }

    /// What `inside` makes ends with it.
    fn ends(&mut self, inside: impl FnOnce(&mut Self)) {
        let before = self.hidden.len();
        inside(self);
        self.hidden.truncate(before);
    }

    fn path(&mut self, path: &str) {
        let mut parts = path.split('.');
        let first = parts.next().unwrap_or(path);
        if self.hidden.iter().any(|hidden| hidden.name == first) {
            parts.for_each(|part| (self.see)(Named::Member(part)));
        } else {
            (self.see)(Named::Path(path.to_string()));
        }
    }

    /// The name of a type can hold a whole text, and then each word of it counts.
    fn type_text(&mut self, text: &str) {
        let hidden: Vec<&Hidden> = self.hidden.iter().filter(|hidden| hidden.in_types && text.contains(&hidden.name)).collect();
        if hidden.is_empty() {
            return (self.see)(Named::Type(text));
        }
        for word in text.split(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '.' | '$'))) {
            let first = word.split('.').next().unwrap_or(word);
            if !word.is_empty() && !hidden.iter().any(|hidden| hidden.name == first) {
                (self.see)(Named::Type(word));
            }
        }
    }

    fn ty(&mut self, ty: &TypeName) {
        self.type_text(&ty.name);
        ty.args.iter().for_each(|arg| self.ty(arg));
    }

    fn generics(&mut self, generics: &[Generic]) {
        generics.iter().for_each(|generic| self.hide(&generic.name, true));
        for generic in generics {
            generic.bounds.iter().for_each(|(bound, _)| self.type_text(bound));
            generic.const_ty.iter().for_each(|ty| self.type_text(ty));
        }
    }

    fn code(&mut self, function: &Function) {
        for param in &function.params {
            param.default.iter().for_each(|value| self.apart(value));
        }
        self.ends(|walk| {
            function.params.iter().for_each(|param| walk.hide(&param.name, false));
            walk.block(&function.body);
        });
    }

    fn block(&mut self, block: &Block) {
        self.ends(|walk| {
            for line in &block.stmts {
                match line {
                    Stmt::Let { name, constant, ty, init, .. } => {
                        ty.iter().for_each(|ty| walk.ty(ty));
                        walk.apart(init);
                        walk.hide(name, *constant);
                    }
                    Stmt::LetPat { pat, init, otherwise, .. } => {
                        walk.apart(init);
                        otherwise.iter().for_each(|block| walk.block(block));
                        walk.pattern(pat);
                    }
                    Stmt::Expr { expr, .. } => walk.apart(expr),
                }
            }
            block.tail.iter().for_each(|tail| walk.apart(tail));
        });
    }

    /// What a pattern names, and then the names that it makes.
    fn pattern(&mut self, pat: &Pattern) {
        in_pattern(pat, self);
        let mut names = Vec::new();
        pat.names(&mut names);
        // `{limit}` in a text pattern compares, and makes nothing.
        let mut compared = Vec::new();
        compares(pat, &mut compared);
        names.iter().filter(|name| !compared.contains(name)).for_each(|name| self.hide(name, false));
    }

    /// An expression whose names nobody sees after it.
    fn apart(&mut self, expr: &Expr) {
        self.ends(|walk| walk.expr(expr));
    }

    /// The names that a condition makes, `var Some(x) = value && x > 0`, stay for what follows it.
    fn expr(&mut self, expr: &Expr) {
        self.own(expr);
        match &expr.kind {
            ExprKind::Block(block) | ExprKind::Trust(block) | ExprKind::Loop { body: block, .. } => self.block(block),
            ExprKind::Binary(BinOp::And, left, right) => {
                self.expr(left);
                self.expr(right);
            }
            ExprKind::PatCond { pat, value } => {
                self.apart(value);
                self.pattern(pat);
            }
            ExprKind::If { cond, then, otherwise } => {
                self.ends(|walk| {
                    walk.expr(cond);
                    walk.block(then);
                });
                otherwise.iter().for_each(|otherwise| self.apart(otherwise));
            }
            ExprKind::IfVar { pat, value, then, otherwise } => {
                self.apart(value);
                self.ends(|walk| {
                    walk.pattern(pat);
                    walk.block(then);
                });
                otherwise.iter().for_each(|otherwise| self.apart(otherwise));
            }
            ExprKind::While { cond, body, .. } => self.ends(|walk| {
                walk.expr(cond);
                walk.block(body);
            }),
            ExprKind::WhileVar { pat, value: from, body, .. } | ExprKind::ForEach { pat, iter: from, body, .. } => {
                self.apart(from);
                self.ends(|walk| {
                    walk.pattern(pat);
                    walk.block(body);
                });
            }
            ExprKind::For { name, from, to, body, .. } => {
                self.apart(from);
                self.apart(to);
                self.ends(|walk| {
                    walk.hide(name, false);
                    walk.block(body);
                });
            }
            ExprKind::Match { scrutinee, arms } => {
                self.apart(scrutinee);
                for arm in arms {
                    self.ends(|walk| {
                        walk.pattern(&arm.pat);
                        arm.guard.iter().for_each(|guard| walk.expr(guard));
                        walk.expr(&arm.body);
                    });
                }
            }
            ExprKind::Lambda { params, captures, body, .. } => {
                captures.iter().flatten().for_each(|capture| self.apart(&capture.value));
                self.ends(|walk| {
                    captures.iter().flatten().for_each(|capture| walk.hide(&capture.name, false));
                    params.iter().for_each(|param| walk.hide(&param.name, false));
                    walk.block(body);
                });
            }
            ExprKind::ConstAssert { cond, msg, .. } => {
                self.apart(cond);
                msg.iter().for_each(|msg| self.apart(msg));
            }
            // The others make no names, so each part stands apart.
            _ => expr.walk(&mut |part| {
                if std::ptr::eq(part, expr) {
                    return true;
                }
                self.apart(part);
                false
            }),
        }
    }

    /// What this expression names itself, without the expressions inside it.
    fn own(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::Name(name) | ExprKind::FnName(name) | ExprKind::Call { name, .. } | ExprKind::CallValue { name, .. } => self.path(name),
            // A variable never hides a type.
            ExprKind::StructLit { name, .. } => self.type_path(name),
            ExprKind::Dot(inner, name) => self.dot(inner, std::slice::from_ref(name)),
            ExprKind::Method { target, path, .. } => self.dot(target, path),
            ExprKind::BoundCall { method, .. } | ExprKind::BoundStatic { method, .. } => (self.see)(Named::Member(method)),
            ExprKind::Binary(..) | ExprKind::Unary(..) | ExprKind::Index(..) | ExprKind::IndexMany(..) | ExprKind::Assign { .. } | ExprKind::Chain { .. } => (self.see)(Named::Operator),
            ExprKind::Cast(_, ty) | ExprKind::CheckedCast { to: ty, .. } | ExprKind::Typed(_, ty, _) => self.ty(ty),
            ExprKind::ClassLit { class, .. } => self.type_text(class),
            ExprKind::Lambda { params, .. } => params.iter().filter_map(|param| param.ty.as_ref()).for_each(|ty| self.ty(ty)),
            ExprKind::ForEach { .. } => (self.see)(Named::Items),
            // They name nothing themselves. The format of a part of `f"..."` is no name either.
            ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Char(_) | ExprKind::Str(_) | ExprKind::AsciiStr(_) | ExprKind::AsciiChar(_) | ExprKind::Suffixed(..)
            | ExprKind::FStr(_) | ExprKind::AFStr(_)
            | ExprKind::Broken | ExprKind::DefaultOf | ExprKind::OutOfRange | ExprKind::NotANumber | ExprKind::Unit | ExprKind::Order(_) | ExprKind::Limit { .. } | ExprKind::ConstParam { .. } => {}
            ExprKind::CallField { .. } | ExprKind::Tuple(_) | ExprKind::Field(..) | ExprKind::Some(_) | ExprKind::None | ExprKind::Ok(_) | ExprKind::Err(_) | ExprKind::HandUp(_) | ExprKind::Discard(_)
            | ExprKind::Range { .. } | ExprKind::OpenRange { .. } | ExprKind::RangeIter(_) | ExprKind::KeepIter(_) | ExprKind::RangeField(..) | ExprKind::Spread { .. } | ExprKind::MapLit { .. }
            | ExprKind::ArrayLit(_) | ExprKind::ArrayFill { .. } | ExprKind::VecLit(_) | ExprKind::VecFill { .. } | ExprKind::Break { .. } | ExprKind::Continue { .. } | ExprKind::Return(_) => {}
            // `expr` goes through these, with their patterns and blocks.
            ExprKind::Block(_) | ExprKind::Trust(_) | ExprKind::Loop { .. } | ExprKind::While { .. } | ExprKind::WhileVar { .. } | ExprKind::For { .. } | ExprKind::If { .. } | ExprKind::IfVar { .. }
            | ExprKind::PatCond { .. } | ExprKind::Match { .. } | ExprKind::ConstAssert { .. } => {}
            // The checker makes these, from what was named before.
            ExprKind::CaseLit { .. } | ExprKind::EnumAll(_) | ExprKind::Upcast(..) | ExprKind::Super(..) | ExprKind::Unbox(_) | ExprKind::AnyUp(_) | ExprKind::Fit(..) | ExprKind::DownCast { .. } => {}
        }
    }

    fn type_path(&mut self, path: &str) {
        (self.see)(Named::Path(path.to_string()));
    }

    fn dot(&mut self, front: &Expr, more: &[String]) {
        match dotted(front) {
            Some(front) => self.path(&[&[front], more].concat().join(".")),
            None => more.iter().for_each(|part| (self.see)(Named::Member(part))),
        }
    }
}

/// The names in text patterns that must be equal to a variable.
fn compares(pat: &Pattern, names: &mut Vec<String>) {
    match &pat.kind {
        PatKind::FStr { parts, .. } => names.extend(parts.iter().filter(|part| part.compare).map(|part| part.name.clone())),
        PatKind::Some(inner) | PatKind::Ok(inner) | PatKind::Err(inner) | PatKind::Repeat { item: inner, .. } => compares(inner, names),
        PatKind::Tuple(items) | PatKind::Or(items) | PatKind::List { items, .. } | PatKind::Case { items, .. } => items.iter().for_each(|item| compares(item, names)),
        _ => {}
    }
}

fn in_pattern(pat: &Pattern, walk: &mut Walk) {
    match &pat.kind {
        PatKind::Bind { ty: Some(ty), .. } => walk.ty(ty),
        PatKind::Else | PatKind::Bind { .. } | PatKind::None | PatKind::Nothing | PatKind::Rest(_) => {}
        PatKind::Lit(value) => walk.apart(value),
        PatKind::Range { from, to, .. } => {
            walk.apart(from);
            walk.apart(to);
        }
        PatKind::Same(name) => walk.path(name),
        // Made by the checker, after this.
        PatKind::Equal(..) => {}
        PatKind::Some(inner) | PatKind::Ok(inner) | PatKind::Err(inner) => in_pattern(inner, walk),
        PatKind::Tuple(items) | PatKind::Or(items) | PatKind::List { items, .. } => items.iter().for_each(|item| in_pattern(item, walk)),
        PatKind::Repeat { item, count, .. } => {
            in_pattern(item, walk);
            walk.apart(count);
        }
        PatKind::FStr { parts, .. } => {
            parts.iter().filter(|part| part.compare).for_each(|part| walk.path(&part.name));
            parts.iter().filter_map(|part| part.ty.as_ref()).for_each(|ty| walk.type_text(ty));
        }
        PatKind::Case { path, items, .. } => {
            walk.type_path(path);
            items.iter().for_each(|item| in_pattern(item, walk));
        }
        PatKind::Down { ty, .. } => walk.ty(ty),
    }
}
