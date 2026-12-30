//! Operators on classes (slice 4, step Oa): `fn +` and the others, what comes for free, `=> default` and
//! `impl Copy` (section 5, "Operators" and "Default and delete").
//!
//! A written operator is a method with a fixed name, `op_add` for `+`, and `a + b` is a call of it. A class with
//! `=> default` gets the Rust `derive`, and `a == b` stays a Rust `==`.

use super::*;

/// The method names of the operators that `=> default` can write on a class with one field.
const ARITHMETIC: &[&str] = &["op_add", "op_sub", "op_mul", "op_div", "op_rem", "op_neg"];

impl Checker {
    /// `fn == => default` and the others, before the functions are declared: a flag for `==`, the orderings,
    /// `clone` and `as<str>`, and a written body for `+` and the others on a class with one field.
    pub(super) fn default_ops(&mut self, program: &mut Program) {
        let mut keep = Vec::new();
        let own_equal: HashSet<Vec<String>> = program.functions.iter().filter(|function| !function.default_body && function.name.ends_with(".op_eq")).map(|function| function.scope.clone()).collect();
        for mut function in std::mem::take(&mut program.functions) {
            let class = self.block_type(&function.scope);
            let found = self.struct_ids.get(&class).copied().filter(|id| self.types.structs[*id].class);
            let (Some(id), true) = (found, function.default_body) else {
                keep.push(function);
                continue;
            };
            let short = function.name.rsplit('.').next().unwrap_or_default().to_string();
            let ops = &mut self.types.tree.ops[id];
            // `=> delete` (step Obc1): a note for each use, and no function.
            if matches!(&function.body.tail, Some(tail) if matches!(&tail.kind, ExprKind::Name(marker) if marker == "#delete")) {
                if short == "clone" || short.ends_with('~') || (short.starts_with("op_") && op_symbol(&short) != "?") {
                    ops.deleted.push(short);
                } else {
                    let message = format!("`{short}` is not something a class gets by itself, so there is nothing to delete (section 5)");
                    self.errors.push(Error::new(function.line, "no-method", message));
                }
                continue;
            }
            match short.as_str() {
                "op_eq" => ops.eq_default = true,
                "op_lt" | "op_gt" | "op_le" | "op_ge" => ops.ord_default = true,
                "clone" => ops.clone_default = true,
                // The hash is free when `==` is, so saying it changes nothing. A free one next to a written `==` would not agree with it.
                "hash" => {
                    if own_equal.contains(&function.scope) {
                        let message = "a free `hash` would count fields that the written `==` does not look at, so write the `hash` too (section 9, \"Keys\")";
                        self.errors.push(Error::new(function.line, "no-default", message));
                        self.free_headers.retain(|(owner, ..)| *owner != class);
                    }
                }
                "op_as_str" => ops.show_default = true,
                name if ARITHMETIC.contains(&name) => match self.one_field_body(&mut function, id, name) {
                    Ok(()) => keep.push(function),
                    Err(error) => self.errors.push(error),
                },
                // `fn []! => default`: nothing says what it takes or gives. The conversions and `[;]` have rules of their own.
                name if name.starts_with("op_index") || matches!(name, "op_list" | "op_pairs") => {
                    let message = format!("`{}` has no obvious body, so write it (section 5, \"Default and delete\")", op_symbol(name));
                    self.errors.push(Error::new(function.line, "no-default", message));
                    self.poisoned_items.insert(function.name.clone());
                }
                _ => keep.push(function),
            }
        }
        program.functions = keep;
        // A `struct` has all of these by itself, each when its fields can (section 5). A written one comes before it.
        for (id, _) in self.struct_decls.iter().enumerate().filter(|(_, decl)| decl.data) {
            let ops = &mut self.types.tree.ops[id];
            let has = |name: &str| !ops.deleted.iter().any(|deleted| deleted == name);
            (ops.eq_default, ops.ord_default, ops.show_default) = (has("op_eq"), has("op_lt"), has("op_as_str"));
            (ops.clone_default, ops.copy) = (has("clone"), has("clone"));
        }
    }

    /// `fn + => default` on a class with one field: `Meters(.value + other.value)`.
    fn one_field_body(&self, function: &mut Function, id: usize, op: &str) -> Result<()> {
        let decl = &self.struct_decls[id];
        let symbol = op_symbol(op);
        if decl.fields.len() != 1 || decl.parent.is_some() {
            let message = format!("`{symbol}` has no obvious body for a class with more than one field, so write it (section 5, \"Default and delete\")");
            return Err(Error::new(function.line, "no-default", message));
        }
        let line = function.line;
        let field = decl.fields[0].name.clone();
        let short = decl.name.rsplit('.').next().unwrap_or_default().to_string();
        let ty = |borrowed: bool| TypeName { name: short.clone(), borrowed, mutable: false, args: Vec::new(), size: None, line };
        let param = |name: &str, dot: bool| Param { name: name.to_string(), ty: ty(true), line, default: None, dot, resolved: Ty::Prim(Prim::Void), many: false };
        let part = |name: &str| Expr::new(ExprKind::Dot(Box::new(Expr::new(ExprKind::Name(name.to_string()), line)), field.clone()), line);
        let value = match op {
            "op_neg" => Expr::new(ExprKind::Unary(UnOp::Neg, Box::new(part("self"))), line),
            _ => {
                let bin = match op {
                    "op_add" => BinOp::Add,
                    "op_sub" => BinOp::Sub,
                    "op_mul" => BinOp::Mul,
                    "op_div" => BinOp::Div,
                    _ => BinOp::Rem,
                };
                Expr::new(ExprKind::Binary(bin, Box::new(part("self")), Box::new(part("other"))), line)
            }
        };
        function.params = if op == "op_neg" { vec![param("self", true)] } else { vec![param("self", true), param("other", false)] };
        function.ret = Some(ty(false));
        let literal = ExprKind::StructLit { name: short.clone(), fields: vec![FieldInit { name: field, value, line }], id: 0, spread: None, own: Ty::Never };
        function.body = Block { stmts: Vec::new(), tail: Some(Box::new(Expr::new(literal, line))), line, level: None };
        function.default_body = false;
        Ok(())
    }

    /// The value between the `[]`, as an argument. `wants`: the operator takes a borrow.
    fn index_arg(&mut self, arg: &Expr, wants: bool, line: usize) -> Arg {
        let already = matches!(arg.kind, ExprKind::Unary(UnOp::Borrow | UnOp::BorrowMut, _))
            || self.peek_type(arg).is_some_and(|ty| matches!(self.types.parts(ty), Some((Head::Ref | Head::RefMut, _))));
        let value = if wants && !already { Expr::new(ExprKind::Unary(UnOp::Borrow, Box::new(arg.clone())), line) } else { arg.clone() };
        Arg { name: None, value }
    }

    /// `items[i]` on a `T` with a bound that has the `[]`: which values it takes as a borrow, and whether it can panic.
    fn bound_index(&mut self, base: &Expr, name: &str, count: usize, line: usize) -> Result<Option<(Vec<bool>, bool)>> {
        let Some(ty) = self.peek_type(base).map(|ty| self.peel(ty).0) else { return Ok(None) };
        let Some((Head::Param(id), _)) = self.types.parts(ty) else { return Ok(None) };
        let info = self.types.params[id].clone();
        let ways = self.bound_ways(&info, ty, name, line)?;
        // A `T...` takes any number of positions here; `way_arguments` counts them.
        let takes = |way: &generics::BoundWay| way.method.params.len() == count || way.method.many.is_some();
        Ok(ways.into_iter().find(takes).map(|way| {
            let wanted = |at: usize| match &way.method.many {
                Some((place, _)) if at >= *place => self.types.parts(self.peel(way.method.params[*place]).0).map(|(_, parts)| parts[0]),
                _ => way.method.params.get(at).copied(),
            };
            let wants = (0..count).map(|at| wanted(at).is_some_and(|ty| matches!(self.types.parts(ty), Some((Head::Ref, _))))).collect();
            (wants, way.method.panics && way.marked)
        }))
    }

    /// `g[i]`, `g[row, col]`, `&g[i]`, `&mut g[i]` and `g[i] = v` on a class with `fn []`: calls of `op_index` and
    /// `op_index_mut` (step Obb). A read gives the item itself, as `scores[0]` does.
    pub(super) fn index_calls(&mut self, expr: &mut Expr) -> Result<()> {
        let line = expr.line;
        // What is written through: an assignment, or `&mut`; a plain `&` borrows what the operator gives.
        let (slot, write, borrow): (&mut Expr, bool, bool) = match &mut expr.kind {
            // `g[i].x = v`, `g[i].0 += 1`: the item is reached through the `&mut` the operator gives.
            ExprKind::Assign { target, .. } => match &mut target.kind {
                ExprKind::Field(inner, _) | ExprKind::Dot(inner, _) => (&mut **inner, true, true),
                _ => (&mut **target, true, false),
            },
            ExprKind::Unary(UnOp::BorrowMut, inner) => (&mut **inner, true, true),
            ExprKind::Unary(UnOp::Borrow, inner) => (&mut **inner, false, true),
            // `g[i].len()` and `g[i].name`: the item is reached through the borrow the operator gives.
            // A method that changes its receiver reaches the item through `op_index_mut`.
            ExprKind::Method { target, path, .. } => {
                let changes = self.item_changes(target, &path.join("."));
                (&mut **target, changes, true)
            }
            ExprKind::Dot(inner, _) | ExprKind::Field(inner, _) => (&mut **inner, false, true),
            ExprKind::Index(..) | ExprKind::IndexMany(..) => (expr, false, false),
            _ => return Ok(()),
        };
        // `b[1]` where `b` is a `Box`: an item of what it holds.
        if let ExprKind::Index(base, _) | ExprKind::IndexMany(base, _) = &mut slot.kind {
            self.unbox_target(base);
        }
        // `g[a][b] = v`, `g[a][b].push(x)`: the inner `g[a]` is turned into a call first, written through when the outer is.
        if matches!(&slot.kind, ExprKind::Index(..) | ExprKind::IndexMany(..)) {
            let inner: Option<&mut Box<Expr>> = match &mut slot.kind {
                ExprKind::Index(base, _) | ExprKind::IndexMany(base, _) => Some(base),
                _ => None,
            };
            if let Some(inner) = inner {
                if matches!(&inner.kind, ExprKind::Index(..) | ExprKind::IndexMany(..)) {
                    let op = if write { UnOp::BorrowMut } else { UnOp::Borrow };
                    let mut probe = Expr::new(ExprKind::Unary(op, inner.clone()), line);
                    self.index_calls(&mut probe)?;
                    if let ExprKind::Unary(_, call) = probe.kind {
                        if matches!(&call.kind, ExprKind::Method { .. }) {
                            **inner = Expr::new(ExprKind::Unary(UnOp::Deref, call), line);
                        }
                    }
                }
            }
        }
        let (base, args): (&Expr, Vec<&Expr>) = match &slot.kind {
            ExprKind::Index(base, index) => (base, vec![&**index]),
            ExprKind::IndexMany(base, at) => (base, at.iter().collect()),
            _ => return Ok(()),
        };
        if let Some((wants, panics)) = self.bound_index(base, if write { "op_index_mut" } else { "op_index" }, args.len(), line)? {
            let args = args.into_iter().zip(wants).map(|(arg, wants)| self.index_arg(arg, wants, line)).collect();
            let path = vec![if write { "op_index_mut" } else { "op_index" }.to_string()];
            let call = Expr::new(ExprKind::Method { target: Box::new(base.clone()), path, marked: panics, args, opens: false }, line);
            *slot = if borrow { call } else { Expr::new(ExprKind::Unary(UnOp::Deref, Box::new(call)), line) };
            return Ok(());
        }
        let Some(class) = self.method_class(base) else { return Ok(()) };
        let Some(&id) = self.struct_ids.get(&class) else { return Ok(()) };
        if !self.types.structs[id].class {
            return Ok(());
        }
        let short = class.rsplit('.').next().unwrap_or(&class).to_string();
        let name = if write { "op_index_mut" } else { "op_index" };
        let found = self.op_method(&class, name);
        // A `get` that gives an `Option` gives `[]` for free: it opens the `Option` or panics (section 5). `get.&mut` gives the one
        // that writes.
        // In a `cat fn get`, the plain one is the member `get.get`.
        let get = if write { "get.&mut" } else { "get" };
        let written = |this: &Self| this.op_method(&class, get).or_else(|| this.op_method(&class, "get.get").filter(|_| !write));
        if let Some((full, _)) = found.is_none().then(|| written(self)).flatten() {
            let fits: Vec<&Sig> = self.versions[&full].iter().map(|key| &self.fns[key]).filter(|sig| sig.params.len() == args.len() + 1).collect();
            let items: Vec<Ty> = fits.iter().filter_map(|sig| self.types.parts(sig.ret)).filter(|(head, _)| *head == Head::Optional).map(|(_, parts)| parts[0]).collect();
            if let Some(item) = items.first().copied() {
                let wants: Vec<bool> = (1..=args.len()).map(|at| fits.iter().any(|sig| matches!(self.types.parts(sig.params[at]), Some((Head::Ref, _))))).collect();
                let lent = matches!(self.types.parts(item), Some((Head::Ref | Head::RefMut, _)));
                let base = base.clone();
                let args = args.into_iter().zip(wants).map(|(arg, wants)| self.index_arg(arg, wants, line)).collect();
                let path = get.split('.').map(str::to_string).collect();
                let call = Expr::new(ExprKind::Method { target: Box::new(base), path, marked: false, args, opens: false }, line);
                let why = Arg { name: None, value: Expr::new(ExprKind::Str(format!("`{get}` of `{short}`{INDEX_FROM_GET}")), line) };
                let call = Expr::new(ExprKind::Method { target: Box::new(call), path: vec!["unwrap".to_string()], marked: true, args: vec![why], opens: false }, line);
                *slot = if lent && !borrow { Expr::new(ExprKind::Unary(UnOp::Deref, Box::new(call)), line) } else { call };
                return Ok(());
            }
        }
        if found.is_none() {
            if self.poisoned_items.contains(&format!("{class}.{name}")) {
                return Err(Error::poisoned(line));
            }
            let message = if write && (self.op_method(&class, "get").is_some() || self.op_method(&class, "get.get").is_some()) {
                format!("`{short}` has only the read version of `[]`, from its `get`; changing an item needs `fn get.&mut(&mut self, ...) -> Option<&mut T>`")
            } else if self.op_method(&class, "op_index").is_some() {
                format!("`{short}` has only the read version of `[]`; changing an item needs `fn []!(&mut self, ...) -> &mut T`")
            } else {
                format!("`{short}` has no `[]`; a class has only what is written (section 5)")
            };
            return Err(Error::new(line, "no-method", message));
        }
        // `g[r, c]` in a `for (r, c) in g.neighbors(..)` loop: the position is inside (spec section 8), so the call that
        // gives no panic mark is written, the `$index_inside` of the class.
        let safe = args.len() == 2 && self.fns.contains_key(&format!("{class}.$index_inside")) && self.grid_safe(base, args[0], args[1]);
        // `m[key]` borrows the key by itself, as `x in a` does: the operator is the short way (spec section 2, "Copying").
        let args: Vec<Arg> = args.into_iter().enumerate().map(|(at, arg)| {
            let wants = found.as_ref().is_some_and(|(full, _)| self.versions[full].iter().any(|key| self.place_type(&self.fns[key], at + 1).is_some_and(|ty| matches!(self.types.parts(ty), Some((Head::Ref, _))))));
            self.index_arg(arg, wants, line)
        }).collect();
        // Reading through an `&mut` only looks at it, so a lambda can do that with one from outside.
        let through = matches!(&base.kind, ExprKind::Name(name) if self.lookup(name).is_some_and(|local| matches!(self.types.parts(local.ty), Some((Head::RefMut, _)))));
        let target = if through && !write {
            Expr::new(ExprKind::Unary(UnOp::Borrow, Box::new(Expr::new(ExprKind::Unary(UnOp::Deref, Box::new(base.clone())), line))), line)
        } else {
            base.clone()
        };
        let panics = found.is_some_and(|(full, _)| self.versions[&full].iter().any(|key| self.fns[key].panics)) && !safe;
        let name = if safe { if write { "$index_inside_mut" } else { "$index_inside" } } else { name };
        let call = Expr::new(ExprKind::Method { target: Box::new(target), path: vec![name.to_string()], marked: panics, args, opens: false }, line);
        if borrow {
            *slot = call;
        } else {
            *slot = Expr::new(ExprKind::Unary(UnOp::Deref, Box::new(call)), line);
        }
        Ok(())
    }

    /// `m["a"].n = 1`, `m["a"].0.push(x)`: an item of a class with `fn []` as a part of a longer place is the `&mut` that the operator gives.
    pub(super) fn item_place(&mut self, slot: &mut Expr) -> Result<()> {
        let (ExprKind::Index(base, _) | ExprKind::IndexMany(base, _)) = &slot.kind else { return Ok(()) };
        if self.method_class(base).is_none() {
            return Ok(());
        }
        let line = slot.line;
        let item = std::mem::replace(slot, Expr::new(ExprKind::Unit, line));
        let mut whole = Expr::new(ExprKind::Unary(UnOp::BorrowMut, Box::new(item)), line);
        self.index_calls(&mut whole)?;
        if let ExprKind::Unary(_, item) = whole.kind {
            *slot = *item;
        }
        Ok(())
    }

    /// A use of what `=> delete` forbids: `a.clone()`, `-a`, `a + b`, `a == b` and the like (step Obc1).
    fn deleted_uses(&mut self, expr: &Expr) -> Result<()> {
        let line = expr.line;
        let (target, name): (&Expr, String) = match &expr.kind {
            ExprKind::Method { target, path, .. } if path.last().is_some_and(|name| name == "clone" && path.len() == 1 || name.ends_with('~')) => (target, path.join(".")),
            ExprKind::Unary(UnOp::Neg, inner) => (inner, "op_neg".to_string()),
            ExprKind::Binary(op, left, _) if !matches!(op, BinOp::And | BinOp::Or) => (left, match op {
                BinOp::Add => "op_add".to_string(),
                BinOp::Sub => "op_sub".to_string(),
                BinOp::Mul => "op_mul".to_string(),
                BinOp::Div => "op_div".to_string(),
                BinOp::Rem => "op_rem".to_string(),
                BinOp::Eq | BinOp::Ne => "op_eq".to_string(),
                _ => "op_lt".to_string(),
            }),
            _ => return Ok(()),
        };
        let Some(class) = self.method_class(target) else { return Ok(()) };
        let Some(&id) = self.struct_ids.get(&class) else { return Ok(()) };
        let ops = &self.types.tree.ops[id];
        let hit = ops.deleted.iter().any(|gone| *gone == name || (name == "op_lt" && matches!(gone.as_str(), "op_gt" | "op_le" | "op_ge")));
        if hit {
            let short = class.rsplit('.').next().unwrap_or(&class);
            let what = if op_symbol(&name) == "?" { name.clone() } else { op_symbol(&name).to_string() };
            let message = format!("`{short}` has `{what}` deleted (`=> delete`), so it cannot be used (section 5)");
            return Err(Error::new(line, "deleted", message));
        }
        Ok(())
    }

    /// `for x in &coll`: when the class has `iter.&`, the loop goes over what that gives (step Dc3).
    pub(super) fn for_class_iter(&mut self, iter: &mut Expr) {
        // `for x in list` (moved) calls `list.iter.iter()` of a class that has that member, as the `List` of std does.
        if !matches!(&iter.kind, ExprKind::Unary(UnOp::Borrow | UnOp::BorrowMut, _) | ExprKind::Method { .. } | ExprKind::Call { .. } | ExprKind::RangeIter(_)) {
            if let Some(class) = self.method_class(iter) {
                // A name that holds a borrow (`m: &CMap<K, V>`) is looped over by borrow: `m.iter.&()` or `m.iter.&mut()`.
                let held = self.peek_type(iter).and_then(|ty| self.peel(ty).1);
                let which = match held {
                    Some(true) => "&mut",
                    Some(false) => "&",
                    None => "",
                };
                if !which.is_empty() && self.versions.contains_key(&format!("{class}.iter.{which}")) {
                    let line = iter.line;
                    let inner = std::mem::replace(&mut iter.kind, ExprKind::Unit);
                    iter.kind = ExprKind::Method { target: Box::new(Expr::new(inner, line)), path: vec!["iter".to_string(), which.to_string()], marked: false, args: Vec::new(), opens: false };
                    return;
                }
                if self.versions.contains_key(&format!("{class}.iter.iter")) && self.types.tree.ops.get(self.struct_ids.get(&class).copied().unwrap_or(usize::MAX)).is_some_and(|ops| ops.iter_item.is_none()) {
                    let line = iter.line;
                    let inner = std::mem::replace(&mut iter.kind, ExprKind::Unit);
                    iter.kind = ExprKind::Method { target: Box::new(Expr::new(inner, line)), path: vec!["iter".to_string(), "iter".to_string()], marked: false, args: Vec::new(), opens: false };
                }
            }
            return;
        }
        let (ExprKind::Unary(UnOp::Borrow | UnOp::BorrowMut, inner), mutable) = (&iter.kind, matches!(&iter.kind, ExprKind::Unary(UnOp::BorrowMut, _))) else { return };
        let Some(class) = self.method_class(inner) else { return };
        let which = if mutable { "&mut" } else { "&" };
        if !self.versions.contains_key(&format!("{class}.iter.{which}")) {
            return;
        }
        let line = iter.line;
        let ExprKind::Unary(_, inner) = std::mem::replace(&mut iter.kind, ExprKind::Unit) else { unreachable!() };
        iter.kind = ExprKind::Method { target: inner, path: vec!["iter".to_string(), which.to_string()], marked: false, args: Vec::new(), opens: false };
        iter.line = line;
    }

    /// `for x in bag.clone()`: the type of the object is known only after its check, and then `iter.iter()` of its class is called.
    pub(super) fn items_of_result(&mut self, iter: &mut Expr, ty: Ty) -> Result<Ty> {
        let Some((Head::Struct(id), _)) = self.types.parts(ty) else { return Ok(ty) };
        let member = format!("{}.iter.iter", self.types.structs[id].name);
        if self.class_items(ty).is_some() || !self.versions.contains_key(&member) {
            return Ok(ty);
        }
        let line = iter.line;
        let made = std::mem::replace(iter, Expr::new(ExprKind::Unit, line));
        let target = Box::new(Expr { kept: true, ty, ..made });
        iter.kind = ExprKind::Method { target, path: vec!["iter".to_string(), "iter".to_string()], marked: false, args: Vec::new(), opens: false };
        self.iter_ok = true;
        self.expr(iter, None)
    }

    /// `a.cmp(b)` (section 5): every type with `Comparable` has it, a type argument too. It is a call of `$order` in std text. A type
    /// with a `cmp` of its own keeps that one, and std has lines for numbers and for what can be looped over.
    fn order_call(&mut self, expr: &mut Expr) -> Result<()> {
        let line = expr.line;
        let ExprKind::Method { target, marked, args, .. } = &mut expr.kind else { return Ok(()) };
        if let Some(class) = self.method_class(target) {
            if self.op_method(&class, "cmp").is_some() {
                return Ok(());
            }
        }
        let left = self.on_a_copy(target, |this, ty| Ok(this.ordered(this.peel(ty).0, line)?.then(|| this.borrows(ty))));
        let Some(left) = left.transpose()?.flatten() else { return Ok(()) };
        if *marked {
            return Err(Error::new(line, "wrong-mark", "`cmp` cannot panic, so call it as `cmp(...)`".to_string()));
        }
        if args.len() != 1 {
            return Err(Error::new(line, "wrong-argument-count", format!("`cmp` takes 1, but got {}", args.len())));
        }
        if let Some(name) = args[0].name.take().filter(|name| name != "b") {
            return Err(Error::new(line, "unknown-name", format!("`cmp` has no argument called `{name}`; it has b")));
        }
        let right = self.on_a_copy(&args[0].value, |this, ty| this.borrows(ty)).unwrap_or_default();
        let ExprKind::Method { target, mut args, .. } = std::mem::replace(&mut expr.kind, ExprKind::Unit) else { unreachable!() };
        let mut value = args.pop().expect("one argument");
        value.value = one_borrow(value.value, &right);
        let first = crate::ast::Arg { value: one_borrow(*target, &left), ..value.clone() };
        expr.kind = ExprKind::Call { name: "$order".to_string(), marked: false, args: vec![first, value], opens: false, fills: Vec::new() };
        Ok(())
    }

    /// Does `cmp` of this type come from its order, and not from a line of std or a trait of its own?
    fn ordered(&mut self, ty: Ty, line: usize) -> Result<bool> {
        let own_line = self.lazy_items(ty).is_some() || match self.types.parts(ty) {
            Some((Head::Vec | Head::Array(_) | Head::Slice | Head::Iter | Head::DynIter, _)) => true,
            Some((Head::Param(id), _)) => {
                let info = self.types.params[id].clone();
                !info.ord || info.int || info.float || self.bound_has(&info, "cmp", line)?
            }
            Some(_) => false,
            None => matches!(self.kind(ty), K::Int | K::Float | K::Str | K::RefStr | K::Ascii | K::RefAscii | K::Any),
        };
        let lack = if own_line { None } else { self.lacks(ty, Ask::Ord) };
        if let Some(lack) = lack {
            let shown = self.types.describe(ty);
            let why = self.lack_name(&lack).filter(|name| format!("`{name}`") != shown).map_or(String::new(), |name| format!(", because `{name}` has none"));
            return Err(Error::new(line, "no-method", format!("{shown} has no method `cmp`: it has no order (a `<`){why}")));
        }
        Ok(!own_line)
    }

    /// What `read` says about the type of a value that is not checked yet. What is no plain place is looked at on a copy, and
    /// its type is gone after that.
    fn on_a_copy<R>(&mut self, value: &Expr, read: impl FnOnce(&mut Self, Ty) -> R) -> Option<R> {
        if let Some(ty) = self.peek_type(value) {
            return Some(read(self, ty));
        }
        let snapshot = self.snapshot();
        self.place_ok = true;
        let ty = self.expr(&mut value.clone(), None).ok();
        let found = ty.map(|ty| read(self, ty));
        self.restore(snapshot);
        found
    }

    /// The borrows around a value, from the outside in.
    fn borrows(&self, ty: Ty) -> Vec<Head> {
        let (mut all, mut at) = (Vec::new(), ty);
        while let Some((head @ (Head::Ref | Head::RefMut), parts)) = self.types.parts(at) {
            all.push(head);
            at = parts[0];
        }
        all
    }

    /// `a.add(b)`, `a.neg()` and `a.equals(b)` on a class that wrote the operator (section 5, "Every operator has a
    /// function"): a call of the operator. A function the class wrote itself is used as it is. (the name is `cmp`.)
    fn named_op_calls(&mut self, expr: &mut Expr) -> Result<()> {
        let line = expr.line;
        let ExprKind::Method { target, path, args, .. } = &mut expr.kind else { return Ok(()) };
        if path.len() != 1 {
            return Ok(());
        }
        let name = path[0].clone();
        // The function of `op_add` is `add`.
        if name == "cmp" {
            return self.order_call(expr);
        }
        let known = name == "equals" || ARITHMETIC.contains(&format!("op_{name}").as_str());
        if !known || args.len() != usize::from(name != "neg") {
            return Ok(());
        }
        let Some(class) = self.method_class(target) else { return Ok(()) };
        let Some(&id) = self.struct_ids.get(&class) else { return Ok(()) };
        if !self.types.structs[id].class || self.op_method(&class, &name).is_some() {
            return Ok(());
        }
        let op = match name.as_str() {
            "equals" => "op_eq".to_string(),
            other => format!("op_{other}"),
        };
        let ops = self.types.tree.ops[id].clone();
        let known = if name == "equals" && ops.eq_default { true } else { self.op_method(&class, &op).is_some() };
        if !known {
            return Ok(());
        }
        let ExprKind::Method { target, mut args, .. } = std::mem::replace(&mut expr.kind, ExprKind::Unit) else { unreachable!() };
        let value = args.pop().map(|arg| arg.value);
        let Some((full, _)) = self.op_method(&class, &op) else {
            // `fn == => default;`: the operator itself.
            let right = value.expect("one argument");
            let first = if self.is_borrow_value(&right) && !self.is_borrow_value(&target) { Expr::new(ExprKind::Unary(UnOp::Borrow, target), line) } else { *target };
            expr.kind = ExprKind::Binary(BinOp::Eq, Box::new(first), Box::new(right));
            return Ok(());
        };
        expr.kind = self.op_expr(*target, &full, &op, value, line).kind;
        Ok(())
    }

    /// The word for the target of a conversion in the name of its function: `a_Port` for the class `a.Port`, wherever it is
    /// written and however (`Port` inside `cat a`). So two classes with the same last name are two targets.
    pub(super) fn conversion_to(&self, scope: &[String], written: &str) -> String {
        crate::files::places(scope, written)
            .find_map(|full| {
                let wanted = mangle_type(&full);
                let declared = self.struct_ids.keys().chain(self.union_ids.keys()).filter(|full| mangle_type(full) == wanted).min();
                declared.or_else(|| self.type_imports.iter().filter(|(full, _)| mangle_type(full) == wanted).min().map(|(_, target)| target))
            })
            .map_or_else(|| written.to_string(), |full| mangle_type(full))
    }

    /// Gives each conversion that is written its name: `fn as<a.Port>` is `op_as_a_Port`.
    ///
    /// One that stands outside a class, `fn as<Color>(@code: i32)`, belongs to the type it makes, as if it stood inside. An `enum`
    /// has no other place for it.
    pub(super) fn conversion_names(&mut self, program: &mut crate::ast::Program) {
        let mut renamed: HashMap<String, String> = HashMap::new();
        for function in &mut program.functions {
            let (owner, last) = function.name.rsplit_once('.').unwrap_or(("", &function.name));
            let Some((op, target)) = ["op_as_", "op_cast_"].iter().find_map(|op| last.strip_prefix(op).map(|target| (op, target))) else { continue };
            let _file = crate::files::at(function.line);
            let to = self.conversion_to(&function.scope, target);
            let inside = self.struct_ids.contains_key(owner) || self.union_ids.contains_key(owner) || !function.cond.is_empty() || crate::mode::std_line(function.line);
            let owner = if inside {
                owner.to_string()
            } else {
                let Some(made) = self.struct_ids.keys().chain(self.union_ids.keys()).filter(|full| mangle_type(full) == to).min().cloned() else {
                    self.errors.push(Error::not_supported(function.line, "a conversion outside a class to a type that is not a class, a union or an `enum` of the program is"));
                    continue;
                };
                function.public = true;
                made
            };
            let new = format!("{owner}.{op}{to}");
            if new != function.name {
                renamed.insert(std::mem::replace(&mut function.name, new.clone()), new);
            }
        }
        for name in program.cond_impls.iter_mut().flat_map(|block| &mut block.functions).chain(program.impls.iter_mut().flat_map(|block| &mut block.functions)) {
            if let Some(new) = renamed.get(name) {
                name.clone_from(new);
            }
        }
    }

    /// A conversion you wrote (issue 87): `x as Color`, `cast<Port>(x)` and `x.as<Color>()` call the `fn as<Color>(@code: i32)` or
    /// `fn cast<Port>(@number: i32)` of the class that is the target.
    fn conversion_calls(&mut self, expr: &mut Expr) -> Result<()> {
        let line = expr.line;
        // `x.as<str>()` is `x as str`, also where no function was written for it: a number, a list, a `T impl As<str>`.
        if let ExprKind::Method { target, path, marked: false, args, opens: false } = &mut expr.kind {
            if path.len() == 1 && path[0] == "op_as_str" && args.is_empty() && !self.has_user_method(target, "op_as_str") {
                let value = std::mem::replace(target, Box::new(Expr::new(ExprKind::Unit, line)));
                expr.kind = ExprKind::Cast(value, TypeName { name: "str".to_string(), borrowed: false, mutable: false, args: Vec::new(), size: None, line });
            }
        }
        // A `Box` stands for its value in a conversion too. One to another `Box` or a borrow is about the `Box` itself.
        match &mut expr.kind {
            ExprKind::Cast(inner, to) if to.name != "str" && to.name != "Box" && !to.borrowed => self.unbox_target(inner),
            ExprKind::CheckedCast { value, to, .. } if to.name != "Box" && !to.borrowed => self.unbox_target(value),
            _ => {}
        }
        // On a type argument with `impl As<T>` or `impl Cast<T>` the bound answers, when the types are known (step GB3).
        let value = match &expr.kind {
            ExprKind::Cast(inner, _) => Some(&**inner),
            ExprKind::CheckedCast { value, .. } => Some(&**value),
            _ => None,
        };
        if let Some(ty) = value.and_then(|value| self.peek_type(value)) {
            if let Some((Head::Param(id), _)) = self.types.parts(self.peel(ty).0) {
                if self.types.params[id].bound_args.iter().any(|(name, _)| name == "#As" || name == "#Cast") {
                    return Ok(());
                }
            }
        }
        if self.shaped_conversion(expr)? {
            return Ok(());
        }
        let marked = matches!(&expr.kind, ExprKind::CheckedCast { marked: true, .. });
        // `n as Num` with `syn Num = i64;`: the second name goes, and the rest sees the real one.
        if let ExprKind::Cast(_, name) = &mut expr.kind {
            if name.args.is_empty() && Prim::from_name(&name.name).is_none() {
                if let Ok(Ty::Prim(real)) = self.resolve_type(&TypeName { borrowed: false, mutable: false, ..name.clone() }) {
                    name.name = real.name().to_string();
                }
            }
        }
        let (op, written, value) = match &mut expr.kind {
            ExprKind::Cast(inner, name) if !name.borrowed && name.args.is_empty() => ("op_as_", name.name.clone(), std::mem::replace(inner, Box::new(Expr::new(ExprKind::Unit, line)))),
            ExprKind::CheckedCast { value, to, .. } if !to.borrowed && to.args.is_empty() => ("op_cast_", to.name.clone(), std::mem::replace(value, Box::new(Expr::new(ExprKind::Unit, line)))),
            ExprKind::Method { target, path, args, .. } if path.len() == 1 && args.is_empty() && path[0].starts_with("op_as_") && path[0] != "op_as_str" => {
                let to = self.conversion_to(&self.scope, &path[0]["op_as_".len()..]);
                path[0] = format!("op_as_{to}");
                if self.has_user_method(target, &path[0]) {
                    return Ok(());
                }
                let class = self.struct_ids.keys().chain(self.union_ids.keys()).filter(|full| mangle_type(full) == to).min().cloned();
                let Some(class) = class else { return Ok(()) };
                let Some((full, _)) = self.op_method(&class, &path[0]) else { return Ok(()) };
                let ExprKind::Method { target, .. } = std::mem::replace(&mut expr.kind, ExprKind::Unit) else { unreachable!() };
                expr.kind = Self::conversion_call(&full, *target);
                return Ok(());
            }
            _ => return Ok(()),
        };
        let ty = self.resolve_type(&TypeName { name: written.clone(), borrowed: false, mutable: false, args: Vec::new(), size: None, line });
        let made = ty.ok().and_then(|ty| self.types.parts(ty));
        // `code as Facing` on a union or an `enum` that has such a function.
        if let Some((Head::Union(id), _)) = made {
            let union = self.types.unions[id].name.clone();
            let full = format!("{union}.{op}{}", mangle_type(&union));
            if self.versions.contains_key(&full) {
                let call = Self::conversion_call(&full, *value);
                expr.kind = if marked {
                    ExprKind::Method { target: Box::new(Expr::new(call, line)), path: vec!["unwrap".to_string()], marked: true, args: Vec::new(), opens: false }
                } else {
                    call
                };
                return Ok(());
            }
        }
        let Some((Head::Struct(id), _)) = made else {
            // `c as f64` or `as<f64>(c)` on a class that wrote `fn as<f64>(&self)`: a call of that function.
            // `cast<i32>(c)` is the same with `fn cast<i32>(&self)`.
            let name = format!("{op}{}", self.conversion_to(&self.scope, &written));
            if self.has_user_method(&value, &name) {
                expr.kind = Self::own_conversion(value, name, marked, line);
                return Ok(());
            }
            self.restore_conversion(expr, value);
            return Ok(());
        };
        let class = self.types.structs[id].name.clone();
        let short = class.rsplit('.').next().unwrap_or(&class).to_string();
        let name = format!("{op}{}", mangle_type(&class));
        // The class of the value may write it too: `fn as<Port>(&self)`.
        if self.op_method(&class, &name).is_none() && self.has_user_method(&value, &name) {
            expr.kind = Self::own_conversion(value, name, marked, line);
            return Ok(());
        }
        let Some((full, _)) = self.op_method(&class, &name) else {
            let what = if op == "op_as_" { "as" } else { "cast" };
            // `enemy as Boss` on an `any Enemy`: going down can fail.
            let behind = if let ExprKind::Unary(UnOp::Borrow | UnOp::BorrowMut, inner) = &value.kind { &**inner } else { &*value };
            let above = self.peek_type(behind).and_then(|ty| {
                let inner = self.peel(ty).0;
                let inner = match self.types.parts(inner) { Some((Head::Box, parts)) => self.peel(parts[0]).0, _ => inner };
                match self.types.parts(inner) { Some((Head::AnyClass(above), _)) if self.is_ancestor(above, id) => Some(above), _ => None }
            });
            if above.is_some() && op == "op_as_" {
                let message = format!("the object may be of another class, and `as` never fails; go down with `cast<&{short}>(...)`, which gives an `Option`");
                return Err(Error::new(line, "no-method", message));
            }
            let message = format!("`{short}` has no `fn {what}<{short}>`; a conversion is only what is written (section 5, \"Conversions\")");
            return Err(Error::new(line, "no-method", message));
        };
        let call = Self::conversion_call(&full, *value);
        // `cast!<Port>(x)` opens the answer or panics, like `unwrap!` (Rust: `Port::try_from(x).unwrap()`).
        expr.kind = if marked {
            ExprKind::Method { target: Box::new(Expr::new(call, line)), path: vec!["unwrap".to_string()], marked: true, args: Vec::new(), opens: false }
        } else {
            call
        };
        Ok(())
    }

    /// `nums.second()` where std text wrote `Vec<T> { pub fn second(&self) .. }`: a call of the function `Vec.second`, with the list
    /// borrowed as the first argument (spec issue 116). A method that lists already have is never replaced.
    fn vec_block_call(&mut self, expr: &mut Expr) -> Result<()> {
        let ExprKind::Method { target, path, marked, args, opens } = &mut expr.kind else { return Ok(()) };
        if *opens {
            return Ok(());
        }
        // `b.second()` where `b` is a `Box` of a list, unless a block for `Box` has the method itself.
        let method = path.join(".");
        if !self.native_name(Head::Box, 1).is_some_and(|name| self.fns.contains_key(&format!("{name}.{method}"))) {
            self.unbox_target(target);
        }
        // A block for `Option` or `Result` works the same way (docs/core_sig_plan.md, C3b): the owner is read off the receiver.
        // The receiver may also be the result of a plain call, `half(4).fine()`: a function that is not generic says its type.
        let mut seen = self.peek_type(target).or_else(|| match &target.kind {
            ExprKind::Call { name, .. } => self.fns.get(name).filter(|sig| sig.generics.is_empty()).map(|sig| sig.ret),
            _ => None,
        });
        // Any other value, `Vec[1].draw()`, `Some(1).draw()` or `xs.sorted().draw()`: its type is found by a check that is undone
        // again. This runs only when such a block has a function with this name.
        let looked = seen.is_none();
        // `list.eat.fast()` is the method `eat.fast` of the block.
        let name = path.join(".");
        let in_block = |key: &String| {
            let front = key.trim_end_matches('!').strip_suffix(&name).and_then(|front| front.strip_suffix('.'));
            front.and_then(|front| front.rsplit('.').next()).is_some_and(|owner| self.native_types.contains_key(owner))
        };
        let mut head = None;
        let mut items = 0;
        let mut borrowed = false;
        let is_lambda = matches!(&target.kind, ExprKind::Lambda { .. });
        if looked && !is_lambda && self.fns.keys().any(in_block) {
            let (snapshot, errors) = (self.snapshot(), self.errors.len());
            let mut probe = (**target).clone();
            self.place_ok = true;
            seen = self.expr(&mut probe, None).ok();
            if let Some(ty) = seen {
                borrowed = matches!(self.types.parts(ty), Some((Head::Ref | Head::RefMut, _)));
                (head, items) = self.types.parts(self.peel(ty).0).map_or((None, 0), |(head, parts)| (Some(head), parts.len()));
            }
            self.restore(snapshot);
            self.errors.truncate(errors);
        } else if let Some(ty) = seen {
            borrowed = matches!(self.types.parts(ty), Some((Head::Ref | Head::RefMut, _)));
            (head, items) = self.types.parts(self.peel(ty).0).map_or((None, 0), |(head, parts)| (Some(head), parts.len()));
        }
        // An array and a borrowed list have what a `Vec` has.
        let owner = head.and_then(|head| self.native_name(head, items)).unwrap_or_else(|| "Vec".to_string());
        // The block may sit in a catalog of std (`std.random.Vec.shuffle`): the key ends with `Vec.name`.
        let plain = format!("{owner}.{name}");
        // A `native fn` of such a block is typed as a method, and its Rust goes at the call (`union_sig_method`).
        if crate::native::has(&plain) {
            return Ok(());
        }
        // A function with a body in a block for `Option` or `Result` of std is typed as a method too (`union_sig_method`),
        // so the receiver can be anything. The writer makes the call of the function.
        // Another type whose block has the method too is not one of these: the name may be in a block for each type.
        let has_it = !matches!(owner.as_str(), "Option" | "Result") && self.fns.contains_key(&plain);
        if !has_it && (self.fns.contains_key(&format!("Option.{name}")) || self.fns.contains_key(&format!("Result.{name}"))) {
            return Ok(());
        }
        // A `cat Vec` of the program, `geo.Vec.second`, is no block for lists.
        let ends = |key: &str, tail: &str| key.strip_suffix(tail).is_some_and(|front| front.is_empty() || front.starts_with("std."));
        let found = |this: &Self, tail: &str| this.fns.keys().filter(|key| ends(key, tail)).min().cloned();
        let key = match found(self, &plain) {
            Some(key) => key,
            None if *marked => match found(self, &format!("{plain}!")) {
                Some(key) => key,
                None => return Ok(()),
            },
            None => return Ok(()),
        };
        let Some(sig) = self.fns.get(&key).filter(|sig| sig.names.first().is_some_and(|name| name == "self")) else { return Ok(()) };
        let Some(first) = sig.params.first().copied() else { return Ok(()) };
        if head.is_none() || owner == "Vec" && !matches!(head, Some(Head::Vec | Head::Array(_) | Head::Slice)) {
            return Ok(());
        }
        let borrow = match self.types.parts(first) {
            Some((Head::RefMut, _)) => Some(UnOp::BorrowMut),
            Some((Head::Ref, _)) => Some(UnOp::Borrow),
            _ => None,
        };
        let marked_call = marked;
        let line = expr.line;
        let receiver = std::mem::replace(target, Box::new(Expr::new(ExprKind::Unit, line)));
        let first_arg = match borrow {
            Some(op) if !borrowed => Expr::new(ExprKind::Unary(op, receiver), line),
            _ => *receiver,
        };
        let mut all = vec![Arg { name: None, value: first_arg }];
        all.append(args);
        expr.kind = ExprKind::Call { name: format!("glob.{key}"), marked: *marked_call, args: all, opens: false, fills: Vec::new() };
        Ok(())
    }

    /// Does this type have `As<target>` (or, with `cast`, `Cast<target>`)? It has what `x as T` and `cast<T>(x)` take today: a
    /// class that writes `fn as<T>(&self)`, a type that the target class takes with `fn as<T>(@x: Src)` or `fn cast<T>(@x: Src)`,
    /// a number to a number, a `bool` or a letter to a whole number, and a type argument with the same bound (spec section 5).
    pub(super) fn has_conversion(&mut self, ty: Ty, target: Ty, cast: bool) -> bool {
        if let Some((Head::Param(id), _)) = self.types.parts(ty) {
            let own = self.types.params[id].bound_args.clone();
            return own.iter().any(|(name, args)| (name == "#As" || cast && name == "#Cast") && self.same_type(args[0], target));
        }
        let found = self.conversions_to(target);
        // A conversion that takes a borrowed text is had by the owned text too: the call lends it.
        let none = HashMap::new();
        let fits = |conv: &crate::types::ConvRust| match (self.types.parts(conv.from), self.types.parts(ty)) {
            // `Wrap<i32>` has what `Wrap<T>` writes, with `i32` for each `T`.
            (Some((of, params)), Some((have, args))) if matches!(of, Head::Struct(_) | Head::Union(_)) && !params.is_empty() => {
                let map = self.block_args(&params).into_iter().zip(args).collect();
                of == have && self.same_filled(conv.to, &map, target, &none)
            }
            _ => self.same_type(conv.from, ty) || self.owned_text(conv.from).is_some_and(|(_, owned)| self.same_type(owned, ty)),
        };
        let fitting: Vec<Ty> = found.iter().filter(|conv| (cast || conv.kind < 2) && fits(conv)).map(|conv| conv.from).collect();
        // The type arguments must have what the block asks of them: `Wrap<T impl As<f64>> impl As<i32> { .. }`.
        let given = self.types.parts(ty).map(|(_, args)| args).unwrap_or_default();
        for from in fitting {
            let params = self.types.parts(from).filter(|(head, _)| matches!(head, Head::Struct(_) | Head::Union(_))).map(|(_, params)| self.block_args(&params)).unwrap_or_default();
            if params.iter().zip(&given).all(|(param, arg)| self.types.params[*param].const_ty.is_some() || self.check_bound(*arg, *param, 0).is_ok()) {
                return true;
            }
        }
        if let (Ty::Prim(from), Ty::Prim(to)) = (self.types.resolved(ty), self.types.resolved(target)) {
            if to == Prim::Ascii && crate::types::free_ascii(from) {
                return true;
            }
            return if cast { crate::types::number_cast(from, to) } else { crate::types::number_as(from, to) };
        }
        false
    }

    /// The type parameters that stand as the type arguments of the object that a function takes: `T` of `&Wrap<T>`.
    fn block_args(&self, args: &[Ty]) -> Vec<usize> {
        args.iter().filter_map(|arg| self.types.parts(*arg).and_then(|(head, _)| if let Head::Param(id) = head { Some(id) } else { None })).collect()
    }

    /// The conversions that classes wrote to this type: `fn as<T>(&self)` in any class, and `fn as<T>(@x: Src)` or
    /// `fn cast<T>(@x: Src)` in the class `T` itself. In a class with type arguments, `from` and `to` may name them.
    pub(super) fn conversions_to(&mut self, target: Ty) -> Vec<crate::types::ConvRust> {
        use crate::types::ConvRust;
        let own = |this: &Self, ty: Ty, id: usize| matches!(this.types.parts(ty), Some((Head::Ref, inner)) if matches!(this.types.parts(inner[0]), Some((Head::Struct(have), _)) if have == id));
        let mut found = Vec::new();
        // A union or an `enum` writes its conversions in a block.
        let classes: HashMap<&str, usize> = self.types.structs.iter().enumerate().map(|(id, info)| (info.name.as_str(), id)).collect();
        let unions: HashMap<&str, usize> = self.types.unions.iter().enumerate().map(|(id, info)| (info.name.as_str(), id)).collect();
        let mut written: Vec<((Option<usize>, Option<usize>), &String)> = self.versions.iter().filter_map(|(full, keys)| {
            let (class, name) = full.rsplit_once('.')?;
            let id = (classes.get(class).copied(), unions.get(class).copied());
            (name.starts_with("op_as_") || name.starts_with("op_cast_")).then_some(())?;
            (id != (None, None)).then_some((id, keys.first()?))
        }).collect();
        written.sort();
        let written: Vec<_> = written.into_iter().map(|(id, key)| (id, key.clone())).collect();
        let mut own_ones = Vec::new();
        for (id, key) in &written {
            let Some((first, ret)) = self.fns.get(key).and_then(|sig| Some((*sig.params.first()?, sig.ret))) else { continue };
            // `fn cast<T>(&self)` gives an `Option` or a `Result` with the `T`.
            let (to, kind) = match self.types.parts(ret) {
                _ if !key.contains(".op_cast_") => (ret, 0),
                Some((Head::Result, parts)) => (parts[0], 4),
                Some((Head::Optional, parts)) => (parts[0], 5),
                _ => continue,
            };
            let from = self.types.parts(first).filter(|(head, _)| *head == Head::Ref).and_then(|(_, inner)| self.types.parts(inner[0])).map(|(head, _)| head);
            let params = match (from, id) {
                (Some(Head::Struct(have)), (Some(id), _)) if have == *id => &self.types.structs[*id].params,
                (Some(Head::Union(have)), (None, Some(id))) if have == *id => &self.types.unions[*id].params,
                _ => continue,
            };
            if self.may_be(to, target, params) {
                found.push(ConvRust { from: self.peel(first).0, to, key: key.clone(), kind, above: false });
            }
            if let (Some(id), _) = id {
                own_ones.push((*id, to, key.clone(), kind));
            }
        }
        self.conversions_from_above(target, &own_ones, &mut found);
        let made = match self.types.parts(target) {
            Some((Head::Struct(id), parts)) if parts.is_empty() => Some((id, self.types.structs[id].name.clone())),
            Some((Head::Union(id), parts)) if parts.is_empty() => Some((usize::MAX, self.types.unions[id].name.clone())),
            _ => None,
        };
        if let Some((id, class)) = made {
            let text = mangle_type(&class);
            for (op, cast) in [("op_as_", false), ("op_cast_", true)] {
                for key in self.versions.get(&format!("{class}.{op}{text}")).cloned().unwrap_or_default() {
                    let Some((first, ret)) = self.fns.get(&key).and_then(|sig| sig.params.first().map(|first| (*first, sig.ret))) else { continue };
                    if own(self, first, id) {
                        continue;
                    }
                    let kind = match (cast, self.types.parts(ret)) {
                        (false, _) => 1,
                        (true, Some((Head::Optional, _))) => 3,
                        (true, _) => 2,
                    };
                    found.push(ConvRust { from: first, to: target, key, kind, above: false });
                }
            }
        }
        found
    }

    /// A child class has the conversions of its parents, with the type arguments it gives them. The nearest one counts.
    fn conversions_from_above(&mut self, target: Ty, written: &[(usize, Ty, String, u8)], found: &mut Vec<crate::types::ConvRust>) {
        for id in 0..self.types.structs.len() {
            if self.parent_of(id).is_none() || !written.iter().any(|(class, ..)| *class != id && self.is_ancestor(*class, id)) {
                continue;
            }
            let params = self.types.structs[id].params.clone();
            let own = params.iter().map(|param| self.types.con(Head::Param(*param), Vec::new())).collect();
            let from = self.types.con(Head::Struct(id), own);
            let mut nearer: Vec<(bool, Ty)> = Vec::new();
            let mut at = Some(from);
            while let Some((Head::Struct(class), args)) = at.and_then(|ty| self.types.parts(ty)) {
                let map: HashMap<usize, Ty> = self.types.structs[class].params.iter().copied().zip(args).collect();
                for (_, to, key, kind) in written.iter().filter(|(of, ..)| *of == class) {
                    let to = self.subst(*to, &map);
                    if nearer.iter().any(|(cast, have)| *cast == (*kind != 0) && self.same_type(*have, to)) {
                        continue;
                    }
                    nearer.push((*kind != 0, to));
                    if class != id && self.may_be(to, target, &params) {
                        found.push(crate::types::ConvRust { from, to, key: key.clone(), kind: *kind, above: true });
                    }
                }
                at = at.and_then(|ty| self.parent_of_ty(ty));
            }
        }
    }

    /// A child class of an iterator is one too: by its own `next`, or by the one of its parent.
    fn iterators_from_above(&mut self) {
        let mut order: Vec<usize> = (0..self.types.structs.len()).filter(|id| self.parent_of(*id).is_some()).collect();
        order.sort_by_key(|id| self.depth(*id));
        for id in order {
            let parent = self.parent_of(id).expect("filtered above");
            let above = self.types.tree.ops[parent].clone();
            let (Some(item), None) = (above.iter_item, self.types.tree.ops[id].iter_item) else { continue };
            let own = self.types.structs[id].params.clone().iter().map(|param| self.types.con(Head::Param(*param), Vec::new())).collect();
            let ty = self.types.con(Head::Struct(id), own);
            let Some((_, args)) = self.parent_of_ty(ty).and_then(|ty| self.types.parts(ty)) else { continue };
            // The parent may be one only for some types.
            let block: HashMap<usize, Ty> = above.iter_generics.iter().copied().zip(args.iter().copied()).collect();
            if !block.iter().all(|(param, ty)| self.cond_holds(*ty, *param, &block)) {
                continue;
            }
            let map: HashMap<usize, Ty> = self.types.structs[parent].params.iter().copied().zip(args).collect();
            let item = self.subst(item, &map);
            // An `over fn next` has the shape of the one above.
            let mine = self.versions.get(&format!("{}.next", self.types.structs[id].name)).into_iter().flatten().find(|key| {
                self.fns.get(*key).is_some_and(|sig| sig.params.len() == 1 && matches!(self.types.parts(sig.params[0]), Some((Head::RefMut, _))))
            }).cloned();
            let life = above.iter_life.and_then(|life| self.types.field_lifetime_start(id, classes::BASE).map(|start| start + life));
            let ops = &mut self.types.tree.ops[id];
            ops.iter_item = Some(item);
            ops.iter_above = mine.is_none();
            ops.iter_key = mine.or(above.iter_key);
            ops.iter_life = life;
        }
    }

    fn names_param(&self, ty: Ty, id: usize) -> bool {
        self.types.parts(ty).is_some_and(|(head, parts)| head == Head::Param(id) || parts.iter().any(|part| self.names_param(*part, id)))
    }

    /// Whether `ty` is `pattern` with some type for each of these type arguments.
    fn may_be(&self, pattern: Ty, ty: Ty, params: &[usize]) -> bool {
        match (self.types.parts(pattern), self.types.parts(ty)) {
            // A `T` is never a `Vec<T>` of itself.
            (Some((Head::Param(id), _)), _) if params.contains(&id) => self.same_type(pattern, ty) || !self.names_param(ty, id),
            (Some((x, xs)), Some((y, ys))) if !xs.is_empty() => x == y && xs.len() == ys.len() && xs.iter().zip(&ys).all(|(p, q)| self.may_be(*p, *q, params)),
            _ => self.same_type(pattern, ty),
        }
    }

    /// `v as T`, `v.as<T>()`, `cast<T>(v)` and `v.cast<T>()` where `v` is a type argument with `impl As<T>` or `impl Cast<T>`: the
    /// type argument and the target, when the bounds give that target. `None` when `v` is no such type argument.
    pub(super) fn bound_target(&mut self, from: Ty, to: &TypeName, cast: bool, line: usize) -> Result<Option<(Ty, Ty)>> {
        let owner = self.peel(from).0;
        let Some((Head::Param(id), _)) = self.types.parts(owner) else { return Ok(None) };
        if !self.types.params[id].bound_args.iter().any(|(name, _)| name == "#As" || name == "#Cast") {
            return Ok(None);
        }
        let target = self.resolve_type(to)?;
        // The text of a value is no entry among the conversions (`bound_arguments`).
        if self.kind(target) == K::Str && self.types.params[id].show {
            return Ok(None);
        }
        if !self.has_conversion(owner, target, cast) {
            let what = if cast { "Cast" } else { "As" };
            let message = format!("`{}` does not have `{what}<{}>`; only its bounds give conversions (section 6)", self.types.params[id].name, self.types.type_text(target));
            return Err(Error::new(line, "missing-trait", message));
        }
        Ok(Some((owner, target)))
    }

    /// The call of the Rust trait for such a conversion, and its type. A `cast` gives something with `Unwrap<T>`: what it is
    /// behind that is not known to the program (spec section 5), so `x^` does not work on it.
    pub(super) fn bound_conversion(&mut self, value: Expr, from: Ty, owner: Ty, target: Ty, cast: bool, line: usize) -> (ExprKind, Ty) {
        let borrowed = matches!(self.types.parts(from), Some((Head::Ref | Head::RefMut, _)));
        let arg = if borrowed {
            value
        } else {
            let mut made = Expr::new(ExprKind::Unary(UnOp::Borrow, Box::new(value)), line);
            made.ty = self.types.con(Head::Ref, vec![from]);
            made
        };
        let rust = self.types.rust_type(target);
        if !cast {
            return (ExprKind::BoundStatic { owner, trait_rust: format!("CAs<{rust}>"), trait_args: Vec::new(), method: "=c_as".to_string(), fills: Vec::new(), args: vec![arg], first: None }, target);
        }
        let opened = crate::types::ParamInfo { name: format!("impl Unwrap<{}>", self.types.type_text(target)), rust: format!("Option<{rust}>"), bound_args: vec![("#Unwrap".to_string(), vec![target])], ..Default::default() };
        self.types.params.push(opened);
        let ty = self.types.con(Head::Param(self.types.params.len() - 1), Vec::new());
        (ExprKind::BoundStatic { owner, trait_rust: format!("CCast<{rust}>"), trait_args: Vec::new(), method: "=c_cast".to_string(), fills: Vec::new(), args: vec![arg], first: None }, ty)
    }

    /// The call of a conversion that the class of the value writes. With the mark of `cast!` the answer is opened.
    fn own_conversion(value: Box<Expr>, name: String, marked: bool, line: usize) -> ExprKind {
        let call = ExprKind::Method { target: value, path: vec![name], marked: false, args: Vec::new(), opens: false };
        if !marked {
            return call;
        }
        ExprKind::Method { target: Box::new(Expr::new(call, line)), path: vec!["unwrap".to_string()], marked: true, args: Vec::new(), opens: false }
    }

    /// `class Two<T> { fn as<T>(&self) ..  fn as<f64>(&self) .. }`: for `Two<f64>` there would be two conversions to one type.
    pub(super) fn conversions_apart(&mut self) {
        for id in 0..self.types.structs.len() {
            let info = &self.types.structs[id];
            if info.params.is_empty() {
                continue;
            }
            for op in ["op_as_", "op_cast_"] {
                let front = format!("{}.{op}", info.name);
                let mut keys: Vec<&String> = self.versions.iter().filter(|(full, _)| full.starts_with(&front)).filter_map(|(_, keys)| keys.first()).collect();
                keys.sort_by_key(|key| self.fns[*key].line);
                let open = |key: &String| {
                    let ret = self.fns[key].ret;
                    if op == "op_cast_" { self.types.parts(ret).and_then(|(_, parts)| parts.first().copied()).unwrap_or(ret) } else { ret }
                };
                let twice = keys.iter().enumerate().find_map(|(at, key)| {
                    let to = open(key);
                    let other = keys[..at].iter().find(|other| self.may_be(open(other), to, &info.params) || self.may_be(to, open(other), &info.params))?;
                    Some((self.fns[*key].line, to, open(other)))
                });
                if let Some((line, to, other)) = twice {
                    let (a, b) = (self.types.type_text(other), self.types.type_text(to));
                    let short = info.name.rsplit('.').next().unwrap_or(&info.name);
                    let message = format!("`{short}` has a conversion to `{a}` and one to `{b}`, and these can be the same type; two conversions between the same types are not allowed (section 5)");
                    self.errors.push(Error::new(line, "name-taken", message));
                }
            }
        }
    }

    /// The expression is not a conversion of a class after all: put its value back.
    fn restore_conversion(&mut self, expr: &mut Expr, value: Box<Expr>) {
        match &mut expr.kind {
            ExprKind::Cast(inner, _) => *inner = value,
            ExprKind::CheckedCast { value: slot, .. } => *slot = value,
            _ => {}
        }
    }

    /// Every `fn as<T>` (or `fn cast<T>`, by `front`) of a class and of its parents: the name of the method, and what it gives.
    pub(super) fn conversions_of(&self, class: &str, front: &str) -> Vec<(String, Ty)> {
        let mut found: Vec<(String, Ty)> = Vec::new();
        let mut at = Some(class.to_string());
        while let Some(class) = at {
            let mut here: Vec<(String, Ty)> = self.versions.iter().filter_map(|(full, keys)| {
                let name = full.strip_prefix(class.as_str())?.strip_prefix('.').filter(|name| name.starts_with(front))?;
                Some((name.to_string(), self.fns.get(keys.first()?)?.ret))
            }).filter(|(name, _)| found.iter().all(|(other, _)| other != name)).collect();
            here.sort_by(|a, b| a.0.cmp(&b.0));
            found.append(&mut here);
            at = self.struct_ids.get(&class).and_then(|id| self.parent_of(*id)).map(|id| self.types.structs[id].name.clone());
        }
        found
    }

    /// `deck as &[i32]`, `bag as Vec<str>`: the target is more than a name, so the `fn as<T>` that gives this type is the one.
    fn shaped_conversion(&mut self, expr: &mut Expr) -> Result<bool> {
        let line = expr.line;
        let (value, to, front, opens) = match &mut expr.kind {
            ExprKind::Cast(value, to) => (value, to, "op_as_", false),
            // `cast<&Boss>(enemy)` goes down, and that is built in.
            ExprKind::CheckedCast { value, to, marked } if !to.borrowed && to.name != "any" => (value, to, "op_cast_", *marked),
            _ => return Ok(false),
        };
        if !to.borrowed && to.args.is_empty() {
            return Ok(false);
        }
        let Some(class) = self.method_class(value).filter(|class| self.struct_ids.contains_key(class) || !self.conversions_of(class, front).is_empty()) else { return Ok(false) };
        let target = self.resolve_type(to)?;
        for (name, _) in self.conversions_of(&class, front) {
            let call = |value: Expr| {
                let target = Expr::new(ExprKind::Method { target: Box::new(value), path: vec![name.clone()], marked: false, args: Vec::new(), opens: false }, line);
                if front == "op_as_" { return target.kind; }
                // What a `cast` gives holds the type in its good case.
                ExprKind::Method { target: Box::new(target), path: vec!["unwrap".to_string()], marked: true, args: Vec::new(), opens: false }
            };
            let (snapshot, errors) = (self.snapshot(), self.errors.len());
            let mut probe = Expr::new(call((**value).clone()), line);
            self.place_ok = true;
            let gives = self.expr(&mut probe, None);
            let fits = gives.is_ok_and(|ty| self.types.unify(target, ty, line).is_ok());
            self.restore(snapshot);
            self.errors.truncate(errors);
            if fits {
                let value = std::mem::replace(&mut **value, Expr::new(ExprKind::Unit, line));
                expr.kind = match call(value) {
                    ExprKind::Method { target, .. } if front == "op_cast_" && !opens => target.kind,
                    kind => kind,
                };
                return Ok(true);
            }
        }
        // `&boss as &any Entity` is built in (`cast_expr`).
        if front == "op_as_" && self.any_behind(target) {
            return Ok(false);
        }
        let short = class.rsplit('.').next().unwrap_or(&class);
        let shown = self.types.type_text(target);
        let what = if front == "op_as_" { "as" } else { "cast" };
        let message = format!("`{short}` has no `fn {what}<{shown}>`; a conversion is only what is written (section 5, \"Conversions\")");
        Err(Error::new(line, "no-method", message))
    }

    /// `Color.op_as_Color(code)`: a call of the function of the class.
    fn conversion_call(full: &str, value: Expr) -> ExprKind {
        ExprKind::Call { name: format!("glob.{full}"), marked: false, args: vec![Arg { name: None, value }], opens: false, fills: Vec::new() }
    }

    /// `x in a` is `a.has?(x)`. A class needs `impl Has<T>`; a text borrows a variable on the left (step Oba).
    fn in_call(&mut self, expr: &mut Expr) -> Result<()> {
        let line = expr.line;
        let ExprKind::Method { target, path, args, .. } = &mut expr.kind else { return Ok(()) };
        if path.len() != 1 || path[0] != "#in" {
            return Ok(());
        }
        path[0] = "has?".to_string();
        if matches!(target.kind, ExprKind::Method { .. } | ExprKind::Call { .. } | ExprKind::ClassLit { .. }) {
            self.settle_value(target, true)?;
        }
        self.unbox_target(target);
        // A type argument with `impl Has<T>`, or `any Has<T>`: its `has?` takes `&T`, so the left side is borrowed by itself.
        if self.peek_type(target).is_some_and(|ty| matches!(self.types.parts(self.peel(ty).0), Some((Head::Param(_) | Head::AnyTrait(..), _)))) {
            let borrowed = self.peek_type(&args[0].value).is_some_and(|ty| matches!(self.types.parts(ty), Some((Head::Ref | Head::RefMut, _))));
            if !borrowed {
                let item = std::mem::replace(&mut args[0].value, Expr::new(ExprKind::Unit, line));
                args[0].value = Expr::new(ExprKind::Unary(UnOp::Borrow, Box::new(item)), line);
            }
            return Ok(());
        }
        if let Some(class) = self.method_class(target).filter(|class| !crate::native::TEXT_TYPES.contains(&class.as_str())) {
            if let Some(&id) = self.struct_ids.get(&class) {
                // The class has a trait that asks for `has?`: `Has<T>` of the library, or a trait that builds on it.
                let own = self.owner_traits.get(&class).into_iter().flatten().map(|(have, _)| have.clone()).collect::<Vec<_>>();
                // A block with bounds may bring the trait too: `Deque<T impl Equatable> impl Has<T>`.
                let brought = self.peek_type(target).map(|ty| self.traits_of(self.peel(ty).0)).unwrap_or_default().into_iter().map(|(have, _)| have);
                let asked = own.into_iter().chain(brought).any(|have| self.trait_decls.get(&have).is_some_and(|decl| decl.functions.iter().any(|function| function.name == "has?")));
                if self.types.structs[id].class && !asked {
                    let short = class.rsplit('.').next().unwrap_or(&class);
                    let message = format!("`x in {short}` needs `impl Has<T>` in the header of `{short}`, because `has?` is a name and not a symbol (section 5)");
                    return Err(Error::new(line, "no-method", message));
                }
            }
            // The class takes `&T`, so the left side is borrowed by itself, unless it is a borrow already.
            let borrowed = self.peek_type(&args[0].value).is_some_and(|ty| matches!(self.types.parts(ty), Some((Head::Ref | Head::RefMut, _))));
            if !borrowed {
                let item = std::mem::replace(&mut args[0].value, Expr::new(ExprKind::Unit, line));
                args[0].value = Expr::new(ExprKind::Unary(UnOp::Borrow, Box::new(item)), line);
            }
            return Ok(());
        }
        // A loop over borrows: `has?` takes `&T` there, so the left side is borrowed too.
        let takes_borrow = self.peek_type(target).is_some_and(|ty| {
            match self.types.parts(self.peel(ty).0) {
                Some((Head::Iter | Head::DynIter, items)) => matches!(self.types.parts(items[0]), Some((Head::Ref, _))),
                // A list of borrows: `word in names` for a `Vec<&str>`.
                Some((Head::Vec | Head::Array(_) | Head::Slice, items)) => matches!(self.types.parts(items[0]), Some((Head::Ref, _))) || matches!(self.kind(items[0]), K::RefStr | K::RefAscii),
                _ => false,
            }
        });
        if takes_borrow {
            if !self.is_borrow_value(&args[0].value) {
                let item = std::mem::replace(&mut args[0].value, Expr::new(ExprKind::Unit, line));
                args[0].value = Expr::new(ExprKind::Unary(UnOp::Borrow, Box::new(item)), line);
            }
            return Ok(());
        }
        // A text takes `&str`, so a `str` variable on the left is borrowed by itself.
        let text = matches!(target.kind, ExprKind::Str(_)) || self.peek_type(target).is_some_and(|ty| matches!(self.kind(self.peel(ty).0), K::Str | K::RefStr));
        // `'a' in word`: a letter is looked for as a text of one letter.
        let letter = matches!(args[0].value.kind, ExprKind::Char(_)) || self.peek_type(&args[0].value).is_some_and(|ty| self.kind(ty) == K::Char);
        if text && letter {
            let item = std::mem::replace(&mut args[0].value, Expr::new(ExprKind::Unit, line));
            let one = Expr::new(ExprKind::FStr(vec![FPart::Code(Box::new(item))]), line);
            args[0].value = Expr::new(ExprKind::Unary(UnOp::Borrow, Box::new(one)), line);
            return Ok(());
        }
        let plain_text = matches!(args[0].value.kind, ExprKind::FStr(_)) || self.peek_type(&args[0].value).is_some_and(|ty| self.kind(ty) == K::Str);
        if text && plain_text {
            let item = std::mem::replace(&mut args[0].value, Expr::new(ExprKind::Unit, line));
            args[0].value = Expr::new(ExprKind::Unary(UnOp::Borrow, Box::new(item)), line);
        }
        Ok(())
    }

    /// `class Countdown impl Iterator<i32>`: the class writes `fn next(&mut self) -> Option<i32>` (step Dc2).
    pub(super) fn class_iterator(&mut self, program: &Program, full: &str, line: usize, arg: &TypeName) -> Result<()> {
        let wanted = arg;
        let arg = crate::parser::trait_arg_text(arg);
        let short = full.rsplit('.').next().unwrap_or(full).to_string();
        let found = program.functions.iter().find(|function| self.block_type(&function.scope) == full && function.name.rsplit('.').next() == Some("next"));
        let Some(function) = found else {
            let message = format!("`{short}` has `impl Iterator<{arg}>`, but does not write `fn next(&mut self) -> Option<{arg}>`");
            return Err(Error::new(line, "missing-method", message));
        };
        if function.panics {
            return Err(Error::new(function.line, "broken-promise", "`Iterator.next` promises not to panic, so it is written without `!`"));
        }
        let borrowed = wanted.borrowed;
        let shape = function.params.len() == 1 && function.params[0].ty.borrowed && function.params[0].ty.mutable;
        let item = function.ret.as_ref().filter(|ret| ret.name == "Option" && ret.args.len() == 1).map(|ret| &ret.args[0]);
        if !shape || !item.is_some_and(|item| crate::parser::trait_arg_text(item) == arg) {
            let message = format!("`next` of `{short}` must be `fn next(&mut self) -> Option<{arg}>`, the shape of `Iterator<{arg}>`");
            return Err(Error::new(function.line, "type-mismatch", message));
        }
        // Items that are borrows must outlive the iterator, so they say what they borrow from (step Dc4).
        if borrowed && function.from.is_empty() {
            let message = format!("an `Iterator<{arg}>` hands out borrows that outlive the iterator, so `next` says what they borrow from: `... from .field`");
            return Err(Error::new(function.line, "needs-from", message));
        }
        // The trait asks for it, so it is visible wherever the trait is (section 5, "Privacy").
        self.item_pub.insert(function.name.clone(), true);
        if let Some(&id) = self.struct_ids.get(full) {
            self.types.tree.ops[id].iterator = true;
        }
        Ok(())
    }

    /// `class Guard impl Drop`: the class writes `fn drop(&mut self)`, without `!`, and is not `Copy` (step Da).
    pub(super) fn class_drop(&mut self, program: &Program, full: &str, line: usize) -> Result<()> {
        let short = full.rsplit('.').next().unwrap_or(full).to_string();
        let found = program.functions.iter().find(|function| self.block_type(&function.scope) == full && function.name.rsplit('.').next() == Some("drop"));
        let Some(function) = found else {
            let message = format!("`{short}` has `impl Drop`, but does not write `fn drop(&mut self)`");
            return Err(Error::new(line, "missing-method", message));
        };
        if function.panics {
            return Err(Error::new(function.line, "wrong-mark", "`drop` cannot be marked `!`; if cleaning up can fail, add a normal `close()` that gives a `Result`"));
        }
        let shape = function.params.len() == 1 && function.params[0].ty.borrowed && function.params[0].ty.mutable && function.ret.as_ref().is_none_or(|ret| matches!(ret.name.as_str(), "void" | "#infer"));
        if !shape {
            let message = format!("`drop` of `{short}` must be `fn drop(&mut self)`, with nothing else and no result");
            return Err(Error::new(function.line, "type-mismatch", message));
        }
        let Some(&id) = self.struct_ids.get(full) else { return Ok(()) };
        if self.types.tree.ops[id].copy {
            return Err(Error::new(line, "has-drop", format!("`{short}` has a `drop`, so it cannot be `Copy` (section 5, \"Cleaning up\")")));
        }
        self.types.tree.ops[id].drop = true;
        Ok(())
    }

    /// Whether an object of this class, or of a parent, has a `drop`.
    pub(super) fn has_drop(&self, id: usize) -> bool {
        let mut at = Some(id);
        while let Some(class) = at {
            if self.types.tree.ops.get(class).is_some_and(|ops| ops.drop) {
                return true;
            }
            at = self.parent_of(class);
        }
        false
    }

    /// `class Point impl Copy`: every field must be copied.
    /// `block`: the type arguments of the block with a condition that says it.
    pub(super) fn class_copy(&mut self, id: usize, line: usize, block: Option<&[usize]>) -> Result<()> {
        if self.types.tree.ops[id].drop {
            let short = self.types.structs[id].name.rsplit('.').next().unwrap_or_default().to_string();
            return Err(Error::new(line, "has-drop", format!("`{short}` has a `drop`, so it cannot be `Copy` (section 5, \"Cleaning up\")")));
        }
        self.types.tree.ops[id].copy = true;
        self.types.tree.ops[id].copy_generics = block.unwrap_or_default().to_vec();
        let given: Vec<Ty> = block.unwrap_or_default().iter().map(|param| self.types.con(Head::Param(*param), Vec::new())).collect();
        let map: HashMap<usize, Ty> = self.types.structs[id].params.iter().copied().zip(given).collect();
        for (name, ty) in self.types.structs[id].fields.clone() {
            let ty = self.subst(ty, &map);
            if !self.types.copyable(ty) {
                self.types.tree.ops[id].copy = false;
                let short = self.types.structs[id].name.rsplit('.').next().unwrap_or_default().to_string();
                let field = if name == classes::BASE { "its parent".to_string() } else { format!("the field `{name}`") };
                let message = format!("`{short}` cannot be `Copy`: {field} is {}, which cannot be copied", self.types.describe(ty));
                return Err(Error::new(line, "missing-trait", message));
            }
        }
        Ok(())
    }

    /// After the functions are declared: the fixed shape of each written operator (section 5, "Operators").
    pub(super) fn operator_checks(&mut self, program: &Program) {
        for function in &program.functions {
            let class = self.block_type(&function.scope);
            let short = function.name.rsplit('.').next().unwrap_or_default().to_string();
            let Some(&id) = self.struct_ids.get(&class) else {
                // `fn cast<Date>(@n: i32)` beside the class (`conversion_names`).
                if (short.starts_with("op_cast_") || short.starts_with("op_as_")) && !crate::mode::std_line(function.line) {
                    if let Some(sig) = self.fns.get(&function.key).cloned() {
                        if let Err(error) = self.conversion_shape(&short, &sig) {
                            self.errors.push(error);
                        }
                    }
                }
                continue;
            };
            // `fn next` of an iterator: the Rust `Iterator` calls it, and the items have its type (step Dc2).
            if short == "next" && self.types.tree.ops[id].iterator {
                if let Some(sig) = self.fns.get(&function.key).cloned() {
                    if let Some((Head::Optional, parts)) = self.types.parts(sig.ret) {
                        // In a block with a condition the item is written with the names of the block.
                        let own: Vec<Ty> = self.types.structs[id].params.clone().into_iter().map(|param| self.types.con(Head::Param(param), Vec::new())).collect();
                        let block = if function.cond.is_empty() { Vec::new() } else { sig.generics.clone() };
                        let item = self.subst(parts[0], &block.iter().copied().zip(own).collect());
                        self.types.tree.ops[id].iter_generics = block;
                        self.types.tree.ops[id].iter_item = Some(item);
                        self.types.tree.ops[id].iter_key = Some(function.key.clone());
                        // `from .history`: the items live as long as what that field borrows (step Dc4).
                        if let Some(name) = function.from.first() {
                            self.types.tree.ops[id].iter_life = self.types.field_lifetime_start(id, name);
                        }
                    }
                }
            }
            if short == "drop" && !self.types.tree.ops[id].drop && !crate::mode::std_line(function.line) && function.ret.is_none()
                && matches!(function.params.as_slice(), [own] if own.name == "self" && own.ty.borrowed && own.ty.mutable) {
                let message = format!("this `drop` does not run by itself, because the header does not say so; write `class {} impl Drop`", class.rsplit('.').next().unwrap_or(&class));
                self.types.warnings.push(Error::new(function.line, "drop-without-header", message));
            }
            // `fn drop`: the Rust `Drop` calls it, and it may not call an `open` method of `self` (step Da).
            if short == "drop" && self.types.tree.ops[id].drop {
                self.types.tree.ops[id].drop_key = Some(function.key.clone());
                // `fn drop(&mut self) => print("bye");`: the body has to give nothing.
                if let Some(ret) = self.fns.get(&function.key).map(|sig| sig.ret) {
                    let _ = self.unify(VOID, ret, function.line, "the result of `drop`");
                }
                if let Some((line, name, through)) = self.open_from_drop(program, id, function) {
                    let through = if through == "drop" { String::new() } else { format!(", also not through `{through}`") };
                    let message = format!("`{name}` is an `open` method, so it cannot be called inside `drop`{through}: the child's part is already gone (section 5, \"Cleaning up\")");
                    self.errors.push(Error::new(line, "open-in-drop", message));
                }
            }
            // A written `fn clone(&self) -> Self`, for every class without type arguments. A pool and a list use it to
            // give a copy a new owner.
            if short == "clone" && function.params.len() == 1 && !function.params[0].name.is_empty() {
                if function.panics {
                    // `clone!` is another function than `clone`.
                    if self.says(id, "clone") {
                        self.errors.push(Error::new(function.line, "broken-promise", "`Clone.clone` promises not to panic, so it is written without `!`"));
                    }
                    continue;
                }
                // A class with type arguments is the class with its own arguments.
                let own: Vec<Ty> = self.types.structs[id].params.clone().iter().map(|param| self.types.con(Head::Param(*param), Vec::new())).collect();
                let class = self.types.con(Head::Struct(id), own);
                let class_name = self.types.describe(class);
                let Some(sig) = self.fns.get(&function.key).cloned() else { continue };
                if !matches!(sig.params.first().and_then(|ty| self.types.parts(*ty)), Some((Head::Ref, _))) {
                    self.errors.push(Error::new(function.line, "type-mismatch", "`clone` only looks at the object, so it takes `&self`"));
                } else if self.types.describe(sig.ret) != class_name {
                    let message = format!("`clone` takes nothing else and gives {class_name}, but this gives {}", self.types.describe(sig.ret));
                    self.errors.push(Error::new(function.line, "type-mismatch", message));
                } else {
                    self.types.tree.ops[id].clone_written = Some(function.key.clone());
                    self.types.tree.ops[id].clone_generics = sig.generics.clone();
                }
                continue;
            }
            // `fn hash` of a class with `impl Key`: the Rust `Hash` calls it. `fill_from_traits` compared its header with the trait.
            if short == "hash" && self.says_key(id) {
                // Another `hash`, with other arguments, is a method like any other.
                if let Some(sig) = self.fns.get(&function.key).cloned().filter(|sig| matches!(sig.params[..], [_, into] if self.types.describe(into) == "`&mut Hasher`")) {
                    if !function.generics.is_empty() {
                        self.errors.push(Error::new(function.line, "type-decided", "`Key.hash` has no type arguments of its own, so this one has none either"));
                    }
                    // A written result was compared with the one of the trait already.
                    if self.types.unify(sig.ret, VOID, function.line).is_err() && function.ret.is_none() {
                        let message = format!("`Key.hash` gives nothing back, but this gives {}; the number comes from `finish()`", self.types.describe(sig.ret));
                        self.errors.push(Error::new(function.line, "type-decided", message));
                    }
                    self.types.tree.ops[id].hash_written = Some(function.key.clone());
                    self.types.tree.ops[id].hash_generics = sig.generics.clone();
                }
                continue;
            }
            if !is_operator(&short) {
                continue;
            }
            let Some(sig) = self.fns.get(&function.key).cloned() else { continue };
            if let Err(error) = self.operator_shape(id, &short, &function.key, &sig) {
                self.errors.push(error);
            }
        }
        self.iterators_from_above();
    }

    /// The first `open` method that `drop` reaches on `self`, straight or through other methods of `self`: the line in `drop`, its
    /// name, and the method that calls it.
    fn open_from_drop(&self, program: &Program, id: usize, drop: &Function) -> Option<(usize, String, String)> {
        // The methods to read: each with the line in `drop` that leads to it.
        let mut queue: Vec<(&Function, Option<usize>)> = vec![(drop, None)];
        let mut seen: HashSet<&str> = HashSet::new();
        while let Some((function, from)) = queue.pop() {
            let mut calls = Vec::new();
            function.body.walk(&mut |expr| {
                if let ExprKind::Method { target, path, .. } = &expr.kind {
                    if matches!(&target.kind, ExprKind::Name(name) if name == "self") {
                        calls.push((expr.line, path.join(".")));
                    }
                }
                true
            });
            for (line, name) in calls {
                let line = from.unwrap_or(line);
                let mut at = Some(id);
                while let Some(class) = at {
                    let key = format!("{}.{name}", self.types.structs[class].name);
                    if self.types.tree.virtuals.contains_key(&key) {
                        let through = function.name.rsplit('.').next().unwrap_or_default().to_string();
                        return Some((line, name, through));
                    }
                    let found: Vec<&Function> = program.functions.iter().filter(|other| other.name == key).collect();
                    if !found.is_empty() {
                        queue.extend(found.into_iter().filter(|other| seen.insert(other.key.as_str())).map(|other| (other, Some(line))));
                        break;
                    }
                    at = self.parent_of(class);
                }
            }
        }
        None
    }

    /// Does the header of this class, or the one of a parent, say `impl Key`?
    pub(super) fn says_key(&self, id: usize) -> bool {
        self.says(id, "key")
    }

    /// Does it say a trait of std that gives this?
    fn says(&self, id: usize, what: &str) -> bool {
        let mut at = Some(id);
        while let Some(class) = at {
            let says = |(name, _): &(String, bool)| self.trait_decls.get(name).is_some_and(|decl| decl.native && crate::native::trait_gives(name) == Some(what));
            if self.owner_traits.get(&self.types.structs[class].name).is_some_and(|traits| traits.iter().any(says)) {
                return true;
            }
            at = self.parent_of(class);
        }
        false
    }

    /// `class A impl Key { fn == => default; }`: what the class gets for free is asked for when its fields are known.
    pub(super) fn free_header_checks(&mut self) {
        for (owner, name, line, cond) in std::mem::take(&mut self.free_headers) {
            let Some(&id) = self.struct_ids.get(&owner) else { continue };
            let params = cond.unwrap_or_else(|| self.types.structs[id].params.clone());
            let own: Vec<Ty> = params.iter().map(|param| self.types.con(Head::Param(*param), Vec::new())).collect();
            let class = self.types.con(Head::Struct(id), own);
            let mut info = crate::types::ParamInfo::default();
            self.native_flags(&mut info, &name);
            let asks: Vec<Ask> = crate::asks::bound_asks(&info).map(|(ask, _)| ask).collect();
            if let Some(lack) = asks.into_iter().find_map(|ask| self.lacks(class, ask)) {
                let short = |name: &str| name.rsplit('.').next().unwrap_or(name).to_string();
                let part = match self.lack_name(&lack) {
                    Some(part) if part != owner => format!("`{}` in it does not have it", short(&part)),
                    _ => "a field of it does not have it".to_string(),
                };
                let message = format!("`{}` says `impl {}`, but {part}", short(&owner), short(&name));
                self.errors.push(Error::new(line, "missing-trait", message));
            }
        }
    }

    /// The fixed shape of `fn cast<T>` and `fn as<T>`, in a class or beside it.
    fn conversion_shape(&mut self, short: &str, sig: &Sig) -> Result<()> {
        // "Two conversions between the same types are a compile error" (section 5): the one that always works and the one that may not.
        let other = if let Some(to) = short.strip_prefix("op_as_") { format!("op_cast_{to}") } else { short.replacen("op_cast_", "op_as_", 1) };
        let owner = sig.key.split('#').next().unwrap_or(&sig.key).rsplit_once('.').map_or("", |(owner, _)| owner).to_string();
        if let Some(key) = self.versions.get(&format!("{owner}.{other}")).and_then(|keys| keys.first()) {
            let theirs = &self.fns[key];
            if sig.params.len() == 1 && theirs.params.len() == 1 && self.types.describe(self.peel(sig.params[0]).0) == self.types.describe(self.peel(theirs.params[0]).0) {
                let to = short.trim_start_matches("op_as_").trim_start_matches("op_cast_");
                let message = format!("line {} converts between the same two types already; `as<{to}>` always works and `cast<{to}>` may fail, so keep one", crate::files::line(theirs.line));
                return Err(Error::new(sig.line, "name-taken", message));
            }
        }
        let wrong = |message: String| Err(Error::new(sig.line, "type-mismatch", message));
        match short {
            // `fn cast<T>`: it can fail, so it gives an `Option` or a `Result` with a `T` in the good case.
            _ if short.starts_with("op_cast_") => {
                let target = &short["op_cast_".len()..];
                if sig.params.len() != 1 {
                    return wrong(format!("`cast<{target}>` takes one value and nothing else"));
                }
                if mangle_type(&self.types.type_text(sig.ret)) == target {
                    return wrong(format!("`cast<{target}>` that gives a plain `{target}` always works, so write `fn as<{target}>` (section 5)"));
                }
                match self.types.parts(sig.ret) {
                    Some((Head::Optional | Head::Result, parts)) => {
                        if mangle_type(&self.types.type_text(parts[0])) != target {
                            return wrong(format!("the good case of `cast<{target}>` must hold a `{target}` (section 5)"));
                        }
                    }
                    // A union of your own with `fn ^ => Done;`: its good case must hold a `T`.
                    Some((Head::Union(union_id), _)) if self.types.unions[union_id].good.is_some() => {
                        let good = self.types.unions[union_id].good.expect("a good case");
                        let fields = self.types.case_fields(sig.ret, good);
                        if fields.len() != 1 || mangle_type(&self.types.type_text(fields[0].1)) != target {
                            return wrong(format!("the good case of `cast<{target}>` must hold exactly a `{target}` (section 5)"));
                        }
                    }
                    _ => {
                        return wrong(format!("`cast<{target}>` can fail, so it gives an `Option`, a `Result` or a union of your own with `fn ^` and a `{target}` in its good case (section 5)"));
                    }
                }
            }
            // `fn as<T>` for any other `T`: it takes `self` and gives exactly a `T`.
            _ if short.starts_with("op_as_") => {
                let target = &short["op_as_".len()..];
                if sig.params.len() != 1 || mangle_type(&self.types.type_text(sig.ret)) != target {
                    return wrong(format!("`as<{target}>` takes nothing else and gives `{target}`, with no `Option`, `Result` or panic (section 5)"));
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn operator_shape(&mut self, id: usize, short: &str, key: &str, sig: &Sig) -> Result<()> {
        let symbol = op_symbol(short);
        // A class with type arguments is the class with its own arguments (step C14).
        let own: Vec<Ty> = self.types.structs[id].params.clone().iter().map(|param| self.types.con(Head::Param(*param), Vec::new())).collect();
        let class = self.types.con(Head::Struct(id), own);
        let class_name = self.types.describe(class);
        let wrong = |message: String| Err(Error::new(sig.line, "type-mismatch", message));
        let self_kind = sig.params.first().and_then(|ty| self.types.parts(*ty)).map(|(head, _)| head);
        let other_is_class = sig.params.get(1).is_some_and(|ty| self.types.describe(self.peel(*ty).0) == class_name);
        if sig.dots.get(1) == Some(&true) && !matches!(short, "op_add" | "op_mul") && !short.starts_with("op_as_") && !short.starts_with("op_cast_") {
            let message = format!("`@` on the other value lets it stand first, and `{symbol}` would then give a wrong answer; only `+` and `*` can have it (section 5, \"Operators\")");
            return Err(Error::new(sig.line, "wrong-place", message));
        }
        // These run on a value that is only looked at: `==` inside a list, `as<str>` for `print`, `+` in a sum.
        if matches!(short, "op_eq" | "op_lt" | "op_gt" | "op_le" | "op_ge" | "op_add" | "op_mul" | "op_as_str") && !matches!(self_kind, Some(Head::Ref | Head::RefMut)) && sig.dots.first() == Some(&true) {
            return wrong(format!("`{symbol}` only looks at the object, so it takes `&self`"));
        }
        // `x as Parent` is built in, and so is the way down with `cast` (section 5, "Conversions").
        if let (true, Some((Head::Struct(to), _))) = (short.starts_with("op_as_") || short.starts_with("op_cast_"), self.types.parts(sig.ret)) {
            if to != id && (self.is_ancestor(to, id) || self.is_ancestor(id, to)) {
                let message = format!("a conversion between a class and its parent or child is built in, so it is not written");
                return Err(Error::new(sig.line, "wrong-kind", message));
            }
        }
        match short {
            "op_eq" | "op_lt" | "op_gt" | "op_le" | "op_ge" => {
                if sig.params.len() != 2 || !other_is_class || self.types.describe(sig.ret) != self.types.describe(BOOL) {
                    return wrong(format!("`{symbol}` takes another {class_name} and gives `bool` (section 5, \"Operators\")"));
                }
                // The type arguments of the block that the operator stands in: their bounds go on the Rust impl.
                let ops = &mut self.types.tree.ops[id];
                // `<` and `<!` are two functions. The one that never panics is the one that counts.
                if short == "op_eq" && (ops.eq_written.is_none() || ops.eq_panics) {
                    ops.eq_written = Some(key.to_string());
                    ops.eq_generics = sig.generics.clone();
                    ops.eq_panics = sig.panics;
                } else if short != "op_eq" && (ops.ord_written.is_none() || ops.ord_panics && !sig.panics) {
                    ops.ord_written = Some((short.to_string(), key.to_string()));
                    ops.ord_generics = sig.generics.clone();
                    ops.ord_panics = sig.panics;
                }
            }
            "op_neg" => {
                if sig.params.len() != 1 {
                    return wrong(format!("`-` with one side takes nothing else"));
                }
                if self.types.describe(sig.ret) != class_name {
                    return wrong(format!("`-x` gives the same type, so here {class_name} (section 5, \"Operators\")"));
                }
            }
            "op_as_str" => {
                if sig.params.len() != 1 || self.kind(sig.ret) != K::Str {
                    return wrong("`as<str>` takes nothing else and gives `str`".to_string());
                }
                self.types.tree.ops[id].show_written = Some(key.to_string());
                self.types.tree.ops[id].show_generics = sig.generics.clone();
            }
            _ if short.starts_with("op_cast_") || short.starts_with("op_as_") => return self.conversion_shape(short, sig),
            _ if short.ends_with("_assign") => {
                if sig.params.len() != 2 || self_kind != Some(Head::RefMut) || !matches!(self.kind(sig.ret), K::Void) {
                    return wrong(format!("`{symbol}` takes `&mut self` and one value, and gives nothing"));
                }
            }
            "op_index" | "op_index_mut" => {
                let want = if short == "op_index" { Head::Ref } else { Head::RefMut };
                if sig.params.len() < 2 {
                    return wrong("`[]` takes at least one index besides `self`".to_string());
                }
                let text_borrow = short == "op_index" && matches!(self.kind(sig.ret), K::RefStr | K::RefAscii);
                if !text_borrow && self.types.parts(sig.ret).map(|(head, _)| head) != Some(want) {
                    let shape = if short == "op_index" { "a borrow, `&T`" } else { "a borrow that can be changed, `&mut T`" };
                    return wrong(format!("`[]` gives {shape}, so the item is not copied or moved out (section 5)"));
                }
            }
            _ => {
                if sig.params.len() != 2 {
                    return wrong(format!("`{symbol}` takes one value besides `self`"));
                }
                if matches!(self.kind(sig.ret), K::Con(Head::Optional | Head::Result)) {
                    return wrong(format!("`{symbol}` gives a plain value, never an `Option` or a `Result`; a check that may fail is a named method"));
                }
            }
        }
        Ok(())
    }

    /// The method of a class for an operator, its own or a parent's: the full name and how many steps up.
    fn op_method(&self, class: &str, name: &str) -> Option<(String, usize)> {
        let own = format!("{class}.{name}");
        if self.versions.contains_key(&own) {
            return Some((own, 0));
        }
        self.inherited_method(class, name)
    }

    /// `a + b`, `-a`, `a == b`, `a < b` and `a += b` on a class with written operators: a call of the method
    /// (step Oa). The orderings that are not written come from the one that is.
    pub(super) fn operator_call(&mut self, expr: &mut Expr) -> Result<()> {
        let line = expr.line;
        self.in_call(expr)?;
        self.deleted_uses(expr)?;
        self.index_calls(expr)?;
        self.conversion_calls(expr)?;
        self.vec_block_call(expr)?;
        self.named_op_calls(expr)?;
        self.open_boxes(expr);
        match &mut expr.kind {
            ExprKind::Binary(op, left, _) => {
                let op = *op;
                if matches!(op, BinOp::And | BinOp::Or) {
                    return Ok(());
                }
                if op == BinOp::Div && self.has_operators(left, &["inverse", "op_mul"]) {
                    let class = self.method_class(left);
                    let ExprKind::Binary(_, left, right) = std::mem::replace(&mut expr.kind, ExprKind::Unit) else { unreachable!() };
                    expr.kind = self.divide_by_inverse(class, *left, *right, line);
                    return Ok(());
                }
                if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem) && self.is_type_argument(left) {
                    // `/` and `%` of a `T impl Div!` or `T impl Rem!` may panic, so the call carries the mark (section 6).
                    let marked = matches!(op, BinOp::Div | BinOp::Rem) && self.bound_has_mark(left, if op == BinOp::Div { "Div" } else { "Rem" });
                    let ExprKind::Binary(_, left, right) = std::mem::replace(&mut expr.kind, ExprKind::Unit) else { unreachable!() };
                    let value = if self.is_borrow_value(&right) { *right } else { Expr::new(ExprKind::Unary(UnOp::Borrow, right), line) };
                    let args = vec![Arg { name: None, value }];
                    expr.kind = ExprKind::Method { target: left, path: vec![arith_name(op).to_string()], marked, args, opens: false };
                    return Ok(());
                }
                if self.turned_operator(expr)? {
                    return Ok(());
                }
                let ExprKind::Binary(_, left, _) = &expr.kind else { unreachable!() };
                let Some(class) = self.method_class(left) else { return Ok(()) };
                let Some(&id) = self.struct_ids.get(&class) else { return Ok(()) };
                if !self.types.structs[id].class {
                    return Ok(());
                }
                let ExprKind::Binary(_, left, right) = std::mem::replace(&mut expr.kind, ExprKind::Unit) else { unreachable!() };
                let (left, right) = (*left, *right);
                let ops = self.types.tree.ops[id].clone();
                let (name, swap, negate) = match op {
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => (arith_name(op).to_string(), false, false),
                    BinOp::Eq | BinOp::Ne if ops.eq_written.is_some() => ("op_eq".to_string(), false, op == BinOp::Ne),
                    // `==` does not come from `<` (section 5): two tasks with the same deadline are not the same task.
                    _ if !matches!(op, BinOp::Eq | BinOp::Ne) && ops.ord_written.is_some() => {
                        let (written, _) = ops.ord_written.clone().expect("checked");
                        let (swap, negate) = ordering(op, &written);
                        (written, swap, negate)
                    }
                    // A default `==` or `<` stays the Rust one; a missing one is reported later.
                    _ => {
                        expr.kind = ExprKind::Binary(op, Box::new(left), Box::new(right));
                        return Ok(());
                    }
                };
                let Some((full, _)) = self.op_method(&class, &name) else {
                    // A `div` or `rem` that gives an `Option` gives `/` and `%` for free: it opens the `Option` or panics.
                    let named = if matches!(op, BinOp::Div | BinOp::Rem) { name.trim_start_matches("op_") } else { "" };
                    if let Some((full, _)) = (!named.is_empty()).then(|| self.op_method(&class, named)).flatten() {
                        let gives_option = self.versions[&full].iter().any(|key| matches!(self.types.parts(self.fns[key].ret), Some((Head::Optional, _))));
                        if gives_option {
                            let call = self.op_expr(left, &full, named, Some(right), line);
                            expr.kind = ExprKind::Method { target: Box::new(call), path: vec!["unwrap".to_string()], marked: true, args: Vec::new(), opens: false };
                            return Ok(());
                        }
                    }
                    let short = class.rsplit('.').next().unwrap_or(&class);
                    let message = format!("`{short}` has no `{}`; a class has only what is written (section 5)", op_symbol(&name));
                    return Err(Error::new(line, "no-method", message));
                };
                let (target, value) = if swap { (right, left) } else { (left, right) };
                let call = self.op_expr(target, &full, &name, Some(value), line);
                expr.kind = if negate { ExprKind::Unary(UnOp::Not, Box::new(call)) } else { call.kind };
            }
            ExprKind::Method { target, path, args, .. } if path.as_slice() == ["div"] && args.len() == 1 && self.has_operators(target, &["inverse", "op_mul"]) && !self.has_user_method(target, "div") => {
                let class = self.method_class(target);
                let ExprKind::Method { target, mut args, .. } = std::mem::replace(&mut expr.kind, ExprKind::Unit) else { unreachable!() };
                let divisor = args.remove(0).value;
                // `a.div(b)` is `b.inverse().map(fn(i) => a * i)`.
                let inverse = Expr::new(ExprKind::Method { target: Box::new(divisor), path: vec!["inverse".to_string()], marked: false, args: Vec::new(), opens: false }, line);
                let product = self.times(class, *target, Expr::new(ExprKind::Name("__inv".to_string()), line), line);
                let lambda = ExprKind::Lambda {
                    params: vec![LambdaParam { name: "__inv".to_string(), ty: None, line, inside: None }],
                    captures: None,
                    panics: false,
                    mutable: false,
                    body: Block { stmts: Vec::new(), tail: Some(Box::new(product)), line, level: None },
                };
                let args = vec![Arg { name: None, value: Expr::new(lambda, line) }];
                expr.kind = ExprKind::Method { target: Box::new(inverse), path: vec!["map".to_string()], marked: false, args, opens: false };
            }
            // `sets.flatten()` for items that are no lists, but that a `for` takes: `sets.map.flat(fn(it) => it)`.
            ExprKind::Method { target, path, args, .. } if path.as_slice() == ["flatten"] && args.is_empty() && !self.has_user_method(target, "flatten") => {
                self.settle_value(target, true)?;
                let ty = if target.kept { target.ty } else { self.peek_type(target).unwrap_or(VOID) };
                let item = match self.types.parts(self.peel(ty).0) {
                    Some((Head::Iter | Head::Vec | Head::Array(_) | Head::Slice, parts)) => self.peel(parts[0]).0,
                    _ => return Ok(()),
                };
                let loops = match self.types.parts(item) {
                    Some((Head::Range | Head::RangeFrom | Head::DynIter, _)) => true,
                    Some((Head::Struct(id), _)) => self.class_items(item).is_some() || self.versions.contains_key(&format!("{}.iter.iter", self.types.structs[id].name)),
                    _ => matches!(self.kind(item), K::Str | K::RefStr | K::Ascii | K::RefAscii),
                };
                if loops {
                    let name = "__items".to_string();
                    let lambda = ExprKind::Lambda {
                        params: vec![LambdaParam { name: name.clone(), ty: None, line, inside: None }],
                        captures: None,
                        panics: false,
                        mutable: false,
                        body: Block { stmts: Vec::new(), tail: Some(Box::new(Expr::new(ExprKind::Name(name), line))), line, level: None },
                    };
                    *path = vec!["map".to_string(), "flat".to_string()];
                    args.push(Arg { name: None, value: Expr::new(lambda, line) });
                }
            }
            // `xs.sum.prefix()` is `sum_prefix(&xs)`, a function of the library.
            ExprKind::Method { target, path, args, .. } if path.as_slice() == ["sum", "prefix"] && args.is_empty() && !self.has_user_method(target, "sum.prefix") => {
                let ExprKind::Method { target, .. } = std::mem::replace(&mut expr.kind, ExprKind::Unit) else { unreachable!() };
                let mut value = if self.is_borrow_value(&target) { *target } else { Expr::new(ExprKind::Unary(UnOp::Borrow, target), line) };
                let found = self.as_list(&mut value, None, true)?;
                value.kept = true;
                if self.peel(found).1.is_none() {
                    value = Expr::new(ExprKind::Unary(UnOp::Borrow, Box::new(value)), line);
                }
                expr.kind = ExprKind::Call { name: crate::own::std_fn("sum_prefix"), marked: false, args: vec![Arg { name: None, value }], opens: false, fills: Vec::new() };
            }
            ExprKind::Method { target, path, args, .. } if path.as_slice() == ["invertible?"] && args.is_empty() && self.has_operators(target, &["inverse"]) && !self.has_user_method(target, "invertible?") => {
                // Every value but zero has an inverse: compare with zero, which is faster than to work out the inverse.
                let ty = self.type_before_dot(target).map(|ty| self.peel(ty).0);
                let compare = ty.is_some_and(|ty| self.can(ty, Ask::Eq) && self.traits_of(ty).iter().any(|(name, _)| name == "NonzeroInverse"));
                let ExprKind::Method { target, .. } = std::mem::replace(&mut expr.kind, ExprKind::Unit) else { unreachable!() };
                if compare {
                    let value = if self.is_borrow_value(&target) { *target } else { Expr::new(ExprKind::Unary(UnOp::Borrow, target), line) };
                    expr.kind = ExprKind::Call { name: format!("glob.{}", crate::own::std_fn("invertible_nonzero?")), marked: false, args: vec![Arg { name: None, value }], opens: false, fills: Vec::new() };
                    return Ok(());
                }
                let inverse = Expr::new(ExprKind::Method { target, path: vec!["inverse".to_string()], marked: false, args: Vec::new(), opens: false }, line);
                expr.kind = ExprKind::Method { target: Box::new(inverse), path: vec!["some?".to_string()], marked: false, args: Vec::new(), opens: false };
            }
            ExprKind::Unary(UnOp::Neg, inner) => {
                if self.is_type_argument(inner) {
                    let ExprKind::Unary(_, inner) = std::mem::replace(&mut expr.kind, ExprKind::Unit) else { unreachable!() };
                    expr.kind = ExprKind::Method { target: inner, path: vec!["op_neg".to_string()], marked: false, args: Vec::new(), opens: false };
                    return Ok(());
                }
                let Some(class) = self.method_class(inner) else { return Ok(()) };
                let Some(&id) = self.struct_ids.get(&class) else { return Ok(()) };
                if !self.types.structs[id].class {
                    return Ok(());
                }
                let Some((full, _)) = self.op_method(&class, "op_neg") else {
                    let short = class.rsplit('.').next().unwrap_or(&class);
                    return Err(Error::new(line, "no-method", format!("`{short}` has no `-` with one side")));
                };
                let ExprKind::Unary(_, inner) = std::mem::replace(&mut expr.kind, ExprKind::Unit) else { unreachable!() };
                expr.kind = self.op_expr(*inner, &full, "op_neg", None, line).kind;
            }
            ExprKind::Assign { op: Some(op), target, .. } => {
                let op = *op;
                // `x += y` on a `T` with `+`: it is `x = x + y`, and the `+` comes from the bound (step N6).
                if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) && self.is_type_argument(target) {
                    let ExprKind::Assign { target, value, .. } = std::mem::replace(&mut expr.kind, ExprKind::Unit) else { unreachable!() };
                    let sum = Expr::new(ExprKind::Binary(op, Box::new((*target).clone()), value), line);
                    expr.kind = ExprKind::Assign { op: None, target, value: Box::new(sum) };
                    return self.operator_call(expr);
                }
                let Some(class) = self.method_class(target) else { return Ok(()) };
                let Some(&id) = self.struct_ids.get(&class) else { return Ok(()) };
                if !self.types.structs[id].class {
                    return Ok(());
                }
                let name = format!("{}_assign", arith_name(op));
                let ExprKind::Assign { target, value, .. } = std::mem::replace(&mut expr.kind, ExprKind::Unit) else { unreachable!() };
                if let Some((full, _)) = self.op_method(&class, &name) {
                    expr.kind = self.op_expr(*target, &full, &name, Some(*value), line).kind;
                    return Ok(());
                }
                // `+=` from a `+` that gives the same type: `a = a + b`.
                let plain = arith_name(op);
                let own = format!("`{}`", self.types.structs[id].name);
                let gives_self = self.op_method(&class, plain).is_some_and(|(full, _)| self.versions[&full].iter().any(|key| self.types.describe(self.fns[key].ret) == own));
                // `/=` from the `/` that `inverse` and `*` give.
                let by_inverse = op == BinOp::Div && self.has_operators(&target, &["inverse", "op_mul"]);
                if !gives_self && !by_inverse {
                    let short = class.rsplit('.').next().unwrap_or(&class);
                    let message = format!("`{short}` has no `{}`, and no `{}` that gives a `{short}`", op_symbol(&name), op_symbol(plain));
                    return Err(Error::new(line, "no-method", message));
                }
                let sum = Expr::new(ExprKind::Binary(op, Box::new((*target).clone()), value), line);
                expr.kind = ExprKind::Assign { op: None, target, value: Box::new(sum) };
                if by_inverse {
                    let ExprKind::Assign { value, .. } = &mut expr.kind else { unreachable!("just made") };
                    self.operator_call(value)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// `v[next()] += x`: the place in front of `+=` and the like is worked out once, also where `x += y` is written as `x = x + y`
    /// (a `+` of a class or of a `T`, a property, a checked `/`). So a position that runs something gets a name first, and the rest is
    /// checked again with that name.
    pub(super) fn place_once(&mut self, expr: &mut Expr) {
        let line = expr.line;
        let ExprKind::Assign { op: Some(op), target, value } = &mut expr.kind else { return };
        let named = |name: &str, init: Expr, mutable: bool| Stmt::Let { mutable, constant: false, name: name.to_string(), ty: None, init, line, var_ty: Ty::Prim(Prim::Void) };
        let mut first = Vec::new();
        name_positions(target, &mut first);
        // `h.it().p += 1`: what stands in front of the place is a call. A number that is changed where it stands needs no name.
        if first.is_empty() && place_root(target).is_some() {
            let twice = matches!(op, BinOp::Div | BinOp::Rem) || self.property_target(target).is_some() || self.is_type_argument(target) || self.adds_by_copy(target, *op);
            if !twice {
                return;
            }
            // The value comes first here, because it may look at what the call borrows.
            let moves = !matches!(value.kind, ExprKind::Call { .. } | ExprKind::Method { .. } | ExprKind::ClassLit { .. } | ExprKind::Binary(..));
            if !written_number(value) && !(moves && !self.peek_type(value).is_some_and(|ty| self.types.copyable(ty))) {
                let name = Expr::new(ExprKind::Name("__value".to_string()), line);
                first.push(named("__value", std::mem::replace(&mut **value, name), false));
            }
            let root = place_root(target).expect("looked at above");
            let name = Expr::new(ExprKind::Name("__place".to_string()), line);
            first.push(named("__place", std::mem::replace(root, name), true));
        }
        if first.is_empty() {
            return;
        }
        let change = std::mem::replace(expr, Expr::new(ExprKind::Unit, line));
        *expr = Expr::new(ExprKind::Block(Block { stmts: first, tail: Some(Box::new(change)), line, level: None }), line);
    }

    /// Is `x += y` written as `x = x + y` for this one, because its class has a `+` and no `+=`?
    fn adds_by_copy(&mut self, target: &Expr, op: BinOp) -> bool {
        let Some(class) = self.method_class(target) else { return false };
        self.struct_ids.get(&class).is_some_and(|id| self.types.structs[*id].class) && self.op_method(&class, &format!("{}_assign", arith_name(op))).is_none()
    }

    /// `2.0 * velocity` with `fn *(&self, @scale: f64)`: the `@` lets the other value stand first (section 5, "Operators"). The left
    /// side is worked out first, as it is written.
    fn turned_operator(&mut self, expr: &mut Expr) -> Result<bool> {
        let line = expr.line;
        // The value on the right is checked once, as the left one is (`once.rs`).
        if let ExprKind::Binary(BinOp::Add | BinOp::Mul, _, right) = &mut expr.kind {
            let mut settled = right.clone();
            match self.settle_value(&mut settled, false) {
                Ok(()) => *right = settled,
                // Only a lambda and an open type may still get something from the other side. Checking a mistake again here and in
                // each step below would double the work with every level of `f(1 + f(1 + ...))`.
                Err(error) if error.code != "type-unknown" && !super::once::holds_lambda(&settled) => return Err(error),
                Err(_) => {}
            }
        }
        let ExprKind::Binary(op @ (BinOp::Add | BinOp::Mul), left, right) = &expr.kind else { return Ok(false) };
        let name = arith_name(*op);
        let Some(class) = self.method_class(right) else { return Ok(false) };
        let Some((full, _)) = self.op_method(&class, name) else { return Ok(false) };
        // The left side is checked for its type, and nothing of that check stays.
        let mut probe = (**left).clone();
        let start = self.snapshot();
        let Ok(found) = self.expr(&mut probe, None) else {
            self.restore(start);
            return Ok(false);
        };
        let given = self.peel(found).0;
        let lent = self.kind(found) == K::RefStr || matches!(self.types.parts(found), Some((Head::Ref | Head::RefMut, _)));
        let turned = self.versions[&full].clone().into_iter().any(|key| {
            let sig = &self.fns[&key];
            if sig.dots.get(1) != Some(&true) {
                return false;
            }
            let wanted = self.peel(sig.params[1]).0;
            let text = |ty: Ty| matches!(self.kind(ty), K::Str | K::RefStr);
            if text(wanted) && text(given) || self.fits_shape(wanted, given, &sig.generics.clone(), &mut HashMap::new()) {
                return true;
            }
            // `2.0`: a number that is written takes the type that is asked for.
            let snapshot = self.snapshot();
            let fits = self.types.unify(wanted, given, line).is_ok();
            self.restore(snapshot);
            fits
        });
        self.restore(start);
        // An operator that the left side has itself comes first.
        if !turned || self.method_class(left).is_some_and(|class| self.struct_ids.get(&class).is_some_and(|id| self.types.structs[*id].class) && self.op_method(&class, name).is_some()) {
            return Ok(false);
        }
        let ExprKind::Binary(_, left, right) = std::mem::replace(&mut expr.kind, ExprKind::Unit) else { unreachable!() };
        let plain = |side: &Expr| matches!(side.kind, ExprKind::Name(_) | ExprKind::Int(_) | ExprKind::Float(..) | ExprKind::Str(_)) || matches!(&side.kind, ExprKind::Unary(UnOp::Neg, inner) if matches!(inner.kind, ExprKind::Int(_) | ExprKind::Float(..)));
        // A borrow may look into a value that lives only as long as this expression, so it gets no name.
        if lent || plain(&left) || matches!(right.kind, ExprKind::Name(_)) {
            expr.kind = self.op_expr(*right, &full, name, Some(*left), line).kind;
            return Ok(true);
        }
        let first = "__first".to_string();
        let value = Expr::new(ExprKind::Name(first.clone()), line);
        let call = self.op_expr(*right, &full, name, Some(value), line);
        let stmt = Stmt::Let { mutable: false, constant: false, name: first, ty: None, init: *left, line, var_ty: Ty::Prim(Prim::Void) };
        expr.kind = ExprKind::Block(Block { stmts: vec![stmt], tail: Some(Box::new(call)), line, level: None });
        Ok(true)
    }

    /// Does the class (or the type argument) of this value have all of these? `inverse` and `op_mul` are looked up as
    /// methods of a class, and as the traits `Inverse` and `Mul` of a type argument.
    fn has_operators(&mut self, value: &Expr, names: &[&str]) -> bool {
        if let Some(ty) = self.peek_type(value) {
            let ty = self.peel(ty).0;
            if matches!(self.types.parts(ty), Some((Head::Param(_), _))) {
                let has = self.traits_of(ty);
                return names.iter().all(|name| {
                    let want = match *name { "inverse" => "Inverse", "op_mul" => "Mul", _ => return false };
                    has.iter().any(|(have, _)| have == want)
                });
            }
        }
        let Some(class) = self.method_class(value) else { return false };
        let Some(&id) = self.struct_ids.get(&class) else { return false };
        self.types.structs[id].class && names.iter().all(|name| self.op_method(&class, name).is_some()) && self.op_method(&class, "op_div").is_none()
    }

    /// The type of a value before its dot. A call such as `Mod(3)` is checked for it, and nothing of that check stays.
    pub(super) fn type_before_dot(&mut self, value: &Expr) -> Option<Ty> {
        if let Some(ty) = self.peek_type(value) {
            return Some(ty);
        }
        let snapshot = self.snapshot();
        let mut probe = value.clone();
        self.place_ok = true;
        let found = self.expr(&mut probe, None).ok().map(|ty| self.types.resolved(ty));
        self.restore(snapshot);
        found
    }

    /// Did the class write this method itself?
    fn has_user_method(&mut self, value: &Expr, name: &str) -> bool {
        match self.method_class(value) {
            Some(class) => self.op_method(&class, name).is_some(),
            None => false,
        }
    }

    /// `a * b`, as the call of the method that the class (or the bound) gives.
    fn times(&self, class: Option<String>, left: Expr, right: Expr, line: usize) -> Expr {
        if let Some(class) = class {
            if let Some((full, _)) = self.op_method(&class, "op_mul") {
                return self.op_expr(left, &full, "op_mul", Some(right), line);
            }
        }
        let value = if self.is_borrow_value(&right) { right } else { Expr::new(ExprKind::Unary(UnOp::Borrow, Box::new(right)), line) };
        Expr::new(ExprKind::Method { target: Box::new(left), path: vec!["op_mul".to_string()], marked: false, args: vec![Arg { name: None, value }], opens: false }, line)
    }

    /// `a / b` is `a * b.inverse()!`. When `b.invertible?()` was checked, the `!` cannot fail and needs no mark.
    fn divide_by_inverse(&self, class: Option<String>, left: Expr, right: Expr, line: usize) -> ExprKind {
        let guarded = matches!(&right.kind, ExprKind::Name(name) if self.lookup(name).is_some_and(|local| self.nonzero.iter().any(|(id, _)| *id == local.id)));
        let inverse = Expr::new(ExprKind::Method { target: Box::new(right), path: vec!["inverse".to_string()], marked: false, args: Vec::new(), opens: false }, line);
        let why = Expr::new(ExprKind::Str("this division has no answer: it is by zero, or the answer does not fit".to_string()), line);
        let mut unwrap = Expr::new(ExprKind::Method { target: Box::new(inverse), path: vec!["unwrap".to_string()], marked: true, args: vec![Arg { name: None, value: why }], opens: false }, line);
        if guarded {
            unwrap = Expr::new(ExprKind::Trust(Block { stmts: Vec::new(), tail: Some(Box::new(unwrap)), line, level: None }), line);
        }
        self.times(class, left, unwrap, line).kind
    }

    /// Is this value a `T` of a generic function, or a borrow of one? Its operators come from its bounds (step N1).
    fn is_type_argument(&self, expr: &Expr) -> bool {
        // The operators are looked at before their sides are checked: `a * b` on a `T` is again a `T`.
        match &expr.kind {
            _ if expr.kept => {}
            ExprKind::Binary(BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem, left, _) | ExprKind::Unary(UnOp::Neg | UnOp::Borrow, left) => return self.is_type_argument(left),
            _ => {}
        }
        let Some(ty) = self.peek_type(expr) else { return false };
        matches!(self.types.parts(self.peel(ty).0), Some((Head::Param(_), _)))
    }

    /// Does the type argument of this value have the trait (or a trait made of it) with a `!`, as in `T impl Rem!`?
    fn bound_has_mark(&mut self, expr: &Expr, trait_name: &str) -> bool {
        let Some(ty) = self.peek_type(expr) else { return false };
        let Some((Head::Param(id), _)) = self.types.parts(self.peel(ty).0) else { return false };
        let bounds = self.types.params[id].bounds.clone();
        bounds.iter().any(|(bound, marked)| *marked && self.trait_family(bound, 0).map(|family| family.iter().any(|member| member == trait_name)).unwrap_or(false))
    }

    /// Is this value already a borrow, so `+` need not borrow it again?
    pub(super) fn is_borrow_value(&self, value: &Expr) -> bool {
        matches!(value.kind, ExprKind::Unary(UnOp::Borrow | UnOp::BorrowMut, _))
            || self.peek_type(value).is_some_and(|ty| matches!(self.types.parts(ty), Some((Head::Ref | Head::RefMut, _))))
    }

    /// A `Box` stands for its value in `+`, `==`, `<` and the others, as a borrow does (issue 84): `b + 1` opens it.
    fn open_boxes(&self, expr: &mut Expr) {
        let open = |side: &mut Box<Expr>| {
            let Some(ty) = self.peek_type(side) else { return };
            let Some((Head::Box, parts)) = self.types.parts(self.peel(ty).0) else { return };
            let line = side.line;
            let inner = std::mem::replace(side, Box::new(Expr::new(ExprKind::Unit, line)));
            *side = Box::new(Expr::typed(ExprKind::Unbox(inner), line, parts[0]));
        };
        match &mut expr.kind {
            ExprKind::Binary(op, left, right) if !matches!(op, BinOp::And | BinOp::Or) => {
                open(left);
                open(right);
            }
            ExprKind::Unary(UnOp::Neg, inner) => open(inner),
            ExprKind::Chain { items, .. } => {
                for item in items {
                    let line = item.line;
                    let mut boxed = Box::new(std::mem::replace(item, Expr::new(ExprKind::Unit, line)));
                    open(&mut boxed);
                    *item = *boxed;
                }
            }
            _ => {}
        }
    }

    /// `target.op_add(&value)`: the value is borrowed when the operator takes a borrow (section 5).
    fn op_expr(&self, target: Expr, full: &str, name: &str, value: Option<Expr>, line: usize) -> Expr {
        let mut args = Vec::new();
        // `fn /!`: the call stays `a / b`, and the function around it needs the `!` (section 5, "Operators").
        let marked = name.starts_with("op_") && self.versions[full].iter().all(|key| self.fns[key].panics);
        if let Some(value) = value {
            let wants_borrow = self.versions[full].iter().any(|key| self.fns[key].params.get(1).is_some_and(|ty| matches!(self.types.parts(*ty), Some((Head::Ref, _)))));
            let already = matches!(value.kind, ExprKind::Unary(UnOp::Borrow | UnOp::BorrowMut, _))
                || self.peek_type(&value).is_some_and(|ty| matches!(self.types.parts(ty), Some((Head::Ref | Head::RefMut, _))));
            let value = if wants_borrow && !already { Expr::new(ExprKind::Unary(UnOp::Borrow, Box::new(value)), line) } else { value };
            args.push(Arg { name: None, value });
        }
        Expr::new(ExprKind::Method { target: Box::new(target), path: vec![name.to_string()], marked, args, opens: false }, line)
    }
}

/// The method name of an arithmetic operator.
fn arith_name(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "op_add",
        BinOp::Sub => "op_sub",
        BinOp::Mul => "op_mul",
        BinOp::Div => "op_div",
        _ => "op_rem",
    }
}

/// How an ordering is made from the written one: swap the sides, then maybe negate. `a > b` is `b < a`, `a <= b`
/// is `!(b < a)`, `a >= b` is `!(a < b)`.
fn ordering(wanted: BinOp, written: &str) -> (bool, bool) {
    // Each one in terms of `<`: (swap, negate).
    let as_lt = |op: BinOp| match op {
        BinOp::Lt => (false, false),
        BinOp::Gt => (true, false),
        BinOp::Le => (true, true),
        _ => (false, true),
    };
    // `<` in terms of the written one.
    let lt_as = match written {
        "op_lt" => (false, false),
        "op_gt" => (true, false),
        "op_le" => (true, true),
        _ => (false, true),
    };
    let (swap_a, neg_a) = as_lt(wanted);
    (swap_a ^ lt_as.0, neg_a ^ lt_as.1)
}

/// The function of an operator that a trait asks for: `fn add(&self, other: &Self) -> Option<Self> => Some(self + other);` for
/// `fn +(&self, other: &Self) -> Self;`. None for one that may panic, and for one that gives something else.
pub(super) fn function_of(operator: &Function) -> Option<Function> {
    let itself = |ty: &TypeName, lent: bool| ty.name == "Self" && ty.args.is_empty() && ty.borrowed == lent && !ty.mutable;
    let takes = operator.params.iter().all(|param| param.name == "self" && param.ty.borrowed && !param.ty.mutable || itself(&param.ty, true));
    if operator.panics || !ARITHMETIC.contains(&operator.name.as_str()) || !takes || operator.params.first()?.name != "self" || !operator.ret.as_ref().is_some_and(|ret| itself(ret, false)) {
        return None;
    }
    let line = operator.line;
    let mut function = operator.clone();
    function.name = operator.name.trim_start_matches("op_").to_string();
    function.key = function.name.clone();
    function.no_body = false;
    let name = |name: &str| Box::new(Expr::new(ExprKind::Name(name.to_string()), line));
    let value = match operator.name.as_str() {
        "op_neg" => ExprKind::Unary(UnOp::Neg, name("self")),
        "op_add" => ExprKind::Binary(BinOp::Add, name("self"), name(&operator.params.get(1)?.name)),
        "op_sub" => ExprKind::Binary(BinOp::Sub, name("self"), name(&operator.params.get(1)?.name)),
        "op_mul" => ExprKind::Binary(BinOp::Mul, name("self"), name(&operator.params.get(1)?.name)),
        "op_div" => ExprKind::Binary(BinOp::Div, name("self"), name(&operator.params.get(1)?.name)),
        _ => ExprKind::Binary(BinOp::Rem, name("self"), name(&operator.params.get(1)?.name)),
    };
    let some = ExprKind::Some(Box::new(Expr::new(value, line)));
    function.body = Block { stmts: Vec::new(), tail: Some(Box::new(Expr::new(some, line))), line, level: None };
    let ret = operator.ret.clone()?;
    function.ret = Some(TypeName { name: "Option".to_string(), args: vec![ret], borrowed: false, mutable: false, size: None, line });
    Some(function)
}

/// The symbol of an operator's method name, for messages. `?` for a name that is no operator.
pub(crate) fn op_symbol(name: &str) -> &'static str {
    match name {
        "op_add" => "+",
        "op_sub" => "-",
        "op_mul" => "*",
        "op_div" => "/",
        "op_rem" => "%",
        "op_neg" => "-",
        "op_eq" => "==",
        "op_lt" => "<",
        "op_gt" => ">",
        "op_le" => "<=",
        "op_ge" => ">=",
        "op_add_assign" => "+=",
        "op_sub_assign" => "-=",
        "op_mul_assign" => "*=",
        "op_div_assign" => "/=",
        "op_rem_assign" => "%=",
        "op_as_str" => "as<str>",
        "op_index" | "op_index_mut" => "[]",
        _ => "?",
    }
}

/// Is this the name of an operator, or of a `fn as<T>` or `fn cast<T>`?
pub(super) fn is_operator(short: &str) -> bool {
    short.starts_with("op_") && (op_symbol(short) != "?" || short.starts_with("op_as_") || short.starts_with("op_cast_"))
}

/// A type as part of a function name: every sign is a `_` and spaces go (`Vec<i32>` is `Vec_i32_`). The parser does the same for
/// `fn as<Vec<i32>>` (step U5).
pub(super) fn mangle_type(text: &str) -> String {
    text.chars().filter(|c| !c.is_whitespace()).map(|c| if c.is_alphanumeric() { c } else { '_' }).collect()
}

/// `&x`, `x` or a borrow of a borrow as one `&T`. `borrows` are those that the value has.
fn one_borrow(value: Expr, borrows: &[Head]) -> Expr {
    if borrows == [Head::Ref] {
        return value;
    }
    let line = value.line;
    let open = borrows.iter().fold(value, |value, _| Expr::new(ExprKind::Unary(UnOp::Deref, Box::new(value)), line));
    Expr::new(ExprKind::Unary(UnOp::Borrow, Box::new(open)), line)
}

/// `5` or `-2.5`: it takes its type from the place where it stands.
fn written_number(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Unary(UnOp::Neg, inner) => written_number(inner),
        _ => matches!(expr.kind, ExprKind::Int(_) | ExprKind::Float(_)),
    }
}

pub(crate) use crate::ast::still;

/// The positions in a place that run something get the names `__at0`, `__at1` and so on, in the order in which they are written.
fn name_positions(place: &mut Expr, first: &mut Vec<Stmt>) {
    match &mut place.kind {
        ExprKind::Dot(inner, _) | ExprKind::Field(inner, _) | ExprKind::Unary(UnOp::Deref, inner) => name_positions(inner, first),
        ExprKind::Index(base, index) => {
            name_positions(base, first);
            name_position(index, first);
        }
        ExprKind::IndexMany(base, at) => {
            name_positions(base, first);
            for at in at {
                // Of `t[f()...]`, the array gets the name.
                name_position(if let ExprKind::Spread { value, .. } = &mut at.kind { value } else { at }, first);
            }
        }
        _ => {}
    }
}

fn name_position(index: &mut Expr, first: &mut Vec<Stmt>) {
    if still(index) || matches!(index.kind, ExprKind::Range { .. } | ExprKind::OpenRange { .. }) {
        return;
    }
    let line = index.line;
    let name = format!("__at{}", first.len());
    let init = std::mem::replace(index, Expr::new(ExprKind::Name(name.clone()), line));
    first.push(Stmt::Let { mutable: false, constant: false, name, ty: None, init, line, var_ty: Ty::Prim(Prim::Void) });
}

/// The value at the start of a place, when it is a call and not a variable.
fn place_root(place: &mut Expr) -> Option<&mut Expr> {
    let further = matches!(place.kind, ExprKind::Dot(..) | ExprKind::Field(..) | ExprKind::Unary(UnOp::Deref, _) | ExprKind::Index(..) | ExprKind::IndexMany(..));
    if !further {
        return (!matches!(place.kind, ExprKind::Name(_))).then_some(place);
    }
    match &mut place.kind {
        ExprKind::Dot(inner, _) | ExprKind::Field(inner, _) | ExprKind::Unary(UnOp::Deref, inner) | ExprKind::Index(inner, _) | ExprKind::IndexMany(inner, _) => place_root(inner),
        _ => unreachable!("looked at above"),
    }
}
