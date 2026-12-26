//! Properties (slice 4, step P): `cat hp: i32 { fn get => default; fn set => default; }` (spec section 5, "Properties").
//!
//! The parser turns a property into a hidden field `#hp` and the methods `$get$hp` and `$set$hp`. This module
//! finds them, and turns `p.hp`, `p.hp = 5` and `p.hp += 1` into calls of them.

use super::*;

impl Checker {
    /// The properties of each class, from the methods the parser made; and a property may not take the name of a
    /// field or a method of its class (step Pa).
    pub(super) fn collect_props(&mut self, program: &Program) {
        for function in &program.functions {
            let short = function.name.rsplit('.').next().unwrap_or_default();
            let (get, name) = match (short.strip_prefix("$get$"), short.strip_prefix("$set$")) {
                (Some(name), _) => (true, name),
                (_, Some(name)) => (false, name),
                _ => continue,
            };
            let Some(&id) = self.struct_ids.get(&function.scope.join(".")) else { continue };
            // `fn set => default;` only keeps the value.
            let keeps = matches!(function.body.stmts.as_slice(), [Stmt::Expr { expr: Expr { kind: ExprKind::Assign { op: None, target, value }, .. }, .. }]
                if matches!(&target.kind, ExprKind::Dot(_, field) if *field == format!("#{name}")) && matches!(&value.kind, ExprKind::Name(arg) if function.params.last().is_some_and(|param| param.name == *arg)));
            if !get && !keeps {
                self.working_sets.insert(function.name.clone());
            }
            let props = &mut self.types.tree.ops[id].props;
            match props.iter_mut().find(|(known, _, _)| known == name) {
                Some(entry) => {
                    if get {
                        entry.1 = true;
                    } else {
                        entry.2 = true;
                    }
                }
                None => props.push((name.to_string(), get, !get)),
            }
            // `fn get.&` alone makes the property too: `pos.&` is a look at the stored value of `pos`.
            if let Some(outer) = name.strip_suffix("$&") {
                if !props.iter().any(|(known, _, _)| known == outer) {
                    props.push((outer.to_string(), false, false));
                }
            }
        }
        // `.n` inside the `get` or `set` of `n` would call itself for ever (step Pb). The stored value is `n` with no dot.
        for function in &program.functions {
            let short = function.name.rsplit('.').next().unwrap_or_default();
            let Some(name) = short.strip_prefix("$get$").or_else(|| short.strip_prefix("$set$")) else { continue };
            let name = name.to_string();
            // A view `celsius.kelvin` is `celsius$kelvin` here: its own use is `.celsius.kelvin`.
            let (outer, view) = match name.split_once("$") {
                Some((outer, view)) => (outer.to_string(), Some(view.to_string())),
                None => (name.clone(), None),
            };
            let shown = name.replace("$", ".");
            let is_self = |expr: &Expr| matches!(&expr.kind, ExprKind::Name(this) if this == "self");
            function.body.walk(&mut |expr| {
                if let ExprKind::Dot(base, field) = &expr.kind {
                    let own = match &view {
                        None => *field == outer && is_self(base),
                        Some(view) => *field == *view && matches!(&base.kind, ExprKind::Dot(inner, middle) if *middle == outer && is_self(inner)),
                    };
                    if own {
                        let message = format!("`.{shown}` inside the `get` or `set` of `{shown}` would call it again for ever; the stored value is `{outer}` with no dot");
                        self.errors.push(Error::new(expr.line, "recursive-property", message));
                    }
                }
                true
            });
        }
        for decl in self.struct_decls.clone() {
            let Some(&id) = self.struct_ids.get(&decl.name) else { continue };
            for (name, _, _) in self.types.tree.ops[id].props.clone() {
                if let Some((outer, _)) = name.split_once("$") {
                    if !self.types.tree.ops[id].props.iter().any(|(known, _, _)| known == outer) {
                        let line = program.functions.iter().find(|function| function.scope.join(".") == decl.name && function.name.rsplit('.').next().is_some_and(|short| short.ends_with(name.as_str()))).map_or(decl.line, |function| function.line);
                        let message = format!("`{}` has no property `{outer}`, so `{}` is a view of nothing", decl.name, name.replace("$", "."));
                        self.errors.push(Error::new(line, "unknown-name", message));
                    }
                    continue;
                }
                let field_clash = decl.fields.iter().any(|field| field.name == name);
                let method_clash = program.functions.iter().any(|function| function.scope.join(".") == decl.name && function.name.rsplit('.').next() == Some(name.as_str()));
                if field_clash || method_clash {
                    let message = format!("`{name}` is already a name in `{}`, so it cannot be a property too", decl.name);
                    let line = program.functions.iter().find(|function| function.scope.join(".") == decl.name && function.name.rsplit('.').next().is_some_and(|short| short == format!("$get${name}") || short == format!("$set${name}"))).map_or(decl.line, |function| function.line);
                    self.errors.push(Error::new(line, "name-taken", message));
                }
            }
        }
    }

    /// The class of `base` and what it has as the property `name`: (class, has get, has set).
    fn property_of(&mut self, base: &Expr, name: &str) -> Option<(String, bool, bool)> {
        let class = match self.method_class(base) {
            Some(class) => class,
            // A `Box` stands for what it holds: `unit.hp` on a `&Box<any Fighter>` (spec issue 84).
            None => {
                let ty = self.peek_type(base)?;
                let (peeled, _) = self.peel(ty);
                let Some((Head::Box, parts)) = self.types.parts(peeled) else { return None };
                match self.types.parts(self.peel(parts[0]).0)? {
                    (Head::Struct(id), _) if self.types.structs[id].class => self.types.structs[id].name.clone(),
                    (Head::AnyClass(id), _) => self.types.structs[id].name.clone(),
                    _ => return None,
                }
            }
        };
        let mut id = *self.struct_ids.get(&class)?;
        // A child has the properties of its parents too; the class that declares it is the one that has its methods.
        loop {
            if let Some((_, get, set)) = self.types.tree.ops[id].props.iter().find(|(known, _, _)| known == name) {
                return Some((self.types.structs[id].name.clone(), *get, *set));
            }
            id = self.parent_of(id)?;
        }
    }

    /// What a place names as a property: `p.age` is (p, "age"), and the view `p.celsius.kelvin` is (p, "celsius$kelvin") (step Pb2).
    fn property_target(&mut self, place: &Expr) -> Option<(Expr, String)> {
        let ExprKind::Dot(base, name) = &place.kind else { return None };
        if let ExprKind::Dot(root, outer) = &base.kind {
            let view = format!("{outer}${name}");
            if self.property_of(root, &view).is_some() {
                return Some(((**root).clone(), view));
            }
        }
        self.property_of(base, name).map(|_| ((**base).clone(), name.clone()))
    }

    /// If the `get` or `set` of a property of `class` has the mark `!` (step Pc). The call that reads or writes the property is
    /// then marked too, so the function around it needs the mark.
    fn accessor_panics(&self, class: &str, which: &str, name: &str) -> bool {
        self.versions.get(&format!("{class}.${which}${name}")).is_some_and(|keys| keys.iter().any(|key| self.fns[key].panics))
    }

    /// `p.age` is `p.$get$age()`, `p.age = v` is `p.$set$age(v)`, `p.age += 1` is `p.$set$age(p.$get$age() + 1)`
    /// (step Pa). `&mut p.age` is an error, because a change would skip `set`.
    pub(super) fn property_calls(&mut self, expr: &mut Expr) -> Result<()> {
        let line = expr.line;
        let call = |target: Expr, name: String, args: Vec<Expr>, marked: bool| {
            let args = args.into_iter().map(|value| Arg { name: None, value }).collect();
            Expr::new(ExprKind::Method { target: Box::new(target), path: vec![name], marked, args, opens: false }, line)
        };
        match &mut expr.kind {
            ExprKind::Assign { op, target, value } => {
                let target = (**target).clone();
                let Some((base, name)) = self.property_target(&target) else { return Ok(()) };
                let Some((class, get, set)) = self.property_of(&base, &name) else { return Ok(()) };
                let short = class.rsplit('.').next().unwrap_or(&class).to_string();
                let shown = name.replace("$", ".");
                if !set {
                    let message = format!("`{shown}` of `{short}` has no `set`, so it cannot be changed (section 5, \"Properties\")");
                    return Err(Error::new(line, "read-only", message));
                }
                let new = match op {
                    None => (**value).clone(),
                    Some(op) => {
                        if !get {
                            let message = format!("`{shown}` of `{short}` has no `get`, so it cannot be read for `+=` and the like");
                            return Err(Error::new(line, "write-only", message));
                        }
                        let marked = self.accessor_panics(&class, "get", &name);
                        Expr::new(ExprKind::Binary(*op, Box::new(call(base.clone(), format!("$get${name}"), Vec::new(), marked)), Box::new((**value).clone())), line)
                    }
                };
                let marked = self.accessor_panics(&class, "set", &name);
                // `p.age += 1` reads first and then writes, so the new value is made before `p` is borrowed to change it.
                if op.is_some() {
                    let local = "__prop_value".to_string();
                    let init = new;
                    let value = Expr::new(ExprKind::Name(local.clone()), line);
                    let tail = call(base, format!("$set${name}"), vec![value], marked);
                    let stmt = Stmt::Let { mutable: false, constant: false, name: local, ty: None, init, line, var_ty: Ty::Prim(Prim::Void) };
                    *expr = Expr::new(ExprKind::Block(Block { stmts: vec![stmt], tail: Some(Box::new(tail)), line }), line);
                } else {
                    *expr = call(base, format!("$set${name}"), vec![new], marked);
                }
            }
            ExprKind::Unary(UnOp::BorrowMut, inner) => {
                let inner = (**inner).clone();
                if let Some((_, name)) = self.property_target(&inner) {
                    let name = name.replace("$", ".");
                    let message = format!("`&mut` of the property `{name}` is not allowed, because a change would skip its `set`");
                    return Err(Error::new(line, "no-borrow", message));
                }
            }
            // `p.age.get()` and `p.age.set(5)`: the property called by name, as `p.age` and `p.age = 5` are its short way (spec
            // section 5, "Properties"). The call then goes on as a call of the method the parser made.
            ExprKind::Method { target, path, .. } if path.len() >= 2 && matches!(path.last().map(String::as_str), Some("get" | "set")) => {
                let which = path.last().cloned().unwrap_or_default();
                let name = path[..path.len() - 1].join("$");
                if path.len() > 3 {
                    return Ok(());
                }
                let base = (**target).clone();
                let Some((class, get, set)) = self.property_of(&base, &name) else { return Ok(()) };
                let short = class.rsplit('.').next().unwrap_or(&class).to_string();
                let shown = name.replace("$", ".");
                if which == "get" && !get {
                    let message = format!("`{shown}` of `{short}` has no `get`, so it cannot be read (section 5, \"Properties\")");
                    return Err(Error::new(line, "write-only", message));
                }
                if which == "set" && !set {
                    let message = format!("`{shown}` of `{short}` has no `set`, so it cannot be changed (section 5, \"Properties\")");
                    return Err(Error::new(line, "read-only", message));
                }
                *path = vec![format!("${which}${name}")];
            }
            // `p.name.len()` and `p.pos.&.len()`: a method of what the property gives. The property is read first.
            ExprKind::Method { target, path, .. } if path.len() >= 2 => {
                let base = (**target).clone();
                let view = format!("{}${}", path[0], path[1]);
                let (name, used) = if path.len() >= 3 && self.property_of(&base, &view).is_some() {
                    (view, 2)
                } else if self.property_of(&base, &path[0]).is_some() {
                    (path[0].clone(), 1)
                } else {
                    return Ok(());
                };
                let Some((class, get, _)) = self.property_of(&base, &name) else { return Ok(()) };
                if !get {
                    let short = class.rsplit('.').next().unwrap_or(&class).to_string();
                    let shown = name.replace("$", ".");
                    let message = format!("`{shown}` of `{short}` has no `get`, so it cannot be read (section 5, \"Properties\")");
                    return Err(Error::new(line, "write-only", message));
                }
                let marked = self.accessor_panics(&class, "get", &name);
                **target = call(base, format!("$get${name}"), Vec::new(), marked);
                path.drain(..used);
            }
            ExprKind::Dot(..) => {
                let place = expr.clone();
                let Some((base, name)) = self.property_target(&place) else { return Ok(()) };
                let Some((class, get, _)) = self.property_of(&base, &name) else { return Ok(()) };
                if !get {
                    let short = class.rsplit('.').next().unwrap_or(&class).to_string();
                    let shown = name.replace("$", ".");
                    let message = format!("`{shown}` of `{short}` has no `get`, so it cannot be read (section 5, \"Properties\")");
                    return Err(Error::new(line, "write-only", message));
                }
                let marked = self.accessor_panics(&class, "get", &name);
                *expr = call(base, format!("$get${name}"), Vec::new(), marked);
            }
            _ => {}
        }
        Ok(())
    }
}
