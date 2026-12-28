//! Properties (slice 4, step P): `cat hp: i32 { fn get => default; fn set => default; }` (spec section 5, "Properties").
//!
//! The parser turns a property into a hidden field `#hp` and the methods `$get$hp` and `$set$hp`. This module
//! finds them, and turns `p.hp`, `p.hp = 5` and `p.hp += 1` into calls of them.

use super::*;
use crate::own::GROUP;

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
            // `fn get => default;` or `fn get => age;`: the stored value itself.
            let gives = |expr: &Expr| matches!(&expr.kind, ExprKind::Dot(_, field) if *field == format!("#{name}"));
            let plain = function.body.stmts.is_empty() && function.body.tail.as_ref().is_some_and(|tail| gives(tail) || matches!(&tail.kind, ExprKind::Unary(UnOp::Borrow, inner) if gives(inner)));
            if get && plain {
                self.plain_gets.insert(function.name.clone());
            }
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
                        let message = format!("`.{shown}` inside the `get` or `set` of `{shown}` would call it again for ever; the stored value is `{outer}` with no dot", outer = outer.rsplit(crate::own::GROUP).next().unwrap_or_default());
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
                // A property that stores nothing has no field of its own, so `inherited_field_checks` does not see it.
                let stores = decl.fields.iter().any(|field| field.name.strip_prefix('#') == Some(name.as_str()));
                let mut above = self.parent_of(id).filter(|_| !stores);
                while let Some(parent) = above {
                    if self.types.structs[parent].fields.iter().any(|(field, _)| field.trim_start_matches('#') == name) || self.types.tree.ops[parent].props.iter().any(|(known, _, _)| *known == name) {
                        let line = program.functions.iter().find(|function| function.scope.join(".") == decl.name && function.name.rsplit('.').next().is_some_and(|short| short == format!("$get${name}") || short == format!("$set${name}"))).map_or(decl.line, |function| function.line);
                        self.errors.push(Error::new(line, "name-taken", format!("`{}` already has `{name}` from its parent", decl.name)));
                        break;
                    }
                    above = self.parent_of(parent);
                }
                let field_clash = decl.fields.iter().any(|field| field.name == name);
                let method_clash = program.functions.iter().any(|function| function.scope.join(".") == decl.name && function.name.rsplit('.').next() == Some(name.as_str()));
                let group_clash = !stores && self.has_group(id, &name);
                if field_clash || method_clash || group_clash {
                    let message = format!("`{name}` is already a name in `{}`, so it cannot be a property too", decl.name);
                    let line = program.functions.iter().find(|function| function.scope.join(".") == decl.name && function.name.rsplit('.').next().is_some_and(|short| short == format!("$get${name}") || short == format!("$set${name}"))).map_or(decl.line, |function| function.line);
                    self.errors.push(Error::new(line, "name-taken", message));
                }
            }
        }
    }

    /// The `cat var`s of each class that hold fields: `stats`, and `stats.deep` for one inside it. None has the name of a field.
    pub(super) fn collect_groups(&mut self) {
        self.groups = vec![Vec::new(); self.types.structs.len()];
        for decl in self.struct_decls.clone() {
            let Some(&id) = self.struct_ids.get(&decl.name) else { continue };
            for field in &decl.fields {
                let name = field.name.trim_start_matches('#');
                for (at, _) in name.match_indices(GROUP) {
                    if !self.groups[id].iter().any(|group| group == &name[..at]) {
                        self.groups[id].push(name[..at].to_string());
                    }
                }
                let full = format!("{}.{}", decl.name, name.replace(GROUP, "."));
                if name.contains(GROUP) && (self.const_index.contains_key(&full) || self.globals.contains_key(&full) || self.cats.contains_key(&full)) {
                    self.errors.push(Error::new(field.line, "name-taken", format!("`{name}` is a name in `{}` already", decl.name)));
                }
            }
        }
        for (id, decl) in self.struct_decls.clone().iter().enumerate() {
            // `cat var stats` in a child of a class with a field `stats`.
            for group in self.groups[id].clone() {
                let mut above = self.parent_of(id);
                while let Some(at) = above {
                    if self.types.structs[at].fields.iter().any(|(field, _)| field.trim_start_matches('#') == group) {
                        self.errors.push(Error::new(decl.line, "name-taken", format!("`{}` has the field `{group}` from its parent, so it cannot have a `cat var {group}`", decl.name)));
                        break;
                    }
                    above = self.parent_of(at);
                }
            }
            for field in &decl.fields {
                let name = field.name.trim_start_matches('#');
                let mut above = Some(id);
                while let Some(at) = above {
                    if self.groups[at].iter().any(|group| group == name) {
                        self.errors.push(Error::new(field.line, "name-taken", format!("`{}` has a `cat var {name}`, so no field can have that name", decl.name)));
                        break;
                    }
                    above = self.parent_of(at);
                }
            }
        }
        self.group_names = self.groups.iter().flatten().filter_map(|group| group.rsplit(GROUP).next()).map(str::to_string).collect();
    }

    /// Has the class, or a parent, a `cat var` with this path that holds fields?
    pub(super) fn has_group(&self, mut id: usize, group: &str) -> bool {
        loop {
            if self.groups[id].iter().any(|known| known == group) {
                return true;
            }
            let Some(parent) = self.parent_of(id) else { return false };
            id = parent;
        }
    }

    /// The class of an object, also in a `Box`.
    pub(super) fn class_id(&mut self, object: &Expr) -> Option<usize> {
        let ty = match self.peek_type(object) {
            Some(ty) => ty,
            None if matches!(&object.kind, ExprKind::Name(name) if self.lookup(name).is_some()) => return None,
            None => {
                let snapshot = self.snapshot();
                let mut probe = object.clone();
                self.place_ok = true;
                // Only the number of the class is kept, because the types made while checking the copy go away.
                let found = self.expr(&mut probe, None).ok().and_then(|ty| self.class_in(ty));
                self.restore(snapshot);
                return found;
            }
        };
        self.class_in(ty)
    }

    fn class_in(&self, ty: Ty) -> Option<usize> {
        match self.types.parts(self.peel(ty).0)? {
            (Head::Struct(id) | Head::AnyClass(id), _) => Some(id),
            (Head::Box, parts) => self.class_in(parts[0]),
            _ => None,
        }
    }

    /// `unit.stats.hp` is one field of `unit`, and in `unit.stats.name.len()` the method is called on that field. Looks at the
    /// place that `expr` starts with too.
    pub(super) fn join_groups(&mut self, expr: &mut Expr) {
        if self.group_names.is_empty() {
            return;
        }
        match &mut expr.kind {
            ExprKind::Dot(..) => {
                let mut names: Vec<String> = Vec::new();
                let mut at = &*expr;
                while let ExprKind::Dot(root, name) = &at.kind {
                    if !names.is_empty() && !self.group_names.contains(name) {
                        break;
                    }
                    names.insert(0, name.clone());
                    at = root;
                    if names.len() < 2 {
                        continue;
                    }
                    let root = (**root).clone();
                    if self.class_id(&root).is_some_and(|id| self.has_group(id, &names[..names.len() - 1].join(&GROUP.to_string()))) {
                        expr.kind = ExprKind::Dot(Box::new(root), names.join(&GROUP.to_string()));
                        break;
                    }
                }
                if let ExprKind::Dot(inner, _) = &mut expr.kind {
                    self.join_groups(inner);
                }
            }
            ExprKind::Method { target, path, .. } => {
                self.join_groups(target);
                if path.len() >= 2 && self.group_names.contains(&path[0]) {
                    if let Some(id) = self.class_id(target) {
                        crate::parser::join_path(path, |front| self.has_group(id, front));
                    }
                }
            }
            ExprKind::Assign { target: inner, .. } | ExprKind::Field(inner, _) | ExprKind::Index(inner, _) | ExprKind::IndexMany(inner, _) | ExprKind::Unary(_, inner) => self.join_groups(inner),
            _ => {}
        }
    }

    /// `unit.stats` alone is no value.
    pub(super) fn no_field(&self, id: usize, name: &str, line: usize) -> Error {
        let class = &self.types.structs[id].name;
        let message = if self.has_group(id, name) {
            format!("`{name}` of `{class}` is a `cat var`, a name for the fields in it and not a value; write the field too, as in `.{name}.x`")
        } else {
            format!("`{class}` has no field `{name}`")
        };
        Error::new(line, "no-field", message)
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

    /// `fn in_months` in the property `age`: `person.age.in_months()` must mean one thing, so the type of `age` has no such method.
    pub(super) fn property_function_clashes(&mut self, program: &Program) {
        for function in program.functions.iter() {
            let short = function.name.rsplit('.').next().unwrap_or_default();
            let Some((name, own)) = short.strip_prefix("$in$").and_then(|rest| rest.rsplit_once('$')) else { continue };
            let class = function.scope.join(".");
            let Some(sig) = self.fns.get(&format!("{class}.$get${name}")) else { continue };
            let ty = self.peel(sig.ret).0;
            let user = match self.types.parts(ty) {
                Some((Head::Struct(id), _)) => self.method_with_self(&format!("{}.{own}", self.types.structs[id].name)),
                // A text, a number, or a type that took a trait in a block.
                _ => self.impl_owner(ty).is_some_and(|owner| self.method_with_self(&format!("{owner}.{own}"))),
            };
            if user || self.library_method(ty, own) {
                let message = format!("{} has a `{own}` already, so `{}.{own}` would mean two things", self.types.describe(ty), name.replace('$', "."));
                self.errors.push(Error::new(function.line, "name-taken", message));
            }
        }
    }

    /// Is this property of `class` only its stored value, and is the code here in the class? Then a change of the value skips no check,
    /// so `.items.push(x)` and `&mut .items` work there (section 5, "Properties").
    fn stored_here(&self, class: &str, name: &str) -> bool {
        let set = format!("{class}.$set${name}");
        self.scope.join(".").split_at_checked(class.len()).is_some_and(|(front, rest)| front == class && (rest.is_empty() || rest.starts_with('.')))
            && self.versions.contains_key(&set) && !self.working_sets.contains(&set) && self.plain_gets.contains(&format!("{class}.$get${name}"))
    }

    /// In `.items[0].x = 5`, the `.items` is the stored value itself. Looks behind the place that is assigned to.
    fn stored_behind(&mut self, target: &mut Expr) {
        let (ExprKind::Index(inner, _) | ExprKind::IndexMany(inner, _) | ExprKind::Dot(inner, _)) = &mut target.kind else { return };
        if let Some((base, name)) = self.property_target(inner) {
            if self.property_of(&base, &name).is_some_and(|(class, _, _)| self.stored_here(&class, &name)) {
                inner.kind = ExprKind::Dot(Box::new(base), format!("#{name}"));
                return;
            }
        }
        self.stored_behind(inner);
    }

    /// What a place names as a property: `p.age` is (p, "age"), and the view `p.celsius.kelvin` is (p, "celsius$kelvin") (step Pb2).
    pub(super) fn property_target(&mut self, place: &Expr) -> Option<(Expr, String)> {
        let ExprKind::Dot(base, name) = &place.kind else { return None };
        if let ExprKind::Dot(root, outer) = &base.kind {
            let view = format!("{outer}${name}");
            if self.property_of(root, &view).is_some() {
                return Some(((**root).clone(), view));
            }
        }
        self.property_of(base, name).map(|_| ((**base).clone(), name.clone()))
    }

    /// The method behind `p.age.in_months()`, or behind `p.temperature.fahrenheit.shown()` for one in a view.
    fn function_in_property(&mut self, target: &Expr, path: &[String]) -> Option<String> {
        let (last, front) = path.split_last()?;
        let name = front.join("$");
        let (class, _, _) = self.property_of(target, &name)?;
        let full = format!("$in${name}${last}");
        self.versions.contains_key(&format!("{class}.{full}")).then_some(full)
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
                if self.property_target(target).is_none() {
                    self.stored_behind(target);
                    return Ok(());
                }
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
                    *expr = Expr::new(ExprKind::Block(Block { stmts: vec![stmt], tail: Some(Box::new(tail)), line, level: None }), line);
                } else {
                    *expr = call(base, format!("$set${name}"), vec![new], marked);
                }
            }
            ExprKind::Unary(UnOp::BorrowMut, inner) => {
                if self.property_target(inner).is_none() {
                    self.stored_behind(inner);
                    return Ok(());
                }
                let place = (**inner).clone();
                if let Some((base, name)) = self.property_target(&place) {
                    if self.property_of(&base, &name).is_some_and(|(class, _, _)| self.stored_here(&class, &name)) {
                        inner.kind = ExprKind::Dot(Box::new(base), format!("#{name}"));
                        return Ok(());
                    }
                    let name = name.replace("$", ".");
                    let message = format!("`&mut` of the property `{name}` is not allowed, because a change would skip its `set`");
                    return Err(Error::new(line, "no-borrow", message));
                }
            }
            // `p.age.in_months()`: a function that stands in the property.
            ExprKind::Method { target, path, .. } if path.len() >= 2 && self.function_in_property(target, path).is_some() => {
                *path = vec![self.function_in_property(target, path).expect("just asked")];
            }
            // `p.age.get()` and `p.age.set(5)`: the property called by name, as `p.age` and `p.age = 5` are its short way (spec
            // section 5, "Properties"). The call then goes on as a call of the method the parser made.
            ExprKind::Method { target, path, .. } if path.len() >= 2 && matches!(path.last().map(String::as_str), Some("get" | "set")) && self.property_of(target, &path[..path.len() - 1].join("$")).is_some() => {
                let which = path.last().cloned().unwrap_or_default();
                let name = path[..path.len() - 1].join("$");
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
                if used == 1 && self.stored_here(&class, &name) {
                    **target = Expr::new(ExprKind::Dot(Box::new(base), format!("#{name}")), line);
                    path.drain(..used);
                    // `h.v.size.get()`: what is left may name a property again.
                    return self.property_calls(expr);
                }
                let marked = self.accessor_panics(&class, "get", &name);
                **target = call(base, format!("$get${name}"), Vec::new(), marked);
                path.drain(..used);
                return self.property_calls(expr);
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
