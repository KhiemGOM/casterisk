//! What would never end: traits that build on themselves, a type or a function that needs a bigger type of its own kind each
//! time, and a lazy list that holds itself. Rust stops at each of them with a message about its own limits.

use super::*;

/// A type argument of a function (by its key) or of a type (no key).
type Place = (String, usize);

/// A type argument that gets another one: `deep(Vec[x])` inside `deep<T>` gives the `T` of `deep` a `Vec<T>`.
struct Flow {
    from: Place,
    to: Place,
    /// It comes in as a part of a bigger type.
    grows: bool,
    line: usize,
    shown: Ty,
}

impl Checker {
    /// `trait A impl B` with `trait B impl A`. It runs before anything asks a trait for the ones that it builds on.
    pub(super) fn trait_cycles(&mut self, program: &mut Program) {
        let mut traits: Vec<(usize, String)> = self.trait_decls.iter().map(|(name, decl)| (decl.line, name.clone())).collect();
        traits.sort();
        let mut reported = HashSet::new();
        for (line, name) in traits {
            // The way from this trait: what each one was reached from.
            let mut from: HashMap<String, String> = HashMap::new();
            let mut todo = vec![name.clone()];
            while let Some(at) = todo.pop() {
                let decl = &self.trait_decls[&at];
                for next in decl.parents.iter().filter_map(|parent| self.parent_named(&decl.scope, parent)) {
                    if !from.contains_key(&next) {
                        from.insert(next.clone(), at.clone());
                        todo.push(next);
                    }
                }
            }
            let Some(mut at) = from.get(&name) else { continue };
            let mut circle = vec![name.clone()];
            while *at != name {
                circle.push(at.clone());
                at = &from[at];
            }
            // A circle of names for lists alone has its own error (`structure_checks`).
            if circle.iter().all(|member| self.trait_decls[member].structure) || circle.iter().any(|member| reported.contains(member)) {
                continue;
            }
            let short = |full: &String| format!("`{}`", full.rsplit('.').next().unwrap_or(full));
            circle.push(name.clone());
            circle.reverse();
            let way = circle.iter().map(short).collect::<Vec<_>>().join(", which builds on ");
            self.errors.push(Error::new(line, "cycle", format!("the trait {} builds on itself: {way}", short(&name))));
            reported.extend(circle);
        }
        for decl in self.trait_decls.values_mut().chain(&mut program.traits).filter(|decl| reported.contains(&decl.name)) {
            decl.parents.clear();
        }
    }

    /// The type `ty`, written inside `within`, fills the type argument `to`.
    fn note_flow(&self, within: &str, ty: Ty, to: Place, line: usize, flows: &mut Vec<Flow>) {
        let mut inside = Vec::new();
        self.params_in(ty, &mut inside);
        let grows = !matches!(self.types.parts(ty), Some((Head::Param(_), _)));
        flows.extend(inside.into_iter().map(|from| Flow { from: (within.to_string(), from), to: to.clone(), grows, line, shown: ty }));
    }

    fn note_field(&self, ty: Ty, line: usize, flows: &mut Vec<Flow>) {
        let Some((head, parts)) = self.types.parts(ty) else { return };
        let params: &[usize] = match head {
            Head::Struct(id) => &self.types.structs[id].params,
            Head::Union(id) => &self.types.unions[id].params,
            _ => &[],
        };
        for (part, param) in parts.iter().zip(params) {
            self.note_flow("", *part, (String::new(), *param), line, flows);
        }
        for part in parts {
            self.note_field(part, line, flows);
        }
    }

    /// Rust makes a copy of a type for each type that fills it. A field that holds a bigger type of the same kind needs copies
    /// without end.
    pub(super) fn growing_fields(&mut self) {
        let mut flows = Vec::new();
        for decl in &self.struct_decls {
            let Some(id) = self.struct_ids.get(&decl.name) else { continue };
            for (_, ty) in &self.types.structs[*id].fields {
                self.note_field(*ty, decl.line, &mut flows);
            }
        }
        for (id, info) in self.types.unions.iter().enumerate() {
            let line = self.union_decls.get(id).map_or(0, |decl| decl.line);
            for (_, ty) in info.cases.iter().flat_map(|case| &case.fields) {
                self.note_field(*ty, line, &mut flows);
            }
        }
        self.growing(flows);
    }

    /// The same for a function that calls itself, near or far, with a bigger type.
    pub(super) fn growing_calls(&mut self, program: &Program) {
        let mut flows = Vec::new();
        for function in program.functions.iter().filter(|function| !function.generic_ids.is_empty()) {
            function.body.walk(&mut |part| {
                if let ExprKind::Call { name, fills, .. } = &part.kind {
                    let key = name.strip_prefix("glob.").unwrap_or(name);
                    let params = self.fns.get(key).map_or(&[][..], |sig| &sig.generics);
                    for (fill, param) in fills.iter().zip(params) {
                        self.note_flow(&function.key, *fill, (key.to_string(), *param), part.line, &mut flows);
                    }
                }
                true
            });
        }
        self.growing(flows);
    }

    fn growing(&mut self, flows: Vec<Flow>) {
        let mut next: HashMap<&Place, Vec<&Place>> = HashMap::new();
        for flow in &flows {
            next.entry(&flow.from).or_default().push(&flow.to);
        }
        let mut told: HashSet<&Place> = HashSet::new();
        for flow in flows.iter().filter(|flow| flow.grows) {
            let mut seen = HashSet::from([&flow.to]);
            let mut todo = vec![&flow.to];
            while let Some(at) = todo.pop() {
                todo.extend(next.get(at).into_iter().flatten().filter(|to| seen.insert(**to)));
            }
            if !seen.contains(&flow.from) || told.contains(&flow.from) {
                continue;
            }
            told.extend(seen);
            let message = format!("this never ends: it needs `{}` in the place of `{}`, and for that a bigger type again, each time; keep the type the same", self.types.type_text(flow.shown), self.types.params[flow.to.1].name);
            self.errors.push(Error::new(flow.line, "recursive-type", message));
        }
    }

    /// `fn f() -> impl Iterator<i32> => f().map(..)`: the lazy list that `f` gives would hold the one that `f` gives.
    pub(super) fn lazy_cycles(&mut self, program: &Program) {
        let lazy = |ty: Ty| matches!(self.types.parts(ty), Some((Head::Iter, _)));
        let mut holds: HashMap<&str, (usize, Vec<String>)> = HashMap::new();
        for function in program.functions.iter().filter(|function| lazy(function.ret_ty)) {
            let mut kept: HashMap<&str, Vec<&Expr>> = HashMap::new();
            let mut given: Vec<&Expr> = function.body.tail.iter().map(|tail| &**tail).collect();
            fn look<'a>(block: &'a Block, kept: &mut HashMap<&'a str, Vec<&'a Expr>>) {
                for stmt in &block.stmts {
                    if let Stmt::Let { name, init, .. } = stmt {
                        kept.entry(name).or_default().push(init);
                    }
                }
            }
            look(&function.body, &mut kept);
            let mut called = Vec::new();
            let mut names: Vec<String> = Vec::new();
            function.body.walk(&mut |part| {
                if let ExprKind::Return(Some(value)) = &part.kind {
                    inside(value, &lazy, &mut called, &mut names);
                }
                !matches!(part.kind, ExprKind::Lambda { .. })
            });
            while let Some(value) = given.pop() {
                inside(value, &lazy, &mut called, &mut names);
                while let Some(name) = names.pop() {
                    given.extend(kept.remove(name.as_str()).into_iter().flatten());
                }
            }
            while let Some(name) = names.pop() {
                for value in kept.remove(name.as_str()).into_iter().flatten() {
                    inside(value, &lazy, &mut called, &mut names);
                }
            }
            holds.insert(&function.key, (function.line, called));
        }
        let mut starts: Vec<(usize, &str)> = holds.iter().map(|(key, (line, _))| (*line, *key)).collect();
        starts.sort();
        let mut told = HashSet::new();
        for (line, start) in starts {
            let mut seen: HashSet<&str> = HashSet::new();
            let mut todo = vec![start];
            while let Some(at) = todo.pop() {
                todo.extend(holds.get(at).into_iter().flat_map(|(_, called)| called.iter().map(String::as_str)).filter(|to| seen.insert(to)));
            }
            if seen.contains(start) && !told.contains(start) {
                told.extend(seen);
                let name = start.split('#').next().unwrap_or(start);
                self.errors.push(Error::new(line, "recursive-type", format!("the lazy list that `{name}` gives would hold itself, without end; give a `Vec`, or an `Iterator` that is kept")));
            }
        }
    }
}

/// The functions whose lazy list is a part of this value, and the variables that are.
fn inside(value: &Expr, lazy: &dyn Fn(Ty) -> bool, called: &mut Vec<String>, names: &mut Vec<String>) {
    value.walk(&mut |part| {
        match &part.kind {
            ExprKind::Call { name, .. } if lazy(part.ty) => called.push(name.strip_prefix("glob.").unwrap_or(name).to_string()),
            ExprKind::Name(name) if lazy(part.ty) => names.push(name.clone()),
            _ => {}
        }
        lazy(part.ty)
    });
}
