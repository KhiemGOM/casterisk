//! `var PRIMES = sieve(100);` outside every function (section 2, "Globals"). A global is a function that runs once, on first use:
//! its body gives the value. A name that means one is written as `glob.PATH`, and is a variable that cannot change.

use super::*;

/// Its value is a function with this mark in the `fns`, so nothing can call it.
pub(super) fn key_of(name: &str) -> String {
    format!("{}{name}", crate::names::GLOBAL)
}

#[derive(Debug, Clone)]
pub(super) struct Global {
    /// The full path.
    pub name: String,
    pub line: usize,
    ty: Ty,
    /// The type is written, or the value was checked already.
    known: bool,
}

impl Checker {
    /// Takes in the name and the type of a global.
    pub(super) fn declare_global(&mut self, function: &mut Function) -> Result<()> {
        let name = function.name.clone();
        let ty = match function.ret.as_ref().filter(|ret| ret.name != "#infer") {
            Some(ty) => {
                let ty = self.resolve_type(ty)?;
                self.owned_fn(ty, true)
            }
            None => self.types.new_var(Kind::Any),
        };
        let known = function.ret.as_ref().is_some_and(|ret| ret.name != "#infer");
        if self.globals.contains_key(&name) {
            return Err(Error::new(function.line, "name-taken", format!("there is already a global called `{name}`")));
        }
        function.key = key_of(&name);
        self.fns.insert(function.key.clone(), Sig { key: function.key.clone(), line: function.line, params: Vec::new(), names: Vec::new(), defaults: Vec::new(), dots: Vec::new(), many: None, threads: Vec::new(), ret: ty, panics: false, generics: Vec::new(), asks: Vec::new() });
        self.item_pub.insert(name.clone(), function.public);
        self.globals.insert(name.clone(), Global { name, line: function.line, ty, known });
        Ok(())
    }

    /// The other things that have a full path come after the globals, so a clash is found when all of them are known.
    pub(super) fn global_names(&mut self) {
        let mut taken: Vec<(usize, String)> = self.globals.iter().filter(|(name, _)| self.versions.contains_key(*name) || self.const_index.contains_key(*name) || self.cats.contains_key(*name) || self.declared_type(name)).map(|(name, global)| (global.line, name.clone())).collect();
        taken.sort();
        for (line, name) in taken {
            self.errors.push(Error::new(line, "name-taken", format!("there is already something else called `{name}`")));
        }
    }

    /// The global that a name means here, when no variable hides it.
    pub(super) fn global_at(&self, name: &str) -> Option<&Global> {
        if self.globals.is_empty() || self.nearest_local(name).is_some() {
            return None;
        }
        self.globals.get(&self.full_of(name))
    }

    /// The global as a variable: it cannot change. No lambda has it from outside, so it stands at no depth.
    pub(super) fn global_local(&self, name: &str) -> Option<Local> {
        self.global_at(name).map(|global| Local { ty: global.ty, mutable: false, id: usize::MAX - global.line, constant: None })
    }

    /// A use of a global: its full path is written, and its type is known.
    pub(super) fn global_use(&mut self, expr: &mut Expr, line: usize) -> Result<Option<Ty>> {
        let ExprKind::Name(name) = &mut expr.kind else { return Ok(None) };
        let Some(Global { name: full, known, ty, .. }) = self.global_at(name).cloned() else { return Ok(None) };
        *name = format!("glob.{full}");
        if self.poisoned_items.contains(&full) {
            return Err(Error::poisoned(line));
        }
        if !known {
            return Err(circle(&full, line));
        }
        Ok(Some(ty))
    }

    /// The globals are checked before the other functions, and each one after those that its value names.
    pub(super) fn global_bodies(&mut self, program: &mut Program) {
        let places: Vec<usize> = (0..program.functions.len()).filter(|at| program.functions[*at].global).collect();
        let short = |name: &str| name.rsplit('.').next().unwrap_or(name).to_string();
        let named: HashMap<usize, HashSet<String>> = places.iter().map(|at| {
            let mut names = HashSet::new();
            program.functions[*at].body.walk(&mut |part| {
                if let ExprKind::Name(name) | ExprKind::Dot(_, name) = &part.kind {
                    names.insert(name.clone());
                }
                if let ExprKind::Method { path, .. } = &part.kind {
                    names.extend(path.iter().cloned());
                }
                true
            });
            (*at, names)
        }).collect();
        let mut order = Vec::new();
        let mut seen = HashSet::new();
        for start in &places {
            // A name goes on the way twice: first to put what it needs before it, then itself.
            let mut todo = vec![(*start, false)];
            while let Some((at, ready)) = todo.pop() {
                if ready {
                    order.push(at);
                } else if seen.insert(at) {
                    todo.push((at, true));
                    todo.extend(places.iter().filter(|other| named[&at].contains(&short(&program.functions[**other].name))).map(|other| (*other, false)));
                }
            }
        }
        for at in order {
            self.global_body(&mut program.functions[at]);
        }
    }

    fn global_body(&mut self, function: &mut Function) {
        self.scope = function.scope.clone();
        let before = self.errors.len();
        let mut result = self.function(function);
        if result.is_ok() && self.errors.len() == before {
            self.types.settle_numbers(function.ret_ty);
            result = self.global_shared(function);
        }
        if let Err(error) = result {
            if error.code != "poisoned" {
                self.errors.push(error);
            }
            self.poisoned_items.insert(function.name.clone());
        } else if self.errors.len() > before || self.follows {
            self.poisoned_items.insert(function.name.clone());
        }
        self.globals.values_mut().filter(|global| global.name == function.name).for_each(|global| global.known = true);
    }

    /// Every thread can see a global.
    fn global_shared(&self, function: &Function) -> Result<()> {
        let ty = function.ret_ty;
        if self.kind(ty) == K::Void {
            return Err(Error::new(function.line, "type-mismatch", format!("the value of `{}` is nothing, so there is nothing to keep", function.name)));
        }
        let what = self.stays_here(ty, false).or_else(|| if matches!(self.lacks(ty, Ask::Send), None | Some(Lack::Borrow)) { None } else { self.stays_here(ty, true) });
        let Some(what) = what else { return Ok(()) };
        let hint = match self.lacks(ty, Ask::Sync) {
            Some(Lack::Fn) => "; write a `fn`",
            _ => "; `Atomic` and `Lock` can",
        };
        Err(Error::new(function.line, "missing-trait", format!("every thread can see a global, but `{}` is {}, which holds {what}, and two threads cannot use that at once{hint}", function.name, self.types.describe(ty))))
    }

    /// Two globals that need each other, also through functions, would never get a value.
    pub(super) fn global_circles(&mut self, program: &Program) {
        if self.globals.is_empty() {
            return;
        }
        let mut needs: HashMap<&str, HashSet<String>> = HashMap::new();
        for function in &program.functions {
            let mut used = HashSet::new();
            let mut look = |part: &Expr| {
                match &part.kind {
                    ExprKind::Call { name, .. } | ExprKind::FnName(name) => {
                        used.insert(name.strip_prefix("glob.").unwrap_or(name).to_string());
                    }
                    ExprKind::Name(name) => used.extend(name.strip_prefix("glob.").map(key_of)),
                    _ => {}
                }
                true
            };
            function.body.walk(&mut look);
            function.params.iter().filter_map(|param| param.default.as_ref()).for_each(|default| default.walk(&mut look));
            needs.insert(&function.key, used);
        }
        let mut told: HashSet<&str> = HashSet::new();
        for function in program.functions.iter().filter(|function| function.global) {
            let start = function.key.as_str();
            let mut seen: HashSet<&str> = HashSet::new();
            let mut todo = vec![start];
            while let Some(at) = todo.pop() {
                todo.extend(needs.get(at).into_iter().flatten().map(String::as_str).filter(|to| seen.insert(to)));
            }
            // What needs the same circle is told once.
            let around = |other: &str| {
                let mut back = HashSet::new();
                let mut todo = vec![other];
                while let Some(at) = todo.pop() {
                    todo.extend(needs.get(at).into_iter().flatten().map(String::as_str).filter(|to| back.insert(*to)));
                }
                back.contains(start)
            };
            if seen.contains(start) && !told.contains(start) {
                told.extend(program.functions.iter().filter(|other| other.global && seen.contains(other.key.as_str()) && around(&other.key)).map(|other| other.key.as_str()));
                self.errors.push(circle(&function.name, function.line));
            }
        }
    }
}

fn circle(name: &str, line: usize) -> Error {
    Error::new(line, "cycle", format!("`{name}` needs itself to get its value"))
}
