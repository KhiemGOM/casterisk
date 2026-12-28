//! The order in which the values of fields, the globals and the bodies are checked. It must not matter where something is written, so
//! what gives a type that is not written (`fn half(n: i32) => n / 2;`, `var START = Vec[1, 2];`) comes before what uses it.
//!
//! The names in the code give a first order (`check_order`). It can be wrong: `p.go()` names the `go` of a class that is not known
//! yet. So it decides nothing: a part that asks for a type which is not known yet is put back, and checked again after the part that
//! gives this type (`check_parts`).

use super::*;
use crate::named::{in_code, in_expr, Named as Said};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Part {
    /// The values written on the fields of this class: its place in `struct_decls`.
    Fields(usize),
    /// The function or global at this place of the program.
    Body(usize),
}

/// What a part of the program names.
#[derive(Default)]
struct Named {
    /// The full paths of functions, globals, `cat`s and classes.
    paths: HashSet<String>,
    /// Fields and methods: only their last name is known here, and not their type. A constant or a global is never one.
    members: HashSet<String>,
    /// Names whose place is not known here: they can be anything that ends so.
    loose: HashSet<String>,
    /// It has an operator or an index, which can be a function of a class.
    operators: bool,
}

/// The name of a member as a program writes it: the `get` of a property `age` is `$get$age`.
fn written(name: &str) -> &str {
    let last = name.rsplit('.').next().unwrap_or(name);
    last.rsplit('$').next().unwrap_or(last)
}

/// What the check of one part changes, besides what a trial of a version changes.
struct Before {
    trial: Snapshot,
    function: Option<Function>,
    errors: usize,
    poisoned_items: HashSet<String>,
    late_headers: usize,
    structure_questions: usize,
}

impl Checker {
    /// What the methods of traits give that do not say it (`results.rs`), and the functions where nothing says it.
    pub(super) fn results_from_bodies(&mut self, program: &mut Program) {
        let mut open = Vec::new();
        for (place, id) in std::mem::take(&mut self.open_results) {
            let Some(function) = program.functions.iter().find(|function| function.id == id && function.name.starts_with('$')) else { continue };
            self.types.settle_numbers(function.ret_ty);
            // A body that only panics gives nothing.
            let known = if self.never_ends(function) { Some(None) } else { crate::results::known(&self.types, function.ret_ty) };
            match known {
                Some(ret) => drop(self.plan.results.insert(place, ret)),
                None => open.push((function.line, crate::parser::method_name(&function.name))),
            }
        }
        if self.errors.iter().any(|error| error.code != "poisoned") || !self.plan.results.is_empty() {
            return;
        }
        // `fn five() => 5;` is an `i32` when no call says more.
        program.functions.iter().filter(|function| crate::results::is_open(&function.ret)).for_each(|function| self.types.settle_numbers(function.ret_ty));
        let circles = program.functions.iter().filter(|function| crate::results::is_open(&function.ret) && matches!(self.types.resolved(function.ret_ty), Ty::Var(_)) && !self.never_ends(function));
        open.extend(circles.map(|function| (function.line, function.name.clone())));
        // Functions that wait for each other need one written type, so the first of them is enough.
        if let Some((line, name)) = open.into_iter().min() {
            let short = name.rsplit('.').next().unwrap_or(&name);
            self.errors.push(Error::new(line, "type-unknown", format!("the body does not tell what `{short}` gives, for example because it needs the answer itself; write it, as in `-> i32`")));
        }
    }

    /// `fn stop!() => panic!("no");`
    fn never_ends(&self, function: &Function) -> bool {
        function.body.tail.as_ref().is_some_and(|tail| matches!(self.types.resolved(tail.ty), Ty::Never))
    }

    pub(super) fn check_parts(&mut self, program: &mut Program) {
        let order = self.check_order(program);
        // The functions and globals whose type comes from their body, by the variable that stands for it. An `over fn` without a result
        // type shares the one of its parent, and the body of the parent decides it.
        let mut givers: HashMap<usize, Vec<usize>> = HashMap::new();
        for (at, function) in program.functions.iter().enumerate().filter(|(_, function)| !self.parent_first.contains_key(&function.key)) {
            if let Some(Ty::Var(var)) = self.fns.get(&function.key).map(|sig| self.types.resolved(sig.ret)) {
                givers.entry(var).or_default().push(at);
            }
        }
        *self.types.asked.open.borrow_mut() = givers.keys().copied().collect();
        let gives: HashMap<usize, usize> = givers.iter().flat_map(|(var, all)| all.iter().map(|at| (*at, *var))).collect();
        let mut started = HashSet::new();
        for part in order {
            let mut todo = if started.insert(part) { vec![part] } else { Vec::new() };
            while let Some(part) = todo.last().copied() {
                // A part that asks for its own type, or for one on the way to it, gets no answer: that is a circle in the program.
                if let Part::Body(at) = part {
                    if let Some(var) = gives.get(&at).filter(|var| givers[var].iter().all(|at| started.contains(&Part::Body(*at)))) {
                        self.types.asked.open.borrow_mut().remove(var);
                    }
                }
                let before = (!self.types.asked.open.borrow().is_empty()).then(|| self.before_part(program, part));
                self.types.asked.wanted.borrow_mut().clear();
                let errors = self.errors.len();
                self.check_part(program, part);
                let mut wanted: Vec<Part> = self.types.asked.wanted.borrow().iter().flat_map(|var| &givers[var]).map(|at| Part::Body(*at)).filter(|part| !started.contains(part)).collect();
                match before {
                    Some(before) if !wanted.is_empty() => {
                        self.put_back(program, part, before);
                        wanted.sort();
                        let first = wanted[0];
                        started.insert(first);
                        todo.push(first);
                    }
                    _ => {
                        if self.errors.len() > errors {
                            self.plan.failed.push(self.plan.by.clone());
                        }
                        todo.pop();
                    }
                }
            }
        }
        self.types.asked.open.borrow_mut().clear();
    }

    fn check_part(&mut self, program: &mut Program, part: Part) {
        let at = match part {
            Part::Fields(at) => {
                self.plan.by = crate::helper::By::Type(self.struct_decls[at].name.clone());
                return self.struct_values(at);
            }
            Part::Body(at) => at,
        };
        let function = &mut program.functions[at];
        self.plan.by = crate::helper::By::Function(function.id);
        if function.global {
            return self.global_body(function);
        }
        self.scope = function.body_scope();
        let _file = crate::files::at(function.line);
        if let Err(error) = self.function(function) {
            if !function.name.ends_with(classes::LEFT_OUT) {
                self.errors.push(error);
            }
        }
    }

    fn before_part(&self, program: &Program, part: Part) -> Before {
        Before {
            trial: self.snapshot(),
            function: match part {
                Part::Fields(_) => None,
                Part::Body(at) => Some(program.functions[at].clone()),
            },
            errors: self.errors.len(),
            poisoned_items: self.poisoned_items.clone(),
            late_headers: self.late_headers.len(),
            structure_questions: self.structure_questions.len(),
        }
    }

    fn put_back(&mut self, program: &mut Program, part: Part, before: Before) {
        self.restore(before.trial);
        if let (Part::Body(at), Some(function)) = (part, before.function) {
            if function.global {
                self.globals.values_mut().filter(|global| global.name == function.name).for_each(|global| global.known = false);
            }
            program.functions[at] = function;
        }
        self.errors.truncate(before.errors);
        self.poisoned_items = before.poisoned_items;
        self.late_headers.truncate(before.late_headers);
        self.structure_questions.truncate(before.structure_questions);
    }

    /// Fields first, then the globals, then the other functions, each kind as it is written. Before each one stands what it needs.
    pub(super) fn check_order(&mut self, program: &Program) -> Vec<Part> {
        let functions = &program.functions;
        let open: Vec<usize> = (0..functions.len()).filter(|at| self.fns.get(&functions[*at].key).is_some_and(|sig| functions[*at].global || matches!(self.types.resolved(sig.ret), Ty::Var(_)))).collect();
        let keys: HashMap<&String, usize> = functions.iter().enumerate().map(|(at, function)| (&function.key, at)).collect();
        let fields = (0..self.struct_decls.len()).map(Part::Fields);
        let bodies = |global: bool| (0..functions.len()).filter(move |at| functions[*at].global == global).map(Part::Body);
        let starts: Vec<Part> = fields.chain(bodies(true)).chain(bodies(false)).collect();
        let (mut order, mut seen) = (Vec::new(), HashSet::new());
        for start in starts {
            // A part goes on the way twice: first to put what it needs before it, then itself.
            let mut todo = vec![(start, false)];
            while let Some((part, ready)) = todo.pop() {
                if ready {
                    order.push(part);
                    continue;
                }
                if !seen.insert(part) {
                    continue;
                }
                todo.push((part, true));
                if let Part::Body(at) = part {
                    // The parent whose body says the result type of an `over fn`.
                    todo.extend(self.parent_first.get(&functions[at].key).and_then(|key| keys.get(key)).map(|up| (Part::Body(*up), false)));
                }
                // A child has the values of the fields of its parent.
                if let Part::Fields(id) = part {
                    todo.extend(self.parent_of(id).map(|parent| (Part::Fields(parent), false)));
                }
                if open.is_empty() && !matches!(part, Part::Fields(_)) {
                    continue;
                }
                let named = self.names_of(program, part);
                let needs = |at: &&usize| {
                    // A constant that a helper computes is a function there, and the code still says the name of the constant.
                    let name = &crate::helper::constant_name(&functions[**at].name);
                    // The default member of a `cat` is called by the name of the `cat`.
                    let default = name.rsplit_once('.').is_some_and(|(cat, last)| cat.rsplit('.').next() == Some(last) && named.paths.contains(cat));
                    let value = functions[**at].global || crate::helper::is_constant(&functions[**at].name);
                    default || named.paths.contains(name) || named.loose.contains(written(name)) || !value && named.members.contains(written(name)) || named.operators && written(name).starts_with("op_")
                };
                todo.extend(open.iter().filter(needs).map(|at| (Part::Body(*at), false)));
                todo.extend((0..self.struct_decls.len()).filter(|at| named.paths.contains(&self.struct_decls[*at].name)).map(|at| (Part::Fields(at), false)));
            }
        }
        order
    }

    fn names_of(&mut self, program: &Program, part: Part) -> Named {
        let scope = match part {
            Part::Fields(at) => self.struct_decls[at].scope.clone(),
            Part::Body(at) => program.functions[at].body_scope(),
        };
        let outer = std::mem::replace(&mut self.scope, scope);
        let mut named = Named::default();
        let mut see = |name: Said| self.name_in(name, &mut named);
        match part {
            Part::Fields(at) => self.struct_decls[at].fields.iter().filter_map(|field| field.default.as_ref()).for_each(|value| in_expr(value, &mut see)),
            Part::Body(at) => in_code(&program.functions[at], &mut see),
        }
        self.scope = outer;
        named
    }

    fn name_in(&self, name: Said, named: &mut Named) {
        match name {
            Said::Path(path) => self.path_in(&path, named),
            Said::Member(name) => drop(named.members.insert(name.to_string())),
            Said::Operator => named.operators = true,
            Said::Items => named.members.extend(["iter", "next", "&", "&mut"].map(str::to_string)),
            // A type is known before any body is checked.
            Said::Type(_) => {}
        }
    }

    /// The names of `a.b.c`. In front of a dot may stand a `cat` or a class, and then a value.
    fn path_in(&self, path: &str, named: &mut Named) {
        let parts: Vec<&str> = path.trim_start_matches("glob.").split('.').map(|part| part.trim_end_matches('!')).collect();
        let Some((mut full, mut found)) = self.nearest(parts[0]) else {
            // A name that an `import` in a block brings is found by its last part.
            return named.loose.extend(parts.into_iter().map(str::to_string));
        };
        let mut rest = parts[1..].iter();
        named.paths.insert(full.clone());
        while found == Found::Cat {
            let Some(part) = rest.next() else { return };
            let next = format!("{full}.{part}");
            let Some(more) = self.found_at(&next) else {
                named.loose.insert(part.to_string());
                break;
            };
            full = if more == Found::Cat { self.canon(&next) } else { next };
            found = more;
            named.paths.insert(full.clone());
        }
        // `K` inside the class `K` finds the constructor `K.K` first.
        if let Some((owner, last)) = full.rsplit_once('.') {
            if owner.rsplit('.').next() == Some(last) {
                full = owner.to_string();
            }
        }
        for part in rest {
            // `Boss.MAX`: a constant of a class.
            full = format!("{full}.{part}");
            named.paths.insert(full.clone());
            named.members.insert(part.to_string());
        }
    }
}
