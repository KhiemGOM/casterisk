//! One copy of a generic function for each type that reaches it, where that is needed (Plan D8).
//!
//! `fn via<T>(x: &T) => show(x)` is checked with a `T` that nothing is known of, so it calls the least specific `show`. When `T`
//! is an `i32`, `over fn show(x: &i32)` is the one that is meant. Rust cannot choose there. So such a function (a *late* one) is
//! not written itself. The program is followed from the functions without type arguments, and each late function that is
//! reached is written once for each set of types, where every call takes the most specific version.

use super::*;

/// The most sets of types for one function. More than this only comes from a function that calls itself with ever bigger types.
const MOST_COPIES: usize = 64;

struct Copies {
    /// The functions that need copies, by key, and the places of all functions.
    late: HashSet<String>,
    place: HashMap<String, usize>,
    /// The copies so far: the function and its types as text, and the key of the copy.
    made: HashMap<String, String>,
    count: HashMap<String, usize>,
    /// The copies whose body still has the calls of the general function.
    queue: Vec<Function>,
}

impl Checker {
    pub(super) fn copies(&mut self, program: &mut Program) {
        let (borrowed_keys, holders) = self.borrowed_keys(program);
        if self.over_beats.is_empty() && !borrowed_keys {
            return;
        }
        let mut late_impls: HashSet<usize> = (0..self.types.impls.len()).filter(|at| self.types.impls[*at].by_type).collect();
        let late = self.late_functions(program, &mut late_impls, holders);
        if late.is_empty() && late_impls.is_empty() && !borrowed_keys {
            return;
        }
        self.types.tables = self.tables(&late);
        for function in program.functions.iter().filter(|function| late.contains(&function.key)) {
            // `Cup.as<str>`, as it is written.
            let (front, last) = function.name.rsplit_once('.').unwrap_or(("", &function.name));
            let shown = match ops::op_symbol(last) { "?" => function.name.clone(), symbol => format!("{front}.{symbol}") };
            self.types.late.push((function.key.clone(), shown, function.line));
        }
        let place = program.functions.iter().enumerate().map(|(at, function)| (function.key.clone(), at)).collect();
        let mut copies = Copies { late, place, made: HashMap::new(), count: HashMap::new(), queue: Vec::new() };
        // The functions that are written as they are.
        for at in 0..program.functions.len() {
            if !copies.late.contains(&program.functions[at].key) {
                let mut function = program.functions[at].clone();
                self.copy_calls(&mut function, program, &mut copies);
                program.functions[at] = function;
            }
        }
        // Each copy can reach more of them, and so can the traits of a class that is made for a new type.
        let mut done = Vec::new();
        let (mut seen, mut shown) = (0, HashSet::new());
        let general: Vec<crate::types::ImplRust> = {
            let mut at = 0..;
            let (apart, plain) = std::mem::take(&mut self.types.impls).into_iter().partition(|_| late_impls.contains(&at.next().expect("endless")));
            self.types.impls = plain;
            apart
        };
        for item in &general {
            if self.all_known(item.owner) {
                self.impls_for(item.owner, &general, &mut shown, program, &mut copies);
            }
        }
        loop {
            while let Some(mut function) = copies.queue.pop() {
                self.copy_calls(&mut function, program, &mut copies);
                done.push(function);
            }
            if general.is_empty() || seen == self.types.con_count() {
                break;
            }
            let end = self.types.con_count();
            for at in seen..end {
                self.impls_for(Ty::Con(at), &general, &mut shown, program, &mut copies);
            }
            seen = end;
        }
        program.functions.retain(|function| !copies.late.contains(&function.key));
        program.functions.extend(done);
    }

    /// Is a call with these types one where a function gives a key that borrows from its argument: `fn(&T) -> K` with an `&str` for
    /// `K`? One Rust type `K` cannot say that, because the borrow is another one in each call. With the types written out it can:
    /// `Fn(&(i32, String)) -> &str`. So such a call gets a copy of the function. A `K` that is also an argument or the result comes
    /// from somewhere else, and Rust can only say which borrow it is when there is one.
    fn borrows_key(&mut self, key: &str, fills: &[Ty]) -> bool {
        if !fills.iter().any(|fill| self.has_borrow(*fill)) {
            return false;
        }
        let Some(sig) = self.fns.get(key).cloned() else { return false };
        let map: HashMap<usize, Ty> = sig.generics.iter().copied().zip(fills.iter().copied()).collect();
        let mut elsewhere = Vec::new();
        self.params_in(sig.ret, &mut elsewhere);
        let mut keys = Vec::new();
        for param in &sig.params {
            match self.types.parts(*param) {
                Some((Head::Fn { .. }, mut parts)) => {
                    let gives = parts.pop().expect("a function type has a result");
                    parts.iter().for_each(|part| self.params_in(*part, &mut elsewhere));
                    if parts.iter().any(|part| matches!(self.types.parts(*part), Some((Head::Ref, _)))) {
                        keys.push((parts, gives));
                    }
                }
                _ => self.params_in(*param, &mut elsewhere),
            }
        }
        keys.into_iter().any(|(takes, gives)| {
            let mut inside = Vec::new();
            self.params_in(gives, &mut inside);
            let lent = inside.iter().any(|id| !elsewhere.contains(id) && map.get(id).is_some_and(|fill| self.has_borrow(*fill)));
            lent && takes.iter().map(|ty| { let ty = self.subst(*ty, &map); self.types.borrow_count(ty, &mut Vec::new()) }).sum::<usize>() == 1
        })
    }

    /// A function given for `fn(&T) -> &T` where `T` is a text. Rust wants a `&String` back, and that cannot be made out of a
    /// `&str`. The same for a function inside a list.
    pub(super) fn text_functions(&mut self, program: &Program) {
        let takes: HashMap<&str, &Function> = program.functions.iter().filter(|function| !function.generic_ids.is_empty()).map(|function| (function.key.as_str(), function)).collect();
        let mut lines = Vec::new();
        for function in program.functions.iter().filter(|function| !function.no_body && !function.native) {
            function.body.walk(&mut |expr| {
                if let ExprKind::Call { name, args, .. } = &expr.kind {
                    if let Some(called) = takes.get(name.strip_prefix("glob.").unwrap_or(name)) {
                        let misfit = args.iter().enumerate().any(|(at, arg)| {
                            let param = match arg.place() {
                                Some(place) => called.params.iter().find(|param| param.name == place),
                                None => called.params.get(at),
                            };
                            param.is_some_and(|param| self.types.text_misfit(param.resolved, arg.value.ty, false))
                        });
                        if misfit {
                            lines.push(expr.line);
                        }
                    }
                }
                true
            });
        }
        for line in lines {
            self.errors.push(Error::not_supported(line, "a function that gives a borrow of a text, or one in a list, for a place where the text is a type argument, is"));
        }
    }

    /// Is there a call with a key that borrows, and the generic functions that have one: they need copies too.
    fn borrowed_keys(&mut self, program: &Program) -> (bool, HashSet<String>) {
        let (mut any, mut holders) = (false, HashSet::new());
        for function in program.functions.iter().filter(|function| !function.no_body && !function.native) {
            let mut calls = Vec::new();
            function.body.walk(&mut |expr| {
                if let ExprKind::Call { name, fills, .. } = &expr.kind {
                    if !fills.is_empty() {
                        calls.push((name.strip_prefix("glob.").unwrap_or(name).to_string(), fills.clone()));
                    }
                }
                true
            });
            for (key, fills) in calls {
                let fills: Vec<Ty> = fills.into_iter().map(|fill| self.settled_type(fill)).collect();
                if self.borrows_key(&key, &fills) {
                    any = true;
                    if fills.iter().any(|fill| self.is_open(*fill)) {
                        holders.insert(function.key.clone());
                    }
                }
            }
        }
        (any, holders)
    }

    /// Does this type name a type argument of a function or a class? A new `n` that a call made is not one of them.
    fn is_open(&self, ty: Ty) -> bool {
        let mut inside = Vec::new();
        self.params_and_sizes_in(ty, &mut inside);
        inside.iter().any(|id| !self.types.params[*id].call_copy)
    }

    /// The type arguments inside a type, also the `n` of a `[T; n]`.
    fn params_and_sizes_in(&self, ty: Ty, out: &mut Vec<usize>) {
        self.params_in(ty, out);
        let Some((head, parts)) = self.types.parts(ty) else { return };
        out.extend(head.size().and_then(|size| size.checked_sub(crate::types::SIZE_PARAM)));
        parts.iter().for_each(|part| self.params_and_sizes_in(*part, out));
    }

    /// What a call gave to the type arguments, where each `n` that the call made is the number it got.
    fn with_sizes(&mut self, fills: Vec<Ty>) -> Vec<Ty> {
        fills.into_iter().map(|fill| if self.types.open_const(fill).is_some() { self.types.with_consts(fill) } else { fill }).collect()
    }

    /// The versions that say `over` this one.
    fn beaters(&self, key: &str) -> Vec<String> {
        let mut all: Vec<String> = self.over_beats.iter().filter(|(_, losers)| losers.iter().any(|loser| loser == key)).map(|(winner, _)| winner.clone()).collect();
        all.sort();
        all
    }

    /// The functions of a class that Rust calls by itself: for printing, copying, comparing, dropping and a `for`.
    fn called_by_rust(&self, id: usize) -> Vec<String> {
        let Some(ops) = self.types.tree.ops.get(id) else { return Vec::new() };
        let ord = ops.ord_written.as_ref().map(|(_, key)| key);
        [ops.show_written.as_ref(), ops.clone_written.as_ref(), ops.eq_written.as_ref(), ops.hash_written.as_ref(), ord, ops.drop_key.as_ref(), ops.iter_key.as_ref()].into_iter().flatten().cloned().collect()
    }

    /// Rust has one `impl` for all the types of a class, so it cannot name the copy for one of them. The object of such a
    /// class carries its functions instead: they are set where it is built, and there its type is known.
    fn tables(&self, late: &HashSet<String>) -> HashMap<usize, Vec<String>> {
        (0..self.types.structs.len())
            .filter(|id| !self.types.structs[*id].params.is_empty())
            .map(|id| (id, self.called_by_rust(id).into_iter().filter(|key| late.contains(key)).collect::<Vec<_>>()))
            .filter(|(_, keys)| !keys.is_empty())
            .collect()
    }

    /// An object of this type is built: what goes in its table, and in the ones of its parents.
    fn fill_tables(&mut self, ty: Ty, line: usize, program: &Program, copies: &mut Copies) {
        if self.types.tables.is_empty() {
            return;
        }
        let whole = self.settled_type(ty);
        let text = self.types.rust_type(whole);
        let mut at = Some(whole);
        while let Some(ty) = at {
            let Some((Head::Struct(id), parts)) = self.types.parts(ty) else { return };
            if let Some(keys) = self.types.tables.get(&id).cloned().filter(|_| !self.types.table_fills.contains_key(&(text.clone(), id))) {
                // Before the calls: a `clone` that builds an object comes here again.
                self.types.table_fills.insert((text.clone(), id), Vec::new());
                let mut fills = Vec::new();
                for key in keys {
                    let block = self.fns[&key].generics.clone();
                    if block.len() != parts.len() {
                        self.errors.push(Error::not_supported(line, &format!("`{}` with type arguments of its own, where a more specific version could be meant, is", plain_key(&key))));
                        continue;
                    }
                    let map = block.iter().copied().zip(parts.iter().copied()).collect();
                    // Written in a block with bounds that these types do not have: Rust never calls it.
                    if !block.iter().zip(&parts).all(|(param, part)| self.types.params[*param].const_ty.is_some() || self.cond_holds(*part, *param, &map)) {
                        fills.push(None);
                        continue;
                    }
                    match self.call_for(&key, parts.clone(), &[], line, program, copies) {
                        Ok((made, _)) => fills.push(Some(made)),
                        Err(error) => self.errors.push(error),
                    }
                }
                self.types.table_fills.insert((text.clone(), id), fills);
            }
            at = self.parent_of_ty(ty);
        }
    }

    /// Does an object of this type, or its part of a parent, have a table?
    fn has_table(&mut self, ty: Ty, tables: &HashMap<usize, Vec<String>>) -> bool {
        let mut at = Some(ty);
        while let Some(ty) = at {
            if matches!(self.types.parts(ty), Some((Head::Struct(id), _)) if tables.contains_key(&id)) {
                return true;
            }
            at = self.parent_of_ty(ty);
        }
        false
    }

    fn late_functions(&mut self, program: &Program, late_impls: &mut HashSet<usize>, mut late: HashSet<String>) -> HashSet<String> {
        // What each generic function calls: the line, the function and its types, and the types that go up to an `any`.
        let mut sites = Vec::new();
        for function in &program.functions {
            if function.no_body || function.native || function.generic_ids.is_empty() {
                continue;
            }
            let (mut calls, mut ups, mut built) = (Vec::new(), Vec::new(), Vec::new());
            let mut look = |expr: &Expr| {
                match &expr.kind {
                    ExprKind::Call { name, fills, .. } => calls.push((name.strip_prefix("glob.").unwrap_or(name).to_string(), fills.clone(), None)),
                    ExprKind::FnName(key) => calls.push((key.clone(), Vec::new(), Some(expr.ty))),
                    ExprKind::AnyUp(inner) => ups.push(inner.ty),
                    ExprKind::StructLit { own, .. } if self.is_open(*own) => built.push(*own),
                    _ => {}
                }
                true
            };
            function.body.walk(&mut look);
            for param in &function.params {
                if let Some(default) = &param.default {
                    default.walk(&mut look);
                }
            }
            let mut found = Vec::new();
            for (key, fills, value) in calls {
                if !self.fns.contains_key(&key) {
                    continue;
                }
                let fills = match value { Some(ty) => self.fills_of_value(&key, ty), None => fills };
                let fills = self.with_sizes(fills);
                if fills.iter().any(|fill| self.is_open(*fill)) {
                    found.push((key, fills));
                }
            }
            sites.push((function.key.clone(), found, ups, built));
        }
        // The calls that a more specific version could take.
        for (function, calls, ..) in &sites {
            for (key, fills) in calls {
                if self.beaters(key).iter().any(|other| self.could_take(other, key, fills)) {
                    late.insert(function.clone());
                }
            }
        }
        loop {
            let before = (late.len(), late_impls.len());
            let tables = self.tables(&late);
            for (function, calls, ups, built) in &sites {
                if late.contains(function) {
                    continue;
                }
                let needs = calls.iter().any(|(key, fills)| {
                    late.contains(key) || self.fns[key].generics.iter().zip(fills).any(|(id, fill)| !self.types.params[*id].bounds.is_empty() && self.has_late_impl(*fill, late_impls))
                });
                if needs || ups.iter().any(|ty| self.has_late_impl(*ty, late_impls)) || built.iter().any(|ty| self.has_table(*ty, &tables)) {
                    late.insert(function.clone());
                }
            }
            for at in 0..self.types.impls.len() {
                let item = &self.types.impls[at];
                if late_impls.contains(&at) {
                    continue;
                }
                // The `impl` of one type can call a late method too: the one of a trait, or of a parent with type arguments.
                let late_method = item.methods.iter().any(|(_, key, _)| late.contains(key));
                if !self.is_open(item.owner) {
                    if late_method {
                        late_impls.insert(at);
                    }
                    continue;
                }
                // A trait that builds on one of them needs it to be there.
                let supers = self.types.traits.iter().find(|def| def.rust == item.trait_rust).map(|def| def.supers.clone()).unwrap_or_default();
                let under = late_impls.iter().any(|other| {
                    let other = &self.types.impls[*other];
                    self.same_head(other.owner, item.owner) && supers.iter().any(|name| name.split('<').next() == Some(other.trait_rust.as_str()))
                });
                if under || late_method {
                    late_impls.insert(at);
                }
            }
            if before == (late.len(), late_impls.len()) {
                return late;
            }
        }
    }

    fn same_head(&self, a: Ty, b: Ty) -> bool {
        if self.types.resolved(a) == self.types.resolved(b) {
            return true;
        }
        matches!((self.types.parts(a), self.types.parts(b)), (Some((x, _)), Some((y, _))) if x.like(y))
    }

    /// Does this type hold a class with type arguments that are not known, whose traits are written for each type?
    fn has_late_impl(&self, ty: Ty, late_impls: &HashSet<usize>) -> bool {
        let Some((_, parts)) = self.types.parts(ty) else { return false };
        self.is_open(ty) && late_impls.iter().any(|at| self.same_head(self.types.impls[*at].owner, ty)) || parts.iter().any(|part| self.has_late_impl(*part, late_impls))
    }

    /// The types that a function used as a value gives to its type arguments: its function type says them.
    fn fills_of_value(&mut self, key: &str, ty: Ty) -> Vec<Ty> {
        let Some((Head::Fn { .. }, parts)) = self.types.parts(ty) else { return Vec::new() };
        let sig = self.instantiate(self.fns[key].clone(), 0);
        let fills = std::mem::take(&mut self.last_fills);
        for (mine, given) in sig.params.iter().chain([&sig.ret]).zip(&parts) {
            let _ = self.unify(*mine, *given, 0, "an argument");
        }
        fills
    }

    /// What this version takes with these types.
    fn takes_with(&mut self, key: &str, fills: &[Ty]) -> (Vec<Ty>, Ty) {
        let sig = self.fns[key].clone();
        let map: HashMap<usize, Ty> = sig.generics.iter().copied().zip(fills.iter().copied()).collect();
        (sig.params.iter().map(|param| self.subst(*param, &map)).collect(), self.subst(sig.ret, &map))
    }

    /// Could this version be the one that is called, once the types that are open here are known?
    fn could_take(&mut self, version: &str, key: &str, fills: &[Ty]) -> bool {
        let snapshot = self.snapshot();
        let before = self.checks.len();
        let (types, _) = self.takes_with(key, fills);
        let mut inside = Vec::new();
        types.iter().for_each(|ty| self.params_and_sizes_in(*ty, &mut inside));
        let mut map = HashMap::new();
        for id in inside {
            if self.types.params[id].const_ty.is_some() {
                let mut copy = self.types.params[id].clone();
                copy.call_copy = true;
                self.types.params.push(copy);
                let made = self.types.con(Head::Param(self.types.params.len() - 1), Vec::new());
                map.insert(id, made);
            } else {
                let made = self.types.new_var(Kind::Any);
                map.insert(id, made);
            }
        }
        let types: Vec<Ty> = types.into_iter().map(|ty| self.subst(ty, &map)).collect();
        let sig = self.instantiate(self.fns[version].clone(), 0);
        let mut fits = sig.params.len() == types.len() && types.iter().zip(&sig.params).all(|(a, b)| self.unify(*a, *b, 0, "an argument").is_ok());
        for check in self.checks[before..].to_vec() {
            if let Check::Bound { ty, param, line } = check {
                fits = fits && (self.types.is_unbound_any(ty) || self.check_bound(ty, param, line).is_ok());
            }
        }
        self.restore(snapshot);
        fits
    }

    /// The version that these types mean, and what they give to its type arguments: the same choice as for a call
    /// (`chain_winner`).
    pub(super) fn best_version(&mut self, key: &str, fills: Vec<Ty>, line: usize) -> Result<(String, Vec<Ty>)> {
        let others = self.beaters(key);
        if others.is_empty() {
            return Ok((key.to_string(), fills));
        }
        let (types, ret) = self.takes_with(key, &fills);
        let mut fit = vec![key.to_string()];
        for other in others {
            if self.version_takes(&other, &types, line) {
                fit.push(other);
            } else if self.could_take(&other, key, &fills) {
                let message = format!("`{}` with a `const` argument of the function around, where a version for one value of it could be meant, is", plain_key(key));
                return Err(Error::not_supported(line, &message));
            }
        }
        let Some(best) = self.chain_winner(&fit) else {
            return Err(Error::bug(line, &format!("more than one version of `{}` fits in a generic function", plain_key(key))));
        };
        if best == key {
            return Ok((best, fills));
        }
        let sig = self.instantiate(self.fns[&best].clone(), line);
        let given = std::mem::take(&mut self.last_fills);
        for (mine, wanted) in sig.params.iter().zip(&types) {
            self.unify(*mine, *wanted, line, "an argument")?;
        }
        self.settle_bounds();
        if !self.same_type(sig.ret, ret) || self.types.rust_type(sig.ret) != self.types.rust_type(ret) {
            let message = format!(
                "`{}` in a generic function, where the more specific version (line {}) gives {} and the one that was checked gives {}, is",
                plain_key(key), crate::files::line(sig.line), self.types.describe(sig.ret), self.types.describe(ret)
            );
            return Err(Error::not_supported(line, &message));
        }
        let given = given.into_iter().map(|ty| self.settled_type(ty)).collect();
        Ok((best, given))
    }

    /// A number that nothing decided is an `i32` or an `f64`.
    pub(super) fn settled_type(&mut self, ty: Ty) -> Ty {
        let ty = self.types.resolved(ty);
        if let Ty::Var(_) = ty {
            return match self.kind(ty) { K::Int => Ty::Prim(Prim::I32), K::Float => Ty::Prim(Prim::F64), _ => ty };
        }
        let Some((head, parts)) = self.types.parts(ty) else { return ty };
        let new: Vec<Ty> = parts.iter().map(|part| self.settled_type(*part)).collect();
        if new == parts { ty } else { self.types.con(head, new) }
    }

    /// The function to call for these types: the best version, or the copy of it. `declared`: the types as the caller wrote them,
    /// with its own type arguments, when they are known.
    fn call_for(&mut self, key: &str, fills: Vec<Ty>, declared: &[Ty], line: usize, program: &Program, copies: &mut Copies) -> Result<(String, Vec<Ty>)> {
        let fills: Vec<Ty> = fills.into_iter().map(|fill| self.settled_type(fill)).collect();
        let raw: Vec<bool> = fills.iter().enumerate().map(|(at, fill)| declared.get(at).is_some_and(|own| self.types.lent_text(*own, *fill))).collect();
        let asked = key;
        let (key, fills) = self.best_version(key, fills, line)?;
        let raw = if key == asked { raw } else { Vec::new() };
        let is_raw = |at: usize| raw.get(at).copied().unwrap_or(false);
        if !copies.late.contains(&key) && !self.borrows_key(&key, &fills) {
            return Ok((key, fills));
        }
        let name = format!("{key} {}", fills.iter().enumerate().map(|(at, fill)| if is_raw(at) { self.types.rust_raw(*fill) } else { self.types.rust_type(*fill) }).collect::<Vec<_>>().join(", "));
        if let Some(made) = copies.made.get(&name) {
            return Ok((made.clone(), Vec::new()));
        }
        let count = copies.count.entry(key.clone()).or_default();
        *count += 1;
        if *count > MOST_COPIES {
            return Err(Error::not_supported(line, &format!("`{}` calls itself with ever bigger types and needs a version of its own for each, which is", plain_key(&key))));
        }
        let new = match key.split_once('#') { Some((base, version)) => format!("{base}#{version}c{count}"), None => format!("{key}#c{count}") };
        let mut function = program.functions[copies.place[&key]].clone();
        function.key = new.clone();
        // An `n` that is an argument of its own stays one: the calls say it. A `bool` or a `char` there has no type for its value.
        let made = |this: &Self, ty: Ty| matches!(this.types.parts(ty), Some((Head::Param(id), _)) if this.types.params[id].call_copy);
        function.fills = function.generic_ids.iter().copied().zip(fills).filter(|(_, fill)| !made(self, *fill)).collect();
        function.raw_fills = function.generic_ids.iter().enumerate().filter(|(at, _)| is_raw(*at)).map(|(_, id)| *id).collect();
        let said: HashSet<String> = function.params.iter().map(|param| param.name.clone()).collect();
        function.generic_ids.retain(|id| self.types.params[*id].fn_const && said.contains(&self.types.params[*id].name));
        function.generics.retain(|generic| generic.const_ty.is_some() && said.contains(&generic.name));
        function.cond.clear();
        if let Some(method) = self.types.tree.methods.get(&key).cloned() {
            self.types.tree.methods.insert(new.clone(), method);
        }
        // An `any` for a type argument: in the copy the argument is the `&any Shape` itself.
        let anys: HashMap<usize, Ty> = function.fills.iter().copied().filter(|(_, ty)| matches!(self.types.parts(*ty), Some((Head::AnyClass(_) | Head::AnyTrait(..), _)))).collect();
        if !anys.is_empty() {
            for param in &mut function.params {
                param.resolved = self.subst(param.resolved, &anys);
            }
            function.body.walk_mut(&mut |expr| {
                expr.ty = self.subst(expr.ty, &anys);
                true
            });
        }
        copies.made.insert(name, new.clone());
        copies.queue.push(function);
        Ok((new, Vec::new()))
    }

    /// Changes the calls in a function to the versions and copies that its types mean.
    fn copy_calls(&mut self, function: &mut Function, program: &Program, copies: &mut Copies) {
        let map: HashMap<usize, Ty> = function.fills.iter().copied().collect();
        let mut visit = |expr: &mut Expr| {
            // The types of a copy are noted, so that the classes among them get their traits.
            if !map.is_empty() {
                self.subst(expr.ty, &map);
            }
            let line = expr.line;
            let ty = expr.ty;
            if let ExprKind::StructLit { own, .. } = &expr.kind {
                let ty = self.subst(*own, &map);
                self.fill_tables(ty, line, program, copies);
                return true;
            }
            let (call, given) = match &mut expr.kind {
                ExprKind::Typed(inner, _, given) => (&mut inner.kind, Some(given)),
                kind => (kind, None),
            };
            let (key, fills) = match call {
                ExprKind::Call { name, fills, .. } => (name.strip_prefix("glob.").unwrap_or(name).to_string(), fills.clone()),
                ExprKind::FnName(key) if self.fns.contains_key(key) => {
                    let ty = self.subst(ty, &map);
                    (key.clone(), self.fills_of_value(&key.clone(), ty))
                }
                _ => return true,
            };
            let fills = self.with_sizes(fills);
            if fills.is_empty() || !self.fns.contains_key(&key) || (map.is_empty() && !copies.late.contains(&key) && !self.borrows_key(&key, &fills)) {
                return true;
            }
            // Inside a function that is written as it is, the call was chosen with all that is ever known.
            if map.is_empty() && fills.iter().any(|fill| self.is_open(*fill)) {
                return true;
            }
            let filled: Vec<Ty> = fills.iter().map(|fill| self.subst(*fill, &map)).collect();
            match self.call_for(&key, filled, &fills, line, program, copies) {
                Ok((new, new_fills)) => {
                    if new != key {
                        if let Some(given) = given {
                            given.clear();
                        }
                        match call {
                            ExprKind::Call { name, fills, .. } => (*name, *fills) = (format!("glob.{new}"), new_fills),
                            kind => *kind = ExprKind::FnName(new),
                        }
                    }
                }
                Err(error) => self.errors.push(error),
            }
            true
        };
        function.body.walk_mut(&mut visit);
        for param in &mut function.params {
            if let Some(default) = &mut param.default {
                default.walk_mut(&mut visit);
            }
        }
    }

    /// The Rust `impl`s of the traits in `general` for this one type, if it is one of theirs and all of it is known.
    fn impls_for(&mut self, ty: Ty, general: &[crate::types::ImplRust], shown: &mut HashSet<String>, program: &Program, copies: &mut Copies) {
        if !general.iter().any(|item| self.same_head(item.owner, ty)) {
            return;
        }
        let ty = self.settled_type(ty);
        if !self.all_known(ty) {
            return;
        }
        for item in general.iter().filter(|item| self.same_head(item.owner, ty)).cloned().collect::<Vec<_>>() {
            let parts_of = |this: &Self, ty: Ty| this.types.parts(ty).map(|(_, parts)| parts).unwrap_or_default();
            let (holes, parts) = (parts_of(self, item.owner), parts_of(self, ty));
            let map: HashMap<usize, Ty> = holes.iter().zip(&parts).filter_map(|(hole, part)| match self.types.parts(*hole) { Some((Head::Param(id), _)) => Some((id, *part)), _ => None }).collect();
            if !map.iter().all(|(id, part)| self.types.params[*id].const_ty.is_some() || self.cond_holds(*part, *id, &map)) {
                continue;
            }
            let args: Vec<Ty> = item.args.iter().map(|arg| self.subst(*arg, &map)).collect();
            let name = format!("{}<{}> {}", item.trait_rust, args.iter().map(|arg| self.types.rust_type(*arg)).collect::<Vec<_>>().join(", "), self.types.rust_type(ty));
            if !shown.insert(name) {
                continue;
            }
            let shapes = item.shapes.iter().map(|(params, ret)| (params.iter().map(|param| self.subst(*param, &map)).collect(), self.subst(*ret, &map))).collect();
            let mut methods = Vec::new();
            for ((index, key, wrap), up) in item.methods.iter().zip(&item.ups) {
                let from = self.up_ty(ty, *up);
                let mut given = map.clone();
                if let (true, Some((Head::Struct(id), parts))) = (*up > 0, self.types.parts(from)) {
                    given.extend(self.types.structs[id].params.iter().copied().zip(parts));
                }
                let line = self.fns[key].line;
                let fills: Vec<Ty> = self.fns[key].generics.iter().filter_map(|id| given.get(id).copied()).collect();
                if fills.len() != self.fns[key].generics.len() {
                    self.errors.push(Error::not_supported(line, &format!("`{}` with type arguments of its own, for a trait, where a more specific version could be meant, is", plain_key(key))));
                    continue;
                }
                match self.call_for(key, fills, &[], line, program, copies) {
                    Ok((new, _)) => methods.push((*index, new, *wrap)),
                    Err(error) => self.errors.push(error),
                }
            }
            self.types.impls.push(crate::types::ImplRust { args, shapes, owner: ty, methods, by_type: false, ..item });
        }
    }

    /// No type argument and nothing that is not decided.
    fn all_known(&self, ty: Ty) -> bool {
        match self.types.parts(ty) {
            Some((Head::Param(_), _)) => false,
            Some((head, parts)) => head.size().is_none_or(|size| size < crate::types::SIZE_PARAM) && parts.iter().all(|part| self.all_known(*part)),
            None => matches!(self.types.resolved(ty), Ty::Prim(_)),
        }
    }
}

/// The name of a function, without the number of its version.
fn plain_key(key: &str) -> &str {
    key.split('#').next().unwrap_or(key)
}
