//! Generic functions and their bounds (section 6, step Ga). A type argument is a `Head::Param`: inside the
//! function it has only what its bounds give. A call fills it with a fresh type, and at the end of the function
//! that type must have every bound. The traits of the program become Rust traits for the writer.

use super::*;
use crate::types::{ImplRust, MethodRust, ParamInfo, TraitRust};

impl Checker {
    /// What the traits that Rust supplies give a type argument: the trait and all it builds on are looked at, and each
    /// `native trait` among them sets what `src/native.rs` says. No name is compared here.
    pub(super) fn native_flags(&self, info: &mut ParamInfo, full: &str) {
        for member in self.trait_family(full, 0).unwrap_or_default() {
            let Some(decl) = self.trait_decls.get(&member).filter(|decl| decl.native) else { continue };
            match crate::native::trait_gives(decl.name.rsplit('.').next().unwrap_or(&decl.name)) {
                Some("copy") => info.copy = true,
                Some("clone") => info.clone = true,
                Some("eq") => info.eq = true,
                Some("ord") => info.ord = true,
                Some("key") => info.key = true,
                Some("int") => info.int = true,
                Some("float") => info.float = true,
                Some("send") => info.send = true,
                Some("sync") => info.sync = true,
                Some("atom") => info.atom = true,
                Some(kind @ ("read" | "made" | "number")) if !info.built_in.contains(&kind) => info.built_in.push(kind),
                _ => {}
            }
        }
        // A number can be copied and compared, and a whole number can be a key.
        info.copy |= info.int || info.float;
        info.ord |= info.int || info.float;
        info.key |= info.int;
        info.eq |= info.ord || info.key;
        info.clone |= info.copy;
        info.send |= info.int || info.float || info.atom;
        info.sync |= info.int || info.float || info.atom;
        info.atom |= info.int;
        // Every number can be shown.
        info.show |= info.int || info.float;
    }

    /// Whether a bound or a header, as it is written, names the trait that Rust supplies for lazy lists (`src/native.rs`).
    pub(super) fn gives_items(&self, scope: &[String], written: &str) -> bool {
        self.native_gives(scope, written) == Some("iter")
    }

    /// What `src/native.rs` says about a bound or a header as it is written, if it names a trait that Rust supplies.
    pub(super) fn native_gives(&self, scope: &[String], written: &str) -> Option<&'static str> {
        let base = written.split('<').next().unwrap_or(written);
        let full = self.trait_named(scope, base).filter(|full| self.trait_decls[full].native)?;
        crate::native::trait_gives(full.rsplit('.').next().unwrap_or(&full))
    }

    /// `T impl As<str>`: the conversion to a text is what `print` and `f"{x}"` ask for (section 6). A trait that builds on it
    /// gives it too.
    pub(super) fn bound_shows(&self, scope: &[String], bound: &str, seen: &mut Vec<String>) -> bool {
        let Some(full) = self.trait_named(scope, bound.split('<').next().unwrap_or(bound)) else { return false };
        let decl = &self.trait_decls[&full];
        if decl.native {
            let conversion = crate::native::trait_key(full.rsplit('.').next().unwrap_or(&full)) == Some("#As");
            return conversion && self.trait_args.get(bound).is_some_and(|args| args.len() == 1 && args[0].name == "str" && !args[0].borrowed && args[0].args.is_empty());
        }
        self.trait_shows(&full, seen)
    }

    /// The same for a trait by its full path, wherever it was declared.
    pub(super) fn trait_shows(&self, full: &str, seen: &mut Vec<String>) -> bool {
        if seen.iter().any(|name| name == full) {
            return false;
        }
        seen.push(full.to_string());
        self.trait_decls.get(full).is_some_and(|decl| decl.parents.iter().any(|parent| self.bound_shows(&decl.scope, parent, seen)))
    }

    /// The same for a bound as it is written, in this scope.
    pub(super) fn native_bound(&self, info: &mut ParamInfo, scope: &[String], bound: &str) {
        if let Some(full) = self.trait_named(scope, bound.split('<').next().unwrap_or(bound)) {
            self.native_flags(info, &full);
            info.show |= self.bound_shows(scope, bound, &mut Vec::new());
        }
    }
}


/// A method of a trait, with `Self` as a type argument of the trait.
#[derive(Debug, Clone)]
pub(super) struct TraitMethod {
    pub name: String,
    pub panics: bool,
    pub self_kind: Option<(bool, bool)>,
    /// Its own type arguments, and the ones of them that a call can write.
    pub generics: Vec<usize>,
    pub asks: Vec<usize>,
    pub params: Vec<Ty>,
    pub ret: Ty,
    /// The place and the name of its `T...`.
    pub many: Option<(usize, String)>,
    /// The names of its arguments, and what the trait writes for one that a call leaves out.
    pub names: Vec<String>,
    pub defaults: Vec<Option<Expr>>,
}

/// The checked header of a trait: its `Self`, and its own methods.
#[derive(Debug, Clone)]
pub(super) struct TraitSig {
    pub self_param: usize,
    /// The type arguments of the trait: `T` of `Holder<T>`.
    pub params: Vec<usize>,
    pub methods: Vec<TraitMethod>,
}

impl Checker {
    /// The items of something that fits a `P impl Iterator<T>`: a lazy list, a range, a kept `Iterator`, or another such `P`.
    pub(super) fn lazy_items(&mut self, ty: Ty) -> Option<Ty> {
        match self.types.parts(self.peel(ty).0) {
            Some((Head::Iter | Head::Range | Head::RangeFrom | Head::DynIter, parts)) => Some(parts[0]),
            Some((Head::Param(other), _)) => self.types.params[other].iter_item,
            _ => self.class_items(ty),
        }
    }

    /// The items of your own iterator: an object of a class with `impl Iterator<T>` gives its `T` (section 9).
    pub(super) fn class_items(&mut self, ty: Ty) -> Option<Ty> {
        let Some((Head::Struct(id), args)) = self.types.parts(self.peel(ty).0) else { return None };
        let item = self.types.tree.ops.get(id)?.iter_item?;
        // `Twice<T impl Clone> impl Iterator<T>`: only where the type arguments fit those of the block.
        let block: HashMap<usize, Ty> = self.types.tree.ops[id].iter_generics.iter().copied().zip(args.iter().copied()).collect();
        if !block.iter().all(|(param, ty)| self.cond_holds(*ty, *param, &block)) {
            return None;
        }
        let map: std::collections::HashMap<usize, Ty> = self.types.structs[id].params.iter().copied().zip(args.iter().copied()).collect();
        Some(self.types.subst(item, &map))
    }

    /// The `Iterator<T>` bounds of these type arguments, read when all of them have a name, so `P impl Iterator<U>` can name `U`.
    pub(super) fn iterator_bounds(&mut self, generics: &[Generic], ids: &[usize], scope: &[String]) -> Result<()> {
        if !generics.iter().any(|generic| generic.bounds.iter().any(|(bound, _)| self.gives_items(scope, bound))) {
            return Ok(());
        }
        let names: HashMap<String, Ty> = generics.iter().zip(ids).map(|(generic, id)| (generic.name.clone(), self.types.con(Head::Param(*id), Vec::new()))).collect();
        self.type_params.push(names);
        let mut result = Ok(());
        for (generic, id) in generics.iter().zip(ids) {
            for (bound, _) in &generic.bounds {
                if self.gives_items(scope, bound) {
                    match self.iterator_bound(bound, generic.line) {
                        Ok(item) => self.types.params[*id].iter_item = item,
                        Err(error) => result = Err(error),
                    }
                }
            }
        }
        self.type_params.pop();
        result
    }

    /// `Iterator<i32>` as a bound of a type argument: the item type. `Iterator` alone has no items (spec section 6).
    pub(super) fn iterator_bound(&mut self, bound: &str, line: usize) -> Result<Option<Ty>> {
        if !bound.contains('<') {
            return Err(Error::new(line, "wrong-argument-count", "`impl Iterator<T>` takes the type of its items"));
        }
        // The item type is a type like any other: `Iterator<(i32, str)>`, `Iterator<Vec<T>>`.
        let Some(args) = self.trait_args.get(bound).cloned() else { return Ok(None) };
        if args.len() != 1 {
            return Err(Error::new(line, "wrong-argument-count", "`impl Iterator<T>` takes the type of its items"));
        }
        Ok(Some(self.resolve_type(&args[0])?))
    }

    /// The type arguments of a function: one `Param` each, with its bounds checked (section 6).
    pub(super) fn generic_params(&mut self, function: &Function) -> Result<HashMap<String, Ty>> {
        let mut found = HashMap::new();
        for generic in &function.generics {
            if found.contains_key(&generic.name) {
                return Err(Error::new(generic.line, "name-taken", format!("there are two type arguments called `{}`", generic.name)));
            }
            let mut info = ParamInfo { name: generic.name.clone(), rust: param_name(&generic.name), of_std: crate::mode::std_line(generic.line), ..Default::default() };
            if let Some(ty) = &generic.const_ty {
                match Prim::from_name(ty) {
                    Some(prim) if prim.is_int() || matches!(prim, Prim::Bool | Prim::Char) => {
                        info.const_ty = Some(prim);
                        info.fn_const = true;
                    }
                    _ => {
                        let message = format!("`const {}: {ty}` must be a whole number, a `bool` or a `char`", generic.name);
                        return Err(Error::new(generic.line, "type-mismatch", message));
                    }
                }
            }
            if generic.name.starts_with("impl#") {
                let names: Vec<String> = generic.bounds.iter().map(|(name, marked)| format!("{name}{}", if *marked { "!" } else { "" })).collect();
                info.name = format!("impl {}", names.join(" impl "));
            }
            for (bound, marked) in &generic.bounds {
                self.native_bound(&mut info, &function.scope, bound);
                match self.trait_named(&function.scope, bound.split('<').next().unwrap_or(bound)) {
                    Some(full) => {
                        let marked_parts = self.marked_leaves(&full);
                        for leaf in self.leaf_bounds(&full) {
                            if !info.bounds.iter().any(|(have, _)| *have == leaf) {
                                let mark = *marked || marked_parts.contains(&leaf);
                                info.bounds.push((leaf, mark));
                            }
                        }
                    }
                    None => return Err(self.not_a_bound(bound, &function.scope, generic.line)),
                }
            }
            // `Comparable` brings `==` too, and `Copy` brings `clone()`.
            info.eq |= info.ord;
            info.clone |= info.copy;
            let id = self.types.params.len();
            self.types.params.push(info);
            found.insert(generic.name.clone(), self.types.con(Head::Param(id), Vec::new()));
        }
        let ids: Vec<usize> = function.generics.iter().filter_map(|generic| match self.types.parts(found[&generic.name]) { Some((Head::Param(id), _)) => Some(id), _ => None }).collect();
        // A bound of a method may name a type argument of its class: `fn get<H impl Holder<T>>` in `class Box<T>`.
        let class_id = self.type_around(&function.scope, &self.struct_ids);
        let class_names: HashMap<String, Ty> = match class_id {
            Some(id) => self.types.structs[id].params.clone().into_iter().map(|param| (self.types.params[param].name.clone(), self.types.con(Head::Param(param), Vec::new()))).collect(),
            None => HashMap::new(),
        };
        self.type_params.push(class_names);
        let done = self.iterator_bounds(&function.generics, &ids, &function.scope).and_then(|_| self.bound_arguments(&function.generics, &ids, &function.scope));
        self.type_params.pop();
        done?;
        Ok(found)
    }

    /// The type arguments of `class Stack<T>`, `struct Pair<A, B>` or `union Maybe<T>` (step Gb). The library
    /// bounds are set here; the traits of the program after they are known, in `generic_type_bounds`.
    pub(super) fn type_params_of(&mut self, generics: &[Generic]) -> Vec<usize> {
        let mut ids = Vec::new();
        for generic in generics {
            let mut info = ParamInfo { name: generic.name.clone(), rust: param_name(&generic.name), of_std: crate::mode::std_line(generic.line), ..Default::default() };
            if let Some(ty) = &generic.const_ty {
                match Prim::from_name(ty) {
                    Some(prim) if prim.is_int() => info.const_ty = Some(prim),
                    _ => {
                        let message = format!("`const {}: {ty}` must have a whole number type, such as `i64` or `usize`", generic.name);
                        self.errors.push(Error::new(generic.line, "type-mismatch", message));
                        info.const_ty = Some(Prim::I64);
                    }
                }
            }
            for (bound, _) in &generic.bounds {
                self.native_bound(&mut info, &[], bound);
            }
            info.eq |= info.ord;
            info.clone |= info.copy;
            ids.push(self.types.params.len());
            self.types.params.push(info);
        }
        if let Err(error) = self.iterator_bounds(generics, &ids, &[]) {
            self.errors.push(error);
        }
        ids
    }

    /// The type arguments of a function from a block `Matrix<T impl Ring, ...> impl Sub { ... }`: a copy of each argument of the
    /// class that has the bounds of the block too. A call needs them, and `rustc` gets them in the header (step N6).
    pub(super) fn widen_params(&mut self, function: &Function, in_class: bool, class_params: Vec<usize>) -> Result<Vec<usize>> {
        if !in_class {
            let message = format!("`{}` is in a block for a class, but there is no such class", function.scope.join("."));
            return Err(Error::new(function.line, "unknown-name", message));
        }
        self.widen_generics(&function.cond, &function.scope, function.line, class_params)
    }

    /// The type arguments of a block `Matrix<T impl Ring, ...> { ... }`, as copies of the ones of the class with the bounds
    /// of the block added. `scope` is the place inside the class.
    pub(super) fn widen_generics(&mut self, cond: &[Generic], scope: &[String], line: usize, class_params: Vec<usize>) -> Result<Vec<usize>> {
        let same = cond.len() == class_params.len()
            && cond.iter().zip(&class_params).all(|(generic, id)| generic.name == self.types.params[*id].name && generic.const_ty.is_some() == self.types.params[*id].const_ty.is_some());
        if !same {
            let message = "this block must list the type arguments of the class, with the same names";
            return Err(Error::new(line, "wrong-argument-count", message));
        }
        let mut out = Vec::new();
        for (generic, id) in cond.iter().zip(&class_params) {
            if generic.bounds.is_empty() {
                out.push(*id);
                continue;
            }
            let mut info = self.types.params[*id].clone();
            for (bound, marked) in &generic.bounds {
                self.native_bound(&mut info, scope, bound);
                match self.trait_named(scope, bound.split('<').next().unwrap_or(bound)) {
                    Some(full) => {
                        let marked_parts = self.marked_leaves(&full);
                        for leaf in self.leaf_bounds(&full) {
                            if !info.bounds.iter().any(|(have, _)| *have == leaf) {
                                { let mark = *marked || marked_parts.contains(&leaf); info.bounds.push((leaf, mark)); }
                            }
                        }
                    }
                    None => return Err(self.not_a_bound(bound, scope, generic.line)),
                }
            }
            info.eq |= info.ord;
            info.clone |= info.copy;
            info.widened_from = Some(*id);
            out.push(self.types.params.len());
            self.types.params.push(info);
        }
        self.iterator_bounds(cond, &out, scope)?;
        self.bound_arguments(cond, &out, scope)?;
        Ok(out)
    }

    /// The traits of the program as bounds of the type arguments of classes, `struct`s and unions.
    pub(super) fn generic_type_bounds(&mut self, program: &Program) {
        let mut all: Vec<(Vec<String>, Vec<Generic>, Vec<usize>)> = Vec::new();
        for decl in &program.structs {
            if let Some(id) = self.struct_ids.get(&decl.name) {
                all.push((decl.scope.clone(), decl.generics.clone(), self.types.structs[*id].params.clone()));
            }
        }
        for decl in &program.unions {
            if let Some(id) = self.union_ids.get(&decl.name) {
                all.push((decl.scope.clone(), decl.generics.clone(), self.types.unions[*id].params.clone()));
            }
        }
        for (scope, generics, ids) in all {
            for (generic, id) in generics.iter().zip(ids.iter().copied()) {
                for (bound, marked) in &generic.bounds {
                    // A trait of the program may build on one that Rust supplies: now that all traits are known.
                    let mut info = self.types.params[id].clone();
                    self.native_bound(&mut info, &scope, bound);
                    self.types.params[id] = info;
                    match self.trait_named(&scope, bound.split('<').next().unwrap_or(bound)) {
                        Some(full) => {
                            let marked_parts = self.marked_leaves(&full);
                            for leaf in self.leaf_bounds(&full) {
                                if !self.types.params[id].bounds.iter().any(|(have, _)| *have == leaf) {
                                    { let mark = *marked || marked_parts.contains(&leaf); self.types.params[id].bounds.push((leaf, mark)); }
                                }
                            }
                        }
                        None => {
                            let error = self.not_a_bound(bound, &scope, generic.line);
                            self.errors.push(error);
                        }
                    }
                }
            }
            let outer = std::mem::replace(&mut self.scope, scope.clone());
            if let Err(error) = self.bound_arguments(&generics, &ids, &scope) {
                self.errors.push(error);
            }
            self.scope = outer;
        }
    }

    /// The type arguments of the bounds that are traits with type arguments: `H impl Holder<Vec<T>>`. They are read when all the
    /// type arguments have a name, so one bound can name another type argument (step GB1).
    pub(super) fn bound_arguments(&mut self, generics: &[Generic], ids: &[usize], scope: &[String]) -> Result<()> {
        if !generics.iter().any(|generic| !generic.bounds.is_empty()) {
            return Ok(());
        }
        let names: HashMap<String, Ty> = generics.iter().zip(ids).map(|(generic, id)| (generic.name.clone(), self.types.con(Head::Param(*id), Vec::new()))).collect();
        self.type_params.push(names);
        let mut result = Ok(());
        'all: for (generic, id) in generics.iter().zip(ids) {
            for (bound, marked) in &generic.bounds {
                let base = bound.split('<').next().unwrap_or(bound);
                let Some(full) = self.trait_named(scope, base) else { continue };
                // The items of a lazy list are read before (`iterator_bounds`).
                if self.gives_items(scope, bound) {
                    continue;
                }
                if self.native_gives(scope, bound).is_some_and(crate::native::header_only) {
                    result = Err(Error::not_supported(generic.line, &format!("`{base}` as a bound (it goes in the header of a class) is")));
                    break 'all;
                }
                let asked = self.trait_decls[&full].params.len();
                let given = self.trait_args.get(bound).cloned().unwrap_or_default();
                if asked != given.len() {
                    let message = format!("`{base}` takes {asked} type arguments, but got {}", given.len());
                    result = Err(Error::new(generic.line, "wrong-argument-count", message));
                    break 'all;
                }
                if asked == 0 {
                    if !self.trait_decls[&full].native {
                        if let Err(error) = self.family_bound_args(*id, &full, &[], *marked) {
                            result = Err(error);
                            break 'all;
                        }
                    }
                    continue;
                }
                // A trait that Rust supplies keeps its type argument under the key that `src/native.rs` gives it. The calls that
                // Rust supplies with it (`x^`, `x as T`) ask for that key.
                let native = self.trait_decls[&full].native.then(|| crate::native::trait_key(full.rsplit('.').next().unwrap_or(&full))).flatten();
                let once = native.is_some_and(crate::native::key_once);
                let full = native.map(str::to_string).unwrap_or(full);
                if once && self.types.params[*id].bound_args.iter().any(|(have, _)| *have == full) {
                    result = Err(Error::not_supported(generic.line, &format!("`{base}` twice in the bounds of one type argument is")));
                    break 'all;
                }
                // The same trait twice asks for two versions, which must differ (Plan D7).
                if generic.bounds.iter().filter(|(other, _)| other == bound).count() > 1 {
                    result = Err(Error::new(generic.line, "overlap", format!("`{bound}` stands twice in the bounds of `{}`", generic.name)));
                    break 'all;
                }
                if native.is_none() {
                    if let Err(error) = self.structure_asks(&full, &given, generic.line) {
                        result = Err(error);
                        break 'all;
                    }
                }
                let mut args = Vec::new();
                for arg in &given {
                    match self.resolve_type(arg) {
                        Ok(ty) => args.push(ty),
                        Err(error) => {
                            result = Err(error);
                            break 'all;
                        }
                    }
                }
                // The conversion to a text is the "can be shown" flag (`native_bound`): `print` and `f"{x}"` ask for it, and
                // every type has it. So it is no conversion that `x as T` looks up.
                if native == Some("#As") && args.len() == 1 && self.kind(args[0]) == K::Str {
                    continue;
                }
                // The traits under it that take type arguments: `H impl NamedHolder<i32>` has `Holder<i32>` too.
                let under = if native.is_none() { Some(full.clone()) } else { None };
                self.add_bound_args(*id, full, args, *marked);
                if let Some(full) = under {
                    if let Err(error) = self.family_bound_args(*id, &full, &given, *marked) {
                        result = Err(error);
                        break 'all;
                    }
                }
            }
        }
        self.type_params.pop();
        result
    }

    /// `syn VecSpace<F> = impl Module<F impl Field>;`: the types given to a structure, here or through another one, have what it
    /// asks for. The types of the program get their traits later, so the questions are kept (`structure_answers`).
    fn structure_asks(&mut self, full: &str, given: &[crate::ast::TypeName], line: usize) -> Result<()> {
        let mut all = self.family_given(full, given);
        all.push((full.to_string(), given.to_vec()));
        for (member, args) in all {
            let decl = self.trait_decls[&member].clone();
            for (param, bound, marked) in &decl.param_bounds {
                let Some(asked) = self.trait_named(&decl.scope, bound) else {
                    return Err(self.not_a_trait(bound, &decl.scope, decl.line));
                };
                let Some(at) = decl.params.iter().position(|name| name == param) else { continue };
                let ty = self.resolve_type(&args[at])?;
                self.structure_questions.push((ty, asked, *marked, member.clone(), line));
            }
        }
        Ok(())
    }

    /// Answers what `structure_asks` kept, when every type has its traits.
    fn structure_answers(&mut self) {
        for (ty, asked, marked, structure, line) in std::mem::take(&mut self.structure_questions) {
            let has = self.traits_of(ty);
            for part in self.leaf_bounds(&asked) {
                let short = |name: &str| name.rsplit('.').next().unwrap_or(name).to_string();
                let message = match has.iter().find(|(name, _)| *name == part) {
                    Some((_, true)) if !marked && self.trait_sigs[&part].methods.iter().any(|method| method.panics) => format!("may panic in `{}`", short(&part)),
                    Some(_) => continue,
                    None => format!("does not have `{}`", short(&part)),
                };
                let message = format!("{} {message}, which `{}` asks for (`{}`)", self.types.describe(ty), short(&structure), short(&asked));
                self.errors.push(Error::new(line, "missing-trait", message));
                break;
            }
        }
    }

    /// The traits under a bound that take type arguments: `H impl NamedHolder<i32>` has `Holder<i32>` too, and so has
    /// `H impl IntHolder` with `trait IntHolder impl Holder<i32>`.
    fn family_bound_args(&mut self, id: usize, full: &str, given: &[crate::ast::TypeName], marked: bool) -> Result<()> {
        let parts = self.marked_leaves(full);
        for (member, written) in self.family_given(full, given) {
            let mut tys = Vec::new();
            for arg in &written {
                tys.push(self.resolve_type(arg)?);
            }
            let marked = marked || parts.contains(&member);
            self.add_bound_args(id, member, tys, marked);
        }
        Ok(())
    }

    /// One more set of type arguments in the bounds of a type argument, with the `!` of its bound.
    fn add_bound_args(&mut self, id: usize, name: String, args: Vec<Ty>, marked: bool) {
        let set = (name, args);
        if !self.has_set(&self.types.params[id].bound_args, &set.0, &set.1) {
            self.types.params[id].bound_args.push(set.clone());
        }
        if marked && !self.has_set(&self.types.params[id].marked_args, &set.0, &set.1) {
            self.types.params[id].marked_args.push(set);
        }
    }

    fn has_set(&self, list: &[(String, Vec<Ty>)], name: &str, args: &[Ty]) -> bool {
        list.iter().any(|(have, tys)| have == name && tys.len() == args.len() && tys.iter().zip(args).all(|(a, b)| self.same_type(*a, *b)))
    }

    /// The type arguments that a type gives to one of its traits: a class says them in its header, a type argument in its bound.
    pub(super) fn trait_args_of(&mut self, ty: Ty, trait_name: &str) -> Option<Vec<Ty>> {
        // `Unwrap<T>`: what the good case holds (spec section 5). A borrow of such a value does not have it.
        if trait_name == "#Unwrap" {
            return match self.types.parts(ty) {
                Some((Head::Optional | Head::Result, parts)) => Some(vec![parts[0]]),
                Some((Head::Union(id), _)) => {
                    let good = self.types.unions[id].good?;
                    Some(vec![self.types.case_fields(ty, good).first()?.1])
                }
                Some((Head::Param(id), _)) => self.types.params[id].bound_args.iter().find(|(name, _)| name == trait_name).map(|(_, args)| args.clone()),
                _ => None,
            };
        }
        // `Span<T>`: a range, and `T` is the type of its ends. `..` has no ends, so it fits every `T`.
        if trait_name == "#Span" {
            return match self.types.parts(ty) {
                Some((Head::Range | Head::RangeFrom | Head::RangeTo, parts)) => Some(parts),
                Some((Head::RangeFull, _)) => Some(vec![self.types.new_var(Kind::Any)]),
                Some((Head::Param(id), _)) => self.types.params[id].bound_args.iter().find(|(name, _)| name == trait_name).map(|(_, args)| args.clone()),
                _ => None,
            };
        }
        // `As<T>` and `Cast<T>` are asked about one target at a time (`has_conversion`). The others can stand on a type more
        // than once (`trait_args_all`).
        None
    }

    /// Every set of type arguments that a type gives to a trait of the program or of std, with its `!`: `i32` and `str` for
    /// `Eats` of `class Cat impl Eats<i32>, Eats<str>` (Plan D7).
    pub(super) fn trait_args_all(&mut self, ty: Ty, trait_name: &str) -> Vec<(Vec<Ty>, bool)> {
        let ty = self.peel(ty).0;
        // A type with a declaration of its own gave them in its header or in a block.
        if let Some((owner, params, args)) = self.trait_owner(ty) {
            let Some(all) = self.trait_given.get(&(owner.clone(), trait_name.to_string())).cloned() else { return self.sets_of_cases(ty, trait_name) };
            let mut found: Vec<(Vec<Ty>, bool)> = Vec::new();
            for given in all {
                let holds = given.block.is_none_or(|block| self.cond_traits.iter().any(|cond| cond.id == block && cond.class == owner && cond.name == trait_name && self.block_holds(cond, ty, &args)));
                if given.tys.is_empty() || !holds {
                    continue;
                }
                // A built-in type has no type arguments of its own: its block named them.
                let params = if params.is_empty() { given.params } else { params.clone() };
                let map: HashMap<usize, Ty> = params.into_iter().zip(args.iter().copied()).collect();
                let tys: Vec<Ty> = given.tys.into_iter().map(|arg| self.subst(arg, &map)).collect();
                if !found.iter().any(|(have, _)| have.iter().zip(&tys).all(|(a, b)| self.same_type(*a, *b))) {
                    found.push((tys, given.marked));
                }
            }
            return found;
        }
        let of_param = |this: &Self, id: usize| -> Vec<(Vec<Ty>, bool)> {
            let info = &this.types.params[id];
            info.bound_args.iter().filter(|(name, _)| name == trait_name).map(|(_, args)| (args.clone(), this.has_set(&info.marked_args, trait_name, args))).collect()
        };
        let marked = matches!(self.types.parts(ty), Some((Head::AnyTrait(_, true), _))) || self.traits_of(ty).iter().any(|(name, marked)| name == trait_name && *marked);
        match self.types.parts(ty) {
            Some((Head::Param(id), _)) => of_param(self, id),
            // `any Holder<i32>` carries them.
            Some((Head::AnyTrait(index, _), args)) if self.types.traits[index].rust == trait_rust(trait_name) => vec![(args, marked)],
            // A trait under the one that `any` names: `any NamedHolder<i32>` has `Holder<i32>`. `Self` of the trait knows them.
            Some((Head::AnyTrait(index, _), args)) => {
                let rust = self.types.traits[index].rust.clone();
                let Some(sig) = self.trait_sigs.iter().find(|(name, _)| trait_rust(name) == rust).map(|(_, sig)| sig.clone()) else { return Vec::new() };
                let map: HashMap<usize, Ty> = sig.params.iter().copied().zip(args).collect();
                of_param(self, sig.self_param).into_iter().map(|(under, _)| (under.into_iter().map(|ty| self.subst(ty, &map)).collect(), marked)).collect()
            }
            _ => Vec::new(),
        }
    }

    /// Does the block with this condition hold for a type with these type arguments?
    /// Is this the type that a block names? A number without a type yet is an `i32` or an `f64`.
    pub(super) fn is_or_will_be(&self, ty: Ty, is: Ty) -> bool {
        match (self.types.parts(ty), self.types.parts(is)) {
            (Some((a, xs)), Some((b, ys))) if !xs.is_empty() => a == b && xs.len() == ys.len() && xs.iter().zip(&ys).all(|(x, y)| self.is_or_will_be(*x, *y)),
            _ if matches!(self.types.resolved(ty), Ty::Prim(_)) => self.same_type(ty, is),
            _ if self.kind(ty) == K::Int => self.types.resolved(is) == Ty::Prim(Prim::I32),
            _ if self.kind(ty) == K::Float => self.types.resolved(is) == Ty::Prim(Prim::F64),
            _ => self.same_type(ty, is),
        }
    }

    fn block_holds(&self, cond: &CondTrait, ty: Ty, args: &[Ty]) -> bool {
        let fixed = matches!(self.types.parts(ty), Some((Head::Array(_), _)));
        let map: HashMap<usize, Ty> = cond.params.iter().copied().zip(args.iter().copied()).collect();
        !(fixed && cond.needs_vec) && cond.params.iter().zip(args).all(|(param, arg)| match self.types.params[*param].is {
            Some(is) => self.is_or_will_be(*arg, is),
            None => self.cond_holds(*arg, *param, &map),
        })
    }

    /// Which of these sets can be the one that is asked for? Nothing is decided here.
    pub(super) fn sets_that_fit(&mut self, wanted: &[Ty], all: &[(Vec<Ty>, bool)]) -> Vec<usize> {
        // The same types, before the ones that would only fit.
        if let Some(exact) = all.iter().position(|(have, _)| have.len() == wanted.len() && have.iter().zip(wanted).all(|(a, b)| self.same_type(*a, *b))) {
            return vec![exact];
        }
        (0..all.len()).filter(|at| {
            let snapshot = self.snapshot();
            let fits = all[*at].0.len() == wanted.len() && wanted.iter().zip(&all[*at].0).all(|(want, have)| self.unify(*want, *have, 0, "the type arguments of the bound").is_ok());
            self.restore(snapshot);
            fits
        }).collect()
    }

    /// A call has filled a type argument whose bound has type arguments: the type arguments of the bound are those of the type
    /// that came in. This runs as soon as the type is known, so `T` of `H impl Holder<T>` is known for the rest of the call.
    pub(super) fn settle_bounds(&mut self) {
        for at in 0..self.bound_vars.len() {
            let (var, name, wanted) = self.bound_vars[at].clone();
            // Not known yet. A number or a text is known: it is the built-in type that took the trait in a block.
            if self.types.parts(self.peel(var).0).is_none() && self.trait_owner(var).is_none() {
                continue;
            }
            // Everything is known already, so there is nothing left to fill.
            if self.is_closed(var) && wanted.iter().all(|want| self.is_closed(*want)) {
                continue;
            }
            let found = match self.trait_args_of(var, &name) {
                Some(found) => found,
                None => {
                    let mut all = self.trait_args_all(var, &name);
                    // With the trait twice, only the one that still fits says something.
                    if all.len() > 1 {
                        let fits = self.sets_that_fit(&wanted, &all);
                        let [only] = fits.as_slice() else { continue };
                        all = vec![all[*only].clone()];
                    }
                    let Some((found, _)) = all.pop() else { continue };
                    found
                }
            };
            for (want, have) in wanted.iter().zip(found) {
                if self.same_type(*want, have) {
                    continue;
                }
                let snapshot = self.snapshot();
                if self.unify(*want, have, 0, "the type arguments of the bound").is_err() {
                    self.restore(snapshot);
                }
            }
        }
    }

    /// `Check::Bound` for a bound with type arguments: the type has the trait with the same type arguments. Gives whether one
    /// of those has a `!` that its bound does not have.
    fn bound_args_fit(&mut self, ty: Ty, bound: &str, info: &ParamInfo, line: usize) -> Result<bool> {
        let own: Vec<Vec<Ty>> = info.bound_args.iter().filter(|(name, _)| name == bound).map(|(_, args)| args.clone()).collect();
        // The ones of the call, with its own type arguments filled in: the last ones noted for this type.
        let mut asked: Vec<Vec<Ty>> = self.bound_vars.iter().rev().filter(|(var, name, _)| *var == ty && name == bound).take(own.len()).map(|(_, _, args)| args.clone()).collect();
        asked.reverse();
        let asked = if asked.len() == own.len() { asked } else { own.clone() };
        let found = match self.trait_args_of(ty, bound) {
            Some(found) => vec![(found, false)],
            None => self.trait_args_all(ty, bound),
        };
        if found.is_empty() {
            return Ok(false);
        }
        let short = bound.rsplit('.').next().unwrap_or(bound).trim_start_matches('#').to_string();
        let text = |this: &Self, args: &[Ty]| format!("`{short}<{}>`", args.iter().map(|arg| this.types.type_text(*arg)).collect::<Vec<_>>().join(", "));
        let mut marked = false;
        for (wanted, bound_set) in asked.into_iter().zip(&own) {
            let mut fits = self.sets_that_fit(&wanted, &found);
            // `Pet(1)` has `Eats<T>` and `Eats<i32>`: a number that nothing else decides is an `i32`, and then they are one.
            if fits.len() > 1 {
                let settled: Vec<Ty> = wanted.iter().map(|ty| self.settled_type(*ty)).collect();
                let same = |this: &mut Self, at: usize| found[at].0.iter().zip(&settled).all(|(have, want)| { let have = this.settled_type(*have); this.same_type(have, *want) });
                if let Some(at) = fits.iter().copied().find(|at| same(self, *at)) {
                    fits = vec![at];
                }
            }
            match fits.as_slice() {
                [at] => {
                    for (want, have) in wanted.iter().zip(&found[*at].0) {
                        self.unify(*want, *have, line, "the type arguments of the bound")?;
                    }
                    marked |= found[*at].1 && !self.has_set(&info.marked_args, bound, bound_set);
                }
                [] => {
                    let has: Vec<String> = found.iter().map(|(args, _)| text(self, args)).collect();
                    let message = format!("{} has {}, but `{}` asks for {}", self.types.describe(ty), has.join(" and "), info.name, text(self, &wanted));
                    return Err(Error::new(line, "missing-trait", message));
                }
                _ => {
                    let has: Vec<String> = fits.iter().map(|at| text(self, &found[*at].0)).collect();
                    let message = format!("{} has {}, and nothing here says which one `{}` is", self.types.describe(ty), has.join(" and "), info.name);
                    return Err(Error::new(line, "ambiguous", message));
                }
            }
        }
        Ok(marked)
    }

    /// The traits that a structure lists with a `!`, as `Euclidean` lists `Rem!` (section 6: a list keeps the marks of its parts).
    pub(super) fn marked_leaves(&self, full: &str) -> Vec<String> {
        let mut found = Vec::new();
        let mut seen = vec![full.to_string()];
        let mut at = 0;
        while at < seen.len() {
            let name = seen[at].clone();
            at += 1;
            let Some(decl) = self.trait_decls.get(&name) else { continue };
            if !decl.structure {
                continue;
            }
            for parent in &decl.parents {
                let Some(part) = self.parent_named(&decl.scope, parent) else { continue };
                if decl.marked_parents.contains(parent) {
                    found.extend(self.leaf_bounds(&part));
                }
                if !seen.contains(&part) {
                    seen.push(part);
                }
            }
        }
        found
    }

    /// A structure (`syn AddMonoid = impl Add, Zero;`) as the traits it is made of; any other trait as itself.
    /// A structure is only a name for a list, so a bound `T impl AddMonoid` asks for each trait of the list.
    pub(super) fn leaf_bounds(&self, full: &str) -> Vec<String> {
        let mut seen = vec![full.to_string()];
        let mut leaves = Vec::new();
        let mut at = 0;
        while at < seen.len() {
            let name = seen[at].clone();
            at += 1;
            let Some(decl) = self.trait_decls.get(&name) else { continue };
            // A trait that Rust supplies is no bound of its own: it sets what the type argument can do (`native_flags`).
            if decl.native {
                continue;
            }
            if !decl.structure {
                leaves.push(name);
                continue;
            }
            for parent in &decl.parents {
                if let Some(found) = self.parent_named(&decl.scope, parent) {
                    if !seen.contains(&found) {
                        seen.push(found);
                    }
                }
            }
        }
        leaves
    }

    /// The structures of the program are made of traits that exist, and never of themselves (section 5, "Algebra").
    pub(super) fn structure_checks(&mut self) {
        let mut structures: Vec<(usize, String)> = self.trait_decls.iter().filter(|(_, decl)| decl.structure).map(|(name, decl)| (decl.line, name.clone())).collect();
        structures.sort();
        let mut broken = HashSet::new();
        for (line, name) in &structures {
            let decl = self.trait_decls[name].clone();
            for parent in &decl.parents {
                if self.parent_named(&decl.scope, parent).is_none() {
                    let error = self.not_a_trait(parent, &decl.scope, *line);
                    self.errors.push(error);
                    broken.insert(name.clone());
                }
            }
        }
        let mut reported = HashSet::new();
        for (line, name) in &structures {
            if broken.contains(name) || reported.contains(name) {
                continue;
            }
            // Walk down from this structure: coming back to it is a loop.
            let mut seen: Vec<String> = Vec::new();
            let mut stack = vec![name.clone()];
            let mut cyclic = false;
            while let Some(next) = stack.pop() {
                let Some(decl) = self.trait_decls.get(&next) else { continue };
                if !decl.structure {
                    continue;
                }
                for parent in &decl.parents {
                    let Some(found) = self.parent_named(&decl.scope, parent) else { continue };
                    if found == *name {
                        cyclic = true;
                    } else if !seen.contains(&found) {
                        seen.push(found.clone());
                        stack.push(found);
                    }
                }
            }
            if cyclic {
                let message = format!("`{}` is made of itself, through the structures after `impl`", name.rsplit('.').next().unwrap_or(name));
                self.errors.push(Error::new(*line, "circular-syn", message));
                reported.insert(name.clone());
                reported.extend(seen);
            }
        }
    }

    /// The names of type arguments, to find them in a header or a body.
    pub(super) fn params_map(&mut self, ids: &[usize]) -> HashMap<String, Ty> {
        ids.iter().map(|id| (self.types.params[*id].name.clone(), self.types.con(Head::Param(*id), Vec::new()))).collect()
    }

    /// A fresh type for each type argument of a type that is built here, with its bounds checked at the end.
    pub(super) fn fresh_args(&mut self, params: &[usize], line: usize) -> Vec<Ty> {
        let mut args = Vec::new();
        for id in params {
            let fresh = self.unknown(line);
            self.checks.push(Check::Bound { ty: fresh, param: *id, line });
            args.push(fresh);
        }
        self.numbers_later(params, &args, line);
        let map: HashMap<usize, Ty> = params.iter().copied().zip(args.iter().copied()).collect();
        for id in params {
            if let Some(item) = self.types.params[*id].iter_item {
                let item = self.subst(item, &map);
                self.iter_vars.push((map[id], item));
            }
            for (name, bound_args) in self.types.params[*id].bound_args.clone() {
                let bound_args = bound_args.into_iter().map(|arg| self.subst(arg, &map)).collect();
                self.bound_vars.push((map[id], name, bound_args));
            }
        }
        args
    }

    /// The type arguments written after a name: `Stack<i32>`. Inside the class itself, a bare `Stack` is
    /// `Stack<T>` with its own `T`.
    pub(super) fn type_args_for(&mut self, name: &TypeName, params: &[usize]) -> Result<Vec<Ty>> {
        if name.args.len() == params.len() {
            let mut out = Vec::new();
            for (arg, id) in name.args.iter().zip(params) {
                out.push(self.type_argument(arg, *id)?);
            }
            self.numbers_given(params, &out, name.line, true);
            return Ok(out);
        }
        if name.args.is_empty() {
            let own: Vec<Ty> = params.iter().map(|id| self.types.con(Head::Param(*id), Vec::new())).collect();
            // The copy of an argument with more bounds (a function of a conditional block) stands for it (step N6).
            let seen = |this: &Self, id: usize| this.type_params.iter().rev().find_map(|map| map.values().copied().find(|ty| matches!(this.types.parts(*ty), Some((Head::Param(other), _)) if other == id || this.types.params[other].widened_from == Some(id))));
            let found: Vec<Option<Ty>> = params.iter().map(|id| seen(self, *id)).collect();
            if found.iter().all(Option::is_some) {
                if found.iter().zip(&own).all(|(found, own)| *found == Some(*own)) {
                    return Ok(own);
                }
                return Ok(found.into_iter().flatten().collect());
            }
        }
        let message = if params.is_empty() {
            format!("`{}` takes no type arguments", name.name)
        } else {
            format!("`{}` takes {} type argument{}, as in `{}<...>`", name.name, params.len(), if params.len() == 1 { "" } else { "s" }, name.name)
        };
        Err(Error::new(name.line, "wrong-argument-count", message))
    }

    /// One type argument, or the number of a `const` argument: `Mod<7>` (spec section 6).
    fn type_argument(&mut self, arg: &TypeName, param: usize) -> Result<Ty> {
        let const_ty = self.types.params[param].const_ty;
        let number = arg.name.strip_prefix("#const:");
        match (const_ty, number) {
            (Some(_), Some(text)) => {
                self.const_argument(text.parse().unwrap_or(i128::MAX), param, arg.line)
            }
            (Some(prim), None) => {
                // `Mod<N>`: a constant by its name. A type argument with that name is nearer.
                let word = arg.name.split('.').next().unwrap_or(&arg.name);
                let around = self.type_params.iter().any(|map| map.contains_key(word));
                if !around && !arg.borrowed && arg.args.is_empty() && !self.declared_type(&self.full_of(&arg.name)) && Prim::from_name(&arg.name).is_none() {
                    let value = self.const_called(&arg.name, prim, arg.line)?;
                    return self.const_argument(value, param, arg.line);
                }
                // Inside the class, `Mod<n>` gives the number on to another type.
                let ty = self.resolve_type(arg)?;
                if matches!(self.types.parts(ty), Some((Head::Param(id), _)) if self.types.params[id].const_ty.is_some()) {
                    return Ok(ty);
                }
                let message = format!("`{}` is a number (`const`), but this is {}", self.types.params[param].name, self.types.describe(ty));
                Err(Error::new(arg.line, "type-mismatch", message))
            }
            (None, Some(text)) => {
                let message = format!("`{}` is a type argument, but {text} is a number", self.types.params[param].name);
                Err(Error::new(arg.line, "type-mismatch", message))
            }
            (None, None) => self.resolve_type(arg),
        }
    }

    /// What a call writes between `<` and `>`: a type, or a number for a `const N`, also by the name of a constant.
    pub(super) fn written_argument(&mut self, arg: &TypeName) -> Result<Ty> {
        let number = match arg.name.strip_prefix("#const:") {
            Some(text) => text.parse().unwrap_or(i128::MAX),
            None => {
                let word = arg.name.split('.').next().unwrap_or(&arg.name);
                let constant = !arg.borrowed && arg.args.is_empty() && !self.type_params.iter().any(|map| map.contains_key(word)) && !self.declared_type(&self.full_of(&arg.name)) && Prim::from_name(&arg.name).is_none()
                    && (self.const_at(&arg.name).is_some() || self.const_index.contains_key(arg.name.strip_prefix("glob.").unwrap_or(&arg.name)));
                if !constant {
                    return self.resolve_type(arg);
                }
                self.const_called(&arg.name, Prim::I64, arg.line)?
            }
        };
        match i64::try_from(number) {
            Ok(number) => Ok(self.types.con(Head::ConstArg(number), Vec::new())),
            Err(_) => Err(Error::new(arg.line, "literal-too-big", format!("{number} is too big for a `const` argument"))),
        }
    }

    /// The written types, by the places of `asks`. The numbers of `const` arguments may be left out: the other arguments tell them.
    pub(super) fn given_places(&self, sig: &Sig, types: &[Ty]) -> Option<Vec<Option<Ty>>> {
        if types.len() == sig.asks.len() {
            return Some(types.iter().copied().map(Some).collect());
        }
        let mut left = types.iter().copied();
        let found: Vec<Option<Ty>> = sig.asks.iter().map(|id| if self.types.params[*id].fn_const { None } else { left.next() }).collect();
        (left.next().is_none() && found.iter().flatten().count() == types.len() && sig.asks.iter().filter(|id| !self.types.params[**id].fn_const).count() == types.len()).then_some(found)
    }

    /// A number for each `const`, and a type for each of the others.
    pub(super) fn given_kinds(&mut self, sig: &Sig, given: &[Option<Ty>], line: usize) -> Result<()> {
        for (id, ty) in sig.asks.iter().zip(given).filter_map(|(id, ty)| Some((*id, (*ty)?))) {
            let info = &self.types.params[id];
            match (info.fn_const, self.types.parts(ty)) {
                (true, Some((Head::ConstArg(number), _))) => {
                    self.const_argument(number as i128, id, line)?;
                }
                (true, Some((Head::Param(other), _))) if self.types.params[other].const_ty.is_some() => {}
                (true, _) => return Err(Error::new(line, "type-mismatch", format!("`{}` is a number (`const`), but this is {}", info.name, self.types.describe(ty)))),
                (false, Some((Head::ConstArg(number), _))) => return Err(Error::new(line, "type-mismatch", format!("`{}` is a type argument, but {number} is a number", info.name))),
                (false, _) => {}
            }
        }
        Ok(())
    }

    /// A number that is given for a `const` argument.
    fn const_argument(&mut self, value: i128, param: usize, line: usize) -> Result<Ty> {
        let info = &self.types.params[param];
        let prim = info.const_ty.unwrap_or(Prim::I64);
        let (low, high) = prim.range();
        if value < low || value > high || value > i64::MAX as i128 {
            let message = format!("{value} does not fit in `{}`, the type of `{}`", prim.name(), info.name);
            return Err(Error::new(line, "literal-too-big", message));
        }
        Ok(self.types.con(Head::ConstArg(value as i64), Vec::new()))
    }

    /// `Num(5)` where `syn Num = Mod<7>;`: a call of the class with the type that the alias gives.
    /// `Num.zero()` and `Num.MAX` are a function and a constant of that class in the same way.
    pub(super) fn alias_call(&mut self, expr: &mut Expr) {
        if let ExprKind::Method { target: root, .. } | ExprKind::Dot(root, _) = &mut expr.kind {
            let Some(name) = Self::front_name(root) else { return };
            if name.starts_with("glob.") || self.lookup(name).is_some() || self.const_at(name).is_some() || self.struct_named(name).is_some() {
                return;
            }
            let Some((target, _)) = self.type_alias(name) else { return };
            if target.borrowed || target.args.is_empty() || self.struct_named(&target.name).is_none() {
                return;
            }
            name.clone_from(&target.name);
            let line = expr.line;
            let inner = std::mem::replace(expr, Expr::new(ExprKind::Unit, line));
            expr.kind = ExprKind::Typed(Box::new(inner), target, Vec::new());
            return;
        }
        let ExprKind::Call { name, .. } = &expr.kind else { return };
        let nearest = self.full_of(name);
        if self.fns.contains_key(&nearest) || self.versions.contains_key(&nearest) {
            return;
        }
        let Some((target, _)) = self.type_alias(name) else { return };
        if target.borrowed || target.args.is_empty() || self.struct_named(&target.name).is_none() {
            return;
        }
        let line = expr.line;
        let ExprKind::Call { marked, args, opens, .. } = std::mem::replace(&mut expr.kind, ExprKind::Unit) else { unreachable!() };
        let call = Expr::new(ExprKind::Call { name: target.name.clone(), marked, args, opens, fills: Vec::new() }, line);
        expr.kind = ExprKind::Typed(Box::new(call), target, Vec::new());
    }

    /// The `a` of `a.b.c`, when there is nothing but names.
    fn front_name(expr: &mut Expr) -> Option<&mut String> {
        match &mut expr.kind {
            ExprKind::Dot(inner, _) => Self::front_name(inner),
            ExprKind::Name(name) => Some(name),
            _ => None,
        }
    }

    /// The `n` of `class Mod<const n: i64>` as a value inside the class.
    pub(super) fn const_param_expr(&mut self, expr: &mut Expr) -> Option<Ty> {
        let ExprKind::Name(name) = &expr.kind else { return None };
        if self.lookup(name).is_some() {
            return None;
        }
        let ty = self.type_params.iter().rev().find_map(|map| map.get(name).copied())?;
        let Some((Head::Param(id), _)) = self.types.parts(ty) else { return None };
        let prim = self.types.params[id].const_ty?;
        expr.kind = ExprKind::ConstParam { id, name: name.clone() };
        Some(Ty::Prim(prim))
    }

    /// The error for a bound that is not a trait we know.
    fn not_a_bound(&self, name: &str, scope: &[String], line: usize) -> Error {
        self.not_a_trait(name, scope, line)
    }

    /// The `Param` ids inside a type.
    pub(super) fn params_in(&self, ty: Ty, out: &mut Vec<usize>) {
        if let Some((head, parts)) = self.types.parts(ty) {
            if let Head::Param(id) = head {
                if !out.contains(&id) {
                    out.push(id);
                }
            }
            for part in parts {
                self.params_in(part, out);
            }
        }
    }

    /// The same type with each `Param` of `map` replaced.
    pub(super) fn subst(&mut self, ty: Ty, map: &HashMap<usize, Ty>) -> Ty {
        let ty = self.types.resolved(ty);
        let Some((head, parts)) = self.types.parts(ty) else { return ty };
        if let Head::Param(id) = head {
            if let Some(found) = map.get(&id) {
                return *found;
            }
        }
        let new_head = self.types.subst_size(head, map);
        if parts.is_empty() {
            return ty;
        }
        let new: Vec<Ty> = parts.iter().map(|part| self.subst(*part, map)).collect();
        if new == parts && new_head == head {
            return ty;
        }
        self.types.con(new_head, new)
    }

    /// A call of a generic function: each type argument becomes a fresh type, which the arguments fill. Its bounds
    /// are checked at the end of the function (section 6).
    pub(super) fn instantiate(&mut self, sig: Sig, line: usize) -> Sig {
        if let Some(types) = &self.given_types {
            // What the writer puts between `<` and `>`. With a wrong number of types nothing is given, and `Typed` says so.
            self.given_all = self.given_places(&sig, types).unwrap_or_else(|| vec![None; sig.asks.len()]);
        }
        let mut given: HashMap<usize, Ty> = match self.given_types.take().and_then(|types| self.given_places(&sig, &types)) {
            Some(found) => sig.asks.iter().copied().zip(found).filter_map(|(id, ty)| Some((id, ty?))).collect(),
            None => HashMap::new(),
        };
        given.extend(std::mem::take(&mut self.given_owner));
        self.last_fills.clear();
        if sig.generics.is_empty() {
            return sig;
        }
        let mut map = HashMap::new();
        for id in &sig.generics {
            // A `const n` of the function is a new `n` for each call; the arrays that are passed give its size.
            if let Some(number) = given.get(id).copied().filter(|_| self.types.params[*id].fn_const) {
                map.insert(*id, number);
                continue;
            }
            if self.types.params[*id].fn_const {
                let mut copy = self.types.params[*id].clone();
                copy.call_copy = true;
                self.types.params.push(copy);
                let made = self.types.con(Head::Param(self.types.params.len() - 1), Vec::new());
                map.insert(*id, made);
                continue;
            }
            // `make<i32>()` says the type itself.
            let fresh = given.remove(id).unwrap_or_else(|| self.unknown(line));
            // The `n` of a class can be known later, as any type of it. An array that is passed can give it too, so its size is a new
            // `n` that stands for that open type.
            let stands = if self.types.params[*id].const_ty.is_some() { self.types.size_for(*id, fresh) } else { fresh };
            map.insert(*id, stands);
            self.checks.push(Check::Bound { ty: fresh, param: *id, line });
        }
        for id in &sig.generics {
            if let Some(item) = self.types.params[*id].iter_item {
                let item = self.subst(item, &map);
                self.iter_vars.push((map[id], item));
            }
            for (name, bound_args) in self.types.params[*id].bound_args.clone() {
                let bound_args = bound_args.into_iter().map(|arg| self.subst(arg, &map)).collect();
                self.bound_vars.push((map[id], name, bound_args));
            }
        }
        self.last_fills = sig.generics.iter().map(|id| map[id]).collect();
        let fills = self.last_fills.clone();
        self.numbers_later(&sig.generics, &fills, line);
        let params = sig.params.iter().map(|ty| self.subst(*ty, &map)).collect();
        let ret = self.subst(sig.ret, &map);
        Sig { params, ret, generics: Vec::new(), asks: Vec::new(), ..sig }
    }

    /// The traits a type has, each with its `!`: the header of a class, `i32 impl ...`, or the bounds of a `T`.
    pub(super) fn traits_of(&self, ty: Ty) -> Vec<(String, bool)> {
        let ty = self.peel(ty).0;
        if let Some((Head::Param(id), _)) = self.types.parts(ty) {
            let mut all = Vec::new();
            for (bound, marked) in &self.types.params[id].bounds {
                for member in self.trait_family(bound, 0).unwrap_or_default() {
                    all.push((member, *marked));
                }
            }
            return all;
        }
        // Its header, and its blocks.
        let args = self.types.parts(ty).map(|(_, args)| args).unwrap_or_default();
        self.traits_with(ty, &args)
    }

    /// The same for a type that is no type argument, with these type arguments.
    pub(super) fn traits_with(&self, ty: Ty, args: &[Ty]) -> Vec<(String, bool)> {
        if matches!(self.types.parts(ty), Some((Head::Param(_), _))) {
            return self.traits_of(ty);
        }
        let Some((name, _, _)) = self.trait_owner(ty) else { return self.traits_of_cases(ty, args) };
        let mut all = self.owner_traits.get(&name).cloned().unwrap_or_default();
        // A trait under a condition: the type arguments here fit the bounds of its block.
        for cond in &self.cond_traits {
            if cond.class == name && !all.iter().any(|(have, _)| *have == cond.name) && self.block_holds(cond, ty, args) {
                all.push((cond.name.clone(), cond.marked));
            }
        }
        // A union has what all its cases have (section 7).
        all.extend(self.traits_of_cases(ty, args));
        all
    }

    /// The built-in type with this name, if the name is one: `i32`, `str`, `ascii`. It is what the name means as a type.
    pub(super) fn built_in_named(&mut self, name: &str, line: usize) -> Option<Prim> {
        let written = TypeName { name: name.to_string(), borrowed: false, mutable: false, args: Vec::new(), size: None, line };
        match self.resolve_type(&written) {
            Ok(Ty::Prim(prim)) => Some(prim),
            _ => None,
        }
    }

    /// The declaration that holds the traits of a type: its name, its type arguments, and what they are here. It is a
    /// class, a `struct` or a union of the program, or a built-in type that took a trait in a block. A borrowed text
    /// is a borrow of a text, so it has what the text has.
    pub(super) fn trait_owner(&self, ty: Ty) -> Option<(String, Vec<usize>, Vec<Ty>)> {
        let ty = self.peel(ty).0;
        match self.types.parts(ty) {
            Some((Head::Struct(id), args)) => Some((self.types.structs[id].name.clone(), self.types.structs[id].params.clone(), args)),
            Some((Head::Union(id), args)) => Some((self.types.unions[id].name.clone(), self.types.unions[id].params.clone(), args)),
            // A built-in type with type arguments took its traits in a block. A list with a fixed size is a list.
            Some((head, args)) => {
                let head = if matches!(head, Head::Array(_)) { Head::Vec } else { head };
                self.native_name(head, args.len()).map(|name| (name, Vec::new(), args))
            }
            None => {
                let name = match self.types.resolved(ty) {
                    Ty::Prim(Prim::RefStr) => Prim::Str.name().to_string(),
                    Ty::Prim(Prim::RefAscii) => Prim::Ascii.name().to_string(),
                    Ty::Prim(prim) => prim.name().to_string(),
                    // A number that has no type yet will be an `i32` or an `f64`.
                    _ if self.kind(ty) == K::Int => "i32".to_string(),
                    _ if self.kind(ty) == K::Float => "f64".to_string(),
                    _ => return None,
                };
                Some((name, Vec::new(), Vec::new()))
            }
        }
    }

    /// The name of the block for a built-in type. Tuples have one for each number of items.
    pub(super) fn native_name(&self, head: Head, items: usize) -> Option<String> {
        self.native_types.iter().find(|(_, (have, count))| *have == head && (head != Head::Tuple || *count == items)).map(|(name, _)| name.clone())
    }

    /// Does this type have the trait of std that only built-in types have (`$Read`, `$Made`)?
    fn built_in_has(&self, ty: Ty, kind: &str) -> bool {
        if let Some((Head::Param(id), _)) = self.types.parts(ty) {
            return self.types.params[id].built_in.contains(&kind) || kind == "number" && self.number_of(ty).is_some();
        }
        match kind {
            "read" => self.readable(ty),
            "made" => self.can_make(ty),
            _ => self.number_of(ty).is_some(),
        }
    }

    /// What keeps this type from having a trait, if anything does (`asks.rs`).
    pub(super) fn lacks(&self, ty: Ty, ask: Ask) -> Option<Lack> {
        self.types.lacks(ty, ask, Some(&|ty, param, map| self.cond_rest(ty, param, map)))
    }

    pub(super) fn can(&self, ty: Ty, ask: Ask) -> bool {
        self.lacks(ty, ask).is_none()
    }

    /// What a class must write to be a key, when it has a `==` of its own.
    pub(super) fn key_help(&self, ty: Ty, ask: Ask) -> Option<String> {
        let Some(Lack::Class(id)) = self.lacks(ty, ask).filter(|_| ask == Ask::Key) else { return None };
        let ops = &self.types.tree.ops[id];
        ops.eq_written.as_ref().filter(|_| ops.hash_written.is_none())?;
        let class = &self.types.structs[id].name;
        let whole = matches!(self.types.parts(ty), Some((Head::Struct(this), _)) if this == id);
        let short = class.rsplit('.').next().unwrap_or(class);
        let (it, its) = if whole { ("it".to_string(), "its".to_string()) } else { (format!("`{short}`"), format!("the header of `{short}`")) };
        if self.versions.contains_key(&format!("{class}.hash")) {
            return Some(format!(": write `impl Key` in {}", if whole { "its header" } else { &its }));
        }
        Some(format!(": {it} has its own `==`, so write `fn hash(&self, into: &mut Hasher)` too, and `impl Key` in its header"))
    }

    /// A class whose `<` or `==` may panic can be compared, but not by code that promises not to panic.
    fn mark_help(&self, ty: Ty, ask: Ask) -> Option<String> {
        let Some(Lack::Class(id)) = self.lacks(ty, ask) else { return None };
        let ops = &self.types.tree.ops[id];
        let symbol = match ask {
            Ask::Eq | Ask::Key if ops.eq_panics => "==",
            Ask::Ord if ops.ord_panics => ops::op_symbol(&ops.ord_written.as_ref()?.0),
            _ => return None,
        };
        Some(format!(": its `{symbol}` has a `!`, and this place promises not to panic"))
    }

    /// The name of the class, the `any` or the type argument that lacks something.
    pub(super) fn lack_name(&self, lack: &Lack) -> Option<String> {
        match lack {
            Lack::Class(id) => Some(self.types.structs[*id].name.clone()),
            Lack::Any(name) => Some(name.clone()),
            Lack::Param(id) => Some(self.types.params[*id].name.clone()),
            _ => None,
        }
    }

    /// Does this type fit the bounds of a type argument of a block? The same questions as `check_bound`, with no error and
    /// no change. A bound with type arguments of its own is not asked here yet.
    pub(super) fn cond_holds(&self, ty: Ty, param: usize, map: &HashMap<usize, Ty>) -> bool {
        let info = &self.types.params[param];
        if info.widened_from.is_none() {
            return true;
        }
        bound_asks(info).all(|(ask, _)| self.can(ty, ask)) && self.cond_rest(ty, param, map)
    }

    /// The bounds that are no question of `asks.rs`: the traits of the program, and the ones with type arguments.
    fn cond_rest(&self, ty: Ty, param: usize, map: &HashMap<usize, Ty>) -> bool {
        let info = &self.types.params[param];
        if info.widened_from.is_none() {
            return true;
        }
        if info.atom && !self.atomic(ty) || info.built_in.iter().any(|kind| !self.built_in_has(ty, kind)) {
            return false;
        }
        if info.iter_item.is_some() || info.bound_args.iter().any(|(name, _)| name.starts_with('#')) {
            return false;
        }
        let has = self.traits_of(ty);
        info.bounds.iter().all(|(bound, _)| has.iter().any(|(name, _)| name == bound)) && info.bound_args.iter().all(|(name, args)| self.gives_set(ty, name, args, map))
    }

    /// Does this type give these type arguments to the trait? Nothing is made or decided here. `map` says what the type arguments
    /// in `wanted` are.
    fn gives_set(&self, ty: Ty, trait_name: &str, wanted: &[Ty], map: &HashMap<usize, Ty>) -> bool {
        let none = HashMap::new();
        let all = |given: &[Ty], own: &HashMap<usize, Ty>| given.len() == wanted.len() && given.iter().zip(wanted).all(|(have, want)| self.same_filled(*have, own, *want, map));
        if let Some((Head::Param(id), _)) = self.types.parts(self.peel(ty).0) {
            return self.types.params[id].bound_args.iter().any(|(name, args)| name == trait_name && all(args, &none));
        }
        let Some((_, _, args)) = self.trait_owner(ty) else { return false };
        self.gives_set_with(ty, &args, trait_name, wanted, map)
    }

    /// The same for a type with these type arguments.
    fn gives_set_with(&self, ty: Ty, args: &[Ty], trait_name: &str, wanted: &[Ty], map: &HashMap<usize, Ty>) -> bool {
        let all = |given: &[Ty], own: &HashMap<usize, Ty>| given.len() == wanted.len() && given.iter().zip(wanted).all(|(have, want)| self.same_filled(*have, own, *want, map));
        if matches!(self.types.parts(self.peel(ty).0), Some((Head::Param(_), _))) {
            return self.gives_set(ty, trait_name, wanted, map);
        }
        let Some((owner, params, _)) = self.trait_owner(ty) else { return false };
        let Some(list) = self.trait_given.get(&(owner.clone(), trait_name.to_string())) else {
            return self.cases_give_set(ty, args, &|ty, args| self.gives_set_with(ty, args, trait_name, wanted, map));
        };
        Some(list).is_some_and(|list| list.iter().any(|given| {
            let params = if params.is_empty() { &given.params } else { &params };
            let own = params.iter().copied().zip(args.iter().copied()).collect();
            all(&given.tys, &own) && given.block.is_none_or(|block| self.cond_traits.iter().any(|cond| cond.id == block && cond.class == owner && cond.name == trait_name && self.block_holds(cond, ty, args)))
        }))
    }

    /// The same type, when the type arguments of each side are filled in.
    pub(super) fn same_filled(&self, a: Ty, a_map: &HashMap<usize, Ty>, b: Ty, b_map: &HashMap<usize, Ty>) -> bool {
        let none = HashMap::new();
        let open = |ty: Ty, map: &HashMap<usize, Ty>| match self.types.parts(ty) { Some((Head::Param(id), _)) => map.get(&id).copied(), _ => None };
        match (open(a, a_map), open(b, b_map)) {
            (Some(a), Some(b)) => self.same_type(a, b),
            (Some(a), None) => self.same_filled(a, &none, b, b_map),
            (None, Some(b)) => self.same_filled(a, a_map, b, &none),
            (None, None) => match (self.types.parts(a), self.types.parts(b)) {
                (Some((x, xs)), Some((y, ys))) if !xs.is_empty() => x == y && xs.len() == ys.len() && xs.iter().zip(&ys).all(|(p, q)| self.same_filled(*p, a_map, *q, b_map)),
                _ => self.same_type(a, b),
            },
        }
    }

    /// A class may write `invertible?` only as `trust fn`: `/` relies on the answer (section 5, "Algebra").
    pub(super) fn trust_check(&mut self, program: &Program) {
        for function in &program.functions {
            let own = function.scope.last().is_some() && function.name.rsplit('.').next() == Some("invertible?");
            if own && self.struct_ids.contains_key(&self.block_type(&function.scope)) && !program.trust_fns.contains(&function.name) {
                let message = "`invertible?` needs `trust fn`, because `/` relies on its answer";
                self.errors.push(Error::new(function.line, "needs-trust", message));
            }
        }
    }

    /// `Check::Bound`: the type that filled a type argument has all of its bounds.
    pub(super) fn check_bound(&mut self, ty: Ty, param: usize, line: usize) -> Result<()> {
        if self.kind(ty) == K::Int && !matches!(self.types.resolved(ty), Ty::Prim(_)) {
            self.unify(Ty::Prim(Prim::I32), ty, line, "a number")?;
        }
        if self.kind(ty) == K::Float && !matches!(self.types.resolved(ty), Ty::Prim(_)) {
            self.unify(Ty::Prim(Prim::F64), ty, line, "a number")?;
        }
        let info = self.types.params[param].clone();
        let describe = self.types.describe(ty);
        // Only a borrow of a part of a list has a size, so the part itself is no value for a `T`.
        if let Some((Head::Slice, _)) = self.types.parts(ty).filter(|_| !info.of_std) {
            let message = format!("this is a borrowed part of a list, and `{}` stands for a whole value; make a list of it first, as in `var part = (&list[1..]).clone();`, or let the function take a part, such as `&[i32]`", info.name);
            return Err(Error::new(line, "type-mismatch", message));
        }
        let missing = |what: &str| {
            let message = format!("{describe} does not have `{what}`, which `{}` asks for", info.name);
            Err(Error::new(line, "missing-trait", message))
        };
        // `Integer` and `Float`: a built-in number of that kind, or a type argument with the same bound.
        let number = |this: &Self, whole: bool| match this.kind(ty) {
            K::Int => whole,
            K::Float => !whole,
            K::Con(Head::Param(id)) => if whole { this.types.params[id].int } else { this.types.params[id].float },
            _ => false,
        };
        if info.int && !number(self, true) {
            return missing("Integer");
        }
        if info.float && !number(self, false) {
            return missing("Float");
        }
        if info.atom && !self.atomic(ty) {
            let message = format!("{describe} is not a whole number or a `bool`, which `{}` asks for", info.name);
            return Err(Error::new(line, "missing-trait", message));
        }
        if let Some(kind) = info.built_in.iter().find(|kind| !self.built_in_has(ty, kind)) {
            if *kind == "number" {
                return Err(Error::new(line, "missing-trait", format!("{describe} is not a number, which `{}` asks for", info.name)));
            }
            let what = if *kind == "read" { "nothing can read" } else { "nothing can make up" };
            let message = format!("{what} {describe}: `{}` stands for a number, a `bool`, a `char`, a text, or a tuple of those{}", info.name, if *kind == "read" { "" } else { ", a `Vec` or an `Option` of them" });
            return Err(Error::new(line, "missing-trait", message));
        }
        for (asked, sent, name) in [(info.send, true, "Send"), (info.sync, false, "Sync")] {
            if !asked {
                continue;
            }
            if let Some(what) = self.stays_here(ty, sent) {
                let why = if sent { "cannot go to another thread" } else { "two threads cannot use at once" };
                let message = format!("{describe} does not have `{name}`, which `{}` asks for: it holds {what}, which {why}", info.name);
                return Err(Error::new(line, "missing-trait", message));
            }
        }
        for (ask, name) in bound_asks(&info) {
            if !(ask == Ask::Clone && self.fill_values.contains(&ty)) && !self.can(ty, ask) {
                let mut error = missing(name).expect_err("it is an error");
                if let Some(help) = self.key_help(ty, ask).or_else(|| self.mark_help(ty, ask)) {
                    error.message.push_str(&help);
                }
                return Err(error);
            }
        }
        // `P impl Iterator<T>`: a lazy list, a range, a kept `Iterator`, or another such type argument, with items of `T`.
        if info.iter_item.is_some() {
            let Some(found) = self.lazy_items(ty) else { return missing("Iterator") };
            // The items the call asks for, with its own type arguments filled in.
            if let Some(item) = self.iter_vars.iter().find(|(var, _)| *var == ty).map(|(_, item)| *item) {
                self.unify(item, found, line, "the items of the lazy list")?;
            }
        }
        // `Unwrap<T>`, `As<T>` and `Cast<T>`: what the type is or writes decides (step GB3).
        for key in ["#Unwrap", "#Span"] {
            if info.bound_args.iter().any(|(name, _)| name == key) {
                if self.trait_args_of(ty, key).is_none() {
                    return missing(&key[1..]);
                }
                self.bound_args_fit(ty, key, &info, line)?;
            }
        }
        for kind in ["#As", "#Cast"] {
            let own: Vec<Ty> = info.bound_args.iter().filter(|(name, _)| name == kind).map(|(_, args)| args[0]).collect();
            if own.is_empty() {
                continue;
            }
            // The targets the call asks for, with its own type arguments filled in: the last ones noted for this type.
            let mut asked: Vec<Ty> = self.bound_vars.iter().rev().filter(|(var, name, _)| *var == ty && name == kind).take(own.len()).map(|(_, _, args)| args[0]).collect();
            asked.reverse();
            let targets = if asked.len() == own.len() { asked } else { own };
            for target in targets {
                if !self.has_conversion(ty, target, kind == "#Cast") {
                    let message = format!("{describe} does not have `{}<{}>`, which `{}` asks for", &kind[1..], self.types.type_text(target), info.name);
                    return Err(Error::new(line, "missing-trait", message));
                }
                // `X impl As<R>`: the bound names a type argument, so only the call says which conversion it needs.
                if !self.types.conv_targets.contains(&target) {
                    self.types.conv_targets.push(target);
                }
            }
        }
        // `Shared<any Entity>` for a `&Shared<T>` of the program: `T` would have no size.
        let any = matches!(self.types.parts(ty), Some((Head::AnyClass(_) | Head::AnyTrait(..), _)));
        if !info.unsized_ok && any && !self.any_fills(&info) {
            return Err(Error::not_supported(line, &format!("{describe} as the type argument `{}` is", info.name)));
        }
        let has = self.any_traits(ty);
        let shown = ty;
        let ty = if any { self.class_part(ty).unwrap_or(ty) } else { ty };
        for (bound, marked) in &info.bounds {
            let short = bound.rsplit('.').next().unwrap_or(bound);
            // With type arguments, the set that is asked for says whether it may panic.
            let by_set = has.iter().any(|(name, _)| name == bound) && info.bound_args.iter().any(|(name, _)| name == bound);
            // Rust gives a trait to `i32`, not to `&i32`. A borrowed text has the traits of the text, but it cannot stand for `Self`.
            let decl = self.trait_decls.get(bound).filter(|decl| !decl.native);
            let borrow = matches!(self.types.parts(ty), Some((Head::Ref | Head::RefMut, _)));
            let text = matches!(self.kind(ty), K::RefStr | K::RefAscii);
            if decl.is_some_and(|decl| borrow || text && decl.functions.iter().any(|function| function.ret.as_ref().is_some_and(super::classes::names_self))) {
                let mut error = missing(short).expect_err("it is an error");
                error.message.push_str("; a borrow is another type than the value, so give a copy, such as `*x` or `x.clone()`");
                return Err(error);
            }
            let (has, marked) = if by_set { (vec![(bound.clone(), self.bound_args_fit(ty, bound, &info, line)?)], false) } else { (has.clone(), *marked) };
            match has.iter().find(|(name, _)| name == bound) {
                // A child has its parent's traits, but not one about the parent itself.
                None if self.parent_trait(shown, bound) => {
                    let message = format!("{describe} does not have `{short}`, which `{}` asks for: a method of `{short}` takes or gives the class itself, so a child does not get it from its parent", info.name);
                    return Err(Error::new(line, "missing-trait", message));
                }
                // The `Zero` of std beside a `Zero` of the program.
                None if self.trait_decls.contains_key(&crate::own::key(bound)) && crate::own::key(bound) != *bound => {
                    let message = format!("{describe} does not have `{}` (the one of the library, not the one of the program), which `{}` asks for", bound, info.name);
                    return Err(Error::new(line, "missing-trait", message));
                }
                // A class with only `/!`.
                None if self.half_operator(ty, bound).is_some() => {
                    let (symbol, function) = self.half_operator(ty, bound).expect("checked");
                    let message = format!("{describe} does not have `{short}`, which `{}` asks for: `{symbol}` may panic, so it needs a `{function}` too, which gives an `Option`", info.name);
                    return Err(Error::new(line, "missing-trait", message));
                }
                None => return missing(short),
                Some((_, true)) if !marked && self.trait_sigs[bound].methods.iter().any(|method| method.panics) => {
                    let message = format!("{describe} has `impl {short}!`, so it may panic, but `{}` asks for `{short}` without `!`", info.name);
                    return Err(Error::new(line, "broken-promise", message));
                }
                Some(_) => {}
            }
        }
        Ok(())
    }

    /// The headers of the traits, with `Self` as a type argument, and their Rust traits for the writer.
    pub(super) fn trait_signatures(&mut self) {
        self.structure_checks();
        let mut names: Vec<String> = self.trait_decls.keys().cloned().collect();
        names.sort();
        for name in &names {
            let decl = self.trait_decls[name].clone();
            // A trait that Rust supplies has no Rust trait of ours.
            if decl.native {
                continue;
            }
            let short = name.rsplit('.').next().unwrap_or(name).to_string();
            let self_param = self.types.params.len();
            self.types.params.push(ParamInfo { name: "Self".to_string(), rust: "Self".to_string(), bounds: vec![(name.clone(), true)], ..Default::default() });
            // `trait Ranked impl Comparable`: inside the trait, `Self` can do what the traits under it give.
            let mut own = self.types.params[self_param].clone();
            self.native_flags(&mut own, name);
            self.types.params[self_param] = own;
            let self_ty = self.types.con(Head::Param(self_param), Vec::new());
            self.scope = decl.scope.clone();
            let mut in_scope = HashMap::from([("Self".to_string(), self_ty), (short.clone(), self_ty)]);
            // `trait Holder<T>`: each type argument of the trait is a type argument of the Rust trait (step GB1).
            let mut trait_params = Vec::new();
            for param in &decl.params {
                let id = self.types.params.len();
                self.types.params.push(ParamInfo { name: param.clone(), rust: param_name(param), ..Default::default() });
                in_scope.insert(param.clone(), self.types.con(Head::Param(id), Vec::new()));
                trait_params.push(id);
            }
            if !trait_params.is_empty() {
                let own: Vec<Ty> = trait_params.iter().map(|id| self.types.con(Head::Param(*id), Vec::new())).collect();
                self.types.params[self_param].bound_args.push((name.clone(), own));
            }
            self.type_params.push(in_scope);
            // The traits it builds on that take type arguments: `trait NamedHolder<T> impl Holder<T>`. `Self` has them, and
            // the Rust trait names them: `trait Tr_NamedHolder<P_T>: Tr_Holder<P_T>`.
            let plain = |param: &String| crate::ast::TypeName { name: param.clone(), borrowed: false, mutable: false, args: Vec::new(), size: None, line: decl.line };
            let own_names: Vec<crate::ast::TypeName> = decl.params.iter().map(plain).collect();
            let mut super_args: HashMap<String, Vec<String>> = HashMap::new();
            for parent in &decl.parents {
                let Some(parent_full) = self.parent_named(&decl.scope, parent) else { continue };
                let asked = self.trait_decls[&parent_full].params.len();
                let got = self.trait_args.get(parent).map_or(0, Vec::len);
                if asked != got && !self.trait_decls[&parent_full].native {
                    let short = parent.split('<').next().unwrap_or(parent);
                    self.errors.push(Error::new(decl.line, "wrong-argument-count", format!("`{short}` takes {asked} type arguments, but got {got}")));
                }
            }
            for (member, written) in self.family_given(name, &own_names) {
                let mut tys = Vec::new();
                for arg in &written {
                    match self.resolve_type(arg) {
                        Ok(ty) => tys.push(ty),
                        Err(error) => self.errors.push(error),
                    }
                }
                if tys.len() == written.len() {
                    super_args.entry(member.clone()).or_default().push(format!("<{}>", tys.iter().map(|ty| self.types.rust_type(*ty)).collect::<Vec<_>>().join(", ")));
                    self.types.params[self_param].bound_args.push((member, tys));
                }
            }
            let mut methods = Vec::new();
            for function in &decl.functions {
                let self_kind = function.params.first().filter(|param| param.name == "self").map(|param| (param.ty.borrowed, param.ty.mutable));
                let (generics, asks) = match self.own_params(function, &decl.scope, &decl.params) {
                    Ok(found) => found,
                    Err(error) => {
                        self.errors.push(error);
                        continue;
                    }
                };
                let own = generics.iter().zip(&function.generics).map(|(id, generic)| (generic.name.clone(), self.types.con(Head::Param(*id), Vec::new()))).collect();
                self.type_params.push(own);
                let mut params = Vec::new();
                let mut ok = true;
                for (at, param) in function.params.iter().enumerate().filter(|(_, param)| param.name != "self") {
                    match self.resolve_type(&param.ty) {
                        // A trait keeps the functions that it is given, when one of its classes may (section 3, "Keeping a lambda").
                        Ok(ty) => {
                            let kept = self.kept.contains(&(format!("{}.{}", decl.name, function.name), at));
                            params.push(self.owned_fn(ty, kept));
                        }
                        Err(error) => {
                            self.errors.push(error);
                            ok = false;
                        }
                    }
                }
                let ret = match &function.ret {
                    // Its body tells it, and then the program is read again (`results.rs`). What uses it now has no answer.
                    ret if crate::results::is_open(ret) => self.types.con(Head::Broken, Vec::new()),
                    Some(ty) => self.resolve_type(ty).map(|ty| self.owned_fn(ty, true)).unwrap_or_else(|error| {
                        self.errors.push(error);
                        ok = false;
                        VOID
                    }),
                    None => VOID,
                };
                self.type_params.pop();
                if ok {
                    let many = function.params.iter().filter(|param| param.name != "self").enumerate().find(|(_, param)| param.many).map(|(at, param)| (at, param.name.clone()));
                    let written = || function.params.iter().filter(|param| param.name != "self");
                    let (names, defaults) = (written().map(|param| param.name.clone()).collect(), written().map(|param| param.default.clone()).collect());
                    methods.push(TraitMethod { name: function.name.clone(), panics: function.panics, self_kind, generics, asks, params, ret, many, names, defaults });
                }
            }
            self.type_params.pop();
            let mut supers: Vec<String> = decl
                .parents
                .iter()
                .filter_map(|parent| self.parent_named(&decl.scope, parent))
                .filter(|full| !self.trait_decls[full].native)
                .flat_map(|full| super_args.get(&full).cloned().unwrap_or(vec![String::new()]).into_iter().map(move |args| format!("{}{args}", trait_rust(&full))))
                .collect();
            // `trait Named impl As<str>`: an `&any Named` is shown by the real object.
            let shows = decl.parents.iter().any(|parent| self.bound_shows(&decl.scope, parent, &mut Vec::new()));
            if shows {
                supers.push("CShow".to_string());
            }
            supers.sort();
            supers.dedup();
            let rust_methods = methods
                .iter()
                .map(|method| MethodRust { rust: method_rust(&method.name), self_kind: method.self_kind, generics: method.generics.clone(), numbers: self.const_places(&method.names, &method.generics).into_iter().map(|(at, _, place)| (at, place)).collect(), params: method.params.clone(), ret: method.ret })
                .collect();
            let filled = TraitRust { name: name.clone(), rust: trait_rust(name), params: decl.params.iter().map(|param| param_name(param)).collect(), ids: trait_params.clone(), supers, shows, methods: rust_methods };
            match self.types.traits.iter().position(|known| known.rust == filled.rust) {
                Some(at) => self.types.traits[at] = filled,
                None => self.types.traits.push(filled),
            }
            self.trait_sigs.insert(name.clone(), TraitSig { self_param, params: trait_params, methods });
        }
        self.scope.clear();
    }

    /// `class Deg impl As<f64>`: the header says a trait that Rust supplies with a type argument. The class must have it, by
    /// the same check as for a type that is given to a bound.
    fn native_header_checks(&mut self) {
        for (owner, key, written, scope, line, shown, cond) in std::mem::take(&mut self.native_headers) {
            let (head, params) = match (self.struct_ids.get(&owner), self.union_ids.get(&owner)) {
                (Some(&id), _) => (Head::Struct(id), self.types.structs[id].params.clone()),
                (None, Some(&id)) => (Head::Union(id), self.types.unions[id].params.clone()),
                (None, None) => {
                    self.errors.push(Error::not_supported(line, &format!("`impl {shown}` in the header of a type that is no class is")));
                    continue;
                }
            };
            // `Box2<T impl As<str>> impl As<str>`: for the type arguments that fit the block.
            let params = cond.unwrap_or(params);
            // `class Wrap<T> impl As<Vec<T>>`: the header may name the type arguments, and it holds for all of them.
            let map = self.params_map(&params);
            self.type_params.push(map);
            let outer = std::mem::replace(&mut self.scope, scope);
            let target = self.resolve_type(&written);
            self.scope = outer;
            self.type_params.pop();
            let target = match target {
                Ok(target) => target,
                Err(error) => {
                    self.errors.push(error);
                    continue;
                }
            };
            let args = params.iter().map(|param| self.types.con(Head::Param(*param), Vec::new())).collect();
            let ty = self.types.con(head, args);
            let before = self.types.params.len();
            self.types.params.push(ParamInfo { name: owner.clone(), bound_args: vec![(key.to_string(), vec![target])], ..Default::default() });
            let checked = self.check_bound(ty, before, line);
            self.types.params.truncate(before);
            if checked.is_err() {
                let short = owner.rsplit('.').next().unwrap_or(&owner);
                let message = format!("`{short}` says `impl {shown}`, but it does not have it; a type has it by what it is, or by the conversion it writes (section 5)");
                self.errors.push(Error::new(line, "missing-method", message));
            }
        }
    }

    /// The targets that only a call named (`check_bound`), when all bodies are checked and so all types are known.
    pub(super) fn asked_conversions(&mut self) {
        for target in self.types.conv_targets.split_off(self.conversions_done) {
            if self.names_a_param(target) || self.types.conv_targets.iter().any(|have| self.same_type(*have, target)) {
                continue;
            }
            let found = self.conversions_to(target);
            self.types.conversions.extend(found);
            self.types.conv_targets.push(target);
        }
    }

    pub(super) fn names_a_param(&self, ty: Ty) -> bool {
        self.types.parts(ty).is_some_and(|(head, parts)| matches!(head, Head::Param(_)) || parts.iter().any(|part| self.names_a_param(*part)))
    }

    /// For the writer: an `impl` of each Rust trait for each type that has it, after the functions are declared.
    pub(super) fn trait_impls(&mut self) {
        self.operator_traits();
        self.conversions_apart();
        self.native_header_checks();
        // What the `As<T>` and `Cast<T>` bounds of the program name, and the conversions classes wrote to those types (step GB3).
        let mut targets: Vec<Ty> = Vec::new();
        for info in self.types.params.to_vec() {
            for (name, args) in &info.bound_args {
                if (name == "#As" || name == "#Cast") && !targets.iter().any(|have| self.same_type(*have, args[0])) {
                    targets.push(args[0]);
                }
            }
        }
        for target in &targets {
            let found = self.conversions_to(*target);
            self.types.conversions.extend(found);
        }
        self.types.conv_targets = targets;
        self.conversions_done = self.types.conv_targets.len();
        // The type arguments each class gave to a trait in its header, as types (step GB1).
        let mut keys: Vec<(String, String)> = self.trait_given.keys().cloned().collect();
        keys.sort();
        for key in &keys {
            for at in 0..self.trait_given[key].len() {
                let given = self.trait_given[key][at].clone();
                // An operator gave it: its types are known already (`operator_traits`).
                if given.args.is_empty() {
                    continue;
                }
                // The type arguments of the type itself may stand in them: `Pair<T> impl Holder<T>`.
                let own = match (self.struct_ids.get(&key.0), self.union_ids.get(&key.0)) {
                    (Some(&id), _) => self.types.structs[id].params.clone(),
                    (None, Some(&id)) => self.types.unions[id].params.clone(),
                    (None, None) => given.params,
                };
                let names: HashMap<String, Ty> = own.into_iter().map(|param| (self.types.params[param].name.clone(), self.types.con(Head::Param(param), Vec::new()))).collect();
                self.type_params.push(names);
                let outer = std::mem::replace(&mut self.scope, given.scope);
                let mut tys = Vec::new();
                for arg in &given.args {
                    match self.resolve_type(arg) {
                        Ok(ty) => tys.push(ty),
                        Err(error) => self.errors.push(error),
                    }
                }
                self.scope = outer;
                self.type_params.pop();
                if tys.len() == given.args.len() {
                    self.trait_given.get_mut(key).expect("a key of it")[at].tys = tys;
                }
            }
        }
        self.structure_answers();
        self.inherited_traits();
        // Which version is more specific: that asks who has which trait, so it comes here and not with the declarations.
        self.chain_checks();
        self.clear_versions();
        let mut owners: Vec<(String, Option<(Vec<usize>, DeclId)>, Vec<(String, bool)>)> = self.owner_traits.iter().map(|(owner, traits)| (owner.clone(), None, traits.clone())).collect();
        owners.sort();
        // A trait under a condition is an impl for the type arguments of its block: `impl<P_T: Tr_Drawable> Tr for S_Stack<P_T>`.
        owners.extend(self.cond_traits.iter().map(|cond| (cond.class.clone(), Some((cond.params.clone(), cond.id)), vec![(cond.name.clone(), cond.marked)])));
        for (owner, block, traits) in owners {
            let from = block.as_ref().map(|(_, id)| *id);
            let block = block.map(|(params, _)| params);
            let mut fixed = None;
            let ty = match self.struct_ids.get(&owner) {
                // A generic class is its own type arguments: `impl<P_T> Tr for S_Pair<P_T>`.
                Some(id) => {
                    let ids = block.unwrap_or_else(|| self.types.structs[*id].params.clone());
                    let args: Vec<Ty> = ids.iter().map(|param| self.types.con(Head::Param(*param), Vec::new())).collect();
                    self.types.con(Head::Struct(*id), args)
                }
                None => match (self.built_in_named(&owner, 0), self.union_ids.get(&owner)) {
                    (Some(prim), _) => Ty::Prim(prim),
                    // A union is its own type arguments too: `impl<P_T: Tr_Named> Tr_Named for U_Maybe<P_T>`.
                    (None, Some(id)) => {
                        let ids = block.unwrap_or_else(|| self.types.unions[*id].params.clone());
                        let args: Vec<Ty> = ids.iter().map(|param| self.types.con(Head::Param(*param), Vec::new())).collect();
                        self.types.con(Head::Union(*id), args)
                    }
                    (None, None) => {
                        // `impl<P_T: Tr_Drawable> Tr_Drawable for Vec<P_T>`: a built-in type with type arguments.
                        let Some((head, _)) = self.native_types.get(&owner).copied() else { continue };
                        let ids = block.unwrap_or_default();
                        let args: Vec<Ty> = ids.iter().map(|param| self.types.params[*param].is.unwrap_or_else(|| self.types.con(Head::Param(*param), Vec::new()))).collect();
                        // The same for a list with a fixed size: `impl<P_T: Tr_Drawable, const P___vN: usize> .. for [P_T; P___vN]`.
                        let grows = traits.iter().any(|(name, _)| self.cond_traits.iter().any(|cond| cond.class == owner && cond.name == *name && Some(cond.id) == from && cond.needs_vec));
                        if head == Head::Vec && !grows {
                            let size = self.types.params.len();
                            self.types.params.push(ParamInfo { name: "N".to_string(), rust: param_name("#N"), const_ty: Some(Prim::Usize), ..Default::default() });
                            fixed = Some(self.types.con(Head::Array(crate::types::SIZE_PARAM + size), args.clone()));
                        }
                        self.types.con(head, args)
                    }
                },
            };
            // One Rust `impl` for each set of type arguments that the type gives to the trait here (Plan D7).
            let mut wanted_impls = Vec::new();
            for (ty, trait_name) in std::iter::once(ty).chain(fixed).flat_map(|ty| traits.iter().map(move |(name, _)| (ty, name.clone()))) {
                if self.trait_sigs.get(&trait_name).is_none_or(|sig| sig.params.is_empty()) {
                    wanted_impls.push((ty, trait_name, Vec::new()));
                    continue;
                }
                let Some((_, params, args)) = self.trait_owner(ty) else { continue };
                for given in self.trait_given.get(&(owner.clone(), trait_name.clone())).cloned().unwrap_or_default() {
                    if given.block == from && !given.tys.is_empty() {
                        let params = if params.is_empty() { given.params } else { params.clone() };
                        let map: HashMap<usize, Ty> = params.into_iter().zip(args.iter().copied()).collect();
                        let tys = given.tys.into_iter().map(|arg| self.subst(arg, &map)).collect();
                        wanted_impls.push((ty, trait_name.clone(), tys));
                    }
                }
            }
            let of_block = from;
            for (ty, trait_name, trait_args) in wanted_impls {
                let Some(sig) = self.trait_sigs.get(&trait_name).cloned() else { continue };
                let rust = trait_rust(&trait_name);
                let at = self.types.traits.iter().position(|item| item.rust == rust).expect("every trait has a Rust trait");
                let mut methods = Vec::new();
                let mut fronts = Vec::new();
                let mut ups = Vec::new();
                // `Self` is this type, and the type arguments of the trait are the ones the header gave.
                let mut filled = HashMap::from([(sig.self_param, ty)]);
                filled.extend(sig.params.iter().copied().zip(trait_args.iter().copied()));
                for (index, method) in sig.methods.iter().enumerate() {
                    // A child has the method itself, or the nearest parent does.
                    let mut giver = owner.clone();
                    let mut up = 0;
                    while !self.versions.contains_key(&format!("{giver}.{}", method.name)) && !self.trait_only.contains_key(&format!("{giver}.{}", method.name)) {
                        let Some(parent) = self.struct_ids.get(&giver).and_then(|id| self.parent_of(*id)) else { break };
                        giver = self.types.structs[parent].name.clone();
                        up += 1;
                    }
                    // The type arguments of that parent, as this type gives them.
                    let from = self.up_ty(ty, up);
                    let given: HashMap<usize, Ty> = match self.types.parts(from) {
                        Some((Head::Struct(id), args)) if up > 0 => self.types.structs[id].params.iter().copied().zip(args).collect(),
                        _ => HashMap::new(),
                    };
                    // The function of an operator that the type did not write, or wrote in another shape.
                    if let Some((key, _)) = self.op_defaults.get(&(trait_name.clone(), method.name.clone())).cloned() {
                        if self.op_version(&giver, method, &filled, &given).is_none() {
                            methods.push((index, key, None));
                            fronts.push(vec![""; method.params.len()]);
                            ups.push(0);
                            continue;
                        }
                    }
                    let full = format!("{giver}.{}", method.name);
                    // A program's block on a text type: its own method, also when the library has one with this name.
                    let mut keys = self.versions.get(&full).cloned().unwrap_or_default();
                    // Two blocks may give this type the trait, each for other type arguments: the body of this one counts.
                    if of_block.is_some() && keys.iter().any(|key| self.fn_blocks.get(key) == of_block.as_ref()) {
                        keys.retain(|key| self.fn_blocks.get(key) == of_block.as_ref());
                    }
                    // Two traits may ask for a method of the same name: the version with the arguments of this one counts.
                    let wanted: Vec<Ty> = method.params.iter().map(|param| self.subst(*param, &filled)).collect();
                    let skip = usize::from(method.self_kind.is_some());
                    // What a version takes, as this type sees it: a method of a parent names the type arguments of the parent.
                    let keyed = keys.iter().chain(self.trait_only.get(&full)).cloned().collect::<Vec<_>>();
                    let mut takes: HashMap<String, Vec<Ty>> = HashMap::new();
                    for key in keyed {
                        // The type arguments of the method itself are the ones of the trait's, at the same places.
                        let own = self.fns[&key].generics.clone();
                        let mut given = given.clone();
                        for (mine, theirs) in own.iter().rev().zip(method.generics.iter().rev()) {
                            given.insert(*mine, self.types.con(Head::Param(*theirs), Vec::new()));
                        }
                        let mut mine: Vec<Ty> = self.fns[&key].params.clone().into_iter().map(|param| self.subst(param, &given)).collect();
                        // A class that only calls a function gets it lent, also where the trait keeps it.
                        for (param, want) in mine.iter_mut().skip(skip).zip(&wanted) {
                            if self.is_fn(*param) && !self.is_kept_fn(*param) && self.is_kept_fn(*want) {
                                *param = self.owned_fn(*param, true);
                            }
                        }
                        takes.insert(key, mine);
                    }
                    let fits = |this: &Self, key: &String| {
                        let mine = &takes[key];
                        mine.len() == wanted.len() + skip && mine[skip..].iter().zip(&wanted).all(|(have, want)| this.same_type(*have, *want))
                    };
                    let hidden = self.trait_only.get(&full).filter(|own| keys.len() < 2 || fits(self, own) || !keys.iter().any(|key| fits(self, key)));
                    if hidden.is_none() && keys.iter().any(|key| fits(self, key)) {
                        keys.retain(|key| fits(self, key));
                    } else if hidden.is_none() && keys.iter().any(|key| self.argument_fronts(&takes[key], skip, &wanted).is_some()) {
                        keys.retain(|key| self.argument_fronts(&takes[key], skip, &wanted).is_some());
                    }
                    if let Some(own) = hidden {
                        keys = vec![own.clone()];
                    } else if keys.iter().any(|key| !crate::mode::std_line(self.fns[key].line)) {
                        keys.retain(|key| !crate::mode::std_line(self.fns[key].line));
                    }
                    if keys.is_empty() {
                        continue;
                    }
                    let key = keys.iter().find(|key| self.fns[*key].panics == method.panics).or(keys.first()).cloned().expect("a version");
                    let mut wrap = self.promised.get(&(giver.clone(), method.name.clone(), self.fns[&key].line)).copied();
                    if self.op_function(&trait_name, &method.name) && self.op_version(&giver, method, &filled, &given).is_some_and(|(_, plain)| plain) {
                        wrap = Some("Some");
                    }
                    // A child that replaces the method of its parent may promise more than the trait too. Its header names no trait.
                    if wrap.is_none() && !self.types.is_unbound_any(self.fns[&key].ret) {
                        let (have, want) = (self.subst(self.fns[&key].ret, &given), self.subst(method.ret, &filled));
                        wrap = match self.types.parts(want) {
                            Some((head @ (Head::Optional | Head::Result), parts)) if !self.same_type(have, want) && self.same_type(have, parts[0]) => Some(if head == Head::Optional { "Some" } else { "Ok" }),
                            _ => None,
                        };
                    }
                    // A return type that was left out is the one the trait gives (spec section 3, [P]).
                    let have = self.fns[&key].ret;
                    if self.types.is_unbound_any(have) {
                        let want = self.subst(method.ret, &filled);
                        let line = self.fns[&key].line;
                        if let Err(error) = self.unify(want, have, line, "the result of this method") {
                            self.errors.push(error);
                        }
                    }
                    let Some(front) = self.argument_fronts(&takes[&key], skip, &wanted) else {
                        let short = trait_name.rsplit('.').next().unwrap_or(&trait_name);
                        let name = match super::ops::op_symbol(&method.name) { "?" => &method.name, symbol => symbol };
                        let message = format!("`{name}` must match `{short}.{name}`: a value stands in for its borrow only when it can be copied");
                        self.errors.push(Error::new(self.fns[&key].line, "type-mismatch", message));
                        continue;
                    };
                    methods.push((index, key, wrap));
                    fronts.push(front);
                    ups.push(up);
                }
                if methods.len() == sig.methods.len() {
                    let mut shapes = Vec::new();
                    if !sig.params.is_empty() {
                        for method in &sig.methods {
                            let params = method.params.iter().map(|param| self.subst(*param, &filled)).collect();
                            let ret = self.subst(method.ret, &filled);
                            // Rust has a `&String` where the trait says `&T`, and that cannot be made out of a `&str`.
                            if self.types.lent_text(method.ret, ret) {
                                let short = trait_name.rsplit('.').next().unwrap_or(&trait_name);
                                let line = self.types.structs.iter().position(|item| item.name == owner).map_or(0, |id| self.struct_decls[id].line);
                                self.errors.push(Error::not_supported(line, &format!("`{}` of `{short}` gives a borrow of a text here, and that for a trait with type arguments, is", method.name)));
                            }
                            shapes.push((params, ret));
                        }
                    }
                    self.types.impls.push(ImplRust { trait_rust: self.types.traits[at].rust.clone(), args: trait_args, shapes, owner: ty, methods, fronts, ups, by_type: self.by_type.contains(&(owner.clone(), trait_name.clone())) });
                }
            }
        }
    }

    /// The version of a method of an operator trait that this type wrote, when it has the shape that the trait asks for. The second
    /// part is true for a function that gives a plain value where the trait asks for an `Option`.
    fn op_version(&mut self, owner: &str, method: &TraitMethod, filled: &HashMap<usize, Ty>, given: &HashMap<usize, Ty>) -> Option<(String, bool)> {
        let full = format!("{owner}.{}", method.name);
        let keys: Vec<String> = self.versions.get(&full).into_iter().flatten().chain(self.trait_only.get(&full)).cloned().collect();
        let asked: Vec<Ty> = method.params.iter().map(|param| self.subst(*param, filled)).collect();
        let ret = self.subst(method.ret, filled);
        let inner = match self.types.parts(ret) { Some((Head::Optional, parts)) => Some(parts[0]), _ => None };
        for key in keys {
            let sig = self.fns[&key].clone();
            let takes: Vec<Ty> = sig.params.iter().map(|param| self.subst(*param, given)).collect();
            let have = self.subst(sig.ret, given);
            let lent = takes.first().is_some_and(|own| matches!(self.types.parts(*own), Some((Head::Ref, _))));
            let same = asked.iter().zip(takes.iter().skip(1)).all(|(a, b)| self.same_type(self.peel(*a).0, self.peel(*b).0));
            if !lent || !same || self.argument_fronts(&takes, 1, &asked).is_none() || (sig.panics && !method.panics) {
                continue;
            }
            // A result that is left out is the one the trait gives.
            if self.same_type(have, ret) || self.types.is_unbound_any(have) {
                return Some((key, false));
            }
            if inner.is_some_and(|inner| self.same_type(have, inner)) {
                return Some((key, true));
            }
        }
        None
    }

    /// Can a child have this trait from its parent? Each method takes `self`, because only those come from a parent, and none
    /// takes or gives `Self`: that is the parent, and a child is no parent. The traits it builds on must allow it too.
    pub(super) fn trait_goes_down(&self, trait_name: &str) -> bool {
        let names = |ty: Ty, param: usize| {
            fn inside(types: &crate::types::Types, ty: Ty, param: usize) -> bool {
                match types.parts(ty) {
                    Some((Head::Param(id), _)) => id == param,
                    Some((_, parts)) => parts.iter().any(|part| inside(types, *part, param)),
                    None => false,
                }
            }
            inside(&self.types, ty, param)
        };
        let Ok(family) = self.trait_family(trait_name, 0) else { return false };
        // A trait that Rust supplies has no signature here: what its declaration says counts. One that asks for nothing
        // (`Copy`, `Clone`, `Send`) is about the value itself, and the child answers for its own.
        let supplied = |member: &String| {
            let decl = &self.trait_decls[member];
            let says_self = |function: &Function| function.params.iter().filter(|param| param.name != "self").map(|param| &param.ty).chain(&function.ret).any(super::classes::names_self);
            decl.native && !(decl.functions.is_empty() && decl.params.is_empty()) && !decl.functions.iter().any(says_self)
        };
        family.iter().all(|member| {
            supplied(member) ||
            self.trait_sigs.get(member).is_some_and(|sig| {
                sig.methods.iter().all(|method| method.self_kind.is_some() && !names(method.ret, sig.self_param) && !method.params.iter().any(|param| names(*param, sig.self_param)))
            })
        })
    }

    /// A child class has the traits of its parent (section 6), with the type arguments that the child gives to the parent.
    fn inherited_traits(&mut self) {
        let mut order: Vec<usize> = (0..self.types.structs.len()).filter(|id| self.parent_of(*id).is_some()).collect();
        order.sort_by_key(|id| self.depth(*id));
        for id in order {
            let parent = self.parent_of(id).expect("filtered above");
            let (child, above) = (self.types.structs[id].name.clone(), self.types.structs[parent].name.clone());
            let own: Vec<Ty> = self.types.structs[id].params.clone().iter().map(|param| self.types.con(Head::Param(*param), Vec::new())).collect();
            let ty = self.types.con(Head::Struct(id), own);
            let Some((_, args)) = self.parent_of_ty(ty).and_then(|ty| self.types.parts(ty)) else { continue };
            let map: HashMap<usize, Ty> = self.types.structs[parent].params.iter().copied().zip(args).collect();
            for (name, marked) in self.owner_traits.get(&above).cloned().unwrap_or_default() {
                if !self.trait_goes_down(&name) {
                    continue;
                }
                for mut given in self.trait_given.get(&(above.clone(), name.clone())).cloned().unwrap_or_default() {
                    given.tys = given.tys.into_iter().map(|ty| self.subst(ty, &map)).collect();
                    given.above = true;
                    let has = self.trait_given.get(&(child.clone(), name.clone())).is_some_and(|list| list.iter().any(|have| have.tys.len() == given.tys.len() && have.tys.iter().zip(&given.tys).all(|(a, b)| self.same_type(*a, *b))));
                    if !has && given.block.is_none() {
                        self.trait_given.entry((child.clone(), name.clone())).or_default().push(given);
                    }
                }
                let has = self.owner_traits.entry(child.clone()).or_default();
                if !has.iter().any(|(have, _)| *have == name) {
                    has.push((name, marked));
                }
            }
        }
    }

    /// The versions that one trait asks for twice must be clear by the overload rules (section 3, Plan D7). `T` stands for any
    /// type, the same one on both sides.
    fn clear_versions(&mut self) {
        let mut keys: Vec<(String, String)> = self.trait_given.keys().cloned().collect();
        keys.sort();
        let mut said: Vec<usize> = Vec::new();
        for key in keys {
            let list = self.trait_given[&key].clone();
            let Some(sig) = self.trait_sigs.get(&key.1).cloned() else { continue };
            'pairs: for (at, second) in list.iter().enumerate() {
                for first in &list[..at] {
                    if first.tys.is_empty() || second.tys.is_empty() {
                        continue;
                    }
                    let Some((method, why)) = self.versions_clash(&key.0, &sig, first, second) else { continue };
                    // Rust cannot choose there, so it gets one `impl` for each type (`checker/copies.rs`).
                    if first.above && second.above || why.is_empty() {
                        self.by_type.insert(key.clone());
                        continue;
                    }
                    let short = key.1.rsplit('.').next().unwrap_or(&key.1).to_string();
                    let text = |this: &Self, given: &Given| format!("`{short}<{}>`", given.tys.iter().map(|ty| this.types.type_text(*ty)).collect::<Vec<_>>().join(", "));
                    let owner = key.0.rsplit('.').next().unwrap_or(&key.0);
                    let of = method.as_ref().map_or(String::new(), |method| format!("the two versions of `{}` ", match super::ops::op_symbol(method) { "?" => method.clone(), symbol => symbol.to_string() }));
                    let hint = if method.is_some() && why.starts_with("could") { "; write `over fn` on the version that takes fewer types" } else { "" };
                    let message = format!("`{owner}` cannot have both {} and {}: {of}{why}{hint}", text(self, first), text(self, second));
                    let line = first.line.max(second.line);
                    // The body that the second one misses is no news then.
                    self.errors.retain(|error| error.line != line || error.code != "missing-method");
                    self.errors.push(Error::new(line, "overlap", message));
                    said.push(line);
                    break 'pairs;
                }
            }
            // A method that gives the borrow back would need a lifetime that C* cannot write. As an argument it needs none.
            let mut given_back = Vec::new();
            sig.methods.iter().for_each(|method| self.params_in(method.ret, &mut given_back));
            for given in list.iter().filter(|given| given.direct && !given.above && !given.args.is_empty()) {
                let borrowed = given.tys.iter().zip(&sig.params).any(|(ty, param)| given_back.contains(param) && self.holds_borrow(*ty));
                if borrowed && !said.contains(&given.line) {
                    let short = key.1.rsplit('.').next().unwrap_or(&key.1);
                    self.errors.push(Error::not_supported(given.line, &format!("a borrowed type as a type argument of `{short}`, which a method of `{short}` gives back, is")));
                }
            }
        }
    }

    /// Of the methods that the type `owner` has for these two sets of type arguments: is one `over` the other?
    fn over_between(&self, owner: &str, sig: &TraitSig, method: &str, first: &Given, second: &Given) -> bool {
        let Some(asked) = sig.methods.iter().find(|item| item.name == method) else { return false };
        let skip = usize::from(asked.self_kind.is_some());
        let keys = self.versions.get(&format!("{owner}.{method}")).cloned().unwrap_or_default();
        let none = HashMap::new();
        let key_of = |given: &Given| {
            let map: HashMap<usize, Ty> = sig.params.iter().copied().zip(given.tys.iter().copied()).collect();
            keys.iter().find(|key| {
                let mine = &self.fns[*key].params;
                mine.len() == asked.params.len() + skip && mine[skip..].iter().zip(&asked.params).all(|(have, want)| self.same_filled(*have, &none, *want, &map))
            })
        };
        let (Some(a), Some(b)) = (key_of(first), key_of(second)) else { return false };
        [(a, b), (b, a)].iter().any(|(winner, loser)| self.over_beats.get(*winner).is_some_and(|losers| losers.contains(loser)))
    }

    /// Why one trait with these two sets of type arguments is not clear, if it is not: the method, and the reason. No reason
    /// when `over` says which version is meant.
    fn versions_clash(&mut self, owner: &str, sig: &TraitSig, first: &Given, second: &Given) -> Option<(Option<String>, String)> {
        // `Vec<i32> impl Holds<i32>` and `Vec<str> impl Holds<str>`: no type is both.
        let named = |given: &Given, at: usize| given.params.get(at).and_then(|param| self.types.params[*param].is);
        if (0..first.params.len()).any(|at| matches!((named(first, at), named(second, at)), (Some(a), Some(b)) if !self.same_type(a, b))) {
            return None;
        }
        let snapshot = self.snapshot();
        // Each type argument of the type is one unknown type, for both.
        let mut fresh: HashMap<usize, Ty> = HashMap::new();
        let mut open = |this: &mut Self, given: &Given| -> Vec<Ty> {
            for ty in &given.tys {
                let mut inside = Vec::new();
                this.params_in(*ty, &mut inside);
                for param in inside {
                    let name = given.params.iter().position(|own| *own == param).unwrap_or(param);
                    let made = *fresh.entry(name).or_insert_with(|| this.types.new_var(Kind::Any));
                    fresh.insert(param, made);
                }
            }
            given.tys.iter().map(|ty| this.subst(*ty, &fresh)).collect()
        };
        let (a, b) = (open(self, first), open(self, second));
        let mut clash = None;
        for method in &sig.methods {
            let fill = |this: &mut Self, args: &[Ty], ty: Ty| this.subst(ty, &sig.params.iter().copied().zip(args.iter().copied()).collect());
            let pairs: Vec<(Ty, Ty)> = method.params.iter().map(|param| (fill(self, &a, *param), fill(self, &b, *param))).collect();
            let same = pairs.iter().all(|(x, y)| self.same_type(*x, *y));
            let (left, right) = (fill(self, &a, method.ret), fill(self, &b, method.ret));
            if same && self.same_type(left, right) {
                continue;
            }
            let inner = self.snapshot();
            let meets = pairs.iter().all(|(x, y)| self.places_meet(*x, *y));
            self.restore(inner);
            if meets {
                if !same && self.over_between(owner, sig, &method.name, first, second) {
                    clash = Some((None, String::new()));
                    continue;
                }
                clash = Some((Some(method.name.clone()), if same { "differ only in what they give".to_string() } else { "could take the same arguments (section 3)".to_string() }));
                break;
            }
        }
        // Without a method that names them, they still cannot be one and the same.
        if clash.is_none() && a.iter().zip(&b).all(|(x, y)| self.unify(*x, *y, 0, "a type argument").is_ok()) {
            clash = Some((None, "they could be the same".to_string()));
        }
        self.restore(snapshot);
        clash
    }

    /// Can one value fit both places? As `place_overlaps`, for types that still have an unknown part.
    fn places_meet(&mut self, a: Ty, b: Ty) -> bool {
        if self.place_overlaps(a, b) {
            return true;
        }
        let lent = |this: &Self, ty: Ty| match this.types.parts(ty) { Some((Head::Ref | Head::RefMut, parts)) => Some(parts[0]), _ => None };
        let mut ways = vec![(a, b)];
        match (lent(self, a), lent(self, b)) {
            (Some(x), Some(y)) => {
                ways.push((x, y));
                // A list can be passed as a slice.
                if let (Some((Head::Slice, p)), Some((Head::Vec | Head::Array(_), q))) | (Some((Head::Vec | Head::Array(_), p)), Some((Head::Slice, q))) = (self.types.parts(x), self.types.parts(y)) {
                    ways.push((p[0], q[0]));
                }
            }
            (Some(x), None) if self.types.copyable(b) || self.types.parts(b).is_none() => ways.push((x, b)),
            (None, Some(y)) if self.types.copyable(a) || self.types.parts(a).is_none() => ways.push((a, y)),
            _ => {}
        }
        for (x, y) in ways {
            let snapshot = self.snapshot();
            if self.unify(x, y, 0, "an argument").is_ok() {
                return true;
            }
            self.restore(snapshot);
        }
        false
    }

    /// What the Rust `impl` writes before each argument when this method serves a trait that asks for `wanted`: nothing for the
    /// same type, `*` where the trait lends a copyable value, `&` where the trait gives a value. `None` when it does not fit.
    fn argument_fronts(&self, takes: &[Ty], skip: usize, wanted: &[Ty]) -> Option<Vec<&'static str>> {
        let mine = takes.get(skip..)?;
        if mine.len() != wanted.len() {
            return None;
        }
        mine.iter().zip(wanted).map(|(have, want)| {
            let lent = |ty: Ty| match self.types.parts(ty) { Some((Head::Ref, parts)) => Some(parts[0]), _ => None };
            match (lent(*have), lent(*want)) {
                _ if self.same_type(*have, *want) => Some(""),
                (None, Some(inner)) if self.same_type(*have, inner) && self.types.copyable(*have) => Some("*"),
                (Some(inner), None) if self.same_type(inner, *want) => Some("&"),
                // Not known yet (a result that is worked out later), or a mistake that is reported elsewhere.
                (None, None) | (Some(_), Some(_)) => Some(""),
                _ => None,
            }
        }).collect()
    }

    /// Writing an operator satisfies its trait (section 5): a class that writes `fn +` has `Add` without saying so. That is
    /// each trait of std for one operator, with or without the function of it. The type arguments of the trait come from the method:
    /// `fn *(&self, factor: f64) -> Self` gives `Scale<f64>`. The shapes must match.
    fn operator_traits(&mut self) {
        let mut classes: Vec<String> = self.struct_ids.iter().filter(|(_, id)| self.types.structs[**id].class).map(|(name, _)| name.clone()).collect();
        classes.sort();
        let mut operators: Vec<(String, TraitSig)> = self.trait_sigs.iter()
            .filter(|(name, sig)| crate::mode::std_line(self.trait_decls[*name].line) && sig.methods.first().is_some_and(|first| first.name.starts_with("op_")) && sig.methods[1..].iter().all(|method| self.op_function(name, &method.name)))
            .map(|(name, sig)| (name.clone(), sig.clone()))
            .collect();
        operators.sort_by(|a, b| a.0.cmp(&b.0));
        for (trait_name, sig) in operators {
            let wanted = &sig.methods[0];
            for class in &classes {
                let id = self.struct_ids[class];
                let own = self.types.structs[id].params.clone();
                let mut found: Vec<(Sig, Vec<Ty>, bool)> = Vec::new();
                // `a / b` comes from a `div` that gives an `Option`, so that is enough to have `Div!`.
                if self.op_defaults.contains_key(&(trait_name.clone(), wanted.name.clone())) && !self.versions.contains_key(&format!("{class}.{}", wanted.name)) {
                    let args: Vec<Ty> = own.iter().map(|param| self.types.con(Head::Param(*param), Vec::new())).collect();
                    let filled = HashMap::from([(sig.self_param, self.types.con(Head::Struct(id), args))]);
                    let from = sig.methods[1..].iter().any(|method| self.op_version(class, method, &filled, &HashMap::new()).is_some_and(|(_, plain)| !plain));
                    let has = self.owner_traits.entry(class.clone()).or_default();
                    if from && !has.iter().any(|(name, _)| *name == trait_name) {
                        has.push((trait_name.clone(), true));
                    }
                    continue;
                }
                for key in self.versions.get(&format!("{class}.{}", wanted.name)).cloned().unwrap_or_default() {
                    let mine = self.fns[&key].clone();
                    // An operator in a block with bounds gives the trait under that condition.
                    let block = mine.generics.len() >= own.len() && mine.generics.iter().take(own.len()).any(|generic| self.types.params[*generic].widened_from.is_some());
                    let ids: Vec<usize> = if block { mine.generics.iter().take(own.len()).copied().collect() } else { own.clone() };
                    let args: Vec<Ty> = ids.iter().map(|param| self.types.con(Head::Param(*param), Vec::new())).collect();
                    let ty = self.types.con(Head::Struct(id), args);
                    let mut map = HashMap::from([(sig.self_param, ty)]);
                    // The type arguments of the trait are what the method has in their place.
                    for param in &sig.params {
                        let given = wanted.params.iter().zip(mine.params.iter().skip(1)).find_map(|(asked, have)| {
                            matches!(self.types.parts(self.peel(*asked).0), Some((Head::Param(at), _)) if at == *param).then(|| self.peel(*have).0)
                        });
                        map.extend(given.map(|given| (*param, given)));
                    }
                    if !sig.params.iter().all(|param| map.contains_key(param)) {
                        continue;
                    }
                    let asked: Vec<Ty> = wanted.params.iter().map(|param| self.subst(*param, &map)).collect();
                    let ret = self.subst(wanted.ret, &map);
                    if self.argument_fronts(&mine.params, 1, &asked).is_none() || !asked.iter().zip(mine.params.iter().skip(1)).all(|(a, b)| self.same_type(self.peel(*a).0, self.peel(*b).0)) || !self.same_type(mine.ret, ret) {
                        continue;
                    }
                    // `/!` alone cannot give a `div` that never panics.
                    if mine.panics && !sig.methods[1..].iter().all(|method| self.op_version(class, method, &map, &HashMap::new()).is_some()) {
                        continue;
                    }
                    let given: Vec<Ty> = sig.params.iter().map(|param| map[param]).collect();
                    // With `*` by itself and `*` by a number, the number is the one that scales.
                    let by_itself = given.iter().any(|given| self.same_type(*given, ty));
                    found.push((mine, given, by_itself));
                }
                // The header says it. With type arguments, `*` by each kind of number is one more (Plan D7).
                if self.owner_traits.get(class).is_some_and(|has| has.iter().any(|(name, _)| *name == trait_name)) {
                    continue;
                }
                if found.iter().any(|(_, given, by_itself)| !by_itself && !given.is_empty()) {
                    found.retain(|(_, _, by_itself)| !by_itself);
                } else {
                    found.truncate(1);
                }
                for (mine, given, _) in found {
                let ids: Vec<usize> = mine.generics.iter().take(own.len()).copied().collect();
                let block = mine.generics.len() >= own.len() && ids.iter().any(|generic| self.types.params[*generic].widened_from.is_some());
                if !given.is_empty() {
                    let back: HashMap<usize, Ty> = if block { ids.iter().copied().zip(own.iter().map(|param| self.types.con(Head::Param(*param), Vec::new())).collect::<Vec<_>>()).collect() } else { HashMap::new() };
                    let tys: Vec<Ty> = given.into_iter().map(|ty| self.subst(ty, &back)).collect();
                    let list = self.trait_given.get(&(class.clone(), trait_name.clone())).cloned().unwrap_or_default();
                    if list.iter().any(|have| have.tys.iter().zip(&tys).all(|(a, b)| self.same_type(*a, *b))) {
                        continue;
                    }
                    let line = mine.line;
                    self.trait_given.entry((class.clone(), trait_name.clone())).or_default().push(Given { args: Vec::new(), scope: Vec::new(), line, marked: mine.panics, block: block.then_some(mine.id), params: Vec::new(), tys, direct: true, above: false });
                }
                if block {
                    if !sig.params.is_empty() || !self.cond_traits.iter().any(|cond| cond.class == *class && cond.name == trait_name) {
                        self.cond_traits.push(CondTrait { class: class.clone(), name: trait_name.clone(), marked: mine.panics, params: ids, needs_vec: false, id: mine.id });
                    }
                } else {
                    let has = self.owner_traits.entry(class.clone()).or_default();
                    if !has.iter().any(|(name, _)| *name == trait_name) {
                        has.push((trait_name.clone(), mine.panics));
                    }
                }
                }
            }
        }
    }

    /// `T.zero()` where `T` is a type argument: a function without `self` of one of its bounds (step N1).
    /// Gives the type of the call, or `None` when the name is not a type argument.
    pub(super) fn static_bound_call(&mut self, expr: &mut Expr, said: Option<Vec<Ty>>) -> Result<Option<Ty>> {
        let line = expr.line;
        let ExprKind::Method { target, path, marked, args, .. } = &mut expr.kind else { return Ok(None) };
        let ExprKind::Name(type_name) = &target.kind else { return Ok(None) };
        if path.len() != 1 || self.lookup(type_name).is_some() {
            return Ok(None);
        }
        let Some(param_ty) = self.type_params.iter().rev().find_map(|map| map.get(type_name).copied()) else { return Ok(None) };
        let Some((Head::Param(id), _)) = self.types.parts(param_ty) else { return Ok(None) };
        let info = self.types.params[id].clone();
        let name = path[0].clone();
        let ways = self.bound_ways(&info, param_ty, &name, line)?;
        let found = if ways.is_empty() { None } else { Some(self.pick_way(param_ty, &info.name, &name, ways, *marked, args, line)?) };
        let Some(BoundWay { trait_name, method, marked: marked_bound, args: trait_args, .. }) = found else {
            let message = format!("`{}` has no function `{name}`; only its bounds give functions (section 6)", info.name);
            return Err(Error::new(line, "no-method", message));
        };
        if method.self_kind.is_some() {
            let message = format!("`{name}` takes `self`, so call it on a value: `x.{name}()`");
            return Err(Error::new(line, "wrong-kind", message));
        }
        match (method.panics, marked_bound, *marked) {
            (true, true, false) => {
                let message = format!("`{name}` may panic here, because the bound is `{}!`; write `.{name}!()`", trait_name.rsplit('.').next().unwrap_or(&trait_name));
                return Err(Error::new(line, "missing-mark", message));
            }
            (true, true, true) => self.note_panic(line, &format!("it calls `{name}!`")),
            (_, _, true) => {
                let message = format!("`{name}` cannot panic here, so call it as `.{name}()`");
                return Err(Error::new(line, "wrong-mark", message));
            }
            _ => {}
        }
        let slots = self.way_arguments(&name, &method, args, line)?;
        let map = self.way_map(param_ty, &trait_name, &trait_args);
        let WayValues { values, first, fills, ret } = self.way_values((&trait_name, &name, &method), args, &slots, &map, said, line)?;
        expr.kind = ExprKind::BoundStatic { owner: param_ty, trait_rust: trait_rust(&trait_name), trait_args, method: name.clone(), fills, args: values, first: first.map(Box::new) };
        Ok(Some(ret))
    }

    /// Does one of the traits that this type argument is bound by have a method `name`?
    pub(super) fn bound_has(&mut self, info: &ParamInfo, name: &str, line: usize) -> Result<bool> {
        for (bound, _) in &info.bounds {
            for member in self.trait_family(bound, line)? {
                if self.trait_sigs.get(&member).is_some_and(|sig| sig.methods.iter().any(|method| method.name == name)) && !self.op_function(&member, name) {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// `x.draw()` where `x` is a `T` (or a borrow of one): a method of one of its bounds (section 6). Gives the
    /// type of the call, or `None` when the receiver is not a type argument.
    pub(super) fn bound_call(&mut self, expr: &mut Expr, said: Option<Vec<Ty>>) -> Result<Option<Ty>> {
        let line = expr.line;
        let ExprKind::Method { target, path, marked, args, .. } = &mut expr.kind else { return Ok(None) };
        // `shared.look!().speak()`: what a call gives is known when the call is checked.
        let probed = || matches!(target.kind, ExprKind::Call { .. } | ExprKind::Method { .. } | ExprKind::HandUp(_) | ExprKind::Index(..) | ExprKind::Unary(..) | ExprKind::Binary(..));
        let receiver = match self.peek_type(target) {
            Some(ty) => ty,
            None if probed() => {
                let snapshot = self.snapshot();
                let mut probe = target.clone();
                self.place_ok = true;
                let found = self.expr(&mut probe, None).ok().map(|ty| self.types.resolved(ty));
                let Some(found) = found.filter(|ty| matches!(self.types.parts(self.peel(*ty).0), Some((Head::Param(_) | Head::AnyTrait(..), _))) || self.case_bounds(self.peel(*ty).0, &path.join(".")).is_some()) else {
                    self.restore(snapshot);
                    return Ok(None);
                };
                // Its type stands in the tables now, so what was checked is kept.
                *target = probe;
                found
            }
            None => return Ok(None),
        };
        let param_ty = self.peel(receiver).0;
        // `t.label()` on an `&any Named` takes the methods of the trait, as a `T impl Named` does (step A).
        let info = match self.types.parts(param_ty) {
            // `P impl Iterator<T>`: the lazy methods answer (`next`, `map`, `sum`), unless one of its other bounds has the name.
            Some((Head::Param(id), _)) if self.types.params[id].iter_item.is_some() && !self.types.params[id].bounds.iter().any(|(bound, _)| self.trait_sigs.get(bound).is_some_and(|sig| sig.methods.iter().any(|method| method.name == path.join(".")))) => return Ok(None),
            // `v.as<f64>()` on a type argument with `impl As<f64>`: the same as `v as f64` (step GB3).
            Some((Head::Param(id), _)) if path.len() == 1 && path[0].starts_with("op_as_") && path[0] != "op_as_str" && args.is_empty() && self.types.params[id].bound_args.iter().any(|(name, _)| name == "#As") => {
                let written = TypeName { name: path[0]["op_as_".len()..].to_string(), borrowed: false, mutable: false, args: Vec::new(), size: None, line };
                self.place_ok = true;
                let from = self.expr(target, None)?;
                let Some((owner, to)) = self.bound_target(from, &written, false, line)? else { return Ok(None) };
                let value = std::mem::replace(&mut **target, Expr::new(ExprKind::Unit, line));
                let (kind, ty) = self.bound_conversion(value, from, owner, to, false, line);
                expr.kind = kind;
                return Ok(Some(ty));
            }
            // `U impl Unwrap<T>`: the free methods of `fn ^` answer, after `to.option()` (methods.rs).
            Some((Head::Param(id), _)) if self.types.params[id].bound_args.iter().any(|(name, _)| name == "#Unwrap") && self.versions.contains_key(&format!("$Unwrap.{}", path.join("."))) => return Ok(None),
            Some((Head::Param(id), _)) => self.types.params[id].clone(),
            Some((Head::AnyTrait(index, may_panic), _)) => {
                let full = self.types.traits[index].name.clone();
                ParamInfo { name: format!("any {}", full.rsplit('.').next().unwrap_or(&full)), bounds: vec![(full, may_panic)], ..Default::default() }
            }
            // A union that has the trait from its cases (section 7).
            _ => match self.case_bounds(param_ty, &path.join(".")) {
                Some(info) => info,
                None => return Ok(None),
            },
        };
        // `s.sort.by_key(f)` is the variant `sort.by_key` of a catalog the trait asks for (step GB4).
        let written = path.join(".");
        // `T impl Integer` and `T impl Float` have the lines of the blocks for these numbers, unless another bound has the name.
        if (info.int || info.float) && self.is_number_method(&written) && !self.bound_has(&info, &written, line)? {
            return Ok(None);
        }
        let mut name = path[0].clone();
        let ways = self.bound_ways(&info, param_ty, &written, line)?;
        // More than one trait gives it, so the Rust call says which one.
        let many = ways.len() > 1 || ways.iter().any(|way| way.hides);
        let found = match ways.len() {
            0 => None,
            _ => {
                name = ways[0].method.name.clone();
                Some(self.pick_way(param_ty, &info.name, &name, ways, *marked, args, line)?)
            }
        };
        // `clone()` with `Clone` or `Copy`.
        if found.is_none() && name == "clone" && info.clone && args.is_empty() {
            return Ok(None);
        }
        if found.is_none() && path.len() != 1 {
            return Err(Error::new(line, "no-method", format!("`{}` has no method `{written}`", info.name)));
        }
        let Some(BoundWay { trait_name, method, marked: marked_bound, args: trait_args, .. }) = found else {
            let what = match ops::op_symbol(&name) {
                "?" => format!("method `{name}`"),
                symbol => format!("`{symbol}`"),
            };
            let message = format!("`{}` has no {what}; only its bounds give methods (section 6)", info.name);
            return Err(Error::new(line, "no-method", message));
        };
        if method.self_kind.is_none() {
            return Err(Error::not_supported(line, "calling a method without `self` on a type argument is"));
        }
        // Behind `any` the real class is not known, so there is no `Self` to take or to give.
        if matches!(self.types.parts(param_ty), Some((Head::AnyTrait(..), _))) {
            let names_self = method.params.iter().chain([&method.ret]).any(|ty| self.types.describe(*ty).split(|letter: char| !letter.is_alphanumeric() && letter != '_').any(|word| word == "Self"));
            if !method.generics.is_empty() {
                let message = format!("`{name}` has type arguments of its own, and the real class behind `any` is not known; use a type argument, `T impl {}` (section 5, \"`any`\")", trait_name.rsplit('.').next().unwrap_or(&trait_name));
                return Err(Error::new(line, "no-method", message));
            }
            // `impl Iterator<i32>` stands for a type argument too.
            let lists = method.params.iter().any(|ty| matches!(self.types.parts(*ty), Some((Head::Iter, _))));
            let why = if names_self { "mentions `Self`" } else if lists { "takes an `impl Iterator`" } else { "takes `self` itself" };
            if names_self || lists || matches!(method.self_kind, Some((false, _))) {
                let message = format!("`{name}` {why}, and the real class behind `any` is not known; use a type argument, `T impl {}` (section 5, \"`any`\")", trait_name.rsplit('.').next().unwrap_or(&trait_name));
                return Err(Error::new(line, "no-method", message));
            }
        }
        match (method.panics, marked_bound, *marked) {
            (true, true, false) => {
                let message = format!("`{name}` may panic here, because the bound is `{}!`; write `.{name}!()`", trait_name.rsplit('.').next().unwrap_or(&trait_name));
                return Err(Error::new(line, "missing-mark", message));
            }
            (true, true, true) => self.note_panic(line, &format!("it calls `{name}!`")),
            (_, _, true) => {
                let message = format!("`{name}` cannot panic here, so call it as `.{name}()`");
                return Err(Error::new(line, "wrong-mark", message));
            }
            _ => {}
        }
        // `r.reset()` with `fn reset(&mut self)`: `r` must be something that can change.
        if matches!(method.self_kind, Some((true, true))) && matches!(target.kind, ExprKind::Name(_) | ExprKind::Dot(..) | ExprKind::Field(..) | ExprKind::Index(..) | ExprKind::Unbox(_)) {
            let place = self.place(&mut target.clone(), line)?;
            if !place.data_mutable {
                return Err(place.not_mutable(line));
            }
        }
        let slots = self.way_arguments(&name, &method, args, line)?;
        let map = self.way_map(param_ty, &trait_name, &trait_args);
        self.place_ok = true;
        let from = self.expr(target, None)?;
        let WayValues { mut values, mut first, fills, ret } = self.way_values((&trait_name, &name, &method), args, &slots, &map, said, line)?;
        let target = std::mem::replace(target, Box::new(Expr::new(ExprKind::Unit, line)));
        if many || first.is_some() {
            // `<P_A as Tr_Eats<i32>>::m_eat(a, ..)`: the value goes in as the method takes it.
            let lent = matches!(self.types.parts(from), Some((Head::Ref | Head::RefMut, _)));
            let target = match method.self_kind {
                Some((true, mutable)) if !lent => {
                    let (op, head) = if mutable { (UnOp::BorrowMut, Head::RefMut) } else { (UnOp::Borrow, Head::Ref) };
                    let ty = self.types.con(head, vec![from]);
                    Expr::typed(ExprKind::Unary(op, target), line, ty)
                }
                _ => *target,
            };
            match &mut first {
                // The value is worked out before the arguments, as in every call.
                Some(first) => {
                    values.insert(0, Expr::typed(ExprKind::Name(given_name("self")), line, target.ty));
                    first.written.insert(0, (given_name("self"), target));
                }
                None => values.insert(0, target),
            }
            expr.kind = ExprKind::BoundStatic { owner: param_ty, trait_rust: trait_rust(&trait_name), trait_args, method: name.clone(), fills, args: values, first: first.map(Box::new) };
            return Ok(Some(ret));
        }
        let lent = matches!(self.types.parts(from), Some((Head::Ref | Head::RefMut, _)));
        let lend = match method.self_kind { Some((true, mutable)) if !lent => if mutable { "&mut " } else { "&" }, _ => "" };
        let by = Some(crate::ast::BoundBy { owner: param_ty, trait_rust: trait_rust(&trait_name), trait_args, lend });
        expr.kind = ExprKind::BoundCall { target, method: name.clone(), fills, args: values, by };
        Ok(Some(ret))
    }
}

/// The hidden name of an argument that is worked out before the call (`First`).
fn given_name(name: &str) -> String {
    format!("__given_{name}")
}

/// A call through a bound, checked: the values in the order of the method, what comes before them, the type arguments of the
/// method itself, and the result.
struct WayValues {
    values: Vec<Expr>,
    first: Option<First>,
    fills: Vec<Fill>,
    ret: Ty,
}

/// One way to call a method through the bounds of a type argument: the trait, its method, the `!` of the bound, and the type
/// arguments of the trait.
#[derive(Clone)]
pub(super) struct BoundWay {
    pub trait_name: String,
    pub method: TraitMethod,
    pub marked: bool,
    pub args: Vec<Ty>,
    /// Another trait gives this name too, as the function of its operator, so the Rust call names the trait.
    pub hides: bool,
}

impl Checker {
    /// Every trait of the bounds that has a method of this name, once for each set of type arguments (Plan D7).
    pub(super) fn bound_ways(&mut self, info: &ParamInfo, param_ty: Ty, name: &str, line: usize) -> Result<Vec<BoundWay>> {
        let mut ways: Vec<BoundWay> = Vec::new();
        for (bound, marked) in &info.bounds {
            for member in self.trait_family(bound, line)? {
                if ways.iter().any(|way| way.trait_name == member) {
                    continue;
                }
                let Some(sig) = self.trait_sigs.get(&member) else { continue };
                let Some(method) = sig.methods.iter().find(|method| method.name == name).cloned() else { continue };
                let sets = if sig.params.is_empty() { vec![(Vec::new(), *marked)] } else { self.trait_args_all(param_ty, &member) };
                ways.extend(sets.into_iter().map(|(args, marked)| BoundWay { trait_name: member.clone(), method: method.clone(), marked, args, hides: false }));
            }
        }
        // The function that comes with an operator gives way to a method that another bound asks for.
        if ways.iter().any(|way| !self.op_function(&way.trait_name, name)) {
            let before = ways.len();
            ways.retain(|way| !self.op_function(&way.trait_name, name));
            let hides = ways.len() < before;
            ways.iter_mut().for_each(|way| way.hides = hides);
        }
        Ok(ways)
    }

    /// The operator that a type has and the function that it lacks, when that is why it does not have the trait of the operator.
    fn half_operator(&self, ty: Ty, trait_name: &str) -> Option<(String, String)> {
        let Some((Head::Struct(id), _)) = self.types.parts(ty) else { return None };
        let owner = &self.types.structs[id].name;
        let sig = self.trait_sigs.get(trait_name)?;
        let function = sig.methods.iter().find(|method| self.op_function(trait_name, &method.name))?;
        let operator = sig.methods.iter().find(|method| self.versions.contains_key(&format!("{owner}.{}", method.name)))?;
        (operator.name != function.name).then(|| (format!("{}!", ops::op_symbol(&operator.name)), function.name.clone()))
    }

    /// Does every bound of this type argument that has the method `name` give a `Self` for it?
    pub(super) fn bound_gives_self(&self, ty: Ty, name: &str) -> bool {
        let Some((Head::Param(id), _)) = self.types.parts(ty) else { return false };
        let family = self.types.params[id].bounds.iter().flat_map(|(bound, _)| self.trait_family(bound, 0).unwrap_or_default());
        let mut gives = family.filter_map(|member| {
            let sig = self.trait_sigs.get(&member)?;
            let method = sig.methods.iter().find(|method| method.name == name)?;
            Some(matches!(self.types.parts(method.ret), Some((Head::Param(own), _)) if own == sig.self_param))
        }).peekable();
        gives.peek().is_some() && gives.all(|gives| gives)
    }

    /// Is this the function that comes with the operator of the trait, such as `add` of `Add`?
    fn op_function(&self, trait_name: &str, name: &str) -> bool {
        !name.starts_with("op_") && self.op_defaults.contains_key(&(trait_name.to_string(), name.to_string()))
    }

    /// The arguments of a call through a bound or `any`: the place of each in the method. A `T...` takes its part as one.
    fn way_arguments(&mut self, name: &str, method: &TraitMethod, args: &mut Vec<Arg>, line: usize) -> Result<Vec<usize>> {
        let count = method.params.len();
        let defaults: Vec<bool> = method.defaults.iter().map(Option::is_some).collect();
        if let Some((place, shown)) = &method.many {
            let sig = Sig { key: String::new(), line, id: DeclId::default(), params: method.params.clone(), names: method.names.clone(), defaults: defaults.clone(), dots: vec![false; count], many: Some(*place), threads: vec![None; count], ret: method.ret, panics: false, generics: Vec::new(), asks: Vec::new() };
            if let Some((gathered, _)) = self.gather(name, &sig, args, &[], line)? {
                *args = gathered;
                let list = args.iter().find(|arg| arg.gathered()).expect("just gathered").value.clone();
                self.right_count(shown, &list, method.params[*place])?;
            }
        }
        if args.len() != count && !defaults.contains(&true) && args.iter().all(|arg| arg.name.is_none()) {
            let message = format!("`{name}` takes {count} value{}, but got {}", if count == 1 { "" } else { "s" }, args.len());
            return Err(Error::new(line, "wrong-argument-count", message));
        }
        let slots = Self::fill_places(name, &method.names, &defaults, None, args, line)?;
        args.iter_mut().for_each(|arg| arg.name = None);
        Ok(slots)
    }

    /// The arguments of a call through a bound, checked. With type arguments of the method itself, this call says what they are
    /// (`m.both(&3)`, `m.make<i32>()`). `given` is what the call wrote between `<` and `>`.
    fn way_values(&mut self, (trait_name, name, method): (&str, &str, &TraitMethod), args: &mut [Arg], slots: &[usize], map: &HashMap<usize, Ty>, given: Option<Vec<Ty>>, line: usize) -> Result<WayValues> {
        let mut params: Vec<Ty> = method.params.iter().map(|param| self.subst(*param, map)).collect();
        let mut ret = self.subst(method.ret, map);
        let mut fills = Vec::new();
        // A list for an `impl Iterator` is taken as a function takes it.
        let lists = params.iter().any(|ty| matches!(self.types.parts(*ty), Some((Head::Iter, _))));
        if method.generics.is_empty() && !lists {
            for (arg, at) in args.iter_mut().zip(slots) {
                self.trait_argument(&mut arg.value, params[*at])?;
            }
        } else {
            // As for any generic function. A bound may name a type argument of the trait: `H impl Holds<T>`.
            let mut around: Vec<(usize, Ty)> = map.iter().filter(|(id, _)| self.types.params[**id].name != "Self").map(|(id, ty)| (*id, *ty)).collect();
            around.sort_by_key(|(id, _)| *id);
            let generics = around.iter().map(|(id, _)| *id).chain(method.generics.iter().copied()).collect();
            let count = params.len();
            let names = (0..count).map(|at| format!("{name} #{}", at + 1)).collect();
            let sig = Sig { key: String::new(), line, id: DeclId::default(), params, names, defaults: vec![false; count], dots: vec![false; count], many: None, threads: vec![None; count], ret, panics: method.panics, generics, asks: method.asks.clone() };
            if let Some(found) = given.as_ref().and_then(|types| self.given_places(&sig, types)) {
                self.given_kinds(&sig, &found, line)?;
            }
            self.given_types = given;
            let before = around.len();
            self.given_owner = around;
            let sig = self.instantiate(sig, line);
            let made = self.last_fills.split_off(before);
            let places = self.const_places(&method.names, &method.generics);
            self.const_arguments(places.clone(), &method.names, slots, args, &made, line)?;
            fills = made.into_iter().map(Fill::Type).collect();
            let given_all = std::mem::take(&mut self.given_all);
            self.check_arguments(&sig, slots, args, &vec![false; args.len()])?;
            self.given_all = given_all;
            for (index, _, place) in places {
                if let Some(at) = slots.iter().position(|slot| *slot == index) {
                    fills[place] = Fill::Number(Box::new(args[at].value.clone()));
                }
            }
            (params, ret) = (sig.params, sig.ret);
        }
        // The defaults of the trait, for what the call left out.
        let left: Vec<usize> = (0..params.len()).filter(|at| !slots.contains(at)).collect();
        let uses = |at: usize| method.defaults[at].as_ref().map(|value| names_in(value, &method.names[..at])).unwrap_or_default();
        let used: Vec<String> = left.iter().flat_map(|at| uses(*at)).collect();
        let mut made: HashMap<usize, Expr> = HashMap::new();
        for at in &left {
            made.insert(*at, self.trait_default(trait_name, method, *at, &params, map)?);
        }
        if used.is_empty() && slots.is_sorted() {
            made.extend(slots.iter().copied().zip(args.iter().map(|arg| arg.value.clone())));
            let values = (0..params.len()).map(|at| made.remove(&at).expect("written, or a default")).collect();
            return Ok(WayValues { values, first: None, fills, ret });
        }
        let named = |at: usize| Expr::typed(ExprKind::Name(given_name(&method.names[at])), line, params[at]);
        let written = slots.iter().zip(args).map(|(at, arg)| (given_name(&method.names[*at]), arg.value.clone())).collect();
        let mut first = First { written, defaults: Vec::new() };
        let mut values = Vec::new();
        for at in 0..params.len() {
            match made.remove(&at) {
                // Before the call, so that an argument it reads is still there.
                Some(value) if used.contains(&method.names[at]) || !uses(at).is_empty() => {
                    first.defaults.push((given_name(&method.names[at]), value));
                    values.push(named(at));
                }
                Some(value) => values.push(value),
                None => values.push(named(at)),
            }
        }
        Ok(WayValues { values, first: Some(first), fills, ret })
    }

    /// The default of an argument, for one call through a bound. It is read where the trait stands and sees only the arguments
    /// before it, so a variable of the caller with such a name is another one.
    fn trait_default(&mut self, trait_name: &str, method: &TraitMethod, at: usize, params: &[Ty], map: &HashMap<usize, Ty>) -> Result<Expr> {
        let mut value = method.defaults[at].clone().expect("the places are filled");
        if self.bad_defaults.contains(&(trait_name.to_string(), method.name.clone())) {
            return Err(Error::poisoned(value.line));
        }
        let lent = self.names_to_lend(&method.names[..at], params);
        value.walk_mut(&mut |inner| lend_names(inner, &lent));
        let names = map.iter().map(|(id, ty)| (self.types.params[*id].name.clone(), *ty)).collect();
        let result = self.in_trait(trait_name, names, |this| {
            for (name, ty) in method.names[..at].iter().zip(params) {
                let local = Local { argument: true, ..this.local(*ty, false) };
                this.scopes[0].insert(name.clone(), local);
            }
            this.trait_argument(&mut value, params[at])
        });
        result?;
        value.walk_mut(&mut |part| {
            if let ExprKind::Name(name) = &mut part.kind {
                if method.names[..at].contains(name) {
                    *name = given_name(name);
                }
            }
            true
        });
        Ok(value)
    }

    /// Checks something that stands in the header of a trait: the names around it, and none of the variables here.
    fn in_trait<R>(&mut self, trait_name: &str, names: HashMap<String, Ty>, check: impl FnOnce(&mut Self) -> R) -> R {
        let scope = std::mem::replace(&mut self.scope, self.trait_decls[trait_name].scope.clone());
        let scopes = std::mem::replace(&mut self.scopes, vec![HashMap::new()]);
        let type_params = std::mem::replace(&mut self.type_params, vec![names]);
        let panic = self.first_panic.take();
        let result = check(self);
        (self.scope, self.scopes, self.type_params, self.first_panic) = (scope, scopes, type_params, panic);
        result
    }

    /// The defaults in the traits of the program, each checked once where it stands (section 3).
    pub(super) fn trait_defaults_check(&mut self) {
        let mut traits: Vec<String> = self.trait_sigs.keys().cloned().collect();
        traits.sort();
        for trait_name in traits {
            let sig = self.trait_sigs[&trait_name].clone();
            for method in &sig.methods {
                let own = method.generics.iter().chain(&sig.params).chain([&sig.self_param]);
                let names: HashMap<String, Ty> = own.copied().collect::<Vec<_>>().into_iter().map(|id| (self.types.params[id].name.clone(), self.types.con(Head::Param(id), Vec::new()))).collect();
                for (at, value) in method.defaults.iter().enumerate() {
                    let Some(mut value) = value.clone() else { continue };
                    let _file = crate::files::at(value.line);
                    let checked = self.in_trait(&trait_name, names.clone(), |this| {
                        for (name, ty) in method.names[..at].iter().zip(&method.params) {
                            let local = Local { argument: true, ..this.local(*ty, false) };
                            this.scopes[0].insert(name.clone(), local);
                        }
                        this.default_value(&mut value, method.params[at], &method.names[..at], &method.params[..at])
                    });
                    if let Err(error) = checked {
                        self.errors.push(error);
                        self.bad_defaults.insert((trait_name.clone(), method.name.clone()));
                    }
                }
            }
        }
    }

    /// The type arguments that a method of a trait has itself, and those of them that a call can write.
    fn own_params(&mut self, function: &Function, scope: &[String], taken: &[String]) -> Result<(Vec<usize>, Vec<usize>)> {
        if let Some(generic) = function.generics.iter().find(|generic| taken.contains(&generic.name)) {
            return Err(Error::new(function.line, "name-taken", format!("`{}` is already a type argument of the trait, so the method cannot take it again", generic.name)));
        }
        // The names in its bounds are read where the trait stands.
        let map = self.generic_params(&Function { scope: scope.to_vec(), ..function.clone() })?;
        let ids: Vec<usize> = function.generics.iter().filter_map(|generic| match self.types.parts(map[&generic.name]) { Some((Head::Param(id), _)) => Some(id), _ => None }).collect();
        for (id, generic) in ids.iter().zip(&function.generics) {
            self.types.params[*id].rust = crate::names::own_param_name(&generic.name);
        }
        let asks = ids.iter().zip(&function.generics).filter(|(_, generic)| !generic.name.starts_with("impl#")).map(|(id, _)| *id).collect();
        Ok((ids, asks))
    }

    /// The arguments that are `const`: their place, their type, and the place of the type argument that they fill.
    pub(super) fn const_places(&self, names: &[String], generics: &[usize]) -> Vec<(usize, Prim, usize)> {
        names.iter().enumerate().filter_map(|(index, name)| {
            let place = generics.iter().position(|id| self.types.params[*id].fn_const && self.types.params[*id].name == *name)?;
            Some((index, self.types.params[generics[place]].const_ty?, place))
        }).collect()
    }

    /// `roll(6)` for `fn roll(const sides: i32)`: those arguments must be known while compiling.
    pub(super) fn const_arguments(&mut self, places: Vec<(usize, Prim, usize)>, names: &[String], slots: &[usize], args: &mut [Arg], fills: &[Ty], line: usize) -> Result<()> {
        for (index, wanted, place) in places {
            let Some(at) = slots.iter().position(|slot| *slot == index) else { continue };
            // The `const` argument of the function around goes on as it is.
            if let Some(ty) = self.const_param_expr(&mut args[at].value) {
                if ty != Ty::Prim(wanted) {
                    let message = format!("this is {}, but `{}` is needed here", self.types.describe(ty), wanted.name());
                    return Err(Error::new(args[at].value.line, "type-mismatch", message));
                }
                // `[i32; n]` in the result has that name too.
                if let (ExprKind::ConstParam { id, .. }, Some(made)) = (&args[at].value.kind, fills.get(place).copied()) {
                    let around = self.types.con(Head::Param(*id), Vec::new());
                    let made = self.types.with_consts(made);
                    self.unify(made, around, line, &format!("the `const` argument `{}`", names[index]))?;
                }
                continue;
            }
            let known = self.eval_known(&args[at].value)?;
            // The value is written as it is: Rust gets the number, not a call that it cannot run there.
            match self.known_as(&args[at].value, known, wanted)?.value {
                Value::Int(v) => {
                    args[at].value.kind = ExprKind::Int(v);
                    if let (Some(made), Ok(number)) = (fills.get(place).copied(), i64::try_from(v)) {
                        let number = self.types.con(Head::ConstArg(number), Vec::new());
                        let made = self.types.with_consts(made);
                        self.unify(made, number, line, &format!("the `const` argument `{}`", names[index]))?;
                    }
                }
                Value::Bool(v) => {
                    self.number_plain(fills.get(place).copied(), i64::from(v));
                    args[at].value.kind = ExprKind::Bool(v);
                }
                Value::Char(v) => {
                    self.number_plain(fills.get(place).copied(), i64::from(u32::from(v)));
                    args[at].value.kind = ExprKind::Char(v);
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// The way that a call means: as for any function with several versions (section 3, `pick_version`).
    fn pick_way(&mut self, owner: Ty, shown: &str, name: &str, ways: Vec<BoundWay>, marked: bool, args: &mut [Arg], line: usize) -> Result<BoundWay> {
        // One method that two traits ask for in the same words has one body, so it does not matter which one is called.
        let mut different: Vec<(BoundWay, Vec<Ty>, Ty)> = Vec::new();
        for way in ways {
            let map = self.way_map(owner, &way.trait_name, &way.args);
            let params: Vec<Ty> = way.method.params.iter().map(|param| self.subst(*param, &map)).collect();
            let ret = self.subst(way.method.ret, &map);
            let known = different.iter().any(|(other, theirs, gives)| other.method.panics == way.method.panics && theirs.len() == params.len() && theirs.iter().zip(&params).all(|(a, b)| self.same_type(*a, *b)) && self.same_type(*gives, ret));
            if !known {
                different.push((way, params, ret));
            }
        }
        if different.len() == 1 {
            return Ok(different.remove(0).0);
        }
        let shown = format!("{shown}.{name}");
        let kept = self.versions.remove(&shown);
        let mut keys = Vec::new();
        for (at, (way, params, ret)) in different.iter().enumerate() {
            let key = format!("{shown}#way{at}");
            let count = params.len();
            let (names, defaults) = (way.method.names.clone(), way.method.defaults.iter().map(Option::is_some).collect());
            let params = params.iter().map(|param| self.lent_text(*param).unwrap_or(*param)).collect();
            let sig = Sig { key: key.clone(), line, id: DeclId::default(), params, names, defaults, dots: vec![false; count], many: way.method.many.as_ref().map(|(place, _)| *place), threads: vec![None; count], ret: *ret, panics: way.method.panics && way.marked, generics: Vec::new(), asks: Vec::new() };
            self.fns.insert(key.clone(), sig);
            keys.push(key);
        }
        self.versions.insert(shown.clone(), keys.clone());
        let picked = self.pick_version(&shown, marked, args, line);
        for key in &keys {
            self.fns.remove(key);
        }
        match kept {
            Some(kept) => self.versions.insert(shown, kept),
            None => self.versions.remove(&shown),
        };
        let (key, _) = picked?;
        let at = keys.iter().position(|have| *have == key).expect("one of them");
        Ok(different.swap_remove(at).0)
    }

    /// `Self` and the type arguments of the trait, for a call on this type.
    fn way_map(&self, owner: Ty, trait_name: &str, args: &[Ty]) -> HashMap<usize, Ty> {
        let sig = &self.trait_sigs[trait_name];
        std::iter::once((sig.self_param, owner)).chain(sig.params.iter().copied().zip(args.iter().copied())).collect()
    }
}

/// The Rust name of a trait of the program.
pub(super) use crate::names::{param_name, method_name as method_rust, trait_name as trait_rust};

impl Checker {
    /// A `&str` inside another type cannot go where a function or a type asks for a `&T` inside it: `Option<&T>` with a `str`
    /// for `T`. A `&T` of its own, and one in the header of a function value, are fine.
    pub(super) fn lent_texts_inside(&mut self, program: &Program) {
        fn holds(this: &Checker, ty: Ty, top: bool, found: &mut Vec<usize>) {
            match this.types.parts(ty) {
                Some((Head::Fn { .. }, _)) | None => {}
                Some((Head::Ref, inner)) if matches!(this.types.parts(inner[0]), Some((Head::Param(_), _))) => {
                    if let (false, Some((Head::Param(id), _))) = (top, this.types.parts(inner[0])) {
                        found.push(id);
                    }
                }
                Some((Head::Ref | Head::RefMut, inner)) => holds(this, inner[0], false, found),
                Some((_, parts)) => parts.into_iter().for_each(|part| holds(this, part, false, found)),
            }
        }
        let mut errors = Vec::new();
        for function in &program.functions {
            function.body.walk(&mut |part| {
                let (params, fills, asked): (&[usize], Vec<Ty>, Vec<Ty>) = match &part.kind {
                    ExprKind::Call { name, fills, .. } => match self.fns.get(name.strip_prefix("glob.").unwrap_or(name)) {
                        Some(sig) if !crate::mode::std_line(sig.line) => (&sig.generics, fills.clone(), sig.params.clone()),
                        _ => return true,
                    },
                    ExprKind::StructLit { id, own, .. } if !crate::mode::std_line(self.struct_decls[*id].line) => {
                        let info = &self.types.structs[*id];
                        (&info.params, self.types.parts(*own).map_or(Vec::new(), |(_, parts)| parts), info.fields.iter().map(|(_, ty)| *ty).collect())
                    }
                    _ => return true,
                };
                for ty in asked {
                    let mut found = Vec::new();
                    holds(self, ty, true, &mut found);
                    let text = found.iter().any(|id| params.iter().position(|param| param == id).and_then(|at| fills.get(at)).is_some_and(|fill| matches!(self.kind(*fill), K::Str | K::Ascii)));
                    if text {
                        errors.push(Error::not_supported(part.line, &format!("a borrowed text for the `&{}` inside `{}` is", self.types.params[found[0]].name, self.types.type_text(ty))));
                        break;
                    }
                }
                true
            });
        }
        self.errors.append(&mut errors);
    }
}
