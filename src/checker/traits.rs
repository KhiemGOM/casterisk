//! Traits (section 6). A trait is checked by itself, then each type that takes it gets a copy of the bodies
//! that come with it, with `Self` filled in. After that, its methods are normal methods of the type, so the rest
//! of the checker and the writer need nothing new. Generics and `any` (steps G and A) add the Rust traits.

use super::*;

/// What a type that takes traits needs: its full name, its short name, its line, and the `cat` of its methods.
struct Owner {
    full: String,
    short: String,
    /// The type arguments that `Self` has in a block for a built-in type: `T` of `Vec<T>`.
    args: Vec<String>,
    /// The type arguments of a type of the program, as its class or its block names them. `Bag<T>` is `Self` there.
    params: Vec<String>,
    line: usize,
}

/// What a parent class brings to its child.
struct Above<'a> {
    /// The traits of its header, and the same with the type arguments that it gives them.
    traits: Vec<String>,
    given: HashSet<(String, Vec<String>)>,
    /// Its methods with `self`.
    methods: Vec<&'a Function>,
    /// It has no type arguments, so its types can be compared as they are written.
    plain: bool,
}

/// A trait that a header or a block asks for, with one set of type arguments. `direct` when it is written there itself.
struct Asked {
    name: String,
    marked: bool,
    args: Vec<TypeName>,
    direct: bool,
}

/// The method that a function of a type is, as a trait names it: `eat.fast` for `zoo.Cat.eat.fast`, and `eat` for `zoo.Cat.eat.eat`.
fn method_of(name: &str, owner: &str) -> String {
    match name.strip_prefix(owner).and_then(|rest| rest.strip_prefix('.')) {
        Some(rest) => crate::parser::method_name(rest),
        None => name.rsplit('.').next().unwrap_or(name).to_string(),
    }
}

impl Checker {
    /// The names of the traits, before the fields of the classes are made, with their Rust names in the writer's list. The
    /// methods of each are filled in later by `trait_signatures`.
    pub(super) fn predeclare_native_traits(&mut self, program: &Program) {
        for decl in program.traits.iter().filter(|decl| decl.native) {
            self.trait_decls.entry(decl.name.clone()).or_insert_with(|| decl.clone());
        }
    }

    /// `numbers: impl Iterator<i32>`: an argument with `impl` of the trait that gives items is a lazy list of those items,
    /// so a list, a range or a lazy list can be given (section 6). The trait is found by its declaration. An `impl` of
    /// any other trait, or of more than one, stays a type argument with bounds.
    pub(super) fn lazy_arguments(&mut self, program: &mut Program) {
        let trait_args = program.trait_args.clone();
        let mut errors = Vec::new();
        let functions = program.functions.iter_mut().chain(program.traits.iter_mut().flat_map(|decl| decl.functions.iter_mut()));
        for function in functions {
            let mut at = 0;
            while at < function.generics.len() {
                let generic = &function.generics[at];
                let lazy = generic.name.starts_with("impl#") && generic.bounds.len() == 1 && self.gives_items(&[], &generic.bounds[0].0);
                if !lazy {
                    at += 1;
                    continue;
                }
                let bound = generic.bounds[0].0.clone();
                let base = bound.split('<').next().unwrap_or(&bound).to_string();
                let line = generic.line;
                let args = trait_args.get(&bound).cloned().unwrap_or_default();
                let name = function.generics.remove(at).name;
                for param in function.params.iter_mut().filter(|param| param.ty.name == name) {
                    if args.len() != 1 {
                        errors.push(Error::new(line, "wrong-argument-count", format!("`impl {base}<T>` takes the type of its items")));
                    } else if param.ty.borrowed {
                        errors.push(Error::not_supported(line, &format!("a borrowed `impl {base}<T>` is; take it as it is,")));
                    }
                    param.ty = TypeName { name: format!("impl {base}"), borrowed: false, mutable: false, args: args.clone(), size: None, line };
                }
            }
        }
        self.errors.extend(errors);
    }

    pub(super) fn predeclare_traits(&mut self, program: &Program) {
        let mut names: Vec<String> = Vec::new();
        for decl in &program.traits {
            if self.struct_ids.contains_key(&decl.name) || self.union_ids.contains_key(&decl.name) || self.trait_decls.contains_key(&decl.name) {
                continue;
            }
            self.trait_decls.insert(decl.name.clone(), decl.clone());
            names.push(decl.name.clone());
        }
        names.sort();
        for name in names {
            self.types.traits.push(crate::types::TraitRust { name: name.clone(), rust: super::generics::trait_rust(&name), params: Vec::new(), supers: Vec::new(), shows: false, methods: Vec::new() });
        }
    }

    /// Checks every trait, every class header and every `Type impl Trait`, and adds the copied bodies to the
    /// program's functions. Errors are noted, and the work goes on with the next type.
    pub(super) fn expand_traits(&mut self, program: &mut Program) {
        self.blocks_in_cats(program);
        // A trait whose name is taken is gone from the program, so nothing later meets it (docs/critic_fix_plan.md, F1).
        program.traits.retain(|decl| {
            let taken = self.trait_decls.get(&decl.name).is_some_and(|known| known.line != decl.line) || self.struct_ids.contains_key(&decl.name) || self.union_ids.contains_key(&decl.name);
            if taken {
                self.errors.push(Error::new(decl.line, "name-taken", format!("there is already something called `{}`", decl.name)));
                return false;
            }
            self.trait_decls.insert(decl.name.clone(), decl.clone());
            true
        });
        let mut added = self.operator_defaults();
        self.free_minus(program);
        for decl in &program.traits {
            if let Err(error) = self.trait_bodies(decl) {
                self.errors.push(error);
            }
        }
        for decl in program.structs.clone() {
            if decl.traits.is_empty() {
                continue;
            }
            let owner = Owner { short: decl.name.rsplit('.').next().unwrap_or(&decl.name).to_string(), full: decl.name.clone(), args: Vec::new(), params: decl.generics.iter().map(|generic| generic.name.clone()).collect(), line: decl.line };
            let scope = decl.scope.clone();
            match self.take_traits(program, &owner, &scope, &decl.traits, None) {
                Ok(mut copies) => added.append(&mut copies),
                Err(error) => self.errors.push(error),
            }
        }
        for block in program.impls.clone() {
            match self.impl_block(program, &block) {
                Ok(mut copies) => added.append(&mut copies),
                Err(error) => self.errors.push(error),
            }
        }
        for block in program.cond_impls.clone() {
            let header = self.header_errors;
            match self.cond_impl(program, &block) {
                Ok(mut copies) => added.append(&mut copies),
                // An error of the header is reported once: on the first function of the block, when it has one.
                Err(_) if self.header_errors > header && !block.empty => {}
                Err(error) => self.errors.push(error),
            }
        }
        // A `struct` or a union has no functions of its own: a block for one holds only the methods of its traits.
        let mut allowed: HashMap<String, HashSet<String>> = HashMap::new();
        for block in &program.cond_impls {
            let found = (0..=block.scope.len()).rev().map(|depth| Self::alias_full(&block.scope[..depth], &block.class)).find(|full| self.struct_ids.contains_key(full) || self.union_ids.contains_key(full));
            // The same for a built-in type with type arguments, in a block of the program.
            let built_in = self.native_types.contains_key(&block.class) && !crate::mode::std_line(block.line);
            let found = found.or(built_in.then(|| block.class.clone()));
            let Some(full) = found.filter(|full| !self.struct_ids.get(full).is_some_and(|id| self.types.structs[*id].class)) else { continue };
            let methods = allowed.entry(full).or_default();
            for (name, _) in &block.traits {
                let Some(trait_full) = self.trait_named(&block.scope, name.split('<').next().unwrap_or(name)) else { continue };
                for member in self.trait_family(&trait_full, block.line).unwrap_or_default() {
                    methods.extend(self.trait_decls[&member].functions.iter().map(|function| function.name.clone()));
                }
            }
        }
        // A block without a trait (`Got<T> { .. }`) may stand for a union or a `struct` too. Std text gives its own unions functions
        // this way; in a program such a block has no trait, so nothing in it is allowed.
        for function in program.functions.iter().filter(|function| function.params.first().is_some_and(|param| param.name == "self")) {
            let owner = (1..=function.scope.len()).map(|depth| function.scope[..depth].join(".")).find(|full| self.union_ids.contains_key(full) || self.struct_ids.get(full).is_some_and(|id| !self.types.structs[*id].class));
            let Some(full) = owner else { continue };
            if crate::mode::std_line(function.line) {
                self.impl_types.insert(full);
            } else {
                allowed.entry(full).or_default();
            }
        }
        // The same type may have a block of one trait too: `Point impl Eats { .. }`, which `impl_block` looks at.
        for block in &program.impls {
            let Some(methods) = allowed.get_mut(&self.type_full(&block.scope, &block.ty)) else { continue };
            methods.extend(block.functions.iter().map(|name| method_of(name, &self.type_full(&block.scope, &block.ty))));
        }
        for function in &program.functions {
            let at = function.name.match_indices('.').map(|(at, _)| at).find(|at| allowed.contains_key(&function.name[..*at]));
            let Some((owner, methods)) = at.and_then(|at| allowed.get_key_value(&function.name[..at])) else { continue };
            // A block of std text for a built-in type holds what it likes.
            if crate::mode::std_line(function.line) {
                continue;
            }
            let short = method_of(&function.name, owner);
            if !methods.contains(&short) {
                let message = format!("`{short}` is not a method of a trait of this block; a block for a type that is not a class holds only the methods of its traits");
                self.errors.push(Error::new(function.line, "wrong-kind", message));
            }
        }
        program.functions.extend(added);
    }

    /// A class with a `-` for two sides and a `zero()` has a `-` for one side: `fn -(&self) -> Self => zero() - self` (spec section
    /// 5, "Some come for free"). It is a method like the written ones, so it counts for a header, for a bound and for `neg()`.
    fn free_minus(&self, program: &mut Program) {
        let mut made = Vec::new();
        for decl in program.structs.iter().filter(|decl| decl.class) {
            let named = |name: &str| {
                let full = format!("{}.{name}", decl.name);
                program.functions.iter().filter(move |function| function.name == full).collect::<Vec<_>>()
            };
            if !named("op_neg").is_empty() || !named("zero").iter().any(|zero| zero.params.is_empty() && !zero.panics) {
                continue;
            }
            let short = decl.name.rsplit('.').next().unwrap_or(&decl.name);
            let line = decl.line;
            let args: Vec<TypeName> = decl.generics.iter().map(|generic| TypeName { name: generic.name.clone(), borrowed: false, mutable: false, args: Vec::new(), size: None, line }).collect();
            let own = |borrowed: bool, line: usize| TypeName { name: short.to_string(), borrowed, mutable: false, args: args.clone(), size: None, line };
            let is_own = |ty: &TypeName| matches!(ty.name.as_str(), "Self") || crate::own::plain(&ty.name) == crate::own::plain(short);
            // `=> default` has no arguments yet, and takes a borrow. `=> delete` has the same shape and gives nothing.
            let deleted = |function: &Function| matches!(&function.body.tail, Some(tail) if matches!(&tail.kind, ExprKind::Name(marker) if marker == "#delete"));
            let minus = named("op_sub").into_iter().find(|minus| if minus.default_body { !deleted(minus) } else { minus.params.len() == 2 && minus.params[0].name == "self" && is_own(&minus.params[1].ty) });
            let Some(minus) = minus else { continue };
            let line = minus.line;
            let name = |word: &str| Expr::new(ExprKind::Name(word.to_string()), line);
            let zero = Expr::new(ExprKind::Call { name: format!("glob.{}.zero", decl.name), marked: false, args: Vec::new(), opens: false, fills: Vec::new() }, line);
            let start = Stmt::Let { mutable: false, constant: false, name: "$zero".to_string(), ty: Some(own(false, line)), init: zero, line, var_ty: Ty::Never };
            let value = Expr::new(ExprKind::Binary(BinOp::Sub, Box::new(name("$zero")), Box::new(name("self"))), line);
            let mut function = minus.clone();
            function.name = format!("{}.op_neg", decl.name);
            function.default_body = false;
            let borrowed = minus.params.get(1).is_none_or(|other| other.ty.borrowed);
            function.params = vec![Param { name: "self".to_string(), ty: own(borrowed, line), line, default: None, dot: true, resolved: Ty::Prim(Prim::Void), many: false }];
            function.ret = Some(minus.ret.clone().unwrap_or_else(|| own(false, line)));
            function.body = Block { stmts: vec![start], tail: Some(Box::new(value)), line };
            made.push(function);
        }
        program.functions.extend(made);
    }

    /// The function of an operator, as a body of the trait that has the operator. A trait with `fn +` that never panics has
    /// `fn add(&self, other: &Self) -> Option<Self> => Some(self + other);` without writing it, in std and in a program. In std text
    /// `Div` and `Rem` write both, each by the other, so a type writes one of the two. Such a body is one function for every type
    /// with the trait: `fn add<T impl Add>(it: &T, other: &T) -> Option<T> => Some(it + other)`. A class does not get a copy: for
    /// it `add` gives the plain value of its `+`.
    fn operator_defaults(&mut self) -> Vec<Function> {
        let mut names: Vec<String> = self.trait_decls.iter().filter(|(_, decl)| !decl.native).map(|(name, _)| name.clone()).collect();
        names.sort();
        let mut made = Vec::new();
        for name in names {
            let decl = self.trait_decls[&name].clone();
            let both = crate::mode::std_line(decl.line) && decl.functions.first().is_some_and(|first| first.name.starts_with("op_"));
            let mut bodies: Vec<Function> = decl.functions.iter().filter(|function| both && !function.no_body).cloned().collect();
            for operator in &decl.functions {
                let Some(function) = super::ops::function_of(operator).filter(|function| !decl.functions.iter().any(|have| have.name == function.name)) else { continue };
                self.trait_decls.get_mut(&name).expect("listed above").functions.push(function.clone());
                bodies.push(function);
            }
            for mut function in bodies {
                let key = format!("${name}.{}", function.name);
                self.op_defaults.insert((name.clone(), function.name.clone()), (key.clone(), function.panics));
                let line = function.line;
                let whole = Owner { full: String::new(), short: "$T".to_string(), args: Vec::new(), params: Vec::new(), line };
                function.params[0].name = "it".to_string();
                function.params[0].ty.name = "Self".to_string();
                function.params.iter_mut().for_each(|param| fill_self(&mut param.ty, &whole));
                function.ret.iter_mut().for_each(|ret| fill_self(ret, &whole));
                function.body.walk_mut(&mut |expr| {
                    if let ExprKind::Name(word) = &mut expr.kind {
                        if word == "self" {
                            *word = "it".to_string();
                        }
                    }
                    true
                });
                // `trait Joined<F>`: its type arguments are ones of the function too.
                let generic = |name: &str, bounds| crate::ast::Generic { name: name.to_string(), bounds, line, const_ty: None };
                let mut bound = name.clone();
                if !decl.params.is_empty() {
                    bound = format!("{name}<{}>", decl.params.join(", "));
                    self.trait_args.insert(bound.clone(), decl.params.iter().map(|param| TypeName { name: param.clone(), borrowed: false, mutable: false, args: Vec::new(), size: None, line }).collect());
                }
                function.generics = decl.params.iter().map(|param| generic(param, Vec::new())).collect();
                function.generics.push(generic("$T", vec![(bound, function.panics)]));
                function.name = key.clone();
                function.key = key;
                function.scope = decl.scope.clone();
                function.public = true;
                made.push(function);
            }
        }
        made
    }

    /// The nearest trait with this name, seen from a scope.
    pub(super) fn trait_named(&self, scope: &[String], name: &str) -> Option<String> {
        let name = name.strip_prefix("glob.").unwrap_or(name);
        let found = (0..=scope.len()).rev().map(|depth| Self::alias_full(&scope[..depth], name)).find(|full| self.trait_decls.contains_key(full))?;
        // A trait without `pub` can be used only inside its own `cat` (section 5, "Privacy").
        let decl = &self.trait_decls[&found];
        let parent = &decl.scope;
        let seen = decl.public || (scope.len() >= parent.len() && scope.iter().zip(parent).all(|(a, b)| a == b));
        seen.then_some(found)
    }

    /// A trait that another one builds on, as it wrote it: `Holder<T>` is the trait `Holder`.
    pub(super) fn parent_named(&self, scope: &[String], parent: &str) -> Option<String> {
        self.trait_named(scope, parent.split('<').next().unwrap_or(parent))
    }

    /// The traits under a trait that take type arguments, with those arguments. `given` are the arguments of the trait
    /// itself: `NamedHolder<i32>` with `trait NamedHolder<T> impl Holder<T>` gives `Holder` with `i32`. One rule for a
    /// header, a bound, and `Self` inside the trait.
    pub(super) fn family_given(&self, full: &str, given: &[TypeName]) -> Vec<(String, Vec<TypeName>)> {
        let mut found: Vec<(String, Vec<TypeName>)> = Vec::new();
        let text = |name: &str, args: &[TypeName]| format!("{name}<{}>", args.iter().map(type_text).collect::<Vec<_>>().join(", "));
        let mut seen = vec![text(full, given)];
        let mut todo = vec![(full.to_string(), given.to_vec())];
        while let Some((name, args)) = todo.pop() {
            let Some(decl) = self.trait_decls.get(&name) else { continue };
            if decl.params.len() != args.len() {
                continue;
            }
            for parent in &decl.parents {
                let Some(parent_full) = self.parent_named(&decl.scope, parent) else { continue };
                let mut parent_args = self.trait_args.get(parent).cloned().unwrap_or_default();
                for arg in &mut parent_args {
                    put_in_arguments(arg, &decl.params, &args);
                }
                if seen.contains(&text(&parent_full, &parent_args)) {
                    continue;
                }
                seen.push(text(&parent_full, &parent_args));
                if !parent_args.is_empty() {
                    found.push((parent_full.clone(), parent_args.clone()));
                }
                todo.push((parent_full, parent_args));
            }
        }
        found
    }

    /// A trait and all the ones it builds on, each once, the trait itself first.
    pub(super) fn trait_family(&self, name: &str, line: usize) -> Result<Vec<String>> {
        let mut family = vec![name.to_string()];
        let mut at = 0;
        while at < family.len() {
            let decl = self.trait_decls[&family[at]].clone();
            for parent in &decl.parents {
                let Some(full) = self.parent_named(&decl.scope, parent) else {
                    return Err(self.not_a_trait(parent, &decl.scope, line));
                };
                if !family.contains(&full) {
                    family.push(full);
                }
            }
            at += 1;
        }
        Ok(family)
    }

    /// The error for a name in an `impl` list that is not one of our traits.
    pub(super) fn not_a_trait(&self, name: &str, scope: &[String], line: usize) -> Error {
        // A trait with type arguments only works in the header of a class for now (step C5).
        let base = name.split('<').next().unwrap_or(name).strip_prefix("glob.").unwrap_or_else(|| name.split('<').next().unwrap_or(name));
        if (0..=scope.len()).rev().map(|depth| Self::alias_full(&scope[..depth], base)).any(|full| self.generic_traits.contains_key(&full) || self.trait_decls.get(&full).is_some_and(|decl| !decl.params.is_empty())) {
            return Error::not_supported(line, &format!("the trait `{base}` with type arguments, as a bound or as `any`, is"));
        }
        let name = name.strip_prefix("glob.").unwrap_or(name);
        let saved: Vec<String> = (0..=scope.len()).rev().map(|depth| Self::alias_full(&scope[..depth], name)).collect();
        if let Some(hidden) = saved.iter().find(|full| self.trait_decls.contains_key(*full)) {
            let message = format!("the trait `{hidden}` is not `pub`, so only the code inside its `cat` can use it");
            return Error::new(line, "not-visible", message);
        }
        for full in saved {
            if self.struct_ids.contains_key(&full) || self.union_ids.contains_key(&full) {
                return Error::new(line, "wrong-kind", format!("`{name}` is a type, not a trait; only a trait goes after `impl`"));
            }
        }
        Error::new(line, "unknown-name", format!("there is no trait called `{name}`"))
    }

    /// The bodies of a trait see only the trait (section 6): no fields, and only its own methods on `self`.
    fn trait_bodies(&self, decl: &TraitDecl) -> Result<()> {
        let family = self.trait_family(&decl.name, decl.line)?;
        let methods: HashSet<String> = family.iter().flat_map(|name| self.trait_decls[name].functions.iter().map(|function| function.name.clone())).collect();
        for function in decl.functions.iter().filter(|function| !function.no_body && !self.op_defaults.contains_key(&(decl.name.clone(), function.name.clone()))) {
            let mut result = Ok(());
            let (mut selfs, mut receivers) = (0, 0);
            function.body.walk(&mut |expr| {
                if result.is_err() {
                    return false;
                }
                match &expr.kind {
                    ExprKind::Name(name) if name == "self" => selfs += 1,
                    ExprKind::Method { target, path, .. } if matches!(&target.kind, ExprKind::Name(name) if name == "self") => {
                        receivers += 1;
                        if !methods.contains(&path[0]) {
                            let message = format!("the trait `{}` has no method `{}`; a body of a trait sees only the trait", decl.name, path[0]);
                            result = Err(Error::new(expr.line, "no-method", message));
                        }
                    }
                    ExprKind::Dot(target, name) if matches!(&target.kind, ExprKind::Name(this) if this == "self") => {
                        let message = format!("a trait has no fields, so `.{name}` does not work in the body of `{}`", function.name);
                        result = Err(Error::new(expr.line, "no-field", message));
                    }
                    _ => {}
                }
                true
            });
            result?;
            if selfs > receivers {
                return Err(Error::not_supported(function.line, "using `self` in a trait for anything but its own methods is"));
            }
        }
        Ok(())
    }

    /// `Stack<T impl Drawable> impl Drawable { ... }`: the class has the traits when its type arguments fit the bounds of
    /// the block (section 6). The functions of the block are functions of the class already (step N6).
    fn cond_impl(&mut self, program: &Program, block: &crate::ast::CondImpl) -> Result<Vec<Function>> {
        let found = (0..=block.scope.len()).rev().map(|depth| Self::alias_full(&block.scope[..depth], &block.class)).find(|full| self.struct_ids.contains_key(full));
        // A `struct` of the program takes a trait under a condition as a class does (section 6).
        if let Some(full) = found.as_ref().filter(|full| !self.types.structs[self.struct_ids[*full]].class) {
            self.impl_types.insert(full.clone());
        }
        // And a union of the program.
        let found_union = if found.is_some() { None } else { (0..=block.scope.len()).rev().map(|depth| Self::alias_full(&block.scope[..depth], &block.class)).find(|full| self.union_ids.contains_key(full)) };
        if let Some(full) = &found_union {
            self.impl_types.insert(full.clone());
        }
        if found.is_none() && found_union.is_none() {
            if let Some((_, count)) = self.native_types.get(&block.class).copied() {
                return self.built_in_cond_impl(program, block, count);
            }
        }
        let Some(full) = found.or(found_union.clone()) else {
            self.header_errors += 1;
            return Err(Error::not_supported(block.line, &format!("a trait under a condition on `{}`, which is not a type of the program, is", block.class)));
        };
        let class_params = match found_union {
            Some(_) => self.types.unions[self.union_ids[&full]].params.clone(),
            None => self.types.structs[self.struct_ids[&full]].params.clone(),
        };
        let inside: Vec<String> = full.split('.').map(str::to_string).collect();
        let params = match self.widen_generics(&block.generics, &inside, block.line, class_params) {
            Ok(params) => params,
            Err(error) => {
                self.header_errors += 1;
                return Err(error);
            }
        };
        let owner = Owner { short: block.class.clone(), full, args: Vec::new(), params: block.generics.iter().map(|generic| generic.name.clone()).collect(), line: block.line };
        let mut copies = self.take_traits(program, &owner, &block.scope, &block.traits, Some(params))?;
        // A body that the trait brings is a function of the block.
        for function in &mut copies {
            function.cond = block.generics.clone();
        }
        Ok(copies)
    }

    /// `Vec<T impl Drawable> impl Drawable { ... }` (section 6): a trait on a built-in type with type arguments, for the
    /// arguments that fit. The type has no declaration, so the block names its type arguments itself. Its functions are
    /// functions of a block for that type, as std text writes them, and the trait is kept as for a class.
    fn built_in_cond_impl(&mut self, program: &Program, block: &crate::ast::CondImpl, count: usize) -> Result<Vec<Function>> {
        // The functions are known first, so that an error of the header is the only error of the block.
        self.trait_block_fns.extend(block.functions.iter().cloned());
        if block.generics.len() != count {
            let message = format!("a block for `{}` names its {count} type argument{}", block.class, if count == 1 { "" } else { "s" });
            return Err(Error::new(block.line, "wrong-argument-count", message));
        }
        let library = crate::mode::std_line(block.line);
        for (name, _) in &block.traits {
            // You must own the trait or the type (section 6).
            if let Some(full) = self.trait_named(&block.scope, name.split('<').next().unwrap_or(name)).filter(|_| !library) {
                if self.trait_decls[&full].native || crate::mode::std_line(self.trait_decls[&full].line) {
                    let message = format!("`{}` and `{name}` both come from the library, so neither is yours to join", block.class);
                    return Err(Error::new(block.line, "not-owned", message));
                }
            }
        }
        let own: Vec<usize> = block
            .generics
            .iter()
            .map(|generic| {
                self.types.params.push(crate::types::ParamInfo { name: generic.name.clone(), rust: crate::names::param_name(&generic.name), ..Default::default() });
                self.types.params.len() - 1
            })
            .collect();
        // The type arguments of a trait may name those of the block: `Vec<T> impl Holder<T>`.
        for (name, _) in &block.traits {
            let Some(full) = self.trait_named(&block.scope, name.split('<').next().unwrap_or(name)) else { continue };
            for member in self.trait_family(&full, block.line).unwrap_or_default() {
                self.block_params.insert((block.class.clone(), member), own.clone());
            }
        }
        // The bounds see the names around the block.
        let inside: Vec<String> = block.scope.iter().cloned().chain([block.class.clone()]).collect();
        let params = self.widen_generics(&block.generics, &inside, block.line, own)?;
        let owner = Owner { short: block.class.clone(), full: block.class.clone(), args: block.generics.iter().map(|generic| generic.name.clone()).collect(), params: Vec::new(), line: block.line };
        let before = self.cond_traits.len();
        let mut copies = self.take_traits(program, &owner, &block.scope, &block.traits, Some(params))?;
        for at in before..self.cond_traits.len() {
            let grows = |function: &Function| function.params.first().filter(|param| param.name == "self").is_none_or(|param| param.ty.borrowed && param.ty.mutable);
            self.cond_traits[at].needs_vec = self.trait_decls[&self.cond_traits[at].name].functions.iter().any(grows);
        }
        for function in &mut copies {
            function.cond = block.generics.clone();
            self.trait_block_fns.insert(function.name.clone());
        }
        Ok(copies)
    }

    /// One class with its header: checks what it writes against its traits, and copies the bodies it takes. With `cond`,
    /// the traits hold only for type arguments that fit those of a block.
    fn take_traits(&mut self, program: &Program, owner: &Owner, scope: &[String], wanted: &[(String, bool)], cond: Option<Vec<usize>>) -> Result<Vec<Function>> {
        let supplied = |name: &str| Err(Error::not_supported(owner.line, &format!("`{name}`, a trait that Rust supplies, under a condition is")));
        let mut traits = Vec::new();
        // The same with the type arguments that this type gives: one for each set (Plan D7).
        let mut asked_for: Vec<Asked> = Vec::new();
        let block = cond.as_ref().map(|_| owner.line);
        for (name, marked) in wanted {
            // `class Guard impl Drop`: needs `fn drop(&mut self)` (step Da).
            if cond.is_some() && self.trait_named(scope, name.split('<').next().unwrap_or(name)).is_some_and(|full| self.trait_decls[&full].native) {
                return supplied(name);
            }
            // A trait that only a built-in type has, or a trait that builds on one: no class can take it.
            let base = name.split('<').next().unwrap_or(name);
            let family = self.trait_named(scope, base).map(|full| self.trait_family(&full, owner.line).unwrap_or_default()).unwrap_or_default();
            let built_in = |member: &String| self.trait_decls.get(member).is_some_and(|decl| decl.native && crate::native::trait_gives(decl.name.rsplit('.').next().unwrap_or(&decl.name)).is_some_and(crate::native::built_in_only));
            if let Some(member) = family.iter().find(|member| built_in(member)) {
                let short = member.rsplit('.').next().unwrap_or(member);
                return Err(Error::not_supported(owner.line, &format!("`{short}` on a type of the program (only a built-in type has it) is")));
            }
            if self.native_gives(scope, name) == Some("drop") {
                self.class_drop(program, &owner.full, owner.line)?;
                continue;
            }
            // `class Countdown impl Iterator<i32>`: needs `fn next(&mut self) -> Option<i32>` (step Dc2).
            if self.gives_items(scope, name) {
                let args = program.trait_args.get(name).cloned().unwrap_or_default();
                if args.len() != 1 {
                    return Err(Error::new(owner.line, "wrong-argument-count", "`impl Iterator<T>` takes the type of its items"));
                }
                self.class_iterator(program, &owner.full, owner.line, &args[0])?;
                continue;
            }
            // `class Point impl Copy` (section 3, "Copying", step Oa).
            if self.trait_named(scope, name).is_some_and(|full| self.trait_decls[&full].native && crate::native::trait_gives(name) == Some("copy")) {
                if let Some(&id) = self.struct_ids.get(&owner.full).filter(|id| self.types.structs[**id].class) {
                    self.class_copy(id, owner.line)?;
                    continue;
                }
            }
            let base = name.split('<').next().unwrap_or(name);
            let Some(full) = self.trait_named(scope, base) else {
                return Err(self.not_a_trait(name, scope, owner.line));
            };
            let given = program.trait_args.get(name).cloned().unwrap_or_default();
            let asked = self.trait_decls[&full].params.len();
            if asked != given.len() {
                let message = format!("`{base}` takes {asked} type arguments, but got {}", given.len());
                return Err(Error::new(owner.line, "wrong-argument-count", message));
            }
            // A trait that Rust supplies with a type argument (`As<f64>`): whether the class has it is asked when its
            // functions are known (`native_header_checks`). It has no Rust trait of ours.
            if let Some(key) = self.trait_decls[&full].native.then(|| crate::native::trait_key(full.rsplit('.').next().unwrap_or(&full))).flatten() {
                for written in given {
                    self.native_headers.push((owner.full.clone(), key, written, scope.to_vec(), owner.line, name.clone()));
                }
                continue;
            }
            self.give_trait_args(owner, &owner.full, &full, given, scope, *marked, block, &mut asked_for)?;
            for member in self.trait_family(&full, owner.line)? {
                if !traits.iter().any(|(other, _): &(String, bool)| *other == member) {
                    traits.push((member, *marked));
                }
            }
            // `impl Drawable!` on a trait without any `!` (section 6, "A trait with `!`").
            if *marked && !self.trait_decls[&full].functions.iter().any(|function| function.panics) {
                let message = format!("no method of `{name}` has a `!`, so it is written `impl {name}`");
                return Err(Error::new(owner.line, "wrong-mark", message));
            }
        }
        // The functions of the class, and the ones in a `cat fn` of the class: a trait may ask for those variants (step GB4).
        let deep = format!("{}.", owner.full);
        let own: Vec<&Function> = program
            .functions
            .iter()
            .filter(|function| {
                let scope = function.scope.join(".");
                // A built-in type has functions of std text too. They are not the ones of a block of the program.
                if crate::mode::std_line(function.line) != crate::mode::std_line(owner.line) && !self.struct_ids.contains_key(&owner.full) && !self.union_ids.contains_key(&owner.full) {
                    return false;
                }
                // `cat zoo { Vec<T> impl Named { .. } }`: the methods have the name of the type in front (`blocks_in_cats`).
                let in_cat = || function.scope.last() == Some(&owner.full) && function.name.strip_prefix(&deep).is_some();
                scope == owner.full || in_cat() || scope.starts_with(&deep) && !self.struct_ids.contains_key(&scope)
            })
            .collect();
        match cond {
            Some(params) => {
                for (name, marked) in &traits {
                    self.cond_traits.push(CondTrait { class: owner.full.clone(), name: name.clone(), marked: *marked, params: params.clone(), needs_vec: false, line: owner.line });
                }
            }
            None => self.add_traits(owner.full.clone(), &traits),
        }
        // What the parents have: their methods, and the traits of their headers, which a child has already.
        let mut above = Vec::new();
        let mut at = self.struct_ids.get(&owner.full).and_then(|id| self.parent_of(*id));
        while let Some(parent) = at {
            let decl = &self.struct_decls[parent];
            let has: Vec<String> = decl.traits.iter().filter_map(|(name, _)| self.trait_named(&decl.scope, name.split('<').next().unwrap_or(name))).flat_map(|full| self.trait_family(&full, 0).unwrap_or_default()).collect();
            let methods: Vec<&Function> = program.functions.iter().filter(|function| function.scope.join(".") == decl.name && function.params.first().is_some_and(|param| param.name == "self")).collect();
            let given: HashSet<(String, Vec<String>)> = decl.traits.iter().flat_map(|(name, _)| {
                let Some(full) = self.trait_named(&decl.scope, name.split('<').next().unwrap_or(name)) else { return Vec::new() };
                let args = program.trait_args.get(name).cloned().unwrap_or_default();
                let mut all = self.family_given(&full, &args);
                all.push((full, args));
                all.into_iter().map(|(name, args)| (name, args.iter().map(type_text).collect())).collect()
            }).collect();
            above.push(Above { traits: has, given, methods, plain: decl.generics.is_empty() });
            at = self.parent_of(parent);
        }
        self.fill_from_traits(program, owner, &own, &asked_for, &owner.full.split('.').map(str::to_string).collect::<Vec<_>>(), &above)
    }

    /// The traits of a header or a block, each name once.
    fn add_traits(&mut self, owner: String, traits: &[(String, bool)]) {
        let have = self.owner_traits.entry(owner).or_default();
        for (name, marked) in traits {
            match have.iter_mut().find(|(known, _)| known == name) {
                Some((_, mark)) => *mark |= marked,
                None => have.push((name.clone(), *marked)),
            }
        }
    }

    /// The type arguments a type gives to a trait, in its header or in a block. The traits under that trait get theirs
    /// from it: `NamedHolder<i32>` gives `Holder<i32>`. They are kept under the name of the type, for the Rust `impl` and
    /// for the bounds: `impl Tr_Holder<i32> for S_IntBox` (step GB1). A type can give several sets to one trait (Plan D7).
    #[allow(clippy::too_many_arguments)]
    fn give_trait_args(&mut self, owner: &Owner, key: &str, full: &str, given: Vec<TypeName>, scope: &[String], marked: bool, block: Option<usize>, asked_for: &mut Vec<Asked>) -> Result<()> {
        let texts = |args: &[TypeName]| args.iter().map(type_text).collect::<Vec<_>>();
        let mut with_args = self.family_given(full, &given);
        with_args.insert(0, (full.to_string(), given));
        for member in self.trait_family(full, owner.line)? {
            if !with_args.iter().any(|(name, _)| *name == member) {
                with_args.push((member, Vec::new()));
            }
        }
        for (at, (member, args)) in with_args.into_iter().enumerate() {
            let same = |asked: &Asked| asked.name == member && texts(&asked.args) == texts(&args);
            let direct = at == 0;
            if direct && asked_for.iter().any(|asked| asked.direct && same(asked)) {
                let short = trait_text(&member, &args);
                return Err(Error::new(owner.line, "overlap", format!("`{short}` stands twice in the header of `{}`", owner.short)));
            }
            match asked_for.iter_mut().find(|asked| same(asked)) {
                Some(asked) => asked.direct |= direct,
                None => asked_for.push(Asked { name: member.clone(), marked, args: args.clone(), direct }),
            }
            if args.is_empty() {
                continue;
            }
            let place = (key.to_string(), member.clone());
            let params = self.block_params.get(&place).cloned().unwrap_or_default();
            let list = self.trait_given.entry(place).or_default();
            // The same one through two traits of the header, or through a block that builds on another one.
            if let Some(have) = list.iter_mut().find(|have| texts(&have.args) == texts(&args) && have.block == block && !(have.direct && direct)) {
                have.direct |= direct;
                continue;
            }
            list.push(Given { args, scope: scope.to_vec(), line: owner.line, marked, block, params, tys: Vec::new(), direct, above: false });
        }
        Ok(())
    }

    /// `i32 impl Drawable { ... }` (section 6).
    fn impl_block(&mut self, program: &Program, block: &ImplBlock) -> Result<Vec<Function>> {
        let ours = |this: &Self| {
            (0..=block.scope.len()).rev().map(|depth| Self::alias_full(&block.scope[..depth], &block.ty)).find(|full| this.struct_ids.contains_key(full) || this.union_ids.contains_key(full))
        };
        // A trait that Rust supplies, for a type that is not the program's: Rust already says who has it.
        let base = block.trait_name.split('<').next().unwrap_or(&block.trait_name);
        if self.trait_named(&block.scope, base).is_some_and(|full| self.trait_decls[&full].native) && ours(self).is_none() {
            let message = format!("`{}` and `{}` both come from the library, so neither is yours to join", block.ty, block.trait_name);
            return Err(Error::new(block.line, "not-owned", message));
        }
        let full = match self.trait_named(&block.scope, base) {
            Some(full) => full,
            None => return Err(self.not_a_trait(&block.trait_name, &block.scope, block.line)),
        };
        if let Some(found) = ours(self) {
            if self.struct_ids.get(&found).is_some_and(|id| self.types.structs[*id].class && !self.types.structs[*id].data) {
                let message = format!("`{}` is a class of yours, so the trait goes in its header: `class {} impl {} {{ ... }}`", block.ty, block.ty, block.trait_name);
                return Err(Error::new(block.line, "wrong-kind", message));
            }
        }
        // A `struct`, a union or an `enum` of the program takes a trait as a number does (section 6).
        let own_type = ours(self);
        let alone = self.native_types.get(&block.ty).is_some_and(|(_, count)| *count == 0);
        if own_type.is_none() && !alone && self.built_in_named(&block.ty, block.line).is_none() {
            return Err(Error::not_supported(block.line, &format!("a trait on `{}` is", block.ty)));
        }
        let ty_full = own_type.clone().unwrap_or_else(|| block.ty.clone());
        if let Some(full) = &own_type {
            let generic = self.struct_ids.get(full).is_some_and(|id| !self.types.structs[*id].params.is_empty()) || self.union_ids.get(full).is_some_and(|id| !self.types.unions[*id].params.is_empty());
            if generic {
                let message = format!("a block for `{0}` lists its type arguments, as in `{0}<T> impl {1} {{ ... }}`", block.ty, block.trait_name);
                return Err(Error::new(block.line, "wrong-argument-count", message));
            }
            self.impl_types.insert(full.clone());
        }
        let mut family = self.trait_family(&full, block.line)?;
        // A trait that this one builds on may have a block of its own for the type: that block brings it.
        let elsewhere: Vec<String> = program.impls.iter()
            .filter(|other| self.type_full(&other.scope, &other.ty) == self.type_full(&block.scope, &block.ty))
            .filter_map(|other| self.trait_named(&other.scope, other.trait_name.split('<').next().unwrap_or(&other.trait_name)))
            .collect();
        family.retain(|name| *name == full || !elsewhere.contains(name));
        let methods: HashSet<String> = family.iter().flat_map(|name| self.trait_decls[name].functions.iter().map(|function| function.name.clone())).collect();
        let own: Vec<&Function> = program.functions.iter().filter(|function| block.functions.contains(&function.name) && crate::mode::std_line(function.line) == crate::mode::std_line(block.line)).collect();
        for function in &own {
            let short = method_of(&function.name, &ty_full);
            if !methods.contains(&short) {
                let message = format!("`{short}` is not a method of `{}`; an `impl` of a type that exists holds only the methods of its trait", block.trait_name);
                return Err(Error::new(function.line, "wrong-kind", message));
            }
        }
        if block.marked && !self.trait_decls[&full].functions.iter().any(|function| function.panics) {
            let message = format!("no method of `{}` has a `!`, so it is written `impl {}`", block.trait_name, block.trait_name);
            return Err(Error::new(block.line, "wrong-mark", message));
        }
        let owner = Owner { full: ty_full.clone(), short: block.ty.clone(), args: Vec::new(), params: Vec::new(), line: block.line };
        let mut own = own;
        let traits: Vec<(String, bool)> = family.into_iter().map(|name| (name, block.marked)).collect();
        let key = if own_type.is_some() { ty_full.clone() } else { block.ty.clone() };
        // `str impl Holder<usize> { ... }`: the type arguments of the trait, as a class gives them in its header.
        let given = program.trait_args.get(&block.trait_name).cloned().unwrap_or_default();
        let asked = self.trait_decls[&full].params.len();
        if asked != given.len() {
            let message = format!("`{base}` takes {asked} type arguments, but got {}", given.len());
            return Err(Error::new(block.line, "wrong-argument-count", message));
        }
        if asked > 0 && self.trait_decls[&full].native {
            return Err(Error::not_supported(block.line, &format!("`{}`, a trait that Rust supplies, in a block of a type that exists is", block.trait_name)));
        }
        let mut asked_for = Vec::new();
        self.give_trait_args(&owner, &key, &full, given, &block.scope, block.marked, None, &mut asked_for)?;
        asked_for.retain(|asked| traits.iter().any(|(name, _)| *name == asked.name));
        self.add_traits(key, &traits);
        // A method with this signature that another block of the type has counts for this trait too: it is written once.
        let elsewhere: Vec<&Function> = program.impls.iter()
            .filter(|other| other.line != block.line && self.type_full(&other.scope, &other.ty) == self.type_full(&block.scope, &block.ty))
            .flat_map(|other| program.functions.iter().filter(move |function| other.functions.contains(&function.name) && crate::mode::std_line(function.line) == crate::mode::std_line(other.line)))
            .collect();
        for Asked { name: trait_name, marked, args, .. } in &asked_for {
            for wanted in &self.bound_decl(trait_name, args).functions {
                let same = |function: &&&Function| function.name.rsplit('.').next() == Some(wanted.name.as_str());
                if own.iter().any(|function| same(&function) && self.compare_with_trait(&owner, function, wanted, *marked, trait_name).is_ok()) {
                    continue;
                }
                if let Some(found) = elsewhere.iter().filter(same).find(|function| self.compare_with_trait(&owner, function, wanted, *marked, trait_name).is_ok()) {
                    own.push(*found);
                }
            }
        }
        self.fill_from_traits(program, &owner, &own, &asked_for, &ty_full.split('.').map(str::to_string).collect::<Vec<_>>(), &[])
    }

    /// The common part: the methods a type must write, the checks of what it wrote, and the copies of the bodies
    /// that come with its traits.
    fn fill_from_traits(&mut self, program: &Program, owner: &Owner, own: &[&Function], traits: &[Asked], scope: &[String], above: &[Above]) -> Result<Vec<Function>> {
        // A variant, `sort.by_key`, is the function of that name in the class's `cat fn sort`, and `sort` may be its default, `sort.sort`.
        let deep = format!("{}.", owner.full);
        let written = |name: &str| -> Vec<&Function> {
            own.iter()
                .filter(|function| {
                    let variant = function.name.strip_prefix(&deep).is_some_and(|rest| rest.contains('.'));
                    if variant { crate::parser::method_name(&function.name[deep.len()..]) == name } else { function.name.rsplit('.').next() == Some(name) }
                })
                .copied()
                .collect()
        };
        let mut missing = Vec::new();
        let mut copies = Vec::new();
        let mut promised_more = Vec::new();
        // The bodies that come with the traits: by name, one for each set of arguments that they take.
        let mut taken: Vec<(String, String, Function)> = Vec::new();
        let takes = |function: &Function| function.params.iter().map(|param| type_text(&param.ty)).collect::<Vec<_>>();
        for Asked { name: trait_name, marked, args, .. } in traits {
            let decl = self.bound_decl(trait_name, args);
            // The same trait with other type arguments, which has a version of its own.
            let others: Vec<TraitDecl> = traits.iter().filter(|other| other.name == *trait_name && type_texts(&other.args) != type_texts(args)).map(|other| self.bound_decl(trait_name, &other.args)).collect();
            for (at, function) in decl.functions.iter().enumerate() {
                // Two traits may each ask for a method of this name: the version that fits this trait counts.
                let mine = written(&function.name);
                // `fn == => default;` has no header of its own. What the class gets for free is asked for later (`free_header_checks`).
                if decl.native && self.free_part(program, owner, &written, trait_name, &function.name) {
                    let known = (owner.full.clone(), trait_name.clone(), owner.line);
                    if !self.free_headers.contains(&known) {
                        self.free_headers.push(known);
                    }
                    continue;
                }
                let fits = mine.iter().find(|mine| mine.chooses.is_none() && self.compare_with_trait(owner, mine, function, *marked, trait_name).is_ok());
                // `eat(&i32)` is there and is the one of `Eats<i32>`, so `Eats<str>` still needs one.
                // The function of an operator comes from the operator, or the other way round. One of the two is written. A function
                // that never panics cannot come from an operator that may.
                if let Some((_, panics)) = self.op_defaults.get(&(trait_name.clone(), function.name.clone())) {
                    let other_way = decl.functions.iter().filter(|other| other.name != function.name).any(|other| {
                        written(&other.name).iter().any(|mine| (*panics || !mine.panics) && self.compare_with_trait(owner, mine, other, *marked, trait_name).is_ok())
                    });
                    if fits.is_none() && other_way && (mine.is_empty() || !function.name.starts_with("op_")) {
                        continue;
                    }
                    if mine.is_empty() {
                        // One of the two is enough, so only one is named.
                        let said = decl.functions[..at].iter().any(|other| missing.iter().any(|(have, _): &(Function, bool)| have.name == other.name));
                        if !said {
                            missing.push((function.clone(), false));
                        }
                        continue;
                    }
                }
                let spoken_for = |mine: &&Function| others.iter().any(|other| self.compare_with_trait(owner, mine, &other.functions[at], true, trait_name).is_ok());
                match fits.or(mine.iter().find(|mine| mine.chooses.is_some() || !spoken_for(mine))).copied() {
                    Some(mine) if mine.chooses.is_none() => {
                        if self.compare_with_trait(owner, mine, function, *marked, trait_name)? {
                            promised_more.push(function.name.clone());
                            let wrap = if function.ret.as_ref().is_some_and(|ret| ret.name == "Option") { "Some" } else { "Ok" };
                            self.promised.insert((owner.full.clone(), function.name.clone(), mine.line), wrap);
                        }
                    }
                    Some(_) => {}
                    // A parent has the trait already, or it has the method that the trait only asks for (section 6). With type
                    // arguments, the types are compared when they are known (`trait_impls`).
                    None if above.iter().any(|parent| parent.traits.contains(trait_name) && (args.is_empty() || !parent.plain || parent.given.contains(&(trait_name.clone(), type_texts(args))))) => {}
                    None if function.no_body && above.iter().any(|parent| parent.methods.iter().any(|theirs| theirs.name.rsplit('.').next() == Some(function.name.as_str()) && (!parent.plain || self.compare_with_trait(owner, theirs, function, *marked, trait_name).is_ok()))) => {}
                    None if function.no_body => {
                        if !traits.iter().any(|other| self.trait_decls[&other.name].functions.iter().any(|f| f.name == function.name && !f.no_body)) {
                            missing.push((function.clone(), !others.is_empty()));
                        }
                    }
                    None => {
                        // The same body, for a method that does not name the type argument of the trait.
                        let same = |(name, _, have): &&(String, String, Function)| *name == function.name && takes(have) == takes(function);
                        if taken.iter().any(|item| same(&item) && item.1 == *trait_name && item.2.ret.as_ref().map(type_text) == function.ret.as_ref().map(type_text)) {
                            continue;
                        }
                        if let Some((_, other, _)) = taken.iter().find(|item| same(item) || item.0 == function.name && item.1 != *trait_name) {
                            let message = format!(
                                "`{other}` and `{trait_name}` both bring a body for `{}`; write your own, or take one with `fn {} => {}.{};`",
                                function.name,
                                function.name,
                                other.rsplit('.').next().unwrap_or(other),
                                function.name
                            );
                            return Err(Error::new(owner.line, "choose-one", message));
                        }
                        taken.push((function.name.clone(), trait_name.clone(), function.clone()));
                    }
                }
            }
        }
        // An `open class` may leave them to its children: it is unfinished (section 5, "Unfinished classes").
        if !missing.is_empty() && self.struct_ids.get(&owner.full).is_some_and(|id| self.struct_decls[*id].open) {
            for (function, _) in missing.drain(..) {
                if !taken.iter().any(|(name, _, have)| *name == function.name && takes(have) == takes(&function)) {
                    taken.push((function.name.clone(), String::new(), function));
                }
            }
        }
        if !missing.is_empty() {
            // An operator is shown as it is written: `<`, not its inner name. With the same trait twice, the arguments say which.
            let mut missing: Vec<String> = missing.iter().map(|(function, twice)| {
                let name = match super::ops::op_symbol(&function.name) { "?" => function.name.clone(), symbol => format!("`{symbol}`") };
                let params: Vec<String> = function.params.iter().filter(|param| param.name != "self").map(|param| type_text(&param.ty)).collect();
                if *twice { format!("{name}({})", params.join(", ")) } else { name }
            }).collect();
            missing.dedup();
            let message = format!("`{}` must write {} of its traits: {}", owner.short, if missing.len() == 1 { "a method" } else { "methods" }, missing.join(", "));
            return Err(Error::new(owner.line, "missing-method", message));
        }
        // `fn show => Quiet.show;` takes that body.
        for mine in own.iter().filter(|function| function.chooses.is_some()) {
            let short = mine.name.rsplit('.').next().unwrap_or(&mine.name).to_string();
            let wanted = mine.chooses.clone().expect("checked above");
            taken.retain(|(name, _, _)| *name != short);
            for asked in traits.iter().filter(|asked| asked.name.rsplit('.').next() == Some(wanted.as_str())) {
                let Some(body) = self.bound_decl(&asked.name, &asked.args).functions.into_iter().find(|f| f.name == short && !f.no_body) else { continue };
                if !taken.iter().any(|(name, _, have)| *name == short && takes(have) == takes(&body)) {
                    taken.push((short.clone(), wanted.clone(), body));
                }
            }
            if !taken.iter().any(|(name, _, _)| *name == short) {
                let message = format!("no trait called `{wanted}` in the header brings a body for `{short}`");
                return Err(Error::new(mine.line, "unknown-name", message));
            }
        }
        taken.sort_by(|a, b| a.0.cmp(&b.0));
        for (name, _, function) in &taken {
            for more in &promised_more {
                let mut calls = false;
                function.body.walk(&mut |expr| {
                    if let ExprKind::Method { target, path, .. } = &expr.kind {
                        calls |= matches!(&target.kind, ExprKind::Name(this) if this == "self") && path[0] == *more;
                    }
                    true
                });
                if calls {
                    let message = format!("the body of `{name}` from the trait calls `{more}`, where `{}` promises more", owner.short);
                    return Err(Error::not_supported(owner.line, &format!("{message}; this is")));
                }
            }
            let mut copy = function.clone();
            copy.name = format!("{}.{name}", owner.full);
            copy.scope = scope.to_vec();
            // `eat` next to a `cat fn eat` of the type is the default of that catalog.
            if program.cats.iter().any(|cat| cat.path == copy.name) {
                copy.scope.push(name.clone());
                copy.name = format!("{}.{name}", copy.name);
            }
            copy.key = copy.name.clone();
            copy.public = true;
            copy.chooses = None;
            if let Some(param) = copy.params.first_mut().filter(|param| param.name == "self") {
                param.ty.name = owner.short.clone();
            }
            for param in &mut copy.params {
                fill_self(&mut param.ty, owner);
            }
            if let Some(ret) = &mut copy.ret {
                fill_self(ret, owner);
            }
            copies.push(copy);
        }
        Ok(copies)
    }

    /// Does the type get this function of a trait that Rust supplies for free? An operator with `=> default`, or one that a `struct` has by
    /// itself. A `hash` is free when everything that its trait builds on is.
    fn free_part<'f>(&self, program: &Program, owner: &Owner, written: &dyn Fn(&str) -> Vec<&'f Function>, trait_name: &str, name: &str) -> bool {
        let mine = written(name);
        if mine.iter().any(|mine| mine.default_body) {
            return true;
        }
        if !mine.is_empty() {
            return false;
        }
        if name.starts_with("op_") {
            return self.struct_ids.get(&owner.full).is_some_and(|id| self.struct_decls[*id].data);
        }
        let below = self.trait_family(trait_name, owner.line).unwrap_or_default().into_iter().filter(|other| other != trait_name);
        let parts: Vec<(String, String)> = below.flat_map(|other| self.trait_decls[&other].functions.iter().map(move |part| (other.clone(), part.name.clone())).collect::<Vec<_>>()).collect();
        !parts.is_empty() && parts.iter().all(|(other, part)| self.free_part(program, owner, written, other, part))
    }

    /// A trait as the type that takes it sees it: the type arguments it was given stand in the headers of its methods.
    fn bound_decl(&self, name: &str, args: &[TypeName]) -> TraitDecl {
        let mut decl = self.trait_decls[name].clone();
        if !args.is_empty() {
            let params = decl.params.clone();
            for function in &mut decl.functions {
                for param in &mut function.params {
                    put_in_arguments(&mut param.ty, &params, args);
                }
                if let Some(ret) = &mut function.ret {
                    put_in_arguments(ret, &params, args);
                }
            }
        }
        decl
    }

    /// Checks a method a type writes against the trait's. True when it promises more (section 6).
    fn compare_with_trait(&self, owner: &Owner, mine: &Function, theirs: &Function, marked: bool, trait_name: &str) -> Result<bool> {
        let short_trait = trait_name.rsplit('.').next().unwrap_or(trait_name);
        if mine.panics && !theirs.panics {
            let message = format!("`{short_trait}.{}` promises not to panic, so it is written without `!`", theirs.name);
            return Err(Error::new(mine.line, "broken-promise", message));
        }
        if mine.panics && !marked {
            let message = format!("`{}` may panic, so the header says `impl {short_trait}!`", theirs.name);
            return Err(Error::new(mine.line, "broken-promise", message));
        }
        let self_of = |function: &Function| function.params.first().filter(|param| param.name == "self").map(|param| (param.ty.borrowed, param.ty.mutable));
        let params_of = |function: &Function| -> Vec<String> {
            function.params.iter().filter(|param| param.name != "self").map(|param| {
                let mut ty = param.ty.clone();
                fill_self(&mut ty, owner);
                type_text(&ty)
            }).collect()
        };
        let ret_of = |function: &Function| {
            function.ret.clone().map(|mut ty| {
                fill_self(&mut ty, owner);
                type_text(&ty)
            }).unwrap_or_else(|| "void".to_string())
        };
        let mismatch = || {
            let message = format!("`{}` must match `{short_trait}.{}`", theirs.name, theirs.name);
            Err(Error::new(mine.line, "type-mismatch", message))
        };
        // A copyable value and its borrow can stand in for each other (section 3, rule 6). `trait_impls` asks if it is copyable.
        let stands_in = |a: &String, b: &String| a == b || a.strip_prefix('&') == Some(b.as_str()) || b.strip_prefix('&') == Some(a.as_str());
        let (own, asked) = (params_of(mine), params_of(theirs));
        if self_of(mine) != self_of(theirs) || own.len() != asked.len() || !own.iter().zip(&asked).all(|(a, b)| stands_in(a, b)) {
            return mismatch();
        }
        let (mine_ret, theirs_ret) = (ret_of(mine), ret_of(theirs));
        // `fn zero() => Money(0)`: the type of the body is the return type, which `trait_impls` ties to the trait's.
        let mine_ret = if mine.ret.as_ref().is_some_and(|ret| ret.name == "#infer") { theirs_ret.clone() } else { mine_ret };
        if mine_ret == theirs_ret {
            return Ok(false);
        }
        let wraps = |outer: &str, inner: &str| outer == format!("Option<{inner}>") || outer.starts_with(&format!("Result<{inner}, "));
        if wraps(&theirs_ret, &mine_ret) {
            return Ok(true);
        }
        if wraps(&mine_ret, &theirs_ret) {
            let message = format!("`{short_trait}.{}` promises `{theirs_ret}`, so it cannot give `{mine_ret}`", theirs.name);
            return Err(Error::new(mine.line, "broken-promise", message));
        }
        mismatch()
    }
}

/// `T` in a type written in `trait Holder<T>` becomes the type that the class wrote: `impl Holder<i32>`.
fn put_in_arguments(ty: &mut TypeName, params: &[String], args: &[TypeName]) {
    if ty.args.is_empty() {
        if let Some(at) = params.iter().position(|param| *param == ty.name) {
            let mut found = args[at].clone();
            if ty.borrowed {
                found.borrowed = true;
                found.mutable = ty.mutable;
            }
            *ty = found;
            return;
        }
    }
    for arg in &mut ty.args {
        put_in_arguments(arg, params, args);
    }
}

/// `Self` in a type written in a trait becomes the type that takes the trait.
fn fill_self(ty: &mut TypeName, owner: &Owner) {
    if ty.name == "Self" {
        ty.name = owner.short.clone();
        ty.args = owner.args.iter().map(|name| TypeName { name: name.clone(), borrowed: false, mutable: false, args: Vec::new(), size: None, line: ty.line }).collect();
    }
    // A class in a `cat` whose name std has too: the word has the mark, and the path of the class does not (`own.rs`).
    if ty.name.strip_prefix(crate::own::OWN) == Some(&owner.short) {
        ty.name = owner.short.clone();
    }
    for arg in &mut ty.args {
        fill_self(arg, owner);
    }
    if ty.name == owner.short && !owner.params.is_empty() && type_texts(&ty.args) == owner.params {
        ty.args.clear();
    }
}

/// A type as text, to compare two headers.
fn type_texts(args: &[TypeName]) -> Vec<String> {
    args.iter().map(type_text).collect()
}

/// `Eats<i32>`: a trait as a header writes it.
fn trait_text(full: &str, args: &[TypeName]) -> String {
    let short = full.rsplit('.').next().unwrap_or(full);
    if args.is_empty() { short.to_string() } else { format!("{short}<{}>", type_texts(args).join(", ")) }
}

fn type_text(ty: &TypeName) -> String {
    let front = match (ty.borrowed, ty.mutable) {
        (false, _) => "",
        (true, false) => "&",
        (true, true) => "&mut ",
    };
    let args = if ty.args.is_empty() { String::new() } else { format!("<{}>", ty.args.iter().map(type_text).collect::<Vec<_>>().join(", ")) };
    let size = ty.size.map(|size| format!("; {size}")).unwrap_or_default();
    format!("{front}{}{args}{size}", ty.name)
}
