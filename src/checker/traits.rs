//! Traits (section 6). A trait is checked by itself, then each type that takes it gets a copy of the bodies
//! that come with it, with `Self` filled in. After that, its methods are normal methods of the type, so the rest
//! of the checker and the writer need nothing new. Generics and `any` (steps G and A) add the Rust traits.

use super::*;

/// The type argument of a trait body that is one function for every type with the trait (`one_for_all`).
const ANY_SELF: &str = "Self";

/// The name of such a function.
fn body_key(trait_name: &str, function: &str) -> String {
    format!("${trait_name}.{function}")
}

/// What a type that takes traits needs: its full name, its short name, its line, and the `cat` of its methods.
struct Owner {
    full: String,
    short: String,
    /// What `Self` is in a block for a built-in type: `Vec<T>`, `(i32, str)`.
    me: Option<TypeName>,
    /// The type arguments of a type of the program, as its class or its block names them. `Bag<T>` is `Self` there.
    params: Vec<String>,
    line: usize,
    id: DeclId,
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
    /// Where it is written.
    line: usize,
}

/// A trait as a header or a block writes it, with the place where its name is read.
#[derive(Clone)]
pub(super) struct Wanted {
    name: String,
    marked: bool,
    scope: Vec<String>,
    line: usize,
}

/// The traits of a header, or of a block that names several.
fn wanted(traits: &[(String, bool)], scope: &[String], line: usize) -> Vec<Wanted> {
    traits.iter().map(|(name, marked)| Wanted { name: name.clone(), marked: *marked, scope: scope.to_vec(), line }).collect()
}

/// The method that a function of a type is, as a trait names it: `eat.fast` for `zoo.Cat.eat.fast`, and `eat` for `zoo.Cat.eat.eat`.
fn method_of(name: &str, owner: &str) -> String {
    match name.strip_prefix(owner).and_then(|rest| rest.strip_prefix('.')) {
        Some(rest) => crate::parser::method_name(rest),
        None => name.rsplit('.').next().unwrap_or(name).to_string(),
    }
}

/// `as<i32>` for `op_as_i32`: how the program writes a conversion.
fn conversion_shown(name: &str) -> Option<String> {
    ["as", "cast"].iter().find_map(|word| name.strip_prefix(&format!("op_{word}_")).map(|to| format!("{word}<{to}>")))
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
            self.types.traits.push(crate::types::TraitRust { name: name.clone(), rust: super::generics::trait_rust(&name), params: Vec::new(), ids: Vec::new(), supers: Vec::new(), shows: false, methods: Vec::new() });
        }
    }

    /// Checks every trait, every class header and every `Type impl Trait`, and adds the copied bodies to the
    /// program's functions. Errors are noted, and the work goes on with the next type.
    pub(super) fn expand_traits(&mut self, program: &mut Program) {
        self.blocks_in_cats(program);
        self.types_in_blocks(program);
        // A trait whose name is taken is gone from the program, so nothing later meets it (docs/critic_fix_plan.md, F1).
        program.traits.retain(|decl| {
            let taken = self.trait_decls.get(&decl.name).is_some_and(|known| known.id != decl.id) || self.struct_ids.contains_key(&decl.name) || self.union_ids.contains_key(&decl.name);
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
            match self.trait_bodies(decl) {
                Ok(gives) => gives.into_iter().for_each(|function| {
                    let marked = function.panics;
                    let function = self.one_for_all(decl, function, marked);
                    self.shared_bodies.push(function);
                }),
                Err(error) => self.errors.push(error),
            }
        }
        // The bodies that say what their method gives (`results.rs`).
        for decl in &program.traits {
            for (at, function) in decl.functions.iter().enumerate().filter(|(_, function)| crate::results::is_open(&function.ret)) {
                self.open_results.push(((decl.name.clone(), at), function.id));
                if !self.shared_bodies.iter().any(|have| have.id == function.id) {
                    let body = self.one_for_all(decl, function.clone(), true);
                    self.shared_bodies.push(body);
                }
            }
        }
        let joined = self.blocks_of_classes(program);
        for decl in program.structs.clone() {
            let wanted = self.traits_written(&decl);
            if wanted.is_empty() {
                continue;
            }
            let owner = Owner { short: decl.name.rsplit('.').next().unwrap_or(&decl.name).to_string(), full: decl.name.clone(), me: None, params: decl.generics.iter().map(|generic| generic.name.clone()).collect(), line: decl.line, id: DeclId::default() };
            match self.take_traits(program, &owner, &wanted, None) {
                Ok(mut copies) => added.append(&mut copies),
                Err(error) => self.errors.push(error),
            }
        }
        for block in program.impls.clone().iter().filter(|block| !joined.contains(&block.id)) {
            match self.impl_block(program, block) {
                Ok(mut copies) => added.append(&mut copies),
                Err(error) => self.errors.push(error),
            }
        }
        for block in program.cond_impls.clone().iter().filter(|block| !joined.contains(&block.id)) {
            let header = self.header_errors;
            match self.cond_impl(program, block) {
                Ok(mut copies) => added.append(&mut copies),
                // An error of the header is reported once: on the first function of the block, when it has one.
                Err(_) if self.header_errors > header && !block.empty => {}
                Err(error) => self.errors.push(error),
            }
        }
        // A `struct` or a union has no functions of its own: a block for one holds only the methods of its traits.
        let mut allowed: HashMap<String, HashSet<String>> = HashMap::new();
        for block in &program.cond_impls {
            let found = self.type_at(&block.scope, &block.class, block.line);
            // The same for a built-in type with type arguments, in a block of the program.
            let built_in = self.native_types.contains_key(&block.class) && !crate::mode::std_line(block.line);
            let found = found.or(built_in.then(|| block.class.clone()));
            let Some(full) = found.filter(|full| !self.struct_ids.get(full).is_some_and(|id| self.types.structs[*id].class)) else { continue };
            let conversions: Vec<String> = block.traits.iter().flat_map(|(name, _)| self.conversion_methods(program, &block.scope, name)).collect();
            let methods = allowed.entry(full).or_default();
            methods.extend(conversions);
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
            let Some(methods) = allowed.get_mut(&self.type_full(&block.scope, &block.ty, block.line)) else { continue };
            methods.extend(block.functions.iter().map(|name| method_of(name, &self.type_full(&block.scope, &block.ty, block.line))));
        }
        for function in &program.functions {
            let at = function.name.match_indices('.').map(|(at, _)| at).find(|at| allowed.contains_key(&function.name[..*at]));
            let Some((owner, methods)) = at.and_then(|at| allowed.get_key_value(&function.name[..at])) else { continue };
            // `fn as<Way>(@n: i32) -> Way` beside the type has its name in front too, but it stands in no block.
            if !(1..=function.scope.len()).any(|depth| function.scope[..depth].join(".") == *owner) {
                continue;
            }
            // A block of std text for a built-in type holds what it likes.
            if crate::mode::std_line(function.line) {
                continue;
            }
            let short = method_of(&function.name, owner);
            if !methods.contains(&short) {
                let short = conversion_shown(&short).unwrap_or(short);
                let message = format!("`{short}` is not a method of a trait of this block; a block for a type that is not a class holds only the methods of its traits");
                self.errors.push(Error::new(function.line, "wrong-kind", message));
            }
        }
        // The bodies over the trait come first, so an error says `Self` and not the name of one class.
        program.functions.append(&mut self.shared_bodies);
        program.functions.extend(added);
        self.defaults_of_traits(program);
        self.wide_blocks_win();
    }

    /// `H<T> impl Named` and `H<T impl As<str>> impl Fault`, where `Fault` builds on `Named`: the block for every `T` brings `Named`, so
    /// the narrow one brings only `Fault`. Rust takes no two `impl`s of one trait that fit the same type.
    fn wide_blocks_win(&mut self) {
        // `H<T>` takes every type that `H<T impl As<str>>` takes: each type argument asks for no more.
        let covers = |this: &Self, wide: &CondTrait, narrow: &CondTrait| {
            wide.params.len() == narrow.params.len() && wide.params.iter().zip(&narrow.params).all(|(wide, narrow)| {
                let (wide, narrow) = (&this.types.params[*wide], &this.types.params[*narrow]);
                let flags = |info: &crate::types::ParamInfo| [info.copy, info.clone, info.eq, info.ord, info.key, info.int, info.float, info.send, info.sync, info.atom, info.show, info.iter_item.is_some()];
                let same = |a: Option<Ty>, b: Option<Ty>| a.map(|ty| this.types.describe(ty)) == b.map(|ty| this.types.describe(ty));
                (wide.is.is_none() || same(wide.is, narrow.is))
                    && wide.bounds.iter().all(|(name, _)| narrow.bounds.iter().any(|(other, _)| other == name))
                    && wide.bound_args.is_empty()
                    && wide.built_in.iter().all(|name| narrow.built_in.contains(name))
                    && flags(wide).iter().zip(flags(narrow)).all(|(wide, narrow)| !wide || narrow)
            })
        };
        let conds = std::mem::take(&mut self.cond_traits);
        let kept: Vec<bool> = conds.iter().enumerate().map(|(at, cond)| {
            if !self.trait_decls[&cond.name].params.is_empty() {
                return true;
            }
            // The type itself has the trait, with no condition.
            if self.owner_traits.get(&cond.class).is_some_and(|traits| traits.iter().any(|(name, _)| *name == cond.name)) {
                return false;
            }
            // Of two that ask for the same, the last one stays.
            !conds.iter().enumerate().any(|(other, wide)| other != at && wide.class == cond.class && wide.name == cond.name && covers(self, wide, cond) && (other > at || !covers(self, cond, wide)))
        }).collect();
        self.cond_traits = conds.into_iter().zip(kept).filter_map(|(cond, kept)| kept.then_some(cond)).collect();
    }

    /// The method that a type writes for a trait has the defaults of the trait, so that a call on the object and one through the
    /// trait give the same answer. For the same reason it cannot have another one, as an `over fn` cannot (section 3).
    fn defaults_of_traits(&mut self, program: &mut Program) {
        for (id, trait_name, theirs) in std::mem::take(&mut self.trait_defaults) {
            let scope = self.trait_decls[&trait_name].scope.clone();
            for mine in program.functions.iter_mut().filter(|function| function.id == id && function.params.len() == theirs.params.len()) {
                let names: Vec<(String, String)> = theirs.params.iter().zip(&mine.params).map(|(theirs, mine)| (theirs.name.clone(), mine.name.clone())).collect();
                for (at, asked) in theirs.params.iter().enumerate() {
                    let Some(mut default) = asked.default.clone() else { continue };
                    // The method may call its arguments something else.
                    default.walk_mut(&mut |part| {
                        if let ExprKind::Name(name) = &mut part.kind {
                            if let Some((_, own)) = names[..at].iter().find(|(theirs, _)| theirs == name) {
                                *name = own.clone();
                            }
                        }
                        true
                    });
                    let param = &mut mine.params[at];
                    match &param.default {
                        None => {
                            param.default = Some(default);
                            self.default_scopes.insert((id, at), scope.clone());
                        }
                        Some(own) if super::classes::value_shape(own) != super::classes::value_shape(&default) => {
                            let short = trait_name.rsplit('.').next().unwrap_or(&trait_name);
                            let message = format!("`{short}.{}` gives `{}` another default, and a type cannot change it, so that every call on the same object gives the same answer; leave the default out", theirs.name, param.name);
                            self.errors.push(Error::new(mine.line, "over-default", message));
                        }
                        Some(_) => {}
                    }
                }
            }
        }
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
            function.body = Block { stmts: vec![start], tail: Some(Box::new(value)), line, level: None };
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
            for function in bodies {
                self.op_defaults.insert((name.clone(), function.name.clone()), (body_key(&name, &function.name), function.panics));
                let marked = function.panics;
                made.push(self.one_for_all(&decl, function, marked));
            }
        }
        made
    }

    /// A body of a trait as one function for every type with the trait: `fn show(&self) { log(self); }` of `Shape` is
    /// `fn $Shape.show<Self impl Shape>($self: &Self) { log($self); }`. So it sees only the trait.
    fn one_for_all(&mut self, decl: &TraitDecl, mut function: Function, marked: bool) -> Function {
        let line = function.line;
        let whole = Owner { full: String::new(), short: ANY_SELF.to_string(), me: None, params: Vec::new(), line, id: DeclId::default() };
        if let Some(this) = function.params.first_mut().filter(|param| param.name == "self") {
            this.name = "$self".to_string();
            this.ty.name = "Self".to_string();
        }
        function.params.iter_mut().for_each(|param| fill_self(&mut param.ty, &whole));
        function.ret.iter_mut().for_each(|ret| fill_self(ret, &whole));
        function.body.walk_mut(&mut |expr| {
            match &mut expr.kind {
                ExprKind::Name(word) if word == "self" => *word = "$self".to_string(),
                ExprKind::Lambda { captures: Some(captures), .. } => {
                    captures.iter_mut().filter(|capture| capture.name == "self").for_each(|capture| capture.name = "$self".to_string());
                }
                _ => {}
            }
            true
        });
        // `trait Joined<F>`: its type arguments are ones of the function too.
        let generic = |name: &str, bounds| crate::ast::Generic { name: name.to_string(), bounds, line, const_ty: None, is: None };
        let mut bound = decl.name.clone();
        if !decl.params.is_empty() {
            bound = format!("{bound}<{}>", decl.params.join(", "));
            self.trait_args.insert(bound.clone(), decl.params.iter().map(|param| TypeName { name: param.clone(), borrowed: false, mutable: false, args: Vec::new(), size: None, line }).collect());
        }
        let own = std::mem::take(&mut function.generics);
        function.generics = decl.params.iter().map(|param| generic(param, Vec::new())).collect();
        // With the `!` (`marked`), a type with `impl Shape!` can come here too. A body that calls what may panic needs a `!` of its own.
        function.generics.push(generic(ANY_SELF, vec![(bound, marked)]));
        function.generics.extend(own);
        function.name = body_key(&decl.name, &function.name);
        function.key = function.name.clone();
        function.scope = decl.scope.clone();
        function.public = true;
        function
    }

    /// The nearest trait with this name, seen from a scope.
    pub(super) fn trait_named(&self, scope: &[String], name: &str) -> Option<String> {
        let name = name.strip_prefix("glob.").unwrap_or(name);
        let found = crate::files::levels(scope, name).find(|full| self.trait_decls.contains_key(full))?;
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
        if crate::files::levels(scope, base).any(|full| self.generic_traits.contains_key(&full) || self.trait_decls.get(&full).is_some_and(|decl| !decl.params.is_empty())) {
            return Error::not_supported(line, &format!("the trait `{base}` with type arguments, as a bound or as `any`, is"));
        }
        let name = name.strip_prefix("glob.").unwrap_or(name);
        let saved: Vec<String> = crate::files::levels(scope, name).collect();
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

    /// The bodies of a trait see only the trait (section 6): no fields, and only its own methods on `self`. The ones that also give
    /// `self` to something else come back, to be checked with a `self` that is any type with the trait.
    fn trait_bodies(&self, decl: &TraitDecl) -> Result<Vec<Function>> {
        let mut gives = Vec::new();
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
                gives.push(function.clone());
            }
        }
        Ok(gives)
    }

    /// `Stack<T impl Drawable> impl Drawable { ... }`: the class has the traits when its type arguments fit the bounds of
    /// the block (section 6). The functions of the block are functions of the class already (step N6).
    fn cond_impl(&mut self, program: &Program, block: &crate::ast::CondImpl) -> Result<Vec<Function>> {
        let found = self.type_at(&block.scope, &block.class, block.line).filter(|full| self.struct_ids.contains_key(full));
        // A `struct` of the program takes a trait under a condition as a class does (section 6).
        if let Some(full) = found.as_ref().filter(|full| !self.types.structs[self.struct_ids[*full]].class) {
            self.impl_types.insert(full.clone());
        }
        // And a union of the program.
        let found_union = if found.is_some() { None } else { self.type_at(&block.scope, &block.class, block.line) };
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
            if !crate::files::levels(&block.scope, &block.class).any(|full| self.type_aliases.contains_key(&full)) {
                return Err(Error::new(block.line, "unknown-name", format!("there is no type called `{}`", block.class)));
            }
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
        let owner = Owner { short: block.class.clone(), full, me: None, params: block.generics.iter().map(|generic| generic.name.clone()).collect(), line: block.line, id: block.id };
        let mut copies = self.take_traits(program, &owner, &wanted(&block.traits, &block.scope, block.line), Some(params))?;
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
                    let message = format!("`{}` and `{name}` both come from the library, so neither is yours to join", crate::native::block_shown(&block.class));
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
        // `Option<i32> impl Named`: this place has a type already.
        let outer = std::mem::replace(&mut self.scope, block.scope.clone());
        let written: Result<Vec<Option<Ty>>> = block.generics.iter().map(|generic| generic.is.as_ref().map(|is| self.resolve_type(is)).transpose()).collect();
        self.scope = outer;
        let written = written.inspect_err(|_| self.header_errors += 1)?;
        for (id, is) in own.iter().zip(written) {
            self.types.params[*id].is = is;
        }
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
        let args = block.generics.iter().map(|generic| generic.is.clone().unwrap_or_else(|| super::blocks::plain(&generic.name, block.line))).collect();
        let name = crate::native::block_self(&block.class).unwrap_or(&block.class);
        let me = TypeName { args, ..super::blocks::plain(name, block.line) };
        let short = if name == "(" { type_text(&me) } else { block.class.clone() };
        let owner = Owner { short, full: block.class.clone(), me: Some(me), params: Vec::new(), line: block.line, id: block.id };
        let before = self.cond_traits.len();
        let mut copies = self.take_traits(program, &owner, &wanted(&block.traits, &block.scope, block.line), Some(params))?;
        for at in before..self.cond_traits.len() {
            let grows = |function: &Function| function.params.first().filter(|param| param.name == "self").is_none_or(|param| param.ty.borrowed && param.ty.mutable);
            self.cond_traits[at].needs_vec = self.trait_decls[&self.cond_traits[at].name].functions.iter().any(grows);
        }
        for function in &mut copies {
            function.cond = block.generics.clone();
            function.block = block.id;
            // The bounds of the block are read where the block stands, also when a trait there has the name of one outside.
            function.scope.splice(..1, inside.iter().cloned());
            self.trait_block_fns.insert(function.name.clone());
        }
        Ok(copies)
    }

    /// One class with its header: checks what it writes against its traits, and copies the bodies it takes. With `cond`,
    /// the traits hold only for type arguments that fit those of a block.
    fn take_traits(&mut self, program: &Program, owner: &Owner, wanted: &[Wanted], cond: Option<Vec<usize>>) -> Result<Vec<Function>> {
        let supplied = |name: &str, line: usize| Err(Error::not_supported(line, &format!("`{name}`, a trait that Rust supplies, under a condition is")));
        let mut traits = Vec::new();
        // The same with the type arguments that this type gives: one for each set (Plan D7).
        let mut asked_for: Vec<Asked> = Vec::new();
        let block = cond.as_ref().map(|_| owner.id);
        for (at, Wanted { name, marked, scope, line }) in wanted.iter().enumerate() {
            let line = *line;
            // The same trait twice, with the same type arguments: in one header, in a header and a block, or in two blocks.
            let which = |one: &Wanted| {
                let full = self.trait_named(&one.scope, one.name.split('<').next().unwrap_or(&one.name))?;
                Some((full, type_texts(program.trait_args.get(&one.name).map_or(&[], Vec::as_slice))))
            };
            let this = which(&wanted[at]);
            if let Some(first) = wanted[..at].iter().find(|other| this.is_some() && which(other) == this) {
                let message = if first.line == line {
                    format!("`{name}` stands twice in the header of `{}`", owner.short)
                } else {
                    format!("`{}` has the trait `{name}` already, from line {}", owner.short, crate::files::line(first.line))
                };
                return Err(Error::new(line, "overlap", message));
            }
            // `class Guard impl Drop`: needs `fn drop(&mut self)` (step Da).
            // Under a condition Rust has no `Drop`.
            if cond.is_some() && self.native_gives(scope, name) == Some("drop") {
                return supplied(name, line);
            }
            // A trait that only a built-in type has, or a trait that builds on one: no class can take it.
            let base = name.split('<').next().unwrap_or(name);
            let family = self.trait_named(scope, base).map(|full| self.trait_family(&full, line).unwrap_or_default()).unwrap_or_default();
            let built_in = |member: &String| self.trait_decls.get(member).is_some_and(|decl| decl.native && crate::native::trait_gives(decl.name.rsplit('.').next().unwrap_or(&decl.name)).is_some_and(crate::native::built_in_only));
            if let Some(member) = family.iter().find(|member| built_in(member)) {
                let short = member.rsplit('.').next().unwrap_or(member);
                return Err(Error::not_supported(line, &format!("`{short}` on a type of the program (only a built-in type has it) is")));
            }
            if self.native_gives(scope, name) == Some("drop") {
                self.class_drop(program, &owner.full, line)?;
                continue;
            }
            // `class Countdown impl Iterator<i32>`: needs `fn next(&mut self) -> Option<i32>` (step Dc2).
            if self.gives_items(scope, name) {
                let args = program.trait_args.get(name).cloned().unwrap_or_default();
                if args.len() != 1 {
                    return Err(Error::new(line, "wrong-argument-count", "`impl Iterator<T>` takes the type of its items"));
                }
                self.class_iterator(program, &owner.full, line, &args[0])?;
                continue;
            }
            // `class Point impl Copy` (section 3, "Copying", step Oa).
            if self.trait_named(scope, name).is_some_and(|full| self.trait_decls[&full].native && crate::native::trait_gives(name) == Some("copy")) {
                if let Some(&id) = self.struct_ids.get(&owner.full).filter(|id| self.types.structs[**id].class) {
                    self.class_copy(id, line, cond.as_deref())?;
                    continue;
                }
            }
            let base = name.split('<').next().unwrap_or(name);
            let Some(full) = self.trait_named(scope, base) else {
                return Err(self.not_a_trait(name, scope, line));
            };
            let given = program.trait_args.get(name).cloned().unwrap_or_default();
            let asked = self.trait_decls[&full].params.len();
            if asked != given.len() {
                let message = format!("`{base}` takes {asked} type arguments, but got {}", given.len());
                return Err(Error::new(line, "wrong-argument-count", message));
            }
            // A trait that Rust supplies with a type argument (`As<f64>`): whether the class has it is asked when its
            // functions are known (`native_header_checks`). It has no Rust trait of ours.
            if let Some(key) = self.trait_decls[&full].native.then(|| crate::native::trait_key(full.rsplit('.').next().unwrap_or(&full))).flatten() {
                for written in given {
                    self.native_headers.push((owner.full.clone(), key, written, scope.to_vec(), line, name.clone(), cond.clone()));
                }
                continue;
            }
            self.give_trait_args(owner, &owner.full, &full, given, scope, line, *marked, block, &mut asked_for)?;
            for member in self.trait_family(&full, line)? {
                if !traits.iter().any(|(other, _): &(String, bool)| *other == member) {
                    traits.push((member, *marked));
                }
            }
            // `impl Drawable!` on a trait without any `!` (section 6, "A trait with `!`").
            if *marked && !self.trait_decls[&full].functions.iter().any(|function| function.panics) {
                let message = format!("no method of `{name}` has a `!`, so it is written `impl {name}`");
                return Err(Error::new(line, "wrong-mark", message));
            }
        }
        // The functions of the class, and the ones in a `cat fn` of the class: a trait may ask for those variants (step GB4).
        let deep = format!("{}.", owner.full);
        let mine = program.cond_impls.iter().find(|block| block.id == owner.id).map(|block| block_types(&block.generics)).unwrap_or_default();
        let own: Vec<&Function> = program
            .functions
            .iter()
            .filter(|function| {
                let scope = self.block_type(&function.scope);
                // A built-in type has functions of std text too. They are not the ones of a block of the program.
                if crate::mode::std_line(function.line) != crate::mode::std_line(owner.line) && !self.struct_ids.contains_key(&owner.full) && !self.union_ids.contains_key(&owner.full) {
                    return false;
                }
                // `Vec<i32> impl Named { .. }` is for another type than `Vec<str> impl Named { .. }` is.
                if owner.me.is_some() && function.block != owner.id && block_types(&function.cond) != mine {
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
                    self.cond_traits.push(CondTrait { class: owner.full.clone(), name: name.clone(), marked: *marked, params: params.clone(), needs_vec: false, id: owner.id });
                }
            }
            None => self.add_traits(owner.full.clone(), &traits),
        }
        // What the parents have: their methods, and the traits of their headers, which a child has already.
        let mut above = Vec::new();
        let mut at = self.struct_ids.get(&owner.full).and_then(|id| self.parent_of(*id));
        while let Some(parent) = at {
            let decl = &self.struct_decls[parent];
            let theirs = self.traits_written(decl);
            let has: Vec<String> = theirs.iter().filter_map(|one| self.trait_named(&one.scope, one.name.split('<').next().unwrap_or(&one.name))).flat_map(|full| self.trait_family(&full, 0).unwrap_or_default()).collect();
            let methods: Vec<&Function> = program.functions.iter().filter(|function| self.block_type(&function.scope) == decl.name && function.params.first().is_some_and(|param| param.name == "self")).collect();
            let given: HashSet<(String, Vec<String>)> = theirs.iter().flat_map(|Wanted { name, scope, .. }| {
                let Some(full) = self.trait_named(scope, name.split('<').next().unwrap_or(name)) else { return Vec::new() };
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
    fn give_trait_args(&mut self, owner: &Owner, key: &str, full: &str, given: Vec<TypeName>, scope: &[String], line: usize, marked: bool, block: Option<DeclId>, asked_for: &mut Vec<Asked>) -> Result<()> {
        let texts = |args: &[TypeName]| args.iter().map(type_text).collect::<Vec<_>>();
        let mut with_args = self.family_given(full, &given);
        with_args.insert(0, (full.to_string(), given));
        for member in self.trait_family(full, line)? {
            if !with_args.iter().any(|(name, _)| *name == member) {
                with_args.push((member, Vec::new()));
            }
        }
        for (at, (member, args)) in with_args.into_iter().enumerate() {
            let same = |asked: &Asked| asked.name == member && texts(&asked.args) == texts(&args);
            let direct = at == 0;
            if direct && asked_for.iter().any(|asked| asked.direct && same(asked)) {
                let short = trait_text(&member, &args);
                return Err(Error::new(line, "overlap", format!("`{short}` stands twice in the header of `{}`", owner.short)));
            }
            match asked_for.iter_mut().find(|asked| same(asked)) {
                Some(asked) => asked.direct |= direct,
                None => asked_for.push(Asked { name: member.clone(), marked, args: args.clone(), direct, line }),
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
            list.push(Given { args, scope: scope.to_vec(), line, marked, block, params, tys: Vec::new(), direct, above: false });
        }
        Ok(())
    }

    /// `i32 impl Drawable { ... }` (section 6).
    /// The methods that a block of `As<f64>` or `Cast<f64>` can write: the conversions to the type that the trait is given.
    fn conversion_methods(&self, program: &Program, scope: &[String], trait_name: &str) -> Vec<String> {
        let supplied = self.trait_named(scope, trait_name.split('<').next().unwrap_or(trait_name)).is_some_and(|full| self.trait_decls[&full].native && crate::native::trait_key(full.rsplit('.').next().unwrap_or(&full)).is_some());
        let targets = program.trait_args.get(trait_name).filter(|_| supplied).cloned().unwrap_or_default();
        targets.iter().map(|to| super::ops::mangle_type(&self.conversion_to(scope, &type_text(to)))).flat_map(|to| [format!("op_as_{to}"), format!("op_cast_{to}")]).filter(|name| name != "op_cast_str").collect()
    }

    /// What a class gets from its header, and from the blocks for it.
    fn traits_written(&self, decl: &crate::ast::StructDecl) -> Vec<Wanted> {
        let mut all = wanted(&decl.traits, &decl.scope, decl.line);
        all.extend(self.outside.get(&decl.name).into_iter().flatten().cloned());
        all
    }

    /// `Dog impl Loud { .. }` for a class: the same as the trait in the header, so it is kept beside the header, for the code that reads
    /// one. The same for `Stack<T> impl Loud { .. }`, which sets no condition. Gives the blocks that need nothing else.
    fn blocks_of_classes(&mut self, program: &Program) -> HashSet<DeclId> {
        let mut joined = HashSet::new();
        let class = |this: &Self, scope: &[String], name: &str, line: usize| {
            this.type_at(scope, name, line).filter(|full| this.struct_ids.get(full).is_some_and(|id| this.types.structs[*id].class && !this.types.structs[*id].data))
        };
        for block in &program.impls {
            let Some(full) = class(self, &block.scope, &block.ty, block.line) else { continue };
            joined.insert(block.id);
            if let Err(error) = self.block_of_class(program, block, &full) {
                self.errors.push(error);
                continue;
            }
            self.belongs_in_header(&full, &block.trait_name, block.line);
            self.outside.entry(full).or_default().push(Wanted { name: block.trait_name.clone(), marked: block.marked, scope: block.scope.clone(), line: block.line });
        }
        for block in program.cond_impls.iter().filter(|block| !crate::mode::std_line(block.line)) {
            let Some(full) = class(self, &block.scope, &block.class, block.line) else { continue };
            let own = &self.struct_decls[self.struct_ids[&full]].generics;
            // With other names for the type arguments, the header of the block has an error of its own.
            let same = own.len() == block.generics.len() && own.iter().zip(&block.generics).all(|(a, b)| a.name == b.name && a.const_ty == b.const_ty);
            if !same || block.traits.is_empty() || block.generics.iter().any(|generic| !generic.bounds.is_empty() || generic.is.is_some()) {
                continue;
            }
            joined.insert(block.id);
            for (name, _) in &block.traits {
                self.belongs_in_header(&full, name, block.line);
            }
            self.outside.entry(full).or_default().extend(wanted(&block.traits, &block.scope, block.line));
        }
        joined
    }

    /// The checks of a block for a class that the header does not make.
    fn block_of_class(&self, program: &Program, block: &ImplBlock, full: &str) -> Result<()> {
        let base = block.trait_name.split('<').next().unwrap_or(&block.trait_name);
        let Some(asked) = self.trait_named(&block.scope, base) else {
            return Err(self.not_a_trait(&block.trait_name, &block.scope, block.line));
        };
        let (class, decl) = (&self.struct_decls[self.struct_ids[full]], &self.trait_decls[&asked]);
        if crate::mode::std_line(class.line) && (decl.native || crate::mode::std_line(decl.line)) {
            let message = format!("`{}` and `{}` both come from the library, so neither is yours to join", block.ty, block.trait_name);
            return Err(Error::new(block.line, "not-owned", message));
        }
        if !class.generics.is_empty() {
            let message = format!("a block for `{0}` lists its type arguments, as in `{0}<T> impl {1} {{ ... }}`", block.ty, block.trait_name);
            return Err(Error::new(block.line, "wrong-argument-count", message));
        }
        self.block_methods(program, block, &asked, full).map(|_| ())
    }

    /// The header is the first place to look. In another file the block stands beside the code that needs it, so there it is silent.
    fn belongs_in_header(&mut self, class: &str, trait_name: &str, line: usize) {
        let home = self.struct_decls[self.struct_ids[class]].line;
        if crate::mode::std_line(home) || crate::mode::std_line(line) || crate::files::of(home) != crate::files::of(line) {
            return;
        }
        let short = class.rsplit('.').next().unwrap_or(class);
        let message = format!("`{short}` is a class of this file, so put `impl {trait_name}` and its methods in the header and the body of `{short}`");
        self.types.warnings.push(Error::new(line, "trait-outside-header", message));
    }

    /// The functions of a block with one trait, which may only be methods of that trait. Gives the traits that the block brings, its
    /// functions, and the kind of conversion for `As<f64>`.
    #[allow(clippy::type_complexity)]
    fn block_methods<'a>(&self, program: &'a Program, block: &ImplBlock, full: &str, ty_full: &str) -> Result<(Vec<String>, Vec<&'a Function>, Option<&'static str>)> {
        let mut family = self.trait_family(full, block.line)?;
        // A trait that this one builds on may have a block of its own for the type: that block brings it.
        let elsewhere: Vec<String> = program.impls.iter()
            .filter(|other| self.type_full(&other.scope, &other.ty, other.line) == self.type_full(&block.scope, &block.ty, block.line))
            .filter_map(|other| self.trait_named(&other.scope, other.trait_name.split('<').next().unwrap_or(&other.trait_name)))
            .collect();
        family.retain(|name| *name == full || !elsewhere.contains(name));
        let methods: HashSet<String> = family.iter().flat_map(|name| self.trait_decls[name].functions.iter().map(|function| function.name.clone())).collect();
        let own: Vec<&Function> = program.functions.iter().filter(|function| block.functions.contains(&function.name) && crate::mode::std_line(function.line) == crate::mode::std_line(block.line)).collect();
        // `Color impl As<f64> { fn as<f64>(&self) -> f64 => .. }`: the method is the conversion to the type that the trait is given.
        // Whether the type has it is asked when the functions are known, as for the header of a class (`native_header_checks`).
        let supplied = self.trait_decls[full].native.then(|| crate::native::trait_key(full.rsplit('.').next().unwrap_or(full))).flatten();
        let class = self.struct_ids.get(ty_full).is_some_and(|id| self.types.structs[*id].class && !self.types.structs[*id].data);
        let conversions = self.conversion_methods(program, &block.scope, &block.trait_name);
        for function in &own {
            let short = method_of(&function.name, ty_full);
            if supplied.is_some() && short == "op_as_str" && !class {
                return Err(Error::not_supported(function.line, &format!("a text of its own for `{}`, which is no class, is", block.ty)));
            }
            // `clone` stands in no trait: the compiler supplies it, by the key of the trait.
            let copies = class && short == "clone" && crate::native::trait_gives(&block.trait_name) == Some("clone") && self.trait_decls[full].native;
            if !methods.contains(&short) && !conversions.contains(&short) && !copies {
                let short = conversion_shown(&short).unwrap_or(short);
                let message = format!("`{short}` is not a method of `{}`; an `impl` of a type that exists holds only the methods of its trait", block.trait_name);
                return Err(Error::new(function.line, "wrong-kind", message));
            }
            // Only a class has children, which may replace a method.
            if (function.open || function.over) && !class {
                return Err(Error::new(function.line, "wrong-kind", format!("`{}` is no class, so its methods are neither `open` nor `over`", block.ty)));
            }
        }
        Ok((family, own, supplied))
    }

    fn impl_block(&mut self, program: &Program, block: &ImplBlock) -> Result<Vec<Function>> {
        let ours = |this: &Self| this.type_at(&block.scope, &block.ty, block.line);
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
        let (family, own, supplied) = self.block_methods(program, block, &full, &ty_full)?;
        if block.marked && !self.trait_decls[&full].functions.iter().any(|function| function.panics) {
            let message = format!("no method of `{}` has a `!`, so it is written `impl {}`", block.trait_name, block.trait_name);
            return Err(Error::new(block.line, "wrong-mark", message));
        }
        // The same trait twice. When both blocks write its methods, the second method has the error already.
        let args = |one: &ImplBlock| type_texts(program.trait_args.get(&one.trait_name).map_or(&[], Vec::as_slice));
        let first = program.impls.iter().take_while(|other| other.id != block.id).find(|other| {
            self.type_full(&other.scope, &other.ty, other.line) == ty_full && args(other) == args(block)
                && self.trait_named(&other.scope, other.trait_name.split('<').next().unwrap_or(&other.trait_name)).as_ref() == Some(&full)
        });
        if let Some(first) = first.filter(|first| first.functions.is_empty() || block.functions.is_empty()) {
            let message = format!("`{}` has the trait `{}` already, from line {}", block.ty, block.trait_name, crate::files::line(first.line));
            return Err(Error::new(block.line, "overlap", message));
        }
        let owner = Owner { full: ty_full.clone(), short: block.ty.clone(), me: None, params: Vec::new(), line: block.line, id: block.id };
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
        if let Some(key) = supplied {
            for written in given {
                self.native_headers.push((ty_full.clone(), key, written, block.scope.clone(), block.line, block.trait_name.clone(), None));
            }
            return Ok(Vec::new());
        }
        if asked > 0 && self.trait_decls[&full].native {
            return Err(Error::not_supported(block.line, &format!("`{}`, a trait that Rust supplies, in a block of a type that exists is", block.trait_name)));
        }
        let mut asked_for = Vec::new();
        self.give_trait_args(&owner, &key, &full, given, &block.scope, block.line, block.marked, None, &mut asked_for)?;
        asked_for.retain(|asked| traits.iter().any(|(name, _)| *name == asked.name));
        self.add_traits(key, &traits);
        // A method with this signature that another block of the type has counts for this trait too: it is written once.
        let elsewhere: Vec<&Function> = program.impls.iter()
            .filter(|other| other.id != block.id && self.type_full(&other.scope, &other.ty, other.line) == self.type_full(&block.scope, &block.ty, block.line))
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
        let mut copies: Vec<Function> = Vec::new();
        let mut promised_more = Vec::new();
        // The bodies that come with the traits: by name, one for each set of arguments that they take.
        let mut taken: Vec<(String, String, Function)> = Vec::new();
        let takes = |function: &Function| function.params.iter().map(|param| type_text(&param.ty)).collect::<Vec<_>>();
        for Asked { name: trait_name, marked, args, line, .. } in traits {
            let decl = self.bound_decl(trait_name, args);
            // The same trait with other type arguments, which has a version of its own.
            let others: Vec<TraitDecl> = traits.iter().filter(|other| other.name == *trait_name && type_texts(&other.args) != type_texts(args)).map(|other| self.bound_decl(trait_name, &other.args)).collect();
            for (at, function) in decl.functions.iter().enumerate() {
                // Two traits may each ask for a method of this name: the version that fits this trait counts.
                let mine = written(&function.name);
                // `fn == => default;` has no header of its own. What the class gets for free is asked for later (`free_header_checks`).
                if decl.native && self.free_part(program, owner, &written, trait_name, &function.name) {
                    let known = (owner.full.clone(), trait_name.clone(), owner.line, self.cond_traits.iter().find(|cond| cond.id == owner.id).map(|cond| cond.params.clone()));
                    if !self.free_headers.contains(&known) {
                        self.free_headers.push(known);
                    }
                    continue;
                }
                // One of the four orderings is enough (section 5, "Operators").
                const ORDERS: [&str; 4] = ["op_lt", "op_gt", "op_le", "op_ge"];
                if decl.native && mine.is_empty() && ORDERS.contains(&function.name.as_str())
                    && ORDERS.iter().flat_map(|order| written(order)).any(|mine| self.compare_with_trait(owner, mine, function, *marked, trait_name).is_ok()) {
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
                        let said = decl.functions[..at].iter().any(|other| missing.iter().any(|(have, ..): &(Function, bool, usize)| have.name == other.name));
                        if !said {
                            missing.push((function.clone(), false, *line));
                        }
                        continue;
                    }
                }
                let spoken_for = |mine: &&Function| others.iter().any(|other| self.compare_with_trait(owner, mine, &other.functions[at], true, trait_name).is_ok());
                match fits.or(mine.iter().find(|mine| mine.chooses.is_some() || !spoken_for(mine))).copied() {
                    Some(mine) if mine.chooses.is_none() => {
                        if function.params.iter().any(|param| param.default.is_some()) {
                            self.trait_defaults.push((mine.id, trait_name.clone(), function.clone()));
                        }
                        if function.panics && !mine.panics {
                            promised_more.push(function.name.clone());
                        }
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
                            missing.push((function.clone(), !others.is_empty(), *line));
                        }
                    }
                    None => {
                        // The parent brings one too, and does not have the trait: the class chooses (section 6).
                        let parents = !takes(function).is_empty() && above.iter().any(|parent| parent.methods.iter().any(|theirs| !theirs.no_body && theirs.name.rsplit('.').next() == Some(function.name.as_str()) && takes(theirs)[1..] == takes(function)[1..]));
                        if parents {
                            let (name, from) = (&function.name, trait_name.rsplit('.').next().unwrap_or(trait_name));
                            let message = format!("the parent and `{from}` both bring a body for `{name}`; write your own, or take one with `fn {name} => super.{name};` or `fn {name} => {from}.{name};`");
                            return Err(Error::new(*line, "choose-one", message));
                        }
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
                            return Err(Error::new(*line, "choose-one", message));
                        }
                        taken.push((function.name.clone(), trait_name.clone(), function.clone()));
                    }
                }
            }
        }
        // An `open class` may leave them to its children: it is unfinished (section 5, "Unfinished classes").
        if !missing.is_empty() && self.struct_ids.get(&owner.full).is_some_and(|id| self.struct_decls[*id].open) {
            for (function, ..) in missing.drain(..) {
                if !taken.iter().any(|(name, _, have)| *name == function.name && takes(have) == takes(&function)) {
                    taken.push((function.name.clone(), String::new(), function));
                }
            }
        }
        if let Some((_, _, line)) = missing.first().cloned() {
            // An operator is shown as it is written: `<`, not its inner name. With the same trait twice, the arguments say which.
            let mut missing: Vec<String> = missing.iter().map(|(function, twice, _)| {
                let name = match super::ops::op_symbol(&function.name) { "?" => function.name.clone(), symbol => format!("`{symbol}`") };
                let params: Vec<String> = function.params.iter().filter(|param| param.name != "self").map(|param| type_text(&param.ty)).collect();
                if *twice { format!("{name}({})", params.join(", ")) } else { name }
            }).collect();
            missing.dedup();
            let message = format!("`{}` must write {} of its traits: {}", owner.short, if missing.len() == 1 { "a method" } else { "methods" }, missing.join(", "));
            return Err(Error::new(line, "missing-method", message));
        }
        // `fn show => Quiet.show;` takes that body.
        for mine in own.iter().filter(|function| function.chooses.is_some()) {
            let short = mine.name.rsplit('.').next().unwrap_or(&mine.name).to_string();
            let wanted = mine.chooses.clone().expect("checked above");
            taken.retain(|(name, _, _)| *name != short);
            // `fn show => super.show;`: the one of the parent stays, as if nothing were written.
            if wanted == "super" {
                if !above.iter().any(|parent| parent.methods.iter().any(|theirs| !theirs.no_body && theirs.name.rsplit('.').next() == Some(short.as_str()))) {
                    return Err(Error::new(mine.line, "unknown-name", format!("no parent of `{}` brings a body for `{short}`", owner.short)));
                }
                continue;
            }
            for asked in traits.iter().filter(|asked| asked.name.rsplit('.').next() == Some(wanted.as_str())) {
                let Some(body) = self.bound_decl(&asked.name, &asked.args).functions.into_iter().find(|f| f.name == short && !f.no_body) else { continue };
                if !taken.iter().any(|(name, _, have)| *name == short && takes(have) == takes(&body)) {
                    taken.push((short.clone(), asked.name.clone(), body));
                }
            }
            if !taken.iter().any(|(name, _, _)| *name == short) {
                let message = format!("no trait called `{wanted}` in the header brings a body for `{short}`");
                return Err(Error::new(mine.line, "unknown-name", message));
            }
        }
        taken.sort_by(|a, b| a.0.cmp(&b.0));
        for (name, from, function) in &taken {
            // A method that promises more here gives another type than the body was written for. So the body stays a function over
            // the trait, where the method gives what the trait says, and this type calls it.
            // The same for a trait in a `cat` when the type stands somewhere else: the body reads the names around the trait.
            // A built-in type keeps its copy: a text cannot be lent as a `&T`.
            let ours = self.struct_ids.contains_key(&owner.full) || self.union_ids.contains_key(&owner.full);
            let apart = ours && self.trait_decls.get(from).is_some_and(|decl| !scope.starts_with(&decl.scope));
            let mut calls = apart && function.params.first().is_some_and(|param| param.name == "self");
            function.body.walk(&mut |expr| {
                if let ExprKind::Method { target, path, .. } = &expr.kind {
                    calls |= matches!(&target.kind, ExprKind::Name(this) if this == "self") && promised_more.contains(&path[0]);
                }
                true
            });
            let mut function = function.clone();
            if calls && !function.no_body {
                let decl = self.trait_decls[from].clone();
                let key = body_key(from, name);
                if !self.shared_bodies.iter().any(|have| have.name == key && have.id == function.id) {
                    let body = decl.functions.iter().find(|have| have.id == function.id).expect("the body came from here").clone();
                    let body = self.one_for_all(&decl, body, true);
                    self.shared_bodies.push(body);
                }
                let line = function.line;
                let args = function.params.iter().map(|param| {
                    let value = Expr::new(ExprKind::Name(param.name.clone()), line);
                    Arg { name: None, value: if param.many { Expr::new(ExprKind::Spread { value: Box::new(value), how: SpreadHow::Unknown }, line) } else { value } }
                }).collect();
                let call = Expr::new(ExprKind::Call { name: format!("glob.{key}"), marked: function.panics, args, opens: false, fills: Vec::new() }, line);
                function.body = Block { stmts: Vec::new(), tail: Some(Box::new(call)), line, level: None };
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
            for (at, _) in copy.params.iter().enumerate().filter(|(_, param)| param.default.is_some()) {
                if let Some(decl) = self.trait_decls.get(from) {
                    self.default_scopes.insert((copy.id, at), decl.scope.clone());
                }
            }
            copy.public = true;
            copy.chooses = None;
            // `over fn show => Drawable.show;` replaces the one of the parent.
            if let Some(mine) = own.iter().find(|mine| mine.chooses.is_some() && mine.name.rsplit('.').next() == Some(name.as_str())) {
                (copy.over, copy.line, copy.id) = (mine.over, mine.line, mine.id);
            }
            if let Some(param) = copy.params.first_mut().filter(|param| param.name == "self") {
                param.ty.name = owner.short.clone();
                param.ty.line = owner.line;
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
            let shown = match ops::op_symbol(&theirs.name) { "?" => format!("{short_trait}.{}", theirs.name), symbol => format!("{symbol}` of `{short_trait}") };
            let message = format!("`{shown}` promises not to panic, so it is written without `!`");
            return Err(Error::new(mine.line, "broken-promise", message));
        }
        if mine.panics && !marked {
            let message = format!("`{}` may panic, so the header says `impl {short_trait}!`", theirs.name);
            return Err(Error::new(mine.line, "broken-promise", message));
        }
        // The type arguments of the method itself may have other names: `fn both<U impl Clone>` for `fn both<T impl Clone>`.
        let mut renamed = mine.clone();
        if !mine.generics.is_empty() && mine.generics.len() == theirs.generics.len() {
            let names: Vec<String> = mine.generics.iter().map(|generic| generic.name.clone()).collect();
            let real: Vec<TypeName> = theirs.generics.iter().map(|generic| super::blocks::plain(&generic.name, mine.line)).collect();
            renamed.params.iter_mut().map(|param| &mut param.ty).chain(renamed.ret.as_mut()).for_each(|ty| put_in_arguments(ty, &names, &real));
        }
        let mine = &renamed;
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
        let kinds = |function: &Function| function.generics.iter().map(|generic| generic.const_ty.clone()).collect::<Vec<_>>();
        if kinds(mine) != kinds(theirs) {
            return mismatch();
        }
        // The method may ask less of a type argument than the trait does, and never more: a call knows the trait only.
        for (own, asked) in mine.generics.iter().zip(&theirs.generics) {
            let base = |bound: &str| bound.split('<').next().unwrap_or(bound).to_string();
            let theirs: Vec<String> = asked.bounds.iter().filter_map(|(bound, _)| self.trait_named(&self.trait_decls[trait_name].scope, &base(bound))).flat_map(|full| self.trait_family(&full, 0).unwrap_or_default()).collect();
            let more = own.bounds.iter().find(|(bound, _)| self.trait_named(&mine.scope, &base(bound)).is_some_and(|full| !theirs.contains(&full)));
            if let Some((bound, _)) = more {
                let message = format!("`{}` asks for `{bound}`, and `{short_trait}.{}` does not", mine.name.rsplit('.').next().unwrap_or(&mine.name), mine.name.rsplit('.').next().unwrap_or(&mine.name));
                return Err(Error::new(mine.line, "type-mismatch", message));
            }
        }
        // Not known yet: this is asked again when it is (`results.rs`).
        if crate::results::is_open(&theirs.ret) {
            return Ok(false);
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
        ty.name = owner.me.as_ref().map_or_else(|| owner.short.clone(), |me| me.name.clone());
        ty.args = owner.me.as_ref().map(|me| me.args.clone()).unwrap_or_default();
        // The name comes from the place of the type, not from the text of the trait: `Ordering` in std is another type.
        ty.line = owner.line;
    }
    // A class in a `cat` whose name std has too: the word has the mark, and the path of the class does not (`own.rs`).
    if ty.name.strip_prefix(crate::own::OWN) == Some(&owner.short) {
        ty.name = owner.short.clone();
        ty.line = owner.line;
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

/// The types that exist in the header of a block, at their places: `i32` of `Result<i32, E>`.
fn block_types(generics: &[crate::ast::Generic]) -> Vec<Option<String>> {
    generics.iter().map(|generic| generic.is.as_ref().map(type_text)).collect()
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
    if ty.name == "(" {
        let items: Vec<String> = ty.args.iter().map(type_text).collect();
        return format!("{front}({}{})", items.join(", "), if items.len() < 2 { "," } else { "" });
    }
    let args = if ty.args.is_empty() { String::new() } else { format!("<{}>", ty.args.iter().map(type_text).collect::<Vec<_>>().join(", ")) };
    let size = ty.size.map(|size| format!("; {size}")).unwrap_or_default();
    format!("{front}{}{args}{size}", ty.name)
}
