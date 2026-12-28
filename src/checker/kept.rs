//! Which arguments of function type a function keeps (spec section 3, "Keeping a lambda"). An argument is kept
//! when the function stores it, in a field, a collection or its result, or passes it to an argument that is
//! kept. This is found from the text of the program before it is checked, so that a kept argument can get the
//! type of a function that owns what it uses.

use crate::ast::{Alias, AliasTarget, Arg, BinOp, Block, Expr, ExprKind, Function, Pattern, Program, Stmt, StructDecl, TraitDecl, TypeName, UnOp};
use std::collections::{HashMap, HashSet};

/// The number of an argument that holds a function.
type Place = usize;

/// A variable that starts with a function has a place too, after those of the arguments.
const LOCAL: usize = 1 << 20;

/// What `kept_params` finds.
#[derive(Default)]
pub struct Kept {
    pub kept: HashSet<(String, usize)>,
    pub sent: HashSet<(String, usize)>,
    /// `var f = fn(x) => x + 1; Timer(f)`: the variables that are kept by name and line, and if they go to another thread.
    pub locals: HashMap<(String, usize), bool>,
}

/// Where an argument goes when it is passed on: to the functions with these full names, at this place or with this name. A method has
/// its `self` before it.
#[derive(Clone)]
struct Target {
    names: Vec<String>,
    slot: Slot,
    method: bool,
}

#[derive(Clone)]
enum Slot {
    At(usize),
    Named(String),
}

/// The methods that keep a value they are given, and the places of those arguments after `self`.
pub struct Keeping {
    /// By the name without the type: what any method of that name keeps. For a call on a value whose type is not known.
    any: HashMap<String, HashSet<usize>>,
    /// Every method, by the type or the block that has it and its name.
    of: HashMap<(String, String), HashSet<usize>>,
}

impl Keeping {
    /// Does the call `x.path(..)` keep its argument at this place? The path may start with fields: `.words.push(x)`.
    pub fn keeps(&self, path: &[String], at: usize) -> bool {
        (0..path.len()).any(|from| self.any.get(&path[from..].join(".")).is_some_and(|places| places.contains(&at)))
    }

    /// The same for the method of one type. `None` when the type has no method of that name.
    pub fn method(&self, owner: &str, method: &str, at: usize) -> Option<bool> {
        let owner = crate::native::block_of(owner);
        self.of.get(&(owner.to_string(), method.to_string())).map(|places| places.contains(&at))
    }
}

/// A method keeps a value when its signature says so: it has `&mut self`, and the argument is owned and of a type argument of the
/// class or the block (`fn push(&mut self, value: T)`), or it is a borrow with `from .field`. No method is named here.
pub fn keeping_methods(program: &Program) -> Keeping {
    let classes: HashMap<&str, Vec<&str>> = program.structs.iter().map(|decl| (decl.name.as_str(), decl.generics.iter().map(|generic| generic.name.as_str()).collect())).collect();
    let mut found = Keeping { any: HashMap::new(), of: HashMap::new() };
    for function in &program.functions {
        let Some(own) = function.params.first().filter(|own| own.name == "self") else { continue };
        // The class or the block that the method is in: the function may stand deeper, in a `cat fn`.
        let depth = (1..=function.scope.len()).rev().find(|depth| classes.contains_key(function.scope[..*depth].join(".").as_str())).unwrap_or(function.scope.len());
        let owner = function.scope[..depth].join(".");
        let mut items: Vec<&str> = classes.get(owner.as_str()).cloned().unwrap_or_default();
        items.extend(function.cond.iter().map(|generic| generic.name.as_str()));
        let Some(method) = function.name.strip_prefix(&format!("{owner}.")) else { continue };
        let places = found.of.entry((owner.clone(), method.to_string())).or_default();
        if !own.ty.borrowed || !own.ty.mutable {
            continue;
        }
        for (index, param) in function.params.iter().enumerate().skip(1) {
            let owned = !param.ty.borrowed && !is_fn_type(&param.ty.name) && mentions(&param.ty, &items);
            if owned || function.arg_from.iter().any(|(arg, _)| *arg == param.name) {
                places.insert(index - 1);
                found.any.entry(method.to_string()).or_default().insert(index - 1);
            }
        }
    }
    found
}

/// Does this type have one of these type arguments in it? A function type only takes and gives them.
fn mentions(ty: &TypeName, items: &[&str]) -> bool {
    items.contains(&ty.name.as_str()) || !is_fn_type(&ty.name) && ty.args.iter().any(|arg| mentions(arg, items))
}

/// The functions, classes and second names of the program, to find what a name in a call means before the program is checked.
struct Names<'a> {
    functions: HashSet<&'a str>,
    structs: HashSet<&'a str>,
    /// `syn` and `import` with a name, by their full name.
    aliases: HashMap<String, Vec<&'a Alias>>,
    /// Every `cat` around one of these names, by its full name.
    cats: HashSet<String>,
    /// The variables and constants outside of functions, with their types where those are written.
    values: HashMap<&'a str, Option<&'a TypeName>>,
    /// `import a.*;`, each with the full names of the `cat`s that `a` means there.
    stars: Vec<(&'a Alias, Vec<String>)>,
}

/// What a lookup is after.
#[derive(Clone, Copy, PartialEq)]
enum Wanted {
    Value,
    Cat,
}

/// Where one lookup has been, so that it ends.
#[derive(Default)]
struct Seen {
    /// The second names that it is inside of now.
    names: Vec<*const Alias>,
    /// Each full name that an import with a star led to. `cat`s that import each other lead to the same ones again and again.
    places: HashSet<String>,
}

impl<'a> Names<'a> {
    fn new(program: &'a Program) -> Self {
        let mut aliases: HashMap<String, Vec<&Alias>> = HashMap::new();
        for alias in &program.aliases {
            if let Some(name) = &alias.name {
                aliases.entry(crate::own::join(&alias.scope, &crate::own::key(name))).or_default().push(alias);
            }
        }
        let globals = program.functions.iter().filter(|function| function.global);
        let mut names = Names {
            functions: program.functions.iter().map(|function| function.name.as_str()).collect(),
            structs: program.structs.iter().map(|decl| decl.name.as_str()).collect(),
            cats: HashSet::new(),
            values: globals.map(|function| (function.name.as_str(), function.ret.as_ref())).chain(program.consts.iter().map(|one| (one.name.as_str(), one.ty.as_ref()))).collect(),
            stars: program.aliases.iter().filter(|alias| alias.name.is_none()).map(|alias| (alias, Vec::new())).collect(),
            aliases,
        };
        let full = names.functions.iter().chain(&names.structs).copied().chain(names.aliases.keys().map(String::as_str));
        names.cats = full.flat_map(|full| full.match_indices('.').map(|(at, _)| full[..at].to_string())).collect();
        // One `import a.*;` can bring in the `cat` that another one names, so this goes on until nothing new is found. Each of them is worked
        // out here and once: a lookup that went through all of them again for each one would try every order of them.
        loop {
            let found: Vec<Vec<String>> = names.stars.iter().map(|(alias, _)| names.find(&alias.scope, alias.line, &target(alias), Wanted::Cat, &mut Seen::default())).collect();
            if names.stars.iter().zip(&found).all(|((_, known), found)| found.iter().all(|cat| known.contains(cat))) {
                return names;
            }
            for ((_, known), found) in names.stars.iter_mut().zip(found) {
                for cat in found {
                    if !known.contains(&cat) {
                        known.push(cat);
                    }
                }
            }
        }
    }

    /// The full names of the functions and classes (or of the `cat`s) that `name` means on this line in this scope. The nearest place counts.
    fn find(&self, scope: &[String], line: usize, name: &str, wanted: Wanted, seen: &mut Seen) -> Vec<String> {
        let _here = crate::files::at(line);
        let scope = crate::files::around(scope).unwrap_or(scope);
        let places: Vec<String> = crate::files::places(scope, name).collect();
        for (at, place) in places.iter().enumerate() {
            let mut found = self.at(place, wanted, seen);
            if !found.is_empty() {
                // What a file imports meets the versions that the `cat` itself has.
                if let Some(own) = places.get(at + 1).filter(|_| place.contains(crate::files::LEVEL)) {
                    found.extend(self.at(own, wanted, seen));
                }
                return found;
            }
        }
        Vec::new()
    }

    /// The variable or constant outside of functions that is the nearest thing with this name, with its type where that is written.
    fn value(&self, scope: &[String], line: usize, name: &str) -> Option<Option<&'a TypeName>> {
        let _here = crate::files::at(line);
        for place in crate::files::places(scope, name) {
            if let Some(ty) = self.values.get(place.as_str()) {
                return Some(*ty);
            }
            if self.cats.contains(&place) || self.aliases.contains_key(&place) || self.structs.contains(place.as_str()) || self.functions.contains(place.as_str()) {
                return None;
            }
        }
        None
    }

    /// What stands at this full name, also through a second name for it or for a `cat` around it.
    fn at(&self, place: &str, wanted: Wanted, seen: &mut Seen) -> Vec<String> {
        let known = match wanted {
            Wanted::Value => self.functions.contains(place) || self.structs.contains(place),
            Wanted::Cat => self.cats.contains(place),
        };
        if known {
            return vec![place.to_string()];
        }
        let cuts = std::iter::once(place.len()).chain(place.rmatch_indices('.').map(|(at, _)| at));
        for cut in cuts {
            let named = self.aliases.get(&place[..cut]).into_iter().flatten().map(|alias| (*alias, &place[cut..]));
            let mut found = Vec::new();
            for (alias, rest) in named {
                found.extend(self.through(alias, rest, wanted, seen));
            }
            if !found.is_empty() {
                return found;
            }
        }
        let mut found = Vec::new();
        for (alias, cats) in &self.stars {
            let around = alias.scope.join(".");
            let rest = if around.is_empty() { Some(place) } else { place.strip_prefix(&around).and_then(|rest| rest.strip_prefix('.')) };
            let Some(rest) = rest else { continue };
            // In `geo.area` the name `geo` is known here, so no import gives it.
            if rest.find('.').is_some_and(|dot| self.cats.contains(&place[..place.len() - rest.len() + dot]) || self.aliases.contains_key(&place[..place.len() - rest.len() + dot])) {
                continue;
            }
            for cat in cats {
                let place = format!("{cat}.{}", crate::own::plain(rest));
                if seen.places.insert(place.clone()) {
                    found.extend(self.at(&place, wanted, seen));
                }
            }
        }
        found
    }

    /// `rest` starts with a dot, or is empty.
    fn through(&self, alias: &Alias, rest: &str, wanted: Wanted, seen: &mut Seen) -> Vec<String> {
        // Two second names that lead to each other: the checker has an error for them.
        if seen.names.contains(&std::ptr::from_ref(alias)) {
            return Vec::new();
        }
        seen.names.push(alias);
        let found = self.find(&alias.scope, alias.line, &format!("{}{rest}", target(alias)), wanted, seen);
        seen.names.pop();
        found
    }
}

/// What stands behind the second name, as it is written.
fn target(alias: &Alias) -> String {
    match &alias.target {
        AliasTarget::Path(path) => path.join("."),
        AliasTarget::Type(ty) => ty.name.clone(),
    }
}

/// Each kept argument as (the full name of its function, its place among the arguments). Overloads share a name,
/// so an argument kept by one version counts for all of them; that is the safe side.
/// `sent` has those that go to another thread: to a `$sent fn` of std, also through several functions.
pub fn kept_params(program: &Program) -> Kept {
    let mut functions: Vec<(String, &Function)> = program.functions.iter().map(|function| (function.name.clone(), function)).collect();
    functions.extend(program.traits.iter().flat_map(|decl| decl.functions.iter().map(|function| (format!("{}.{}", decl.name, function.name), function))));
    let names = Names::new(program);
    let given = trait_methods(program, &mut functions);
    let keeping = keeping_methods(program);
    let family = Family::new(program, &names, &functions);
    let mut kept = HashSet::new();
    let mut flows: Vec<((String, usize), Target)> = Vec::new();
    let mut links: Vec<((String, usize), (String, usize))> = Vec::new();
    let mut locals: Vec<((String, usize), (String, usize))> = Vec::new();
    for (full, function) in &functions {
        let mut vars = Vec::new();
        for (index, param) in function.params.iter().enumerate() {
            let holds = if param.name == "self" {
                family.around(full)
            } else if !is_fn_type(&param.ty.name) {
                family.held(&param.ty, full, function, &names)
            } else if function.default_body || (function.no_body && !function.native) || (function.native && (native_keeps(&param.ty.name) || crate::native::needs(full, &format!("kept_{}", param.name)))) {
                // A constructor with `=> default` stores each argument in its field. A function without a body (a
                // trait method) cannot be read, so it is taken as keeping (spec section 3).
                kept.insert((full.clone(), index));
                Holds::Other
            } else {
                Holds::Action(index)
            };
            vars.push((param.name.clone(), holds));
        }
        if crate::mode::std_line(function.line) && !vars.iter().any(|(_, holds)| matches!(holds, Holds::Action(_))) {
            continue;
        }
        let mut read = Read { full, function, names: &names, keeping: &keeping, family: &family, vars, scope: function.body_scope(), kept: HashSet::new(), listed: HashSet::new(), targets: Vec::new(), locals: Vec::new(), links: Vec::new() };
        read.block(&function.body, true);
        let Read { kept: direct, listed, targets, locals: own, links: along, .. } = read;
        links.extend(along.into_iter().map(|(from, to)| ((full.clone(), from), (full.clone(), to))));
        locals.extend(own.into_iter().enumerate().map(|(at, local)| ((full.clone(), LOCAL + at), local)));
        kept.extend(listed.into_iter().filter(|place| *place < LOCAL).map(|place| (full.clone(), place)));
        flows.extend(targets.into_iter().filter(|(place, _)| !direct.contains(place)).map(|(place, target)| ((full.clone(), place), target)));
        kept.extend(direct.into_iter().map(|place| (full.clone(), place)));
    }
    let mut sent: HashSet<(String, usize)> = functions.iter().flat_map(|(full, function)| function.params.iter().enumerate().filter(|(_, param)| for_thread(&param.ty.name) == Some(true)).map(move |(at, _)| (full.clone(), at))).collect();
    // The method of a trait and those of its classes have one signature, so it is not found out for one of them.
    let shared: HashSet<&String> = given.iter().flat_map(|(method, of_class)| [method, of_class]).collect();
    let mut threads = flows.clone();
    threads.retain(|((full, _), _)| !shared.contains(full));
    // A trait keeps what one of its classes keeps: who calls it does not know which class it is.
    for (method, of_class) in &given {
        for (_, function) in functions.iter().filter(|(full, _)| full == method) {
            let own = usize::from(function.params.first().is_some_and(|param| param.name == "self"));
            for (index, _) in function.params.iter().enumerate().filter(|(_, param)| is_fn_type(&param.ty.name)) {
                flows.push(((method.clone(), index), Target { names: vec![of_class.clone()], slot: Slot::At(index - own), method: own == 1 }));
            }
        }
    }
    let mut by_name: HashMap<&str, Vec<(&str, &Function)>> = HashMap::new();
    for (full, function) in &functions {
        by_name.entry(full).or_default().push((full, function));
    }
    // A lambda passed on to a kept argument is kept too, also through several functions.
    spread(&flows, &links, &by_name, &mut kept);
    spread(&threads, &links, &by_name, &mut sent);
    let locals = locals.into_iter().filter(|(place, _)| kept.contains(place) || sent.contains(place)).map(|(place, local)| (local, sent.contains(&place))).collect();
    Kept { kept, sent, locals }
}

/// Adds every argument that is handed on to one in the set, also in the list of a lambda (`links`).
fn spread(flows: &[((String, usize), Target)], links: &[((String, usize), (String, usize))], by_name: &HashMap<&str, Vec<(&str, &Function)>>, kept: &mut HashSet<(String, usize)>) {
    loop {
        let mut changed = false;
        for (from, to) in links {
            changed |= kept.contains(to) && kept.insert(from.clone());
        }
        for (key, target) in flows {
            if kept.contains(key) {
                continue;
            }
            let mut called = target.names.iter().filter_map(|name| by_name.get(name.as_str())).flatten();
            let reaches = called.any(|(full, function)| {
                let own = function.params.first().is_some_and(|param| param.name == "self");
                (own || !target.method) && slot_kept(full, function, &target.slot, usize::from(target.method), kept)
            });
            if reaches {
                kept.insert(key.clone());
                changed = true;
            }
        }
        if !changed {
            return;
        }
    }
}

/// Each method of a trait with the method of a class that serves it, by their full names. A class that did not write one with a body gets
/// that body as its own method, so it is added to `functions`.
fn trait_methods<'a>(program: &'a Program, functions: &mut Vec<(String, &'a Function)>) -> Vec<(String, String)> {
    let decls: HashMap<&str, &TraitDecl> = program.traits.iter().map(|decl| (decl.name.as_str(), decl)).collect();
    let named = |scope: &[String], name: &str| {
        let name = name.split('<').next().unwrap_or(name);
        crate::files::levels(scope, name.strip_prefix("glob.").unwrap_or(name)).find_map(|full| decls.get(full.as_str()).copied())
    };
    let types: HashSet<&str> = program.structs.iter().map(|decl| decl.name.as_str()).chain(program.unions.iter().map(|decl| decl.name.as_str())).collect();
    let typed = |scope: &[String], name: &str| crate::files::levels(scope, name).find(|full| types.contains(full.as_str())).unwrap_or_else(|| name.to_string());
    let mut pairs: Vec<(String, &TraitDecl)> = Vec::new();
    for decl in &program.structs {
        pairs.extend(decl.traits.iter().filter_map(|(name, _)| Some((decl.name.clone(), named(&decl.scope, name)?))));
    }
    for block in &program.impls {
        pairs.extend(named(&block.scope, &block.trait_name).map(|decl| (typed(&block.scope, &block.ty), decl)));
    }
    for block in &program.cond_impls {
        pairs.extend(block.traits.iter().filter_map(|(name, _)| Some((typed(&block.scope, &block.class), named(&block.scope, name)?))));
    }
    // With the traits that a trait builds on.
    let mut at = 0;
    while let Some((class, decl)) = pairs.get(at).cloned() {
        for parent in decl.parents.iter().filter_map(|parent| named(&decl.scope, parent)) {
            if !pairs.iter().any(|(other, have)| *other == class && have.name == parent.name) {
                pairs.push((class.clone(), parent));
            }
        }
        at += 1;
    }
    let mut own: HashSet<String> = functions.iter().map(|(full, _)| full.clone()).collect();
    let mut given = Vec::new();
    for (class, decl) in pairs {
        for method in decl.functions.iter().filter(|method| method.params.iter().any(|param| is_fn_type(&param.ty.name))) {
            let full = format!("{class}.{}", method.name);
            if !method.no_body && own.insert(full.clone()) {
                functions.push((full.clone(), method));
            }
            given.push((format!("{}.{}", decl.name, method.name), full));
        }
    }
    given
}

/// A native function calls the function that it gets and lets it go, but for a `$kept fn` and a `$sent fn`.
pub fn native_keeps(name: &str) -> bool {
    name.starts_with("$kept ") || for_thread(name) == Some(true)
}

/// `$sent fn` and `$shared fn` of std: a function that a thread runs once. Does it go to the thread for good?
pub fn for_thread(name: &str) -> Option<bool> {
    if name.starts_with("$sent ") { Some(true) } else if name.starts_with("$shared ") { Some(false) } else { None }
}

/// The function type without that word.
pub fn plain_fn(name: &str) -> &str {
    ["$sent ", "$shared ", "$kept "].iter().find_map(|word| name.strip_prefix(word)).unwrap_or(name)
}

/// `fn(i32)`, `mut fn(i32)` and `fn!(i32)` as a written type.
pub(super) fn is_fn_type(name: &str) -> bool {
    let name = plain_fn(name);
    matches!(name.strip_suffix('!').unwrap_or(name), "fn" | "mut fn")
}

fn slot_kept(full: &str, function: &Function, slot: &Slot, skip: usize, kept: &HashSet<(String, usize)>) -> bool {
    let index = match slot {
        Slot::At(at) => at + skip,
        Slot::Named(name) => match function.params.iter().position(|param| param.name == *name) {
            Some(index) => index,
            None => return false,
        },
    };
    kept.contains(&(full.to_string(), index))
}

fn slot(index: usize, arg: &Arg) -> Slot {
    match &arg.name {
        Some(name) => Slot::Named(name.clone()),
        None => Slot::At(index),
    }
}

/// What a variable holds, as far as the text says it.
#[derive(Clone, Debug)]
enum Holds {
    /// The function that this argument gave.
    Action(Place),
    /// An object of the class with this full name, or a borrow of one.
    Object(String),
    Other,
}

/// The classes of the program: their fields, and which of them are parents and children of each other.
struct Family<'a> {
    decls: HashMap<&'a str, &'a StructDecl>,
    /// The class itself, its parents and its children. A call on a parent can run the method of a child.
    near: HashMap<&'a str, Vec<&'a str>>,
    /// The classes that have a trait. A method of theirs can come from it.
    with_trait: HashSet<&'a str>,
    traits: HashSet<&'a str>,
    /// The full names of all methods, by the name after the type.
    methods: HashMap<&'a str, Vec<&'a str>>,
}

impl<'a> Family<'a> {
    fn new(program: &'a Program, names: &Names, functions: &'a [(String, &'a Function)]) -> Self {
        let decls: HashMap<&str, &StructDecl> = program.structs.iter().map(|decl| (decl.name.as_str(), decl)).collect();
        let class = |scope: &[String], line: usize, name: &str| {
            let found = names.find(scope, line, name, Wanted::Value, &mut Seen::default());
            found.iter().find_map(|full| decls.get_key_value(full.as_str()).map(|(full, _)| *full))
        };
        let parents: HashMap<&str, &str> = program.structs.iter().filter_map(|decl| Some((decl.name.as_str(), class(&decl.scope, decl.line, &decl.parent.as_ref()?.0)?))).collect();
        let line_up = |from: &'a str| {
            let mut line = vec![from];
            // A class that is its own parent has an error in the checker.
            while let Some(parent) = parents.get(line[line.len() - 1]).filter(|parent| !line.contains(parent)) {
                line.push(parent);
            }
            line
        };
        let lines: Vec<Vec<&str>> = decls.keys().map(|name| line_up(name)).collect();
        let mut near: HashMap<&str, Vec<&str>> = lines.iter().map(|line| (line[0], line.clone())).collect();
        for line in &lines {
            for parent in &line[1..] {
                near.entry(parent).or_default().push(line[0]);
            }
        }
        let mut with_trait: HashSet<&str> = program.structs.iter().filter(|decl| !decl.traits.is_empty()).map(|decl| decl.name.as_str()).collect();
        with_trait.extend(program.impls.iter().filter_map(|block| class(&block.scope, block.line, &block.ty)));
        with_trait.extend(program.cond_impls.iter().filter(|block| !block.traits.is_empty()).filter_map(|block| class(&block.scope, block.line, &block.class)));
        let mut methods: HashMap<&str, Vec<&str>> = HashMap::new();
        for (full, _) in functions.iter().filter(|(_, function)| function.params.first().is_some_and(|param| param.name == "self")) {
            // `Vec.sort.by` is the method `sort.by`, and which part is the type is not known here: each end counts.
            for (at, _) in full.match_indices('.') {
                methods.entry(&full[at + 1..]).or_default().push(full);
            }
        }
        Family { decls, near, with_trait, traits: program.traits.iter().map(|decl| decl.name.as_str()).collect(), methods }
    }

    /// What a value of this type is, where the function stands. A type argument with the name of a class hides the class.
    fn held(&self, ty: &TypeName, full: &str, function: &Function, names: &Names) -> Holds {
        let own = self.decls.get(self.around_name(full).unwrap_or_default()).into_iter().flat_map(|decl| &decl.generics);
        if own.chain(&function.generics).chain(&function.cond).any(|generic| generic.name == ty.name) {
            return Holds::Other;
        }
        self.class_of(names, &function.scope, ty.line, &ty.name)
    }

    fn class_of(&self, names: &Names, scope: &[String], line: usize, name: &str) -> Holds {
        let found = names.find(scope, line, name, Wanted::Value, &mut Seen::default());
        found.into_iter().find(|full| self.decls.contains_key(full.as_str())).map_or(Holds::Other, Holds::Object)
    }

    fn around_name<'f>(&self, full: &'f str) -> Option<&'f str> {
        let mut front = full;
        while let Some((before, _)) = front.rsplit_once('.') {
            if self.decls.contains_key(before) {
                return Some(before);
            }
            front = before;
        }
        None
    }

    /// The class that a function stands in.
    fn around(&self, full: &str) -> Holds {
        self.around_name(full).map_or(Holds::Other, |name| Holds::Object(name.to_string()))
    }

    fn field(&self, class: &str, name: &str, names: &Names) -> Holds {
        let decls = self.near.get(class).into_iter().flatten().filter_map(|class| self.decls.get(class));
        let found = decls.flat_map(|decl| decl.fields.iter().map(move |field| (*decl, field))).find(|(_, field)| field.name == name);
        match found {
            Some((decl, field)) if !decl.generics.iter().any(|generic| generic.name == field.ty.name) => self.class_of(names, &decl.scope, field.line, &field.ty.name),
            _ => Holds::Other,
        }
    }

    /// The methods that `x.path()` can mean, with the class that has them. `path` may start with fields: `.words.push(x)`. Nothing for
    /// an object whose class is not known, and for a method that its class does not have itself.
    fn methods_of(&self, holds: &Holds, path: &[String], names: &Names) -> Option<(Vec<&'a str>, Vec<&'a str>, String)> {
        let mut at = holds.clone();
        for from in 0..path.len() {
            let Holds::Object(class) = &at else { return None };
            let near = self.near.get(class.as_str())?;
            let method = path[from..].join(".");
            let known = self.methods.get(method.as_str()).into_iter().flatten().copied();
            let (of_trait, of_type): (Vec<&str>, Vec<&str>) = known.partition(|full| self.traits.contains(&full[..full.len() - method.len() - 1]));
            let mut own: Vec<&str> = of_type.into_iter().filter(|full| near.contains(&&full[..full.len() - method.len() - 1])).collect();
            if !own.is_empty() {
                // A trait can give one more version of it.
                if near.iter().any(|class| self.with_trait.contains(class)) {
                    own.extend(of_trait);
                }
                return Some((own, near.clone(), method));
            }
            at = self.field(class, &path[from], names);
        }
        None
    }
}

/// One function, read from top to bottom with the variables that are there at each place. The nearest one with a name is meant.
struct Read<'a, 'p> {
    full: &'a str,
    function: &'p Function,
    names: &'a Names<'p>,
    keeping: &'a Keeping,
    family: &'a Family<'p>,
    vars: Vec<(String, Holds)>,
    /// With a level for each block around that has an `import` of its own.
    scope: Vec<String>,
    kept: HashSet<Place>,
    /// Those that a lambda takes by its list. The lambda may be kept, or go to another thread.
    listed: HashSet<Place>,
    targets: Vec<(Place, Target)>,
    /// The variables that start with a function, by name and line: the first has the place `LOCAL`.
    locals: Vec<(String, usize)>,
    /// `var g = fn(x; f) => f(x)`: where `g` is kept, `f` is too.
    links: Vec<(Place, Place)>,
}

impl Read<'_, '_> {
    fn var(&self, name: &str) -> Option<&Holds> {
        self.vars.iter().rev().find(|(own, _)| own == name).map(|(_, holds)| holds)
    }

    /// The argument that this name means.
    fn action(&self, expr: &Expr) -> Option<Place> {
        match &expr.kind {
            ExprKind::Name(name) => match self.var(name) {
                Some(Holds::Action(place)) => Some(*place),
                _ => None,
            },
            _ => None,
        }
    }

    fn keep(&mut self, expr: &Expr) {
        self.kept.extend(self.carried(expr));
    }

    /// The arguments that go along with this value: the function itself, a clone of it, or what a lambda takes in its list.
    fn carried(&self, expr: &Expr) -> Vec<Place> {
        match &expr.kind {
            ExprKind::Lambda { captures: Some(list), .. } => list.iter().flat_map(|capture| self.carried(&capture.value)).collect(),
            ExprKind::Method { target, path, args, .. } if args.is_empty() && path.len() == 1 && path[0] == "clone" => self.carried(target),
            _ => self.action(expr).into_iter().collect(),
        }
    }

    /// `out`: what the block gives is what the function gives.
    fn block(&mut self, block: &Block, out: bool) {
        let (vars, scope) = (self.vars.len(), self.scope.len());
        self.scope.extend(block.level.clone());
        for stmt in &block.stmts {
            match stmt {
                Stmt::Let { name, ty, init, line, .. } => {
                    self.expr(init, false);
                    let named = |this: &Self, name: &str| this.var(name).is_none() && this.names.find(&this.scope, init.line, name, Wanted::Value, &mut Seen::default()).iter().any(|full| this.names.functions.contains(full.as_str()));
                    let function = match &init.kind {
                        ExprKind::Lambda { .. } => true,
                        ExprKind::Name(other) => named(self, other),
                        _ => false,
                    };
                    if function && ty.as_ref().is_none_or(|ty| is_fn_type(&ty.name)) {
                        let place = LOCAL + self.locals.len();
                        self.links.extend(self.carried(init).into_iter().map(|from| (from, place)));
                        self.locals.push((name.clone(), *line));
                        self.vars.push((name.clone(), Holds::Action(place)));
                        continue;
                    }
                    let holds = ty.as_ref().filter(|ty| !is_fn_type(&ty.name)).map_or_else(|| self.holds(init), |ty| self.family.held(ty, self.full, self.function, self.names));
                    self.vars.push((name.clone(), holds));
                }
                Stmt::LetPat { pat, init, otherwise, .. } => {
                    self.expr(init, false);
                    if let Some(otherwise) = otherwise {
                        self.block(otherwise, false);
                    }
                    self.pattern(pat);
                }
                Stmt::Expr { expr, .. } => self.expr(expr, false),
            }
        }
        if let Some(tail) = &block.tail {
            self.expr(tail, out);
        }
        self.vars.truncate(vars);
        self.scope.truncate(scope);
    }

    fn pattern(&mut self, pat: &Pattern) {
        let mut names = Vec::new();
        pat.names(&mut names);
        self.vars.extend(names.into_iter().map(|name| (name, Holds::Other)));
    }

    /// The names of `var Some(x) = value` in a row of `&&`: they are there after it.
    fn cond(&mut self, cond: &Expr) {
        match &cond.kind {
            ExprKind::Binary(BinOp::And, left, right) => {
                self.cond(left);
                self.cond(right);
            }
            ExprKind::PatCond { pat, value } => {
                self.expr(value, false);
                self.pattern(pat);
            }
            _ => self.expr(cond, false),
        }
    }

    /// The object or the function that a value is, where the text says it.
    fn holds(&self, expr: &Expr) -> Holds {
        match &expr.kind {
            ExprKind::Name(name) => self.var(name).cloned().unwrap_or_else(|| match self.names.value(&self.scope, expr.line, name) {
                Some(Some(ty)) => self.family.class_of(self.names, &self.scope, ty.line, &ty.name),
                _ => Holds::Other,
            }),
            // `unit.stats.boss`, a field in a `cat var`.
            ExprKind::Dot(inner, name) if matches!(&inner.kind, ExprKind::Dot(root, group) if matches!(self.holds(root), Holds::Object(class) if !matches!(self.family.field(&class, &format!("{group}{}{name}", crate::own::GROUP), self.names), Holds::Other))) => {
                let ExprKind::Dot(root, group) = &inner.kind else { unreachable!("just asked") };
                let Holds::Object(class) = self.holds(root) else { unreachable!("just asked") };
                self.family.field(&class, &format!("{group}{}{name}", crate::own::GROUP), self.names)
            }
            ExprKind::Dot(inner, name) => match self.holds(inner) {
                Holds::Object(class) => self.family.field(&class, name, self.names),
                _ => Holds::Other,
            },
            ExprKind::Unary(UnOp::Borrow | UnOp::BorrowMut | UnOp::Deref, inner) => self.holds(inner),
            ExprKind::Call { name, .. } | ExprKind::StructLit { name, .. } | ExprKind::ClassLit { class: name, .. } if self.var(name).is_none() => {
                self.family.class_of(self.names, &self.scope, expr.line, name)
            }
            _ => Holds::Other,
        }
    }

    fn expr(&mut self, expr: &Expr, out: bool) {
        let vars = self.vars.len();
        match &expr.kind {
            ExprKind::Name(_) if out => self.keep(expr),
            ExprKind::Block(inner) | ExprKind::Trust(inner) => self.block(inner, out),
            ExprKind::Loop { body, .. } => self.block(body, false),
            ExprKind::Lambda { params, captures, body, .. } => {
                if out {
                    self.keep(expr);
                }
                for capture in captures.iter().flatten() {
                    // A lambda that takes it by its list may be kept itself.
                    self.listed.extend(self.carried(&capture.value));
                    self.expr(&capture.value, false);
                }
                let named = captures.iter().flatten().filter(|capture| capture.named).map(|capture| &capture.name);
                self.vars.extend(named.chain(params.iter().map(|param| &param.name)).map(|name| (name.clone(), Holds::Other)));
                self.block(body, false);
            }
            ExprKind::If { cond, then, otherwise } => {
                self.cond(cond);
                self.block(then, out);
                self.vars.truncate(vars);
                self.other(otherwise, out);
            }
            ExprKind::IfVar { pat, value, then, otherwise } => {
                self.expr(value, false);
                self.pattern(pat);
                self.block(then, out);
                self.vars.truncate(vars);
                self.other(otherwise, out);
            }
            ExprKind::While { cond, body, .. } => {
                self.cond(cond);
                self.block(body, false);
            }
            ExprKind::WhileVar { pat, value, body, .. } | ExprKind::ForEach { pat, iter: value, body, .. } => {
                self.expr(value, false);
                self.pattern(pat);
                self.block(body, false);
            }
            ExprKind::For { name, from, to, body, .. } => {
                self.expr(from, false);
                self.expr(to, false);
                self.vars.push((name.clone(), Holds::Other));
                self.block(body, false);
            }
            ExprKind::Match { scrutinee, arms } => {
                self.expr(scrutinee, false);
                for arm in arms {
                    self.pattern(&arm.pat);
                    if let Some(guard) = &arm.guard {
                        self.cond(guard);
                    }
                    self.expr(&arm.body, out);
                    self.vars.truncate(vars);
                }
            }
            _ => {
                self.uses(expr);
                // The parts of every other kind make no names.
                let mut first = true;
                expr.walk(&mut |inner| {
                    let own = std::mem::take(&mut first);
                    if !own {
                        self.expr(inner, false);
                    }
                    own
                });
            }
        }
        self.vars.truncate(vars);
    }

    fn other(&mut self, otherwise: &Option<Box<Expr>>, out: bool) {
        if let Some(otherwise) = otherwise {
            self.expr(otherwise, out);
        }
    }

    /// Is an argument stored right here, or passed on?
    fn uses(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::Assign { value, .. } => self.keep(value),
            // `return if a { f } else { g };`
            ExprKind::Return(Some(value)) => self.expr(value, true),
            ExprKind::StructLit { fields, spread, .. } => {
                fields.iter().for_each(|field| self.keep(&field.value));
                spread.iter().for_each(|spread| self.keep(spread));
            }
            ExprKind::ArrayLit(items) | ExprKind::VecLit(items) | ExprKind::Tuple(items) | ExprKind::ClassLit { items, .. } => items.iter().for_each(|item| self.keep(item)),
            ExprKind::Some(inner) | ExprKind::Ok(inner) | ExprKind::Err(inner) => self.keep(inner),
            // A call of a function in a variable or a field: nobody can look inside, so it takes only what owns its parts.
            ExprKind::Call { name, args, .. } if self.var(name).is_some() => args.iter().for_each(|arg| self.keep(&arg.value)),
            ExprKind::CallField { args, .. } => args.iter().for_each(|arg| self.keep(&arg.value)),
            ExprKind::Call { name, args, .. } => {
                for (index, arg) in args.iter().enumerate() {
                    let places = self.carried(&arg.value);
                    if places.is_empty() {
                        continue;
                    }
                    // `Button(action)` without a constructor of its own puts it into the field.
                    let found = self.names.find(&self.scope, expr.line, name, Wanted::Value, &mut Seen::default());
                    if !found.is_empty() && !found.iter().any(|full| self.names.functions.contains(full.as_str())) {
                        self.kept.extend(places);
                    } else {
                        self.targets.extend(places.into_iter().map(|place| (place, Target { names: found.clone(), slot: slot(index, arg), method: false })));
                    }
                }
            }
            ExprKind::Method { target, path, args, .. } => {
                for (index, arg) in args.iter().enumerate() {
                    for place in self.carried(&arg.value) {
                        self.passed(place, target, path, index, arg);
                    }
                }
            }
            _ => {}
        }
    }

    /// `x.path(action)`.
    fn passed(&mut self, place: Place, target: &Expr, path: &[String], index: usize, arg: &Arg) {
        let front = front_of(target).filter(|(first, _)| self.var(first).is_none() && self.names.value(&self.scope, target.line, first).is_none());
        if let Some((_, front)) = front {
            // `thread.spawn(action)`: a function of a `cat`.
            let found = self.names.find(&self.scope, target.line, &format!("{front}.{}", path.join(".")), Wanted::Value, &mut Seen::default());
            if !found.is_empty() {
                self.targets.push((place, Target { names: found, slot: slot(index, arg), method: false }));
                return;
            }
        }
        if let Some((own, near, method)) = self.family.methods_of(&self.holds(target), path, self.names) {
            if near.iter().any(|class| self.keeping.method(class, &method, index) == Some(true)) {
                self.kept.insert(place);
            } else {
                self.targets.push((place, Target { names: own.into_iter().map(str::to_string).collect(), slot: slot(index, arg), method: true }));
            }
            return;
        }
        // The class is not known here, so any method of that name counts. That is the safe side.
        if self.keeping.keeps(path, index) {
            self.kept.insert(place);
            return;
        }
        let any = (0..path.len()).find_map(|from| self.family.methods.get(path[from..].join(".").as_str())).into_iter().flatten();
        self.targets.push((place, Target { names: any.map(|name| (*name).to_string()).collect(), slot: slot(index, arg), method: true }));
    }
}

/// The first name of `a.b.c`, and all of it.
fn front_of(expr: &Expr) -> Option<(&str, String)> {
    match &expr.kind {
        ExprKind::Name(name) => Some((name, name.clone())),
        ExprKind::Dot(inner, name) => front_of(inner).map(|(first, front)| (first, format!("{front}.{name}"))),
        _ => None,
    }
}
