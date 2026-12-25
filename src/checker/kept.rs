//! Which arguments of function type a function keeps (spec section 3, "Keeping a lambda"). An argument is kept
//! when the function stores it, in a field, a collection or its result, or passes it to an argument that is
//! kept. This is found from the text of the program before it is checked, so that a kept argument can get the
//! type of a function that owns what it uses.

use crate::ast::{Arg, Expr, ExprKind, Function, Program, TypeName};
use std::collections::{HashMap, HashSet};

/// Where an argument goes when it is passed on.
enum Target {
    /// `f(action)`: the function called `f`, at this place or with this name.
    Call(String, Slot),
    /// `x.m(action)`: any method called `m`, after its `self`.
    Method(String, Slot),
}

enum Slot {
    At(usize),
    Named(String),
}

/// The methods that keep a value they are given: their name without the type, and the places of those arguments after `self`.
pub struct Keeping(HashMap<String, HashSet<usize>>);

impl Keeping {
    /// Does the call `x.path(..)` keep its argument at this place? The path may start with fields: `.words.push(x)`.
    pub fn keeps(&self, path: &[String], at: usize) -> bool {
        (0..path.len()).any(|from| self.0.get(&path[from..].join(".")).is_some_and(|places| places.contains(&at)))
    }
}

/// A method keeps a value when its signature says so: it has `&mut self`, and the argument is owned and of a type argument of the
/// class or the block (`fn push(&mut self, value: T)`), or it is a borrow with `from .field`. No method is named here.
pub fn keeping_methods(program: &Program) -> Keeping {
    let classes: HashMap<&str, Vec<&str>> = program.structs.iter().map(|decl| (decl.name.as_str(), decl.generics.iter().map(|generic| generic.name.as_str()).collect())).collect();
    let mut found: HashMap<String, HashSet<usize>> = HashMap::new();
    for function in &program.functions {
        if !function.params.first().is_some_and(|own| own.name == "self" && own.ty.borrowed && own.ty.mutable) {
            continue;
        }
        // The class or the block that the method is in: the function may stand deeper, in a `cat fn`.
        let depth = (1..=function.scope.len()).rev().find(|depth| classes.contains_key(function.scope[..*depth].join(".").as_str())).unwrap_or(function.scope.len());
        let owner = function.scope[..depth].join(".");
        let mut items: Vec<&str> = classes.get(owner.as_str()).cloned().unwrap_or_default();
        items.extend(function.cond.iter().map(|generic| generic.name.as_str()));
        let Some(method) = function.name.strip_prefix(&format!("{owner}.")) else { continue };
        for (index, param) in function.params.iter().enumerate().skip(1) {
            let owned = !param.ty.borrowed && !is_fn_type(&param.ty.name) && mentions(&param.ty, &items);
            if owned || function.arg_from.iter().any(|(arg, _)| *arg == param.name) {
                found.entry(method.to_string()).or_default().insert(index - 1);
            }
        }
    }
    Keeping(found)
}

/// Does this type have one of these type arguments in it? A function type only takes and gives them.
fn mentions(ty: &TypeName, items: &[&str]) -> bool {
    items.contains(&ty.name.as_str()) || !is_fn_type(&ty.name) && ty.args.iter().any(|arg| mentions(arg, items))
}

/// Each kept argument as (the full name of its function, its place among the arguments). Overloads share a name,
/// so an argument kept by one version counts for all of them; that is the safe side.
pub fn kept_params(program: &Program) -> HashSet<(String, usize)> {
    let functions: Vec<&Function> = program.functions.iter().chain(program.traits.iter().flat_map(|decl| decl.functions.iter())).collect();
    let struct_names: HashSet<String> = program.structs.iter().map(|decl| decl.name.clone()).collect();
    let keeping = keeping_methods(program);
    let mut kept = HashSet::new();
    let mut flows: Vec<((String, usize), Target)> = Vec::new();
    for function in &functions {
        for (index, param) in function.params.iter().enumerate() {
            if !is_fn_type(&param.ty.name) {
                continue;
            }
            let key = (function.name.clone(), index);
            // A constructor with `=> default` stores each argument in its field. A function without a body (a
            // trait method) cannot be read, so it is taken as keeping (spec section 3).
            if function.default_body || (function.no_body && !function.native) || (function.native && native_keeps(&param.ty.name)) {
                kept.insert(key);
                continue;
            }
            let mut direct = false;
            let mut targets = Vec::new();
            let mut visit = |expr: &Expr| {
                scan(expr, &param.name, &struct_names, &functions, &keeping, &mut direct, &mut targets);
                true
            };
            function.body.walk(&mut visit);
            if function.body.tail.as_ref().is_some_and(|tail| is_name(tail, &param.name)) {
                direct = true;
            }
            if direct {
                kept.insert(key);
            } else {
                flows.extend(targets.into_iter().map(|target| (key.clone(), target)));
            }
        }
    }
    // A lambda passed on to a kept argument is kept too, also through several functions.
    loop {
        let mut changed = false;
        for (key, target) in &flows {
            if kept.contains(key) {
                continue;
            }
            let reaches = functions.iter().any(|function| match target {
                Target::Call(name, slot) => {
                    (function.name == *name || function.name.ends_with(&format!(".{name}"))) && slot_kept(function, slot, 0, &kept)
                }
                Target::Method(name, slot) => {
                    let is_method = function.params.first().is_some_and(|param| param.name == "self");
                    is_method && function.name.rsplit('.').next() == Some(name.as_str()) && slot_kept(function, slot, 1, &kept)
                }
            });
            if reaches {
                kept.insert(key.clone());
                changed = true;
            }
        }
        if !changed {
            return kept;
        }
    }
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
fn is_fn_type(name: &str) -> bool {
    let name = plain_fn(name);
    matches!(name.strip_suffix('!').unwrap_or(name), "fn" | "mut fn")
}

fn is_name(expr: &Expr, name: &str) -> bool {
    matches!(&expr.kind, ExprKind::Name(found) if found == name)
}

fn slot_kept(function: &Function, slot: &Slot, skip: usize, kept: &HashSet<(String, usize)>) -> bool {
    let index = match slot {
        Slot::At(at) => at + skip,
        Slot::Named(name) => match function.params.iter().position(|param| param.name == *name) {
            Some(index) => index,
            None => return false,
        },
    };
    kept.contains(&(function.name.clone(), index))
}

fn slot(index: usize, arg: &Arg) -> Slot {
    match &arg.name {
        Some(name) => Slot::Named(name.clone()),
        None => Slot::At(index),
    }
}

/// One expression: is the argument `name` stored right here, or passed on?
fn scan(expr: &Expr, name: &str, structs: &HashSet<String>, functions: &[&Function], keeping: &Keeping, direct: &mut bool, targets: &mut Vec<Target>) {
    match &expr.kind {
        ExprKind::Assign { value, .. } if is_name(value, name) => *direct = true,
        ExprKind::Return(Some(value)) if is_name(value, name) => *direct = true,
        ExprKind::StructLit { fields, spread, .. } => {
            if fields.iter().any(|field| is_name(&field.value, name)) || spread.as_ref().is_some_and(|spread| is_name(spread, name)) {
                *direct = true;
            }
        }
        ExprKind::ArrayLit(items) | ExprKind::VecLit(items) | ExprKind::Tuple(items) if items.iter().any(|item| is_name(item, name)) => {
            *direct = true;
        }
        ExprKind::Some(inner) | ExprKind::Ok(inner) | ExprKind::Err(inner) if is_name(inner, name) => *direct = true,
        // A lambda that takes it by its list may be kept itself.
        ExprKind::Lambda { captures: Some(captures), .. } if captures.iter().any(|capture| is_name(&capture.value, name)) => *direct = true,
        ExprKind::Call { name: callee, args, .. } => {
            for (index, arg) in args.iter().enumerate() {
                if !is_name(&arg.value, name) {
                    continue;
                }
                // `Button(action)` without a constructor of its own puts it into the field.
                let own = functions.iter().any(|function| function.name == *callee || function.name.ends_with(&format!(".{callee}")));
                if !own && (structs.contains(callee) || structs.iter().any(|full| full.ends_with(&format!(".{callee}")))) {
                    *direct = true;
                } else {
                    targets.push(Target::Call(callee.clone(), slot(index, arg)));
                }
            }
        }
        ExprKind::Method { target, path, args, .. } => {
            let method = path.join(".");
            for (index, arg) in args.iter().enumerate() {
                if !is_name(&arg.value, name) {
                    continue;
                }
                // `thread.spawn(action)`: a function of a catalog.
                if let ExprKind::Name(root) = &target.kind {
                    targets.push(Target::Call(format!("{root}.{method}"), slot(index, arg)));
                }
                if keeping.keeps(path, index) {
                    *direct = true;
                } else {
                    targets.push(Target::Method(method.clone(), slot(index, arg)));
                }
            }
        }
        _ => {}
    }
}
