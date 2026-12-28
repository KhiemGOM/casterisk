//! The result types that a trait leaves out: `trait Named { fn name(&self) -> str; fn greet(&self) => f"hi {.name()}"; }` (section 3).
//!
//! Every type with the trait, and every call through it, must know what `greet` gives before any body is checked. So the checker works
//! it out from the body over `Self`, once, and then the program is read again with the type written in the trait. A method that calls
//! another one without a type waits for that one: each time the program is read, at least one more is known.

use crate::ast::{Prim, Program, Ty, TypeName};
use crate::types::{Head, Types};
use std::collections::HashMap;

/// A method of a trait: the full name of the trait, and its place there.
pub type Place = (String, usize);

/// What the methods give, as the user would write it. `None`: nothing.
pub type Known = HashMap<Place, Option<String>>;

/// The word that the parser writes for a result type that comes from the body.
pub const INFER: &str = "#infer";

pub fn is_open(ret: &Option<TypeName>) -> bool {
    ret.as_ref().is_some_and(|ret| ret.name == INFER)
}

/// Writes the known types in the traits.
pub fn put(program: &mut Program, known: &Known) {
    for decl in &mut program.traits {
        for (at, function) in decl.functions.iter_mut().enumerate().filter(|(_, function)| is_open(&function.ret)) {
            let Some(text) = known.get(&(decl.name.clone(), at)) else { continue };
            let line = function.line;
            function.ret = text.as_ref().and_then(|text| {
                let (mut ty, args) = crate::helper::read_type(text)?;
                at_line(&mut ty, line);
                program.trait_args.extend(args);
                Some(ty)
            });
        }
    }
}

fn at_line(ty: &mut TypeName, line: usize) {
    ty.line = line;
    ty.args.iter_mut().for_each(|arg| at_line(arg, line));
}

/// The type as text, when all of it is known. `Some(None)`: it gives nothing.
pub fn known(types: &Types, ty: Ty) -> Option<Option<String>> {
    if matches!(types.resolved(ty), Ty::Prim(Prim::Void)) {
        return Some(None);
    }
    whole(types, ty).then(|| Some(types.type_text(ty)))
}

fn whole(types: &Types, ty: Ty) -> bool {
    match types.resolved(ty) {
        Ty::Prim(_) => true,
        Ty::Con(_) => types.parts(ty).is_some_and(|(head, parts)| !matches!(head, Head::Broken) && parts.into_iter().all(|part| whole(types, part))),
        _ => false,
    }
}
