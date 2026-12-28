//! "Does this type have trait X?": one walk for every trait that a type has when its parts have it, and one cache.
//!
//! The checker asks for a call or a bound, and the writer asks what the Rust type can derive. A new kind of type gets one line in
//! `head_rule`, `class_rule` or `prim_has`, and every question knows it.

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};

use crate::ast::Ty;
use crate::types::{Head, ParamInfo, Types, K};

/// The question. `Ord` is `<` and the other orderings. `Key` is a key of a `Map`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Ask {
    Copy,
    Clone,
    /// The call `x.clone()`. A stored function is not copied by it.
    CloneCall,
    Eq,
    Ord,
    Key,
    Show,
    /// The value can go to another thread, and two threads can use it at once.
    Send,
    Sync,
}

/// The first part that says no.
#[derive(Debug, Clone, PartialEq)]
pub enum Lack {
    /// A class that did not write it, by its place in `structs`.
    Class(usize),
    /// `any Named`, as the user writes it.
    Any(String),
    /// A type argument without the bound.
    Param(usize),
    Fn,
    /// A lazy list. `true`: a kept `Iterator<T>`.
    Lazy(bool),
    Borrow,
    /// What a class of std holds inside.
    Held(&'static str),
    /// A type that never has it.
    Plain,
}

/// What decides for a type.
enum Rule {
    Yes,
    No(Lack),
    /// All parts: the type arguments, or the fields of a `struct` and the values of a union.
    Parts,
    /// The bounds of the block that the class wrote it in.
    Block(Vec<usize>),
}

/// A type without its table: what the cache and the guard against loops compare.
type Code = Vec<(Head, usize)>;

/// The answers so far, for types that are closed: no type argument and nothing undecided in them. They hold once all headers are read.
#[derive(Debug, Default, Clone)]
pub struct Asked {
    pub settled: Cell<bool>,
    known: RefCell<HashMap<(Ask, bool, Code), Option<Lack>>>,
    /// The variables that stand for the result of a function whose body is not checked yet, and those that something asked for.
    pub open: RefCell<HashSet<usize>>,
    pub wanted: RefCell<HashSet<usize>>,
}

/// What stands for the type arguments of the type that the walk is in.
#[derive(Clone, Copy)]
struct Env<'a> {
    params: &'a [usize],
    args: &'a [Ty],
    up: Option<&'a Env<'a>>,
}

/// The bounds that only the checker can ask about: does this type fit this type argument of a block?
pub type Fits<'a> = &'a dyn Fn(Ty, usize, &HashMap<usize, Ty>) -> bool;

struct Walk<'a> {
    types: &'a Types,
    ask: Ask,
    /// What Rust can derive: a type argument says yes, because the `derive` asks for it again, and a class is copied by its fields.
    derive: bool,
    fits: Option<Fits<'a>>,
    /// The types that are asked already. A type inside itself has what the rest of it has, as in a Rust `derive`.
    seen: HashSet<(Ask, Code)>,
    /// The question is about a part of a type, and not about the value itself or what it borrows.
    inside: bool,
    /// The type asked about next is the part of the parent in a class with `=> default`, which looks at every field in it.
    parent_part: bool,
    /// Look at what a borrow borrows too, also where the borrow itself has the trait.
    behind: bool,
}

/// The questions that the bounds of a type argument stand for, each with the name of its trait.
pub fn bound_asks(info: &ParamInfo) -> impl Iterator<Item = (Ask, &'static str)> {
    [
        (info.copy, Ask::Copy, "Copy"),
        (info.ord, Ask::Ord, "Comparable"),
        (info.eq, Ask::Eq, "Equatable"),
        (info.key, Ask::Key, "Key"),
        // What can be copied has a `clone`, also a borrow of a class without one.
        (info.clone && !info.copy, Ask::Clone, "Clone"),
        (info.show, Ask::Show, "As<str>"),
        (info.send, Ask::Send, "Send"),
        (info.sync, Ask::Sync, "Sync"),
    ]
    .into_iter()
    .filter(|(asked, _, _)| *asked)
    .map(|(_, ask, name)| (ask, name))
}

impl Types {
    pub fn has(&self, ty: Ty, ask: Ask) -> bool {
        self.lacks(ty, ask, None).is_none()
    }

    /// Can a value of this type be copied, not moved?
    pub fn copyable(&self, ty: Ty) -> bool {
        self.has(ty, Ask::Copy)
    }

    /// What keeps this type from having the trait, if anything does.
    pub fn lacks(&self, ty: Ty, ask: Ask, fits: Option<Fits>) -> Option<Lack> {
        self.ask(ty, ask, false, fits)
    }

    /// The same for a `derive` in the Rust text.
    pub fn derives(&self, ty: Ty, ask: Ask) -> bool {
        self.ask(ty, ask, true, None).is_none()
    }

    /// Does this type keep an `Iterator<T>` somewhere, also in a class? It cannot be shown, whatever the class says.
    pub fn keeps_lazy(&self, ty: Ty) -> bool {
        let mut walk = Walk { behind: true, ..self.walk(Ask::Clone, true, None) };
        walk.lacks(ty, None) == Some(Lack::Lazy(true))
    }

    /// The word that stands for a part with no text form of its own, a stored function or an object behind `any`, in the text of the
    /// type around it.
    pub fn shown_as(&self, ty: Ty) -> Option<&'static str> {
        self.ask(ty, Ask::Show, true, None).map(|lack| if matches!(lack, Lack::Any(_)) { "any" } else { "fn" })
    }

    fn walk<'a>(&'a self, ask: Ask, derive: bool, fits: Option<Fits<'a>>) -> Walk<'a> {
        Walk { types: self, ask, derive, fits, seen: HashSet::new(), inside: false, parent_part: false, behind: false }
    }

    fn ask(&self, ty: Ty, ask: Ask, derive: bool, fits: Option<Fits>) -> Option<Lack> {
        let mut walk = self.walk(ask, derive, fits);
        if !matches!(self.kind(ty), K::Con(Head::Struct(_) | Head::Union(_))) {
            return walk.lacks(ty, None);
        }
        let code = walk.closed(ty).filter(|_| self.asked.settled.get());
        let key = code.map(|code| (ask, derive, code));
        if let Some(known) = key.as_ref().and_then(|key| self.asked.known.borrow().get(key).cloned()) {
            return known;
        }
        let answer = walk.lacks(ty, None);
        if let Some(key) = key {
            self.asked.known.borrow_mut().insert(key, answer.clone());
        }
        answer
    }
}

impl Walk<'_> {
    /// The type that a type argument stands for here, and the place it was written in.
    fn open<'e>(&self, mut ty: Ty, mut env: Option<&'e Env<'e>>) -> (Ty, Option<&'e Env<'e>>) {
        while let (K::Con(Head::Param(id)), Some(here)) = (self.types.kind(ty), env) {
            let Some(arg) = here.params.iter().position(|param| *param == id).and_then(|at| here.args.get(at)) else { break };
            (ty, env) = (*arg, here.up);
        }
        (ty, env)
    }

    fn code(&self, ty: Ty, env: Option<&Env>, out: &mut Code) {
        let (ty, env) = self.open(ty, env);
        match self.types.parts(ty) {
            Some((head, parts)) => {
                out.push((head, parts.len()));
                parts.iter().for_each(|part| self.code(*part, env, out));
            }
            // A simple type has no head of its own, so it borrows one that never has this many parts.
            None => out.push((Head::Broken, 1 + match self.types.resolved(ty) {
                Ty::Prim(prim) => prim as usize,
                Ty::Never => 1000,
                Ty::Var(at) => 2000 + at,
                Ty::Con(_) => 1999,
            })),
        }
    }

    /// The code of a type whose answer never changes.
    fn closed(&self, ty: Ty) -> Option<Code> {
        let mut code = Vec::new();
        self.code(ty, None, &mut code);
        code.iter().all(|(head, n)| !matches!(head, Head::Param(_)) && !(*head == Head::Broken && *n > 1500)).then_some(code)
    }

    fn lacks(&mut self, ty: Ty, env: Option<&Env>) -> Option<Lack> {
        let (ty, env) = self.open(ty, env);
        let Some((head, parts)) = self.types.parts(ty) else { return self.plain(ty) };
        let rule = match head {
            Head::Struct(id) if std::mem::take(&mut self.parent_part) => self.parent_rule(id),
            _ => self.rule(head),
        };
        let around = self.inside;
        self.inside |= !matches!(head, Head::Ref | Head::RefMut);
        let found = self.lacks_by(rule, ty, head, parts, env);
        self.inside = around;
        found
    }

    fn lacks_by(&mut self, rule: Rule, ty: Ty, head: Head, parts: Vec<Ty>, env: Option<&Env>) -> Option<Lack> {
        match rule {
            Rule::Yes => None,
            Rule::No(lack) => Some(lack),
            Rule::Block(block) => {
                // A key has two blocks, the one of its `==` and the one of its `hash`: each lists all type arguments.
                let map = block.iter().copied().zip(parts.iter().copied().cycle()).collect();
                let whole = if let Head::Struct(id) = head { Lack::Class(id) } else { Lack::Plain };
                block.iter().zip(parts.iter().cycle()).find_map(|(param, part)| self.fits_param(*part, env, *param, &map, &whole))
            }
            Rule::Parts => {
                let types = self.types;
                // Each type of the program has a Rust text form, which asks for one of its type arguments.
                let shown = self.derive && self.ask == Ask::Show;
                let parent = match head {
                    Head::Struct(id) if types.structs[id].class => types.structs[id].fields.first().filter(|(name, _)| name == crate::checker::classes::BASE).map(|(_, ty)| *ty),
                    _ => None,
                };
                let (params, fields): (&[usize], Vec<Ty>) = match head {
                    Head::Struct(id) if !types.structs[id].native && !shown => (&types.structs[id].params, types.structs[id].fields.iter().map(|(_, field)| *field).collect()),
                    Head::Union(id) if !shown => (&types.unions[id].params, types.unions[id].cases.iter().flat_map(|case| case.fields.iter().map(|(_, field)| *field)).collect()),
                    _ => return parts.iter().find_map(|part| self.part(*part, env)),
                };
                let mut code = Vec::new();
                self.code(ty, env, &mut code);
                if self.seen.len() > 1000 || !self.seen.insert((self.ask, code)) {
                    return None;
                }
                let inside = Env { params, args: &parts, up: env };
                // A class says itself that it can be copied, so a function that it keeps does not matter.
                let ask = self.ask;
                if ask == Ask::CloneCall && matches!(head, Head::Struct(id) if types.structs[id].class) {
                    self.ask = Ask::Clone;
                }
                let found = fields.iter().find_map(|field| {
                    self.parent_part = Some(*field) == parent;
                    let lack = self.part(*field, Some(&inside));
                    self.parent_part = false;
                    lack
                });
                self.ask = ask;
                // A thread asks about a type argument that no field holds too, as Rust may (`PhantomData`).
                let more = matches!(self.ask, Ask::Send | Ask::Sync);
                found.or_else(|| more.then(|| parts.iter().find_map(|part| self.part(*part, env))).flatten())
            }
        }
    }

    /// `void` is a value only inside another type: `Result<void, str>`.
    fn part(&mut self, ty: Ty, env: Option<&Env>) -> Option<Lack> {
        if self.types.kind(ty) == K::Void && self.ask != Ask::Key { None } else { self.lacks(ty, env) }
    }

    fn fits_param(&mut self, part: Ty, env: Option<&Env>, param: usize, map: &HashMap<usize, Ty>, whole: &Lack) -> Option<Lack> {
        let types = self.types;
        let info = &types.params[param];
        if info.widened_from.is_none() && info.const_ty.is_some() {
            return None;
        }
        let ask = self.ask;
        let mut found = None;
        for (bound, _) in bound_asks(info) {
            self.ask = bound;
            found = found.or(self.lacks(part, env).map(|lack| if bound == ask { lack } else { whole.clone() }));
        }
        self.ask = ask;
        // The other bounds are known where the type is written out.
        let (ty, env) = self.open(part, env);
        let more = env.is_some() || self.fits.is_none_or(|fits| fits(ty, param, map));
        found.or_else(|| (!more).then(|| whole.clone()))
    }

    /// A type with no parts: a simple one, or one that is not decided yet.
    fn plain(&self, ty: Ty) -> Option<Lack> {
        let kind = self.types.kind(ty);
        let has = match self.ask {
            Ask::Copy => !matches!(kind, K::Str | K::Ascii | K::Void | K::Any),
            Ask::Clone | Ask::CloneCall | Ask::Show | Ask::Sync => true,
            Ask::Send if matches!(kind, K::RefStr | K::RefAscii) => return Some(Lack::Borrow),
            Ask::Send => true,
            Ask::Eq => !matches!(kind, K::Void | K::Never | K::Any),
            Ask::Ord => !matches!(kind, K::Void | K::Never | K::Any | K::OutOfRange | K::NotANumber | K::Utf8Error),
            // A key that is not decided yet is asked about at the end.
            Ask::Key => !matches!(kind, K::Void | K::Never | K::Float | K::OutOfRange | K::NotANumber | K::Utf8Error),
        };
        (!has).then_some(Lack::Plain)
    }

    fn rule(&self, head: Head) -> Rule {
        use Ask::*;
        let yes_if = |yes: bool, lack: Lack| if yes { Rule::Yes } else { Rule::No(lack) };
        let same = matches!(self.ask, Eq | Ord);
        match head {
            Head::Tuple | Head::Optional | Head::Array(_) => Rule::Parts,
            Head::Result if self.ask == Key => Rule::No(Lack::Plain),
            Head::Result => Rule::Parts,
            Head::Vec | Head::Box if self.ask == Copy => Rule::No(Lack::Plain),
            Head::Vec | Head::Box => Rule::Parts,
            Head::Slice if matches!(self.ask, Copy | Key) => Rule::No(Lack::Plain),
            Head::Slice => if self.ask == Send { Rule::No(Lack::Borrow) } else { Rule::Parts },
            Head::Ref | Head::RefMut if self.ask == Send => Rule::No(Lack::Borrow),
            Head::Ref if self.ask == Copy => Rule::Yes,
            Head::Ref if self.ask == Key => Rule::No(Lack::Plain),
            // `x.clone()` on a `&T` copies the `T`. A `&T` inside another type is copied as a borrow, whatever `T` is.
            Head::Ref if !self.behind && (self.ask == Clone || self.ask == CloneCall && self.inside) => Rule::Yes,
            Head::Ref => Rule::Parts,
            // `x.clone()` on an `&mut T` copies the `T`. An `&mut T` inside another type cannot be copied.
            Head::RefMut if self.ask == Clone || self.ask == CloneCall && self.inside => Rule::No(Lack::Plain),
            Head::RefMut | Head::FixedMap(_) => if same || matches!(self.ask, Copy | Key) { Rule::No(Lack::Plain) } else { Rule::Parts },
            Head::Range | Head::RangeFrom | Head::RangeTo | Head::RangeFull => if same || self.ask == Key { Rule::No(Lack::Plain) } else { Rule::Parts },
            // Known when the line is called, and asked again there (`own_types`).
            Head::Own | Head::Unsigned if self.ask == Key => Rule::Yes,
            Head::Own | Head::Unsigned => if same || self.ask == Copy { Rule::No(Lack::Plain) } else { Rule::Parts },
            Head::Iter | Head::DynIter if matches!(self.ask, Send | Sync) => Rule::No(Lack::Lazy(head == Head::DynIter)),
            Head::DynIter => Rule::No(Lack::Lazy(true)),
            Head::Iter => if matches!(self.ask, Clone | CloneCall | Show) { Rule::Parts } else { Rule::No(Lack::Lazy(false)) },
            // A `fn` is a shared borrow of a function, a `mut fn` changes what it uses, and an owned one stands behind an `Rc`.
            Head::Fn { sent: true, mutable, .. } if self.ask == Send || self.ask == Sync && !mutable => Rule::Yes,
            Head::Fn { mutable, owned, .. } => yes_if(!mutable && (self.ask == Copy && !owned || self.ask == Clone && owned), Lack::Fn),
            // The function that the class wrote takes the real object.
            Head::AnyClass(id) if self.ask == Show && self.types.shown_by(id).is_some() => Rule::Yes,
            Head::AnyClass(id) => Rule::No(Lack::Any(format!("any {}", self.types.structs[id].name))),
            Head::AnyTrait(id, _) => {
                let info = &self.types.traits[id];
                yes_if(self.ask == Show && info.shows, Lack::Any(format!("any {}", info.name.rsplit('.').next().unwrap_or(&info.name))))
            }
            Head::ConstArg(_) => Rule::Yes,
            Head::Broken => yes_if(self.ask != Copy, Lack::Plain),
            Head::Param(id) => {
                let info = &self.types.params[id];
                let has = match self.ask {
                    _ if self.derive => true,
                    Copy => info.copy,
                    Clone | CloneCall => info.clone,
                    Eq => info.eq,
                    Ord => info.ord,
                    Key => info.key,
                    Show => info.show,
                    Send => info.send,
                    Sync => info.send || info.sync,
                };
                yes_if(has, Lack::Param(id))
            }
            Head::Union(id) => match self.types.union_text(id).filter(|_| self.ask == Show) {
                Some(item) => Rule::Block(self.types.parts(item.owner).map(|(_, args)| args).unwrap_or_default().into_iter().filter_map(|arg| match self.types.parts(arg) { Some((Head::Param(id), _)) => Some(id), _ => None }).collect()),
                None => Rule::Parts,
            },
            Head::Struct(id) => self.class_rule(id),
        }
    }

    /// The free `==`, `<` and `clone` of a child look at all its fields. What the parent wrote for its own part is used, and a parent
    /// that wrote nothing is looked at field by field.
    fn parent_rule(&self, id: usize) -> Rule {
        let ops = &self.types.tree.ops[id];
        let silent = match self.ask {
            Ask::Eq | Ask::Key => ops.eq_written.is_none(),
            Ask::Ord => ops.ord_written.is_none(),
            Ask::Clone => ops.clone_written.is_none() && !ops.deleted.iter().any(|name| name == "clone"),
            _ => false,
        };
        if silent && !self.types.structs[id].native { Rule::Parts } else { self.class_rule(id) }
    }

    /// A `struct` has what its fields have, and a class only what it wrote (section 5).
    fn class_rule(&self, id: usize) -> Rule {
        let info = &self.types.structs[id];
        if matches!(self.ask, Ask::Send | Ask::Sync) {
            return match crate::native::crosses(&info.name, if self.ask == Ask::Send { "send" } else { "sync" }).filter(|_| info.native) {
                Some("") => Rule::Yes,
                Some("self") => Rule::No(Lack::Class(id)),
                Some(held) => Rule::No(Lack::Held(held)),
                None => Rule::Parts,
            };
        }
        if !info.class {
            return Rule::Parts;
        }
        let ops = &self.types.tree.ops[id];
        let part_of = self.types.tree.part_of.get(id).copied().unwrap_or_default();
        let own = |default: bool, written: bool, block: &[usize]| match (written, default) {
            (true, _) => Rule::Block(block.to_vec()),
            (_, true) => Rule::Parts,
            _ => Rule::No(Lack::Class(id)),
        };
        match self.ask {
            Ask::Copy => own(ops.copy, !ops.copy_generics.is_empty(), &ops.copy_generics),
            Ask::Clone | Ask::CloneCall => {
                let forbidden = ops.deleted.iter().any(|name| name == "clone");
                // What stands behind a pointer is not copied, so it may be anything.
                if info.native && !forbidden && crate::native::pointer(&info.name).is_some() {
                    return Rule::Yes;
                }
                // What a block with a condition makes `Copy` has its `clone` under the same condition.
                if !ops.copy_generics.is_empty() && ops.clone_written.is_none() && !ops.clone_default && !self.derive {
                    return Rule::Block(ops.copy_generics.clone());
                }
                own(ops.clone_default || ops.copy || info.native && !forbidden || self.derive && !info.native, ops.clone_written.is_some(), &ops.clone_generics)
            }
            Ask::Eq => own(ops.eq_default || self.derive && part_of[0], ops.eq_written.is_some() && (self.derive || !ops.eq_panics), &ops.eq_generics),
            Ask::Ord => own(ops.ord_default || self.derive && part_of[1], ops.ord_written.is_some() && (self.derive || !ops.ord_panics), &ops.ord_generics),
            // A key needs `==` and a hash that agree. Both are free, or the class writes its `hash`.
            Ask::Key if ops.eq_written.is_some() => own(false, ops.hash_written.is_some() && (self.derive || !ops.eq_panics), &[&ops.eq_generics[..], &ops.hash_generics[..]].concat()),
            Ask::Key => own(ops.eq_default || self.derive && part_of[0], false, &[]),
            Ask::Show => match self.types.shown_by(id) {
                Some(_) => Rule::Block(ops.show_generics.clone()),
                // In the Rust text each class has a text form, for the error that ends `main`.
                None => own(ops.show_default || self.derive, false, &[]),
            },
            Ask::Send | Ask::Sync => Rule::Parts,
        }
    }
}

impl Types {
    /// The `impl` of a trait that gives this union a text of its own: the trait has an `as<str>`.
    pub fn union_text(&self, id: usize) -> Option<&crate::types::ImplRust> {
        self.impls.iter().find(|item| {
            matches!(self.parts(item.owner), Some((Head::Union(owner), _)) if owner == id)
                && self.traits.iter().any(|def| def.rust == item.trait_rust && item.methods.iter().any(|(at, _, _)| def.methods[*at].rust == "m_op_as_str"))
        })
    }

    /// The written `as<str>` that shows an object of this class, by its key: its own, or the one of the nearest parent.
    pub fn shown_by(&self, id: usize) -> Option<&str> {
        let mut at = Some(id);
        while let Some(class) = at {
            let ops = self.tree.ops.get(class)?;
            if let Some(key) = &ops.show_written {
                return Some(key);
            }
            // `=> default` shows the fields of that class, so a child does not get it.
            if ops.show_default {
                return None;
            }
            at = self.tree.parents.get(class).copied().flatten();
        }
        None
    }
}
