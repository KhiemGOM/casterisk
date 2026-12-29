//! Types while checking. A type is a plain `Prim`, a variable that is not decided yet, or a constructor
//! such as `Option<T>` with arguments. Unifying two types goes into the arguments.

use crate::ast::*;

/// What a variable may become.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Kind {
    /// A whole number literal: any whole number type, `i32` if nothing decides.
    Int,
    /// A decimal literal: `f32` or `f64`, `f64` if nothing decides.
    Float,
    /// `1e9`: a decimal unless a whole number type decides it (section 1). `f64` if nothing decides.
    Whole,
    /// Any type. It must be decided by the end of the function.
    Any,
}

/// The first part of a type with arguments.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Head {
    Tuple,
    Optional,
    Result,
    Vec,
    /// `[T; 3]`. A size from `SIZE_PARAM` up is a `const` argument of a class: `SIZE_PARAM` plus its id.
    Array(usize),
    /// `[T]`, which exists only behind a `Ref`.
    Slice,
    Ref,
    RefMut,
    /// `Range<T>`: a range of whole numbers kept as a value, `a..b` or `a..=b` (spec issue 95). `RangeFrom<T>` is
    /// `a..`, `RangeTo<T>` is `..b` or `..=b`, and `RangeFull` is `..`, as in Rust.
    Range,
    RangeFrom,
    RangeTo,
    RangeFull,
    /// `Iterator<T>`: a lazy list that is kept. It owns what it uses: `Box<dyn Iterator<Item = T>>` (spec issue 114).
    DynIter,
    /// A fixed map (section 9): exactly the keys that are written, in that order. The parts are the key and the
    /// value. The size is known, except behind a borrow, where `&FixedMap<K, V>` takes any size.
    FixedMap(Option<usize>),
    /// `$Unsigned<T>` in a line of std text: the number type of the same size without a sign. It is gone like `$Own<T>`.
    Unsigned,
    /// `$Own<T>` in a line of std text: the item as a value of its own. `&str` gives `str`, and `&T` gives `T`. It is gone as
    /// soon as the line is called, because then `T` is known (`Checker::own_types`).
    Own,
    /// A lazy list, such as what `map(f)` or `enumerate()` gives. It is used right away: as the receiver of
    /// another method, or as the list of a `for`.
    Iter,
    /// A function value. The parts are the arguments, then the result.
    /// `owned`: a function that owns what it uses, a Rust `Box<dyn Fn>` (B1). Otherwise a borrow, `&dyn Fn`.
    /// `lent`: a kept function that may borrow what it uses, `fn(i32) from .on_end` (section 13).
    /// `sent`: a kept function that goes on to another thread, so all that it uses can go there.
    Fn { panics: bool, mutable: bool, owned: bool, lent: bool, sent: bool },
    /// A `struct` (section 5), by its place in `Types::structs`. It has no parts.
    Struct(usize),
    /// A `union` or an `enum` (section 7), by its place in `Types::unions`. It has no parts.
    Union(usize),
    /// A type argument such as `T` in a generic function, or `Self` in a trait (section 6), by its place in
    /// `Types::params`. Inside the function it has only what its bounds give.
    Param(usize),
    /// A number as a type argument: the `7` of `Mod<7>` (spec section 6, `const`).
    ConstArg(i64),
    /// `Box<T>`: one owner, on the heap (section 13, step A).
    Box,
    /// `any Entity` behind a pointer: the `open` class or any child, by its place in `Types::structs` (step A).
    AnyClass(usize),
    /// `any Named` behind a pointer: any class with the trait, by its place in `Types::traits` (step A).
    AnyTrait(usize, bool),
    /// A type whose declaration has an error that was reported already. It fits everything, so nothing more is said about it.
    Broken,
}

/// How `describe` writes a broken type. An error with it in its message only follows from the one that was reported.
pub const BROKEN: &str = "\u{0}";

/// Does `x as T` work from this simple type to that one? A number to a number, and a `bool` or a letter to a whole number
/// (spec section 2). The checker asks for `As<T>` as a bound, and the writer makes the Rust `impl`s from the same rule.
pub fn number_as(from: Prim, to: Prim) -> bool {
    let number = |prim: Prim| prim.is_int() || prim.is_float();
    number(from) && number(to) || matches!(from, Prim::Bool | Prim::Char) && to.is_int()
}

/// Does a value of this simple type have the free `as<ascii>` (spec section 10)?
pub fn free_ascii(from: Prim) -> bool {
    from.is_int() || from.is_float() || matches!(from, Prim::Bool | Prim::Ascii | Prim::RefAscii | Prim::Achar)
}

/// Does `cast<T>(x)` work from this simple type to that one, for the `Cast<T>` bound? As `number_as`, and a text to a
/// number, but a decimal to a whole number is left out (it is not built as a bound yet).
pub fn number_cast(from: Prim, to: Prim) -> bool {
    let text = matches!(from, Prim::Str | Prim::RefStr | Prim::Ascii | Prim::RefAscii);
    number_as(from, to) && !(from.is_float() && to.is_int()) || text && (to.is_int() || to.is_float())
}

/// A conversion that a class wrote, for the Rust `impl` of `CAs` or `CCast`. `kind`: 0 is `fn as<T>(&self)`, 1 is
/// `fn as<T>(@x: Src)`, 2 is `fn cast<T>(@x: Src)` that gives a `Result`, 3 is one that gives an `Option`. 4 and 5 are those
/// two as `fn cast<T>(&self)` in the class of the value.
#[derive(Debug, Clone)]
pub struct ConvRust {
    pub from: Ty,
    pub to: Ty,
    pub key: String,
    pub kind: u8,
    /// A parent of `from` wrote it, and the child has it from there.
    pub above: bool,
}

/// A type argument: its name, its Rust name, and what its bounds give.
#[derive(Debug, Clone, Default)]
pub struct ParamInfo {
    pub name: String,
    pub rust: String,
    /// The traits of the program, each with its `!`, as written.
    pub bounds: Vec<(String, bool)>,
    /// The type arguments of each bound that is a trait with type arguments: `H impl Holder<Vec<T>>` (section 6).
    pub bound_args: Vec<(String, Vec<Ty>)>,
    /// Those of them whose bound has a `!`: `T impl Loud!<i32> impl Loud<bool>` (Plan D7).
    pub marked_args: Vec<(String, Vec<Ty>)>,
    pub copy: bool,
    pub clone: bool,
    pub eq: bool,
    pub ord: bool,
    /// `T impl Key`: it can be a key of a `Map` or an item of a `Set` (it has `==` and a hash).
    pub key: bool,
    /// `T impl Integer`: a whole number. `T impl Float`: a decimal.
    pub int: bool,
    pub float: bool,
    /// `T impl Send`, `T impl Sync` and `T impl $Atom` (std.thread).
    pub send: bool,
    pub sync: bool,
    pub atom: bool,
    /// Traits of std that only built-in types have, by what `native::TRAITS` calls them: `read`, `made` and `number`.
    pub built_in: Vec<&'static str>,
    /// `T impl As<str>`: a value of the type argument can be shown, in `print` and in `f"{x}"` (section 6).
    pub show: bool,
    /// `P impl Iterator<T>`: a value of this type argument is a lazy list of these items.
    pub iter_item: Option<Ty>,
    /// `const n: i64`: a number given while compiling, and its type.
    pub const_ty: Option<Prim>,
    /// What a pointer of std points at (`Shared<T>`): it may be an `any`, which has no size of its own.
    pub unsized_ok: bool,
    /// The function takes it as `&T` only, or once as `&mut T`, and gives nothing back that may hold it. So it can be an `any`: Rust
    /// gets the borrow itself as `T` (`&&dyn Tr_Shape`), which has a size.
    pub lent: bool,
    /// A `const` argument made for one call of a function (it can be given a size).
    pub call_copy: bool,
    /// A `const` argument of a function (not of a class).
    pub fn_const: bool,
    /// `Option<i32> impl Named`: this place of the block takes this type only.
    pub is: Option<Ty>,
    /// A type argument of a line of std: some of those take a borrowed part of a list, which has no size.
    pub of_std: bool,
    /// A copy of a type argument of a class with more bounds, for a function of a conditional block (step N6).
    pub widened_from: Option<usize>,
    /// The type without a sign that `abs.diff` gives for this type argument, a whole number: `$Unsigned<T>`.
    pub unsigned_of: Option<usize>,
}

/// The first size that stands for a `const` argument (`[T; size]` in a class) and not for a number.
pub const SIZE_PARAM: usize = 1 << 40;

impl Head {
    /// The size that is a part of the type: `[T; 3]` and `FixedMap<K, V, 3>`.
    pub fn size(self) -> Option<usize> {
        match self {
            Head::Array(size) => Some(size),
            Head::FixedMap(size) => size,
            _ => None,
        }
    }

    /// The same head with another size.
    pub fn with_size(self, size: usize) -> Head {
        match self {
            Head::Array(_) => Head::Array(size),
            Head::FixedMap(Some(_)) => Head::FixedMap(Some(size)),
            _ => self,
        }
    }

    /// The same head, or one that differs only in its size.
    pub fn like(self, other: Head) -> bool {
        self == other || other.size().is_some_and(|size| self.size().is_some() && self.with_size(size) == other)
    }
}

/// The longest tuple. Rust compares and hashes no longer one.
pub const TUPLE_MAX: usize = 12;

/// A trait of the program as a Rust trait (step Ga): its name, the traits it builds on, and its methods.
#[derive(Debug, Clone)]
pub struct TraitRust {
    /// The full C* name.
    pub name: String,
    pub rust: String,
    /// The Rust names of its type arguments: `trait Tr_Holder<P_T>`.
    pub params: Vec<String>,
    /// Their places in `Types::params`.
    pub ids: Vec<usize>,
    pub supers: Vec<String>,
    /// It builds on `As<str>`, so an `any` with it can be shown.
    pub shows: bool,
    pub methods: Vec<MethodRust>,
}

/// `cast<&BadAge>(&e)` on an `e: Box<any Fault>`: the Rust trait gets a method that answers `None`, and the type itself says `Some`.
#[derive(Debug, Clone)]
pub struct TraitDown {
    /// The place of the trait in `Types::traits`.
    pub of: usize,
    /// The type below, which has no type arguments and holds no borrow. For `&any Net` it is `any` of the class.
    pub target: Ty,
    /// Somewhere the `Box` itself goes down.
    pub boxed: bool,
}

/// `root` of a pattern or a cast that goes down from `any` of a trait. `class` is the place in `Types::trait_downs` then.
pub const TRAIT_ROOT: usize = usize::MAX;

/// One method of a Rust trait. `self_kind` is `None` without `self`, else whether it is borrowed and `&mut`.
#[derive(Debug, Clone)]
pub struct MethodRust {
    pub rust: String,
    pub self_kind: Option<(bool, bool)>,
    /// Its own type arguments: `T` of `fn both<T impl Clone>(&self, x: &T)`.
    pub generics: Vec<usize>,
    /// Its `const` arguments: the place of each one, and of the type argument that holds its number.
    pub numbers: Vec<(usize, usize)>,
    pub params: Vec<Ty>,
    pub ret: Ty,
}

/// Where an object behind `any` may hold a borrow. Each of these has one lifetime for all such objects, `'y`.
#[derive(Debug, Clone, Default)]
pub struct AnyLives {
    /// The traits and the classes, as `any Shape` and `any Entity`.
    traits: std::collections::HashSet<usize>,
    families: std::collections::HashSet<usize>,
    /// The classes and unions that hold such an object, by the number that `held_types` takes.
    holders: std::collections::HashSet<usize>,
}

/// The name of the lifetime of `AnyLives` in a header.
pub const ANY_LIFE: &str = "'y";

/// `impl Tr_Drawable for S_Circle`: for each method, the key of the function that has its body, and `Some` or
/// `Ok` when the class promises more and its value must be wrapped.
#[derive(Debug, Clone)]
pub struct ImplRust {
    pub trait_rust: String,
    /// The type arguments this type gave to the trait: `impl Tr_Holder<i32> for S_IntBox`.
    pub args: Vec<Ty>,
    /// With type arguments: the arguments and the result of each method of the trait, with those types filled in.
    pub shapes: Vec<(Vec<Ty>, Ty)>,
    pub owner: Ty,
    pub methods: Vec<(usize, String, Option<&'static str>)>,
    /// For each of `methods`, what the `impl` writes before each argument: `&` lends it, `*` copies it (section 3, rule 6).
    pub fronts: Vec<Vec<&'static str>>,
    /// For each of `methods`, how many parents up its class is: a child has the traits of its parent (section 6).
    pub ups: Vec<usize>,
    /// The type takes the trait twice in a way that two types make the same (`Eats<T>` beside `Eats<i32>`), so Rust gets one
    /// `impl` for each type that the program uses (`checker/copies.rs`).
    pub by_type: bool,
}

/// A trait that a union has because what each of its cases holds has it (`checker/shared.rs`). `of` is `None` for `Result`.
#[derive(Debug, Clone)]
pub struct CaseImpl {
    pub of: Option<usize>,
    pub trait_at: usize,
}

/// What the type table knows of a `union`: its name, its Rust name and its cases in order.
#[derive(Debug, Clone)]
pub struct UnionInfo {
    pub name: String,
    pub rust: String,
    pub cases: Vec<CaseInfo>,
    pub is_enum: bool,
    /// `union Maybe<T>`: its type arguments, by their place in `Types::params` (step Gb).
    pub params: Vec<usize>,
    /// `fn ^ => Done;`: the place of the good case (step C18).
    pub good: Option<usize>,
    /// `IoError | ParseError`: one case for each class of errors (`checker/errors.rs`).
    pub joined: bool,
}

/// One case: its name, its values (with a name or without), and its number in an `enum`.
#[derive(Debug, Clone)]
pub struct CaseInfo {
    pub name: String,
    pub fields: Vec<(Option<String>, Ty)>,
    pub value: i128,
}

/// What the type table knows of a `struct`: its name for messages, its Rust name, and its fields in order.
#[derive(Debug, Clone)]
pub struct StructInfo {
    /// A `struct` that has functions or traits (`StructDecl::data`). `class` is true for it too.
    pub data: bool,
    pub name: String,
    pub rust: String,
    pub fields: Vec<(String, Ty)>,
    /// A `class`: nothing comes by itself, not even copying (section 5).
    pub class: bool,
    /// `class Stack<T>`: its type arguments, by their place in `Types::params` (step Gb).
    pub params: Vec<usize>,
    /// `native class`: the Rust type comes from `native.rs` (N2c).
    pub native: bool,
}

#[derive(Debug, Clone)]
struct Slot {
    parent: usize,
    kind: Kind,
    /// The type that was decided, and the line that decided it.
    bound: Option<(Ty, usize)>,
}

#[derive(Debug, Clone)]
struct Con {
    head: Head,
    args: Vec<Ty>,
}

/// What a type is like, for the rules of operators.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum K {
    Int,
    Float,
    Bool,
    Char,
    Str,
    RefStr,
    Ascii,
    RefAscii,
    Achar,
    OutOfRange,
    NotANumber,
    Utf8Error,
    Ordering,
    StrPos,
    Void,
    Never,
    Con(Head),
    Any,
}

pub enum UnifyError {
    Mismatch,
    /// A literal was decided as another type on an earlier line.
    Decided { bound: (Prim, usize), wanted: Prim },
}

/// A table that a check hardly ever changes. The checker and its snapshots share it until one of them changes it.
#[derive(Debug, Default)]
pub struct Shared<T>(std::rc::Rc<T>);

impl<T> Clone for Shared<T> {
    fn clone(&self) -> Self {
        Shared(self.0.clone())
    }
}

impl<T> std::ops::Deref for Shared<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.0
    }
}

impl<T: Clone> std::ops::DerefMut for Shared<T> {
    fn deref_mut(&mut self) -> &mut T {
        std::rc::Rc::make_mut(&mut self.0)
    }
}

/// What the table of types was at some moment (`Types::snapshot`).
pub struct TypesBefore {
    slots: usize,
    cons: usize,
    filled_vars: usize,
    /// The other tables. Its own `slots`, `cons` and `filled_vars` are empty.
    tables: Types,
}

/// The table of type variables and constructors. The writer asks it for the final type of every expression.
#[derive(Debug, Default, Clone)]
pub struct Types {
    /// What the program may want to change, though it runs: `FILE:LINE: warning[code]: message`.
    pub warnings: Vec<crate::error::Error>,
    /// The lines on which every test is `slow`: from the first to the last.
    pub slow: Vec<(usize, usize)>,
    /// Where the program uses a variable that has no `clone`: the line and the name, for the message about a moved value.
    pub no_clone: std::collections::HashSet<(usize, String)>,
    /// Those of `no_clone` that go into another object somewhere in their function.
    pub put_away: std::collections::HashSet<(usize, String)>,
    slots: Vec<Slot>,
    cons: Vec<Con>,
    /// Each variable that was filled or joined, and what it was before, so that a trial can be undone.
    filled_vars: Vec<(usize, Slot)>,
    /// Every `struct` of the program, by its place (section 5).
    pub structs: Shared<Vec<StructInfo>>,
    /// Every `union` and `enum` of the program, by its place (section 7).
    pub unions: Shared<Vec<UnionInfo>>,
    /// Every type argument, by its place, and the traits of the program in Rust (section 6).
    pub params: Shared<Vec<ParamInfo>>,
    /// Joined errors that `^` puts in a `Box<any ..>`: the union, the type of the `Box`, and what each case (named `v`) becomes.
    pub joined_ups: Vec<(usize, Ty, Vec<crate::ast::Expr>)>,
    /// What the program goes down to from `any` of a trait (`Checker::down_from_trait`).
    pub trait_downs: Vec<TraitDown>,
    /// The size that a call gave to a `const n` of the function: `[T; const n]` met an array of that size.
    pub size_binds: Shared<std::collections::HashMap<usize, Ty>>,
    pub traits: Shared<Vec<TraitRust>>,
    pub impls: Vec<ImplRust>,
    pub case_impls: Vec<CaseImpl>,
    /// Each union that counts as a child of a class, with the `open` classes that it is below, the nearest first.
    pub case_parents: Vec<(Ty, Vec<(usize, Vec<Ty>)>)>,
    /// The types that an `As<T>` or `Cast<T>` bound names, and the conversions of classes to them (step GB3).
    pub conv_targets: Vec<Ty>,
    pub conversions: Shared<Vec<ConvRust>>,
    /// The class tree, for the writer (step I).
    pub tree: Shared<ClassTree>,
    /// The generic functions that are written only as copies for known types: the key, the name as it is written, and the line.
    pub late: Vec<(String, String, usize)>,
    /// The classes whose objects carry the functions that Rust calls by itself (`copies.rs`): the keys, in the order of the table.
    pub tables: std::collections::HashMap<usize, Vec<String>>,
    /// What stands in the table of an object: by the Rust text of its type and the class whose part it is.
    pub table_fills: Shared<std::collections::HashMap<(String, usize), Vec<Option<String>>>>,
    /// While the writer writes such a copy: the Rust type that stands for each type argument.
    pub filled: std::cell::RefCell<std::collections::HashMap<usize, String>>,
    /// The types whose objects behind `any` may hold a borrow (`find_any_lives`). Empty until the writer starts.
    pub any_lives: std::cell::RefCell<AnyLives>,
    /// While the writer writes a body: Rust finds the lifetimes there, so they have no names.
    pub in_body: std::cell::Cell<bool>,
    /// Which types have which traits (`asks.rs`).
    pub asked: crate::asks::Asked,
}

/// What the writer needs to know of inheritance (step I).
#[derive(Debug, Default, Clone)]
pub struct ClassTree {
    /// The parent of each class, by its place in `structs`.
    pub parents: Vec<Option<usize>>,
    /// The classes above each class, the nearest first: which one, and its type arguments as the class gives them.
    pub above: Vec<Vec<(usize, Vec<Ty>)>>,
    /// Going down from a class to one below it: for each type argument of the lower class, which one of the upper class it is.
    /// There is no entry when the upper class does not say what an argument is, as in `class Pair<A, B> inher Holder<A>`.
    pub downs: std::collections::HashMap<(usize, usize), Vec<usize>>,
    /// The `open` classes. Each gets a Rust trait.
    pub open: Vec<bool>,
    /// The classes that leave a method unwritten. They are never built, so they get no Rust `impl`s.
    pub unfinished: Vec<bool>,
    /// Each method that a child can replace, by its function key: the class whose Rust trait has it.
    pub virtuals: std::collections::HashMap<String, usize>,
    /// An `over fn` that promises more than what it replaces (`-> i32` for `-> Option<i32>`), and the good cases its value goes in,
    /// the outer one first. More than one when its parent promised more already.
    pub wraps: std::collections::HashMap<String, Vec<&'static str>>,
    /// The classes whose parts are compared, ordered or copied by the `=> default` of a class below: `==`, `<`, `clone`.
    pub part_of: Vec<[bool; 3]>,
    /// Each method of a class that takes `self`, by its function key: the class and its short name.
    pub methods: std::collections::HashMap<String, (usize, String)>,
    /// What each class has of `==`, the orderings, `clone`, its text and copying (step Oa).
    pub ops: Vec<ClassOps>,
}

/// What a class has of the things a `struct` gets by itself (step Oa).
#[derive(Debug, Default, Clone)]
pub struct ClassOps {
    /// `fn == => default`, or the key of a written `fn ==`.
    pub eq_default: bool,
    pub eq_written: Option<String>,
    /// The written `==`, or the ordering, has a `!`. The class can be compared, but it is not `Equatable` or `Comparable`.
    pub eq_panics: bool,
    pub ord_panics: bool,
    /// The type arguments of the block that a written `==` or ordering stands in (`Pair<T impl Equatable> { ... }`), in the
    /// order of the class: the Rust impl must have the same bounds.
    pub eq_generics: Vec<usize>,
    /// The written `hash` of a class with `impl Key`, and the type arguments of the block it stands in.
    pub hash_written: Option<String>,
    pub hash_generics: Vec<usize>,
    pub ord_generics: Vec<usize>,
    /// `fn < => default`, or the written ordering: its name (`op_lt`, `op_gt`, `op_le`, `op_ge`) and key.
    pub ord_default: bool,
    pub ord_written: Option<(String, String)>,
    pub clone_default: bool,
    /// A written `fn clone(&self) -> Self`, in std text only: its key.
    pub clone_written: Option<String>,
    /// The type arguments of the block that the written `clone` stands in.
    pub clone_generics: Vec<usize>,
    /// The same for `Copy` and for `Iterator`, when a block with a condition gives them. Empty: the class has it for all types.
    pub copy_generics: Vec<usize>,
    pub iter_generics: Vec<usize>,
    /// `fn as<str> => default`, or the key of a written one.
    pub show_default: bool,
    pub show_written: Option<String>,
    /// The type arguments of the block that the written `as<str>` stands in.
    pub show_generics: Vec<usize>,
    /// `impl Copy` in the header.
    pub copy: bool,
    /// What `=> delete` forbids: `clone`, or the method name of an operator (step Obc1).
    pub deleted: Vec<String>,
    /// `impl Drop` in the header (step Da), and the key of the `fn drop` the class writes.
    pub drop: bool,
    pub drop_key: Option<String>,
    /// `impl Iterator<T>` in the header (step Dc2): the key of its `fn next` and the type of the items.
    pub iterator: bool,
    pub iter_key: Option<String>,
    pub iter_item: Option<Ty>,
    /// A parent of the class wrote that `next`.
    pub iter_above: bool,
    /// The hidden lifetime the items borrow from, when `fn next` says `from .field` (step Dc4).
    pub iter_life: Option<usize>,
    /// The properties of the class: name, has `get`, has `set` (step Pa).
    pub props: Vec<(String, bool, bool)>,
}

impl Types {
    /// Is this an `&mut` all the way, so that the value behind it can be changed?
    pub fn through_mut(&self, ty: Ty) -> bool {
        match self.parts(ty) {
            Some((Head::RefMut, parts)) => !matches!(self.parts(parts[0]), Some((Head::Ref | Head::RefMut, _))) || self.through_mut(parts[0]),
            _ => false,
        }
    }
}

impl crate::ast::Pattern {
    /// Inside another pattern, a list pattern for a `Vec` or a class needs a second look at the value: Rust can only match a slice.
    pub fn needs_slot(&self, types: &Types) -> bool {
        use crate::ast::{ListPat, PatKind};
        match &self.kind {
            PatKind::List { kind: ListPat::Seen(..), .. } => true,
            PatKind::List { .. } => {
                let mut ty = self.ty;
                while let Some((Head::Ref | Head::RefMut, parts)) = types.parts(ty) {
                    ty = parts[0];
                }
                matches!(types.parts(ty), Some((Head::Vec, _)))
            }
            PatKind::Or(alts) => alts.iter().all(|alt| alt.is_list() && alt.needs_slot(types)),
            _ => false,
        }
    }
}

impl Types {
    /// The types of the fields of a `struct`, without making new types: a field that is a type argument is
    /// given as the argument, one that only holds one (`Vec<T>`) as it is written. Good enough to ask if all
    /// fields can be copied or compared, because a type that holds a `T` asks the same of the `T`.
    pub fn struct_fields_ro(&self, id: usize, args: &[Ty]) -> Vec<Ty> {
        self.structs[id].fields.iter().map(|(_, field)| self.arg_for(*field, &self.structs[id].params, args)).collect()
    }

    /// The types of the values of a case, for this use of the union.
    pub fn case_fields_ro(&self, ty: Ty, case: usize) -> Vec<Ty> {
        let Some((Head::Union(id), args)) = self.parts(ty) else { return Vec::new() };
        self.unions[id].cases[case].fields.iter().map(|(_, field)| self.arg_for(*field, &self.unions[id].params, &args)).collect()
    }

    /// True when a value of `ty` holds a value of the struct `target` inside itself, not behind a `Vec`, a `Box` or a borrow.
    /// Such a type would have no end in size, as in Rust (E0072). `seen` keeps the walk from going round a cycle that does not
    /// pass `target`.
    /// `target` is the number of a class, or `usize::MAX - id` for a union.
    pub fn contains_by_value(&self, ty: Ty, target: usize, seen: &mut Vec<usize>) -> bool {
        match self.parts(ty) {
            Some((Head::Struct(id), args)) => {
                if id == target {
                    return true;
                }
                if seen.contains(&id) {
                    return false;
                }
                seen.push(id);
                self.struct_fields_ro(id, &args).iter().any(|field| self.contains_by_value(*field, target, seen))
            }
            Some((Head::Union(id), args)) => {
                // A union has its own numbers: a mark above every struct number keeps them apart in `seen`.
                let mark = usize::MAX - id;
                if mark == target {
                    return true;
                }
                if seen.contains(&mark) {
                    return false;
                }
                seen.push(mark);
                self.union_fields_ro(id, &args).iter().any(|field| self.contains_by_value(*field, target, seen))
            }
            Some((Head::Tuple | Head::Optional | Head::Result | Head::Array(_), parts)) => {
                parts.iter().any(|part| self.contains_by_value(*part, target, seen))
            }
            _ => false,
        }
    }

    /// How many hidden lifetimes a type needs (step Db): each borrow counts one, and a class that holds borrows
    /// brings its own. A class that holds its own kind counts once: it uses the same lifetimes again. Classes and unions
    /// that hold each other in a circle share one lifetime.
    pub fn borrow_count(&self, ty: Ty, seen: &mut Vec<usize>) -> usize {
        if matches!(self.kind(ty), K::RefStr | K::RefAscii) {
            return 1;
        }
        match self.parts(ty) {
            Some((Head::Ref | Head::RefMut, parts)) => 1 + parts.iter().map(|part| self.borrow_count(*part, seen)).sum::<usize>(),
            Some((Head::Fn { lent, .. }, parts)) => self.fn_holds(lent, &parts),
            // The text keys of a fixed map are literals, so they borrow from nothing.
            Some((Head::FixedMap(Some(_)), parts)) => self.borrow_count(parts[1], seen),
            Some((Head::Struct(id) | Head::AnyClass(id), parts)) => {
                let own = if seen.contains(&id) {
                    0
                } else if let Some(circle) = self.circle(id) {
                    self.circle_lifetimes(&circle)
                } else {
                    seen.push(id);
                    let count = self.structs[id].fields.iter().map(|(_, field)| self.borrow_count(*field, seen)).sum::<usize>();
                    seen.pop();
                    count
                };
                own + parts.iter().map(|part| self.borrow_count(*part, seen)).sum::<usize>()
            }
            // A union that holds borrows, the same. It has its own numbers, so a mark above every class number keeps them apart.
            Some((Head::Union(id), parts)) => {
                let mark = usize::MAX - id;
                let own = if seen.contains(&mark) {
                    0
                } else if let Some(circle) = self.circle(mark) {
                    self.circle_lifetimes(&circle)
                } else {
                    seen.push(mark);
                    let count = self.unions[id].cases.iter().flat_map(|case| &case.fields).map(|(_, field)| self.borrow_count(*field, seen)).sum::<usize>();
                    seen.pop();
                    count
                };
                own + parts.iter().map(|part| self.borrow_count(*part, seen)).sum::<usize>()
            }
            // `any Eats<&str>` takes a text however long it lives, and holds none.
            Some((Head::AnyTrait(..), _)) => 0,
            Some((_, parts)) => parts.iter().map(|part| self.borrow_count(*part, seen)).sum(),
            None => 0,
        }
    }

    /// The borrows that a function holds. Its arguments are borrowed only while it runs, so they do not count. A result that comes
    /// from its one borrowed argument does not either: it is a new one in each call.
    pub fn fn_holds(&self, lent: bool, parts: &[Ty]) -> usize {
        let count = |ty: &Ty| self.borrow_count(*ty, &mut Vec::new());
        let gives = parts.split_last().map_or(0, |(ret, params)| if params.iter().map(count).sum::<usize>() == 1 { 0 } else { count(ret) });
        gives + lent as usize
    }

    /// What a class or a union holds itself. A union has the number `usize::MAX - id` here.
    fn held_types(&self, node: usize) -> Vec<Ty> {
        match self.structs.get(node) {
            Some(info) => info.fields.iter().map(|(_, field)| *field).collect(),
            None => self.unions[usize::MAX - node].cases.iter().flat_map(|case| case.fields.iter().map(|(_, field)| *field)).collect(),
        }
    }

    /// The classes and unions that a type names, where it may hold a borrow (as `borrow_count` looks at it).
    fn held_in(&self, ty: Ty, found: &mut Vec<usize>) {
        let Some((head, parts)) = self.parts(ty) else { return };
        match head {
            Head::Struct(id) | Head::AnyClass(id) => found.push(id),
            Head::Union(id) => found.push(usize::MAX - id),
            Head::AnyTrait(..) => return,
            Head::Fn { .. } => return parts.last().map_or((), |result| self.held_in(*result, found)),
            _ => {}
        }
        parts.iter().for_each(|part| self.held_in(*part, found));
    }

    /// Everything that `node` holds, also through others.
    fn reached(&self, node: usize) -> Vec<usize> {
        let (mut all, mut todo) = (Vec::new(), vec![node]);
        while let Some(next) = todo.pop() {
            let mut found = Vec::new();
            self.held_types(next).into_iter().for_each(|ty| self.held_in(ty, &mut found));
            for one in found {
                if !all.contains(&one) {
                    all.push(one);
                    todo.push(one);
                }
            }
        }
        all
    }

    /// The classes and unions that hold each other in a circle with this one. `None` when there are no others.
    pub fn circle(&self, node: usize) -> Option<Vec<usize>> {
        let reached = self.reached(node);
        if !reached.contains(&node) {
            return None;
        }
        let circle: Vec<usize> = reached.into_iter().filter(|other| *other == node || self.reached(*other).contains(&node)).collect();
        (circle.len() > 1).then_some(circle)
    }

    /// One lifetime for all of them, when any of them holds a borrow.
    fn circle_lifetimes(&self, circle: &[usize]) -> usize {
        let mut seen = circle.to_vec();
        circle.iter().flat_map(|node| self.held_types(*node)).any(|ty| self.borrow_count(ty, &mut seen) > 0) as usize
    }

    /// Where the hidden lifetimes of a field start, among those of the class: `from .history` names this one (step Dc4).
    pub fn field_lifetime_start(&self, id: usize, field: &str) -> Option<usize> {
        let circle = self.circle(id);
        let mut seen = circle.clone().unwrap_or(vec![id]);
        let mut at = 0;
        for (name, ty) in &self.structs[id].fields {
            let count = self.borrow_count(*ty, &mut seen);
            if name == field {
                return (count > 0).then_some(if circle.is_some() { 0 } else { at });
            }
            at += count;
        }
        None
    }

    /// The hidden lifetimes of a class or a `struct`: one for each borrow in its fields (step Db).
    pub fn struct_lifetimes(&self, id: usize) -> usize {
        self.own_lifetimes(id)
    }

    /// The same for a class or a union by its number, as `held_types` takes it.
    fn own_lifetimes(&self, node: usize) -> usize {
        if let Some(circle) = self.circle(node) {
            return self.circle_lifetimes(&circle);
        }
        let mut seen = vec![node];
        self.held_types(node).into_iter().map(|field| self.borrow_count(field, &mut seen)).sum()
    }

    /// The hidden lifetimes that a class or a union brings, so that it counts as a borrow itself. 0 for every other type.
    pub fn hidden_lifetimes(&self, head: &Head) -> usize {
        match head {
            // The Rust trait of a class family has the lifetimes of its class.
            Head::Struct(id) | Head::AnyClass(id) => self.struct_lifetimes(*id),
            Head::Union(id) => self.own_lifetimes(usize::MAX - id),
            _ => 0,
        }
    }

    /// The same for every value of every case of a union.
    pub fn union_fields_ro(&self, id: usize, args: &[Ty]) -> Vec<Ty> {
        let params = &self.unions[id].params;
        self.unions[id].cases.iter().flat_map(|case| case.fields.iter().map(|(_, field)| self.arg_for(*field, params, args))).collect()
    }

    pub fn arg_for(&self, field: Ty, params: &[usize], args: &[Ty]) -> Ty {
        if let Ty::Con(index) = self.resolved(field) {
            if let Head::Param(id) = self.cons[index].head {
                if let Some(at) = params.iter().position(|param| *param == id) {
                    return args.get(at).copied().unwrap_or(field);
                }
            }
        }
        field
    }

    /// The same type with each type argument of `map` replaced (steps Ga and Gb).
    /// Lines of std with one name, in blocks such as `$Iter<&T impl Copy>` and `$Iter<T>` (docs/core_sig_plan.md, C19): the ones
    /// that are meant for an item. The first line whose shape fits is meant. When its bounds do not fit, only a line for a
    /// plain `T` lets a later one try, so `copied()` on borrows of a class is not taken by the line for items that are no
    /// borrow. Later lines with the same block are meant too: their arguments differ. The checker and the writer both ask
    /// here. `borrowed`: the item is a borrow of `item`.
    pub fn lines_for(&self, blocks: &[Ty], item: Ty, borrowed: bool) -> Vec<usize> {
        // After a block for `&T` whose bound does not fit, only another block for borrows may take the item.
        let mut shaped = false;
        for (at, block) in blocks.iter().enumerate() {
            let Some(known) = self.item_shape(*block, item, borrowed) else { continue };
            let looked = if self.reads_number(*block) { self.under_borrow(item) } else { item };
            let bare = matches!(self.parts(*block), Some((Head::Param(_), _)));
            if bare && shaped {
                break;
            }
            let good = known.iter().all(|(id, ty)| {
                let info = &self.params[*id];
                let ty = if bare { looked } else { *ty };
                match (info.int, info.float) {
                    (true, _) => self.kind(ty) == K::Int,
                    (_, true) => self.kind(ty) == K::Float,
                    _ => !info.copy || bare && borrowed || self.copyable(ty),
                }
            });
            if good {
                let text = self.line_label(*block);
                return (at..blocks.len()).filter(|other| *other == at || self.line_label(blocks[*other]) == text && !self.closed(blocks[*other])).collect();
            }
            shaped |= !bare;
        }
        Vec::new()
    }

    /// Can what a loop goes over be walked from the back, does it know its length, and does every item keep its position (no
    /// `filter`)? Only for what is sure: lists, text and ranges, through steps that keep it (`native::keeps`).
    pub fn walks_back(&self, expr: &crate::ast::Expr) -> (bool, bool, bool) {
        use crate::ast::ExprKind;
        if let ExprKind::Range { .. } = &expr.kind {
            return (true, false, true);
        }
        // A kept range walks from both sides, one with no end does not.
        if let ExprKind::RangeIter(range) = &expr.kind {
            let whole = match self.parts(range.ty) {
                Some((Head::Ref | Head::RefMut, parts)) => parts[0],
                _ => range.ty,
            };
            let both = matches!(self.parts(whole), Some((Head::Range, _)));
            return (both, false, both);
        }
        let inner = match self.parts(expr.ty) {
            Some((Head::Ref | Head::RefMut, parts)) => parts[0],
            _ => expr.ty,
        };
        match (self.kind(inner), self.parts(inner)) {
            (K::Str | K::RefStr | K::Ascii | K::RefAscii, _) => return (true, false, true),
            (_, Some((Head::Vec | Head::Array(_) | Head::Slice, _))) => return (true, true, true),
            (_, Some((Head::Iter, _))) => {}
            _ => return (false, false, false),
        }
        // A variable: what its value was goes with it.
        if let (ExprKind::Name(_), Some(kept)) = (&expr.kind, &expr.kept_loop) {
            return if kept.walked.get() { (true, false, true) } else { kept.back };
        }
        let ExprKind::Method { target, path, .. } = &expr.kind else { return (false, false, false) };
        if self.through_places(&path.join("."), target) {
            return (true, false, true);
        }
        let (keeps, before) = (crate::native::keeps(&path.join(".")), self.walks_back(target));
        (keeps.0 && before.0, keeps.1 && before.1, keeps.1 && before.2)
    }

    /// Can this give the item at any position at once (section 9, "Binary search")? A range, a list, and what the lines with a
    /// row `~at` make of them, also when it was put in a variable first.
    pub fn by_position(&self, expr: &crate::ast::Expr) -> bool {
        use crate::ast::ExprKind;
        match (&expr.kind, self.parts(self.under_borrow(expr.ty))) {
            (ExprKind::Range { .. }, _) | (_, Some((Head::Vec | Head::Array(_) | Head::Slice, _))) => true,
            (ExprKind::RangeIter(range), _) => matches!(self.parts(self.under_borrow(range.ty)), Some((Head::Range, _))),
            (ExprKind::Name(_), Some((Head::Iter, _))) => expr.kept_loop.as_ref().is_some_and(|kept| kept.places),
            (ExprKind::Method { target, path, .. }, Some((Head::Iter, _))) => {
                let row = match &expr.line_key {
                    Some(key) => format!("{}~at", key.split('#').next().unwrap_or(key)),
                    None => format!("$Iter.{}~at", path.join(".")),
                };
                // `list.iter.&mut()` gives positions of its own list.
                crate::native::body(&row).is_some_and(|row| !row.contains("at_it") || self.by_position(target))
            }
            _ => false,
        }
    }

    /// The variables with a lazy list that this one is made from.
    pub fn loops_in(expr: &crate::ast::Expr) -> Option<&std::rc::Rc<crate::ast::KeptLoop>> {
        match &expr.kind {
            crate::ast::ExprKind::Method { target, .. } => Self::loops_in(target),
            crate::ast::ExprKind::Name(_) => expr.kept_loop.as_ref(),
            _ => None,
        }
    }

    /// How a lazy list is made: two with another shape have another type in Rust, and so have two with a lambda.
    pub fn loop_shape(&self, expr: &crate::ast::Expr) -> String {
        use crate::ast::ExprKind;
        match (&expr.kind, &expr.kept_loop) {
            (ExprKind::Name(_), Some(kept)) => kept.shape.clone(),
            (ExprKind::Method { target, path, args, .. }, _) => {
                let lambda = args.iter().find(|arg| matches!(arg.value.kind, ExprKind::Lambda { .. })).map(|arg| format!("{:p}", arg)).unwrap_or_default();
                format!("{}.{}{lambda}", self.loop_shape(target), path.join("."))
            }
            (ExprKind::Range { .. } | ExprKind::OpenRange { .. }, _) => "range".to_string(),
            _ => String::new(),
        }
    }

    /// Does this method (`rev`) take the items of `target` by position, because the Rust loop cannot be walked from the back, as
    /// after `take`? A row `~place` says how.
    pub fn through_places(&self, name: &str, target: &crate::ast::Expr) -> bool {
        crate::native::has(&format!("$Iter.{name}~place")) && !self.walks_back(target).2 && self.by_position(target)
    }

    /// Can the Rust of this loop be copied before it runs, to start again? Not a lazy list from a function, a kept one, or one with
    /// a state of its own (`scan`). Its items are remembered then (`cagain` in the writer).
    pub fn starts_again(&self, expr: &crate::ast::Expr) -> bool {
        use crate::ast::ExprKind;
        match (&expr.kind, self.parts(expr.ty)) {
            (ExprKind::Range { .. } | ExprKind::OpenRange { .. }, _) => true,
            (ExprKind::RangeIter(inner), _) => matches!(self.parts(self.under_borrow(inner.ty)), Some((Head::Range | Head::RangeFrom, _))),
            (ExprKind::Method { target, path, args, .. }, Some((Head::Iter, _))) => {
                let name = path.join(".");
                let row = ["$Iter", "["].iter().find_map(|block| crate::native::body(&format!("{block}.{name}")));
                let gives = |ty: Ty| matches!(self.parts(ty), Some((Head::Iter, _)));
                row.is_some_and(|row| !row.contains("clazy(")) && !self.through_places(&name, target) && self.starts_again(target) && args.iter().all(|arg| !gives(arg.value.ty) || self.starts_again(&arg.value))
            }
            (_, Some((Head::Iter | Head::DynIter | Head::Struct(_), _))) => false,
            _ => true,
        }
    }

    /// The type behind the borrow, or the type itself.
    fn under_borrow(&self, ty: Ty) -> Ty {
        match self.parts(ty) {
            Some((Head::Ref, parts)) => parts[0],
            _ => ty,
        }
    }

    /// Does an argument of the block have a bound that only some built-in types have (`Integer`, `Float`) or `Copy`?
    fn closed(&self, block: Ty) -> bool {
        match self.parts(block) {
            Some((Head::Param(id), _)) => self.params[id].int || self.params[id].float,
            _ => false,
        }
    }

    /// A block `$Iter<T impl Integer>` reads a borrowed number, as a borrow of a number always stands for its value (spec
    /// section 3).
    pub fn reads_number(&self, block: Ty) -> bool {
        self.closed(block)
    }

    /// The name of the block for the rows of `native.rs`: `Integer` for `$Iter<T impl Integer>`, `&T` for `$Iter<&T>`.
    pub fn line_label(&self, block: Ty) -> String {
        match self.parts(block) {
            Some((Head::Param(id), _)) if self.params[id].int => "Integer".to_string(),
            Some((Head::Param(id), _)) if self.params[id].float => "Float".to_string(),
            _ => self.describe(block).trim_matches('`').to_string(),
        }
    }

    /// Does the item have the shape that the block asks for? Gives the types of the arguments of the block.
    pub fn item_shape(&self, block: Ty, item: Ty, borrowed: bool) -> Option<std::collections::HashMap<usize, Ty>> {
        let mut known = std::collections::HashMap::new();
        let (inner, borrowed) = match self.parts(item) {
            Some((Head::Ref, parts)) if !borrowed => (parts[0], true),
            _ => (item, borrowed),
        };
        let fits = match self.parts(block) {
            Some((Head::Param(id), _)) => {
                known.insert(id, item);
                true
            }
            // A text has no `&T`: its borrow is `&str`.
            Some((Head::Ref, parts)) => borrowed && !matches!(self.kind(inner), K::Str | K::Ascii) && self.same_shape(parts[0], inner, &mut known),
            // `&T` where `T` is a `str`: a borrowed text (the items of a `Set<str>`).
            _ if borrowed => self.kind(block) == K::RefStr && self.kind(inner) == K::Str,
            _ => self.same_shape(block, inner, &mut known),
        };
        fits.then_some(known)
    }

    /// Is the argument of a line for a range: `r: R` with `R impl Span<..>`?
    pub fn takes_range(&self, ty: Ty) -> bool {
        matches!(self.parts(ty), Some((Head::Param(id), _)) if self.params[id].bound_args.iter().any(|(name, _)| name == "#Span"))
    }

    /// For each case of a joined error, the case of a bigger one that has the same class. `None` when one is missing.
    pub fn joined_place(&self, small: &UnionInfo, big: &UnionInfo) -> Option<Vec<usize>> {
        if !small.joined || !big.joined || small.cases.len() >= big.cases.len() {
            return None;
        }
        let class = |case: &CaseInfo| self.describe(case.fields[0].1);
        small.cases.iter().map(|case| big.cases.iter().position(|other| class(other) == class(case))).collect()
    }

    /// Which line a call on this value means: the first one whose `self` has the shape of the value and that takes this many
    /// arguments. Each line is its `self` and the number of its arguments.
    pub fn value_line(&self, lines: &[(Ty, usize)], value: Ty, args: usize) -> usize {
        let fits = |at: &usize| {
            let own = match self.parts(lines[*at].0) {
                Some((Head::Ref | Head::RefMut, parts)) => parts[0],
                _ => lines[*at].0,
            };
            self.same_shape(own, value, &mut std::collections::HashMap::new())
        };
        let shaped: Vec<usize> = (0..lines.len()).filter(fits).collect();
        shaped.iter().copied().find(|at| lines[*at].1 == args).or(shaped.first().copied()).unwrap_or(0)
    }

    fn same_shape(&self, block: Ty, item: Ty, known: &mut std::collections::HashMap<usize, Ty>) -> bool {
        match (self.parts(block), self.parts(item)) {
            (Some((Head::Param(id), _)), _) => *known.entry(id).or_insert(item) == item,
            // Every list is a list here: a `Vec`, an array and a borrowed list.
            (Some((Head::Vec | Head::Slice, want)), Some((Head::Vec | Head::Array(_) | Head::Slice, have))) => self.same_shape(want[0], have[0], known),
            (Some((Head::FixedMap(_), want)), Some((Head::FixedMap(_), have))) => want.iter().zip(&have).all(|(want, have)| self.same_shape(*want, *have, known)),
            (Some((want, wanted)), Some((have, parts))) => want == have && wanted.len() == parts.len() && wanted.iter().zip(&parts).all(|(want, have)| self.same_shape(*want, *have, known)),
            (None, None) => self.resolved(block) == self.resolved(item),
            _ => false,
        }
    }

    pub fn subst(&mut self, ty: Ty, map: &std::collections::HashMap<usize, Ty>) -> Ty {
        let ty = self.resolved(ty);
        let Some((head, parts)) = self.parts(ty) else { return ty };
        if let Head::Param(id) = head {
            if let Some(found) = map.get(&id) {
                return *found;
            }
        }
        let head = self.subst_size(head, map);
        if parts.is_empty() {
            return ty;
        }
        let new: Vec<Ty> = parts.iter().map(|part| self.subst(*part, map)).collect();
        if new == parts && Some(head) == self.parts(ty).map(|(old, _)| old) {
            return ty;
        }
        self.con(head, new)
    }

    /// `[T; size]` where `size` is a `const` argument that now has a value or another name.
    pub fn subst_size(&self, head: Head, map: &std::collections::HashMap<usize, Ty>) -> Head {
        let Some(n) = head.size() else { return head };
        if n < SIZE_PARAM {
            return head;
        }
        let Some(found) = map.get(&(n - SIZE_PARAM)) else { return head };
        match self.parts(*found) {
            Some((Head::ConstArg(value), _)) if value >= 0 => head.with_size(value as usize),
            Some((Head::Param(id), _)) => head.with_size(SIZE_PARAM + id),
            _ => head,
        }
    }

    /// The size in `[T; size]`: a number, or the name of a `const` argument.
    fn size_text(&self, n: usize, rust: bool) -> String {
        if n < SIZE_PARAM {
            return n.to_string();
        }
        let info = &self.params[n - SIZE_PARAM];
        if rust { self.param_rust(n - SIZE_PARAM) } else { info.name.clone() }
    }

    /// The fields of a `struct` type, with its type arguments filled in.
    pub fn struct_fields(&mut self, ty: Ty) -> Vec<(String, Ty)> {
        let Some((Head::Struct(id), args)) = self.parts(ty) else { return Vec::new() };
        let map: std::collections::HashMap<usize, Ty> = self.structs[id].params.iter().copied().zip(args).collect();
        let fields = self.structs[id].fields.clone();
        fields.into_iter().map(|(name, field)| (name, self.subst(field, &map))).collect()
    }

    /// The values of one case of a union type, with its type arguments filled in.
    pub fn case_fields(&mut self, ty: Ty, case: usize) -> Vec<(Option<String>, Ty)> {
        let Some((Head::Union(id), args)) = self.parts(ty) else { return Vec::new() };
        let map: std::collections::HashMap<usize, Ty> = self.unions[id].params.iter().copied().zip(args).collect();
        let fields = self.unions[id].cases[case].fields.clone();
        fields.into_iter().map(|(name, field)| (name, self.subst(field, &map))).collect()
    }

    /// Remembers what there is, for a check that may be undone. Snapshots are undone from the last one back.
    pub fn snapshot(&self) -> TypesBefore {
        let tables = Types {
            slots: Vec::new(),
            cons: Vec::new(),
            filled_vars: Vec::new(),
            warnings: self.warnings.clone(),
            slow: self.slow.clone(),
            no_clone: self.no_clone.clone(),
            put_away: self.put_away.clone(),
            structs: self.structs.clone(),
            unions: self.unions.clone(),
            params: self.params.clone(),
            joined_ups: self.joined_ups.clone(),
            trait_downs: self.trait_downs.clone(),
            any_lives: Default::default(),
            in_body: Default::default(),
            size_binds: self.size_binds.clone(),
            traits: self.traits.clone(),
            impls: self.impls.clone(),
            case_impls: self.case_impls.clone(),
            case_parents: self.case_parents.clone(),
            conv_targets: self.conv_targets.clone(),
            conversions: self.conversions.clone(),
            tree: self.tree.clone(),
            late: self.late.clone(),
            tables: self.tables.clone(),
            table_fills: self.table_fills.clone(),
            filled: self.filled.clone(),
            asked: Default::default(),
        };
        TypesBefore { slots: self.slots.len(), cons: self.cons.len(), filled_vars: self.filled_vars.len(), tables }
    }

    pub fn restore(&mut self, before: TypesBefore) {
        for (index, slot) in self.filled_vars.drain(before.filled_vars..).rev() {
            self.slots[index] = slot;
        }
        self.slots.truncate(before.slots);
        self.cons.truncate(before.cons);
        let mut tables = before.tables;
        tables.slots = std::mem::take(&mut self.slots);
        tables.cons = std::mem::take(&mut self.cons);
        tables.filled_vars = std::mem::take(&mut self.filled_vars);
        tables.asked = std::mem::take(&mut self.asked);
        *self = tables;
    }

    /// The variable, to be changed. What it was is remembered.
    fn slot(&mut self, index: usize) -> &mut Slot {
        self.filled_vars.push((index, self.slots[index].clone()));
        &mut self.slots[index]
    }

    pub fn new_var(&mut self, kind: Kind) -> Ty {
        self.slots.push(Slot { parent: self.slots.len(), kind, bound: None });
        Ty::Var(self.slots.len() - 1)
    }

    /// The name of a type argument in the Rust text, or the type that stands for it in a copy.
    pub fn param_rust(&self, id: usize) -> String {
        self.filled.borrow().get(&id).cloned().unwrap_or_else(|| self.params[id].rust.clone())
    }

    /// How many types with parts were made so far: `Ty::Con(0)` and on.
    pub fn con_count(&self) -> usize {
        self.cons.len()
    }

    pub fn con(&mut self, head: Head, args: Vec<Ty>) -> Ty {
        self.cons.push(Con { head, args });
        Ty::Con(self.cons.len() - 1)
    }

    fn root(&self, mut index: usize) -> usize {
        while self.slots[index].parent != index {
            index = self.slots[index].parent;
        }
        index
    }

    /// Follows decided variables. The result is a `Prim`, a `Con`, `Never` or an undecided `Var`.
    pub fn resolved(&self, ty: Ty) -> Ty {
        match ty {
            Ty::Var(index) => {
                let root = self.root(index);
                match self.slots[root].bound {
                    Some((bound, _)) => self.resolved(bound),
                    None => {
                        if self.asked.open.borrow().contains(&root) {
                            self.asked.wanted.borrow_mut().insert(root);
                        }
                        Ty::Var(root)
                    }
                }
            }
            other => other,
        }
    }

    /// The final type of a plain type: the decided one, or the default.
    pub fn prim(&self, ty: Ty) -> Prim {
        match self.resolved(ty) {
            Ty::Prim(prim) => prim,
            Ty::Var(index) => match self.slots[index].kind {
                Kind::Int => Prim::I32,
                Kind::Float | Kind::Whole => Prim::F64,
                Kind::Any => Prim::Void,
            },
            _ => Prim::Void,
        }
    }

    /// The numbers in this type that nothing decided yet get their usual type, as in a function that is checked to its end.
    pub fn settle_numbers(&mut self, ty: Ty) {
        if let Some((_, parts)) = self.parts(ty) {
            parts.into_iter().for_each(|part| self.settle_numbers(part));
        } else if matches!(self.resolved(ty), Ty::Var(_)) && !self.is_unbound_any(ty) {
            let usual = Ty::Prim(self.prim(ty));
            let _ = self.unify(ty, usual, 0);
        }
    }

    /// The head and arguments of a type with arguments.
    pub fn parts(&self, ty: Ty) -> Option<(Head, Vec<Ty>)> {
        match self.resolved(ty) {
            Ty::Con(index) => Some((self.cons[index].head, self.cons[index].args.clone())),
            _ => None,
        }
    }

    pub fn kind(&self, ty: Ty) -> K {
        match self.resolved(ty) {
            Ty::Never => K::Never,
            Ty::Con(index) => K::Con(self.cons[index].head),
            Ty::Var(index) => match self.slots[index].kind {
                Kind::Int => K::Int,
                Kind::Float | Kind::Whole => K::Float,
                Kind::Any => K::Any,
            },
            Ty::Prim(prim) => match prim {
                p if p.is_int() => K::Int,
                p if p.is_float() => K::Float,
                Prim::Bool => K::Bool,
                Prim::Char => K::Char,
                Prim::Str => K::Str,
                Prim::RefStr => K::RefStr,
                Prim::Ascii => K::Ascii,
                Prim::RefAscii => K::RefAscii,
                Prim::Achar => K::Achar,
                Prim::OutOfRange => K::OutOfRange,
                Prim::NotANumber => K::NotANumber,
                Prim::Utf8Error => K::Utf8Error,
                Prim::Ordering => K::Ordering,
                Prim::StrPos => K::StrPos,
                _ => K::Void,
            },
        }
    }

    pub fn is_unbound_any(&self, ty: Ty) -> bool {
        matches!(self.resolved(ty), Ty::Var(index) if self.slots[index].kind == Kind::Any)
    }

    /// The type and line that decided a literal's variable, if this is one.
    fn decided(&self, ty: Ty) -> Option<(Prim, usize)> {
        let Ty::Var(index) = ty else { return None };
        match self.slots[self.root(index)].bound {
            Some((Ty::Prim(prim), line)) => Some((prim, line)),
            _ => None,
        }
    }

    fn contains(&self, ty: Ty, var: usize) -> bool {
        match self.resolved(ty) {
            Ty::Var(index) => index == var,
            Ty::Con(index) => self.cons[index].args.iter().any(|arg| self.contains(*arg, var)),
            _ => false,
        }
    }

    /// Is there a type in this one that is still to be found out?
    pub fn is_open(&self, ty: Ty) -> bool {
        match self.parts(ty) {
            Some((_, parts)) => parts.iter().any(|part| self.is_open(*part)),
            None => matches!(self.resolved(ty), Ty::Var(_)),
        }
    }

    /// Is this a type whose declaration has an error, or a borrow of one?
    pub fn broken(&self, ty: Ty) -> bool {
        match self.parts(ty) {
            Some((Head::Broken, _)) => true,
            Some((Head::Ref | Head::RefMut, parts)) => self.broken(parts[0]),
            _ => false,
        }
    }

    /// Makes two types the same, or says why that cannot be. `expected` comes first.
    pub fn unify(&mut self, expected: Ty, found: Ty, line: usize) -> Result<Ty, UnifyError> {
        let (decided_a, decided_b) = (self.decided(expected), self.decided(found));
        let (a, b) = (self.resolved(expected), self.resolved(found));
        // The broken type fits everything. A type that is still to be found out becomes the broken one below.
        let open = |ty: Ty| matches!(ty, Ty::Var(v) if self.slots[v].kind == Kind::Any);
        if (self.broken(a) || self.broken(b)) && !open(a) && !open(b) {
            return Ok(a);
        }
        match (a, b) {
            (Ty::Never, other) | (other, Ty::Never) => Ok(other),
            (Ty::Prim(p), Ty::Prim(q)) if p == q => Ok(a),
            (Ty::Prim(p), Ty::Prim(q)) => match (decided_a, decided_b) {
                (Some(bound), _) => Err(UnifyError::Decided { bound, wanted: q }),
                (_, Some(bound)) => Err(UnifyError::Decided { bound, wanted: p }),
                _ => Err(UnifyError::Mismatch),
            },
            (Ty::Con(x), Ty::Con(y)) => {
                if x == y {
                    return Ok(a);
                }
                let (cx, cy) = (self.cons[x].clone(), self.cons[y].clone());
                // `fn size<const n: usize>(m: &Mat<n>)` with a `Mat<3>`.
                let constant = |this: &Self, head: Head| matches!(head, Head::ConstArg(_)) || matches!(head, Head::Param(id) if this.params[id].const_ty.is_some());
                if cx.head != cy.head && constant(self, cx.head) && constant(self, cy.head) {
                    let fits = match (cx.head, cy.head) {
                        (Head::Param(id), _) if self.params[id].call_copy => self.const_fits(id, b),
                        (_, Head::Param(id)) if self.params[id].call_copy => self.const_fits(id, a),
                        _ => false,
                    };
                    return if fits { Ok(a) } else { Err(UnifyError::Mismatch) };
                }
                if !self.heads_fit(cx.head, cy.head) || cx.args.len() != cy.args.len() {
                    return Err(UnifyError::Mismatch);
                }
                for (p, q) in cx.args.iter().zip(&cy.args) {
                    self.unify(*p, *q, line)?;
                }
                Ok(a)
            }
            (Ty::Var(v), Ty::Var(w)) => {
                if v == w {
                    return Ok(a);
                }
                let (kv, kw) = (self.slots[v].kind, self.slots[w].kind);
                match (kv, kw) {
                    (Kind::Any, _) => self.slot(v).parent = w,
                    (_, Kind::Any) => self.slot(w).parent = v,
                    // `1e3` takes the kind of the other side.
                    (Kind::Whole, _) => self.slot(v).parent = w,
                    (_, Kind::Whole) => self.slot(w).parent = v,
                    _ if kv == kw => self.slot(w).parent = v,
                    _ => return Err(UnifyError::Mismatch),
                }
                Ok(self.resolved(a))
            }
            (Ty::Var(v), other) | (other, Ty::Var(v)) => {
                let fits = match (self.slots[v].kind, other) {
                    (Kind::Int, Ty::Prim(prim)) => prim.is_int(),
                    (Kind::Float, Ty::Prim(prim)) => prim.is_float(),
                    (Kind::Whole, Ty::Prim(prim)) => prim.is_float() || prim.is_int(),
                    (Kind::Any, _) => !self.contains(other, v),
                    _ => false,
                };
                if !fits {
                    return Err(UnifyError::Mismatch);
                }
                self.slot(v).bound = Some((other, line));
                Ok(other)
            }
            // `&K` with `K` decided as `str` (or `ascii`) is the plain `&str` (or `&ascii`).
            (Ty::Con(x), Ty::Prim(prim @ (Prim::RefStr | Prim::RefAscii))) | (Ty::Prim(prim @ (Prim::RefStr | Prim::RefAscii)), Ty::Con(x)) if self.cons[x].head == Head::Ref && self.cons[x].args.len() == 1 => {
                let inner = if prim == Prim::RefStr { Prim::Str } else { Prim::Ascii };
                let arg = self.cons[x].args[0];
                self.unify(arg, Ty::Prim(inner), line)?;
                Ok(Ty::Prim(prim))
            }
            _ => Err(UnifyError::Mismatch),
        }
    }

    /// The same head, or `[T; n]` where a call decides `n` from the array it gets (`[T; 3]`).
    fn heads_fit(&mut self, a: Head, b: Head) -> bool {
        if a == b {
            return true;
        }
        let (Some(x), Some(y)) = (a.size(), b.size()) else { return false };
        if !a.like(b) {
            return false;
        }
        let (param, size) = match (x >= SIZE_PARAM, y >= SIZE_PARAM) {
            (true, false) => (x - SIZE_PARAM, y),
            (false, true) => (y - SIZE_PARAM, x),
            (true, true) if self.params[y - SIZE_PARAM].call_copy => (y - SIZE_PARAM, x),
            (true, true) => (x - SIZE_PARAM, y),
            _ => return false,
        };
        // Only the copy of `n` that a call made can take a size; the `n` inside the function is a name.
        if !self.params[param].call_copy {
            return false;
        }
        let given = if size >= SIZE_PARAM { self.con(Head::Param(size - SIZE_PARAM), Vec::new()) } else { self.con(Head::ConstArg(size as i64), Vec::new()) };
        self.const_fits(param, given)
    }

    /// The `n` that a call made takes a number, or the `const` argument of the function around. The same one each time.
    fn const_fits(&mut self, param: usize, given: Ty) -> bool {
        let made = |this: &Self, ty: Ty| matches!(this.parts(ty), Some((Head::Param(id), _)) if this.params[id].call_copy);
        let own = self.con(Head::Param(param), Vec::new());
        let (have, given) = (self.with_consts(own), self.with_consts(given));
        // The `n` of a class that is not known yet takes the other, unless that one is a new `n` itself.
        let unknown = |this: &Self, ty: Ty| matches!(this.resolved(ty), Ty::Var(_));
        if !made(self, have) && !made(self, given) && (unknown(self, have) || unknown(self, given)) {
            return self.unify(have, given, 0).is_ok();
        }
        if self.parts(have) == self.parts(given) {
            return true;
        }
        // One of the two is still open, and takes the other.
        let (open, value) = if made(self, have) { (have, given) } else { (given, have) };
        match self.parts(open) {
            Some((Head::Param(id), _)) if made(self, open) => {
                self.size_binds.insert(id, value);
                true
            }
            _ => false,
        }
    }

    /// A new `n` for the size of an array in one call, which stands for this type.
    pub fn size_for(&mut self, param: usize, ty: Ty) -> Ty {
        let mut copy = self.params[param].clone();
        copy.call_copy = true;
        self.params.push(copy);
        let made = self.params.len() - 1;
        self.size_binds.insert(made, ty);
        self.con(Head::Param(made), Vec::new())
    }

    /// The `const` argument that a call made and that nothing gave a number, if the type has one.
    pub fn open_const(&self, ty: Ty) -> Option<String> {
        let (head, parts) = self.parts(ty)?;
        let id = match head {
            Head::Param(id) => Some(id),
            _ => head.size().and_then(|size| size.checked_sub(SIZE_PARAM)),
        };
        id.filter(|id| self.params[*id].call_copy && self.params[*id].const_ty.is_some()).map(|id| self.params[id].name.clone()).or_else(|| parts.iter().find_map(|part| self.open_const(*part)))
    }

    /// A type in which the `const` arguments that a call made have what the call gave them: `Mat<n>` becomes `Mat<3>`.
    pub fn with_consts(&mut self, ty: Ty) -> Ty {
        if self.size_binds.is_empty() {
            return ty;
        }
        // One may stand for another one, of a call inside this call.
        let last = |mut ty: Ty| {
            while let Some(next) = self.parts(ty).and_then(|(head, _)| if let Head::Param(id) = head { self.size_binds.get(&id).copied() } else { None }) {
                ty = next;
            }
            ty
        };
        let given: std::collections::HashMap<usize, Ty> = self.size_binds.iter().map(|(param, ty)| (*param, last(*ty))).collect();
        self.subst(ty, &given)
    }

    // -- Showing types ---------------------------------------------------------------------------

    /// The type as the user writes it, for messages.
    pub fn type_text(&self, ty: Ty) -> String {
        match self.resolved(ty) {
            Ty::Prim(prim) => prim.name().to_string(),
            Ty::Never => "nothing".to_string(),
            Ty::Var(index) => match self.slots[index].kind {
                Kind::Int => "a whole number".to_string(),
                Kind::Float | Kind::Whole => "a decimal number".to_string(),
                Kind::Any => "a type that is not known yet".to_string(),
            },
            Ty::Con(index) => {
                let con = &self.cons[index];
                // Inside a type, a number that is not decided yet shows as its default type: `Grid<i32>`.
                let texts: Vec<String> = con
                    .args
                    .iter()
                    .map(|arg| match self.resolved(*arg) {
                        Ty::Var(slot) => match self.slots[slot].kind {
                            Kind::Int => "i32".to_string(),
                            Kind::Float | Kind::Whole => "f64".to_string(),
                            Kind::Any => "_".to_string(),
                        },
                        _ => self.type_text(*arg),
                    })
                    .collect();
                match con.head {
                    Head::Tuple if texts.is_empty() => "(,)".to_string(),
                    Head::Tuple if texts.len() == 1 => format!("({},)", texts[0]),
                    Head::Tuple => format!("({})", texts.join(", ")),
                    Head::Optional => format!("Option<{}>", texts[0]),
                    Head::Range => format!("Range<{}>", texts[0]),
                    Head::RangeFrom => format!("RangeFrom<{}>", texts[0]),
                    Head::RangeTo => format!("RangeTo<{}>", texts[0]),
                    Head::RangeFull => "RangeFull".to_string(),
                    Head::DynIter => format!("Iterator<{}>", texts[0]),
                    Head::Own => format!("$Own<{}>", texts[0]),
                    Head::Unsigned => format!("$Unsigned<{}>", texts[0]),
                    Head::Result => format!("Result<{}>", texts.join(", ")),
                    Head::Vec => format!("Vec<{}>", texts[0]),
                    Head::Array(n) => format!("[{}; {}]", texts[0], self.size_text(n, false)),
                    Head::Slice => format!("[{}]", texts[0]),
                    Head::Ref => format!("&{}", texts[0]),
                    Head::RefMut => format!("&mut {}", texts[0]),
                    // The keys are literals, so text keys are kept as `&str`; the user writes `str`.
                    Head::FixedMap(size) => {
                        let key = if texts[0] == "&str" { "str" } else { texts[0].as_str() };
                        match size {
                            Some(n) => format!("FixedMap<{key}, {}, {}>", texts[1], self.size_text(n, false)),
                            None => format!("FixedMap<{key}, {}>", texts[1]),
                        }
                    }
                    Head::Iter => format!("a lazy list of {}", texts[0]),
                    Head::Struct(id) if texts.is_empty() => self.structs[id].name.clone(),
                    Head::Struct(id) => format!("{}<{}>", self.structs[id].name, texts.join(", ")),
                    Head::Union(id) if texts.is_empty() => self.unions[id].name.clone(),
                    Head::Union(id) => format!("{}<{}>", self.unions[id].name, texts.join(", ")),
                    Head::Param(id) => self.params[id].name.clone(),
                    Head::ConstArg(n) => n.to_string(),
                    Head::Broken => BROKEN.to_string(),
                    Head::Box => format!("Box<{}>", texts.join(", ")),
                    Head::AnyClass(id) => format!("any {}{}", self.structs[id].name, if texts.is_empty() { String::new() } else { format!("<{}>", texts.join(", ")) }),
                    Head::AnyTrait(id, marked) => format!("any {}{}{}", self.traits[id].name, if marked { "!" } else { "" }, if texts.is_empty() { String::new() } else { format!("<{}>", texts.join(", ")) }),
                    Head::Fn { panics, mutable, .. } => {
                        let (ret, params) = texts.split_last().expect("a function type has a result");
                        let ret = if ret == "void" { String::new() } else { format!(" -> {ret}") };
                        let front = if mutable { "mut " } else { "" };
                        let mark = if panics { "!" } else { "" };
                        format!("{front}fn{mark}({}){ret}", params.join(", "))
                    }
                }
            }
        }
    }

    pub fn describe(&self, ty: Ty) -> String {
        match self.resolved(ty) {
            Ty::Never => "nothing (it never returns)".to_string(),
            Ty::Var(_) => self.type_text(ty),
            _ => format!("`{}`", self.type_text(ty)),
        }
    }

    /// The type as Rust writes it. Every type is written out in full.
    pub fn rust_type(&self, ty: Ty) -> String {
        self.rust_in(ty, false)
    }

    /// The Rust type inside a `trait` or a function that was written for any `T`: with a text as its `T`, a `&T` is a `&String` there.
    pub fn rust_raw(&self, ty: Ty) -> String {
        self.rust_in(ty, true)
    }

    /// Is this a borrowed text, and of which type? It is one type, or a `&T` whose `T` was found to be a text.
    pub fn lent_kind(&self, ty: Ty) -> Option<Prim> {
        match (self.resolved(ty), self.parts(ty)) {
            (Ty::Prim(Prim::RefStr), _) => Some(Prim::Str),
            (Ty::Prim(Prim::RefAscii), _) => Some(Prim::Ascii),
            (_, Some((Head::Ref, inner))) => match self.resolved(inner[0]) {
                Ty::Prim(prim @ (Prim::Str | Prim::Ascii)) => Some(prim),
                _ => None,
            },
            _ => None,
        }
    }

    /// Finds the types of `AnyLives`. A box of a type that is not in it takes only objects without a borrow, as before.
    pub fn find_any_lives(&self) {
        self.any_lives.take();
        let nodes = || (0..self.structs.len()).chain((0..self.unions.len()).map(|id| usize::MAX - id));
        loop {
            let traits = (0..self.traits.len()).filter(|id| self.impls.iter().any(|item| item.trait_rust == self.traits[*id].rust && self.may_hold(item.owner)));
            let mut families = std::collections::HashSet::new();
            for mut id in (0..self.structs.len()).filter(|id| self.node_may_hold(*id)) {
                while families.insert(id) {
                    match self.tree.parents.get(id).copied().flatten() {
                        Some(parent) => id = parent,
                        None => break,
                    }
                }
            }
            let holders = nodes().filter(|node| self.held_types(*node).into_iter().any(|ty| self.names_any_life(ty)));
            let found = AnyLives { traits: traits.collect(), families, holders: holders.collect() };
            let size = |lives: &AnyLives| lives.traits.len() + lives.families.len() + lives.holders.len();
            let done = size(&found) == size(&self.any_lives.borrow());
            self.any_lives.replace(found);
            if done {
                return;
            }
        }
    }

    /// May an object of this class or union hold a borrow, in a field, in a type argument or behind an `any` of its own?
    fn node_may_hold(&self, node: usize) -> bool {
        let params = self.structs.get(node).map_or_else(|| &self.unions[usize::MAX - node].params, |info| &info.params);
        !params.is_empty() || self.own_lifetimes(node) > 0 || self.any_lives.borrow().holders.contains(&node)
    }

    fn may_hold(&self, ty: Ty) -> bool {
        match self.parts(ty) {
            Some((Head::Struct(id), _)) => self.node_may_hold(id),
            Some((Head::Union(id), _)) => self.node_may_hold(usize::MAX - id),
            Some((Head::Ref | Head::RefMut | Head::Param(_), _)) => true,
            Some((_, parts)) => parts.iter().any(|part| self.may_hold(*part)),
            None => matches!(self.resolved(ty), Ty::Prim(Prim::RefStr | Prim::RefAscii)),
        }
    }

    /// Does the Rust text of the type, in a header, name `'y`?
    pub fn names_any_life(&self, ty: Ty) -> bool {
        let before = self.in_body.replace(false);
        let text = self.rust_type(ty);
        self.in_body.set(before);
        has_life(&text, ANY_LIFE)
    }

    /// Is there an object behind `any` in this type that the type keeps itself, also in a field of a class?
    pub fn keeps_any(&self, ty: Ty, seen: &mut Vec<usize>) -> bool {
        let mut inside = |node: usize| {
            let new = !seen.contains(&node);
            if new {
                seen.push(node);
            }
            new && self.held_types(node).into_iter().any(|field| self.keeps_any(field, seen))
        };
        match self.parts(ty) {
            Some((Head::AnyTrait(..) | Head::AnyClass(_), _)) => true,
            // Behind a borrow it is not kept: the borrow has its own lifetime.
            Some((Head::Ref | Head::RefMut, parts)) if matches!(self.parts(parts[0]), Some((Head::AnyTrait(..) | Head::AnyClass(_), _))) => false,
            Some((Head::Fn { .. }, _)) => false,
            Some((head, parts)) => {
                let own = match head {
                    Head::Struct(id) => inside(id),
                    Head::Union(id) => inside(usize::MAX - id),
                    _ => false,
                };
                own || parts.iter().any(|part| self.keeps_any(*part, seen))
            }
            None => false,
        }
    }

    /// The hidden lifetimes of a class or a union by name: one for each borrow, and `'y` for the objects behind `any`.
    pub fn life_names(&self, node: usize) -> Vec<String> {
        let count = match self.structs.get(node) {
            Some(_) => self.struct_lifetimes(node),
            None => self.own_lifetimes(node),
        };
        (0..count).map(|at| format!("'l{at}")).chain(self.any_life(node)).collect()
    }

    /// `'y`, when the class or the union has it.
    pub fn any_life(&self, node: usize) -> Option<String> {
        self.any_lives.borrow().holders.contains(&node).then(|| ANY_LIFE.to_string())
    }

    /// The hidden lifetimes where the type is used: `'_` for each borrow, and `'y`, which a body leaves to Rust.
    fn used_lives(&self, node: usize, count: usize) -> Vec<String> {
        let own = self.any_life(node).map(|name| if self.in_body.get() { "'_".to_string() } else { name });
        vec!["'_".to_string(); count].into_iter().chain(own).collect()
    }

    /// ` + 'y` after `dyn Tr_Shape`, for an object that may hold a borrow.
    fn dyn_life(&self, lent: bool) -> &'static str {
        match (lent, self.in_body.get()) {
            (false, _) => "",
            (true, true) => " + '_",
            (true, false) => " + 'y",
        }
    }

    /// The types that the writer can take apart, to make each `&String` inside into a `&str` (`Writer::relent`).
    fn opens_up(head: Head) -> bool {
        matches!(head, Head::Optional | Head::Result | Head::Tuple | Head::Vec | Head::Array(_) | Head::Iter | Head::DynIter)
    }

    /// Is there a `&T` in the declared type where the `T` of this use is a text? Rust has a `&String` there, and everything
    /// else a `&str`.
    pub fn lent_text(&self, declared: Ty, actual: Ty) -> bool {
        match (self.parts(declared), self.parts(actual)) {
            (Some((Head::Ref, inner)), _) => self.lent_kind(actual).is_some() && matches!(self.parts(inner[0]), Some((Head::Param(_), _))),
            (Some((a, mine)), Some((b, given))) if a == b && Self::opens_up(a) || matches!((a, b), (Head::Fn { .. }, Head::Fn { .. })) => mine.iter().zip(&given).any(|(mine, given)| self.lent_text(*mine, *given)),
            _ => false,
        }
    }

    /// Can Rust not turn a value of the actual type into one of the declared type? A function that gives a `&str` gives no
    /// `&String`, and one inside a list or a tuple is not wrapped.
    pub fn text_misfit(&self, declared: Ty, actual: Ty, inside: bool) -> bool {
        match (self.parts(declared), self.parts(actual)) {
            (Some((Head::Fn { owned, .. }, mine)), Some((Head::Fn { .. }, given))) => {
                let last = mine.len() - 1;
                // A plain `&T` is wrapped. An `Option<&T>` that the program hands to a kept function is not.
                let part = |at: usize| (at == last || owned && !matches!(self.parts(mine[at]), Some((Head::Ref, _)))) && self.lent_text(mine[at], given[at]);
                if inside { self.lent_text(declared, actual) } else { (0..=last).any(part) }
            }
            (Some((a, mine)), Some((b, given))) if a == b => mine.iter().zip(&given).any(|(mine, given)| self.text_misfit(*mine, *given, true)),
            _ => false,
        }
    }

    fn rust_in(&self, ty: Ty, raw: bool) -> String {
        if !raw && matches!(self.resolved(ty), Ty::Con(_)) {
            match self.lent_kind(ty) {
                Some(Prim::Str) => return "&str".to_string(),
                Some(_) => return "CARef<'_>".to_string(),
                None => {}
            }
        }
        match self.resolved(ty) {
            Ty::Prim(prim) => match prim {
                Prim::Str => "String".to_string(),
                Prim::RefStr => "&str".to_string(),
                Prim::Ascii => "CAscii".to_string(),
                Prim::RefAscii => "CARef<'_>".to_string(),
                Prim::Achar => "char".to_string(),
                Prim::OutOfRange => "COutOfRange".to_string(),
                Prim::NotANumber => "CNotANumber".to_string(),
                Prim::Utf8Error => "CUtf8Error".to_string(),
                Prim::Ordering => "std::cmp::Ordering".to_string(),
                Prim::StrPos => "CStrPos".to_string(),
                Prim::Void => "()".to_string(),
                other => other.name().to_string(),
            },
            Ty::Never => "()".to_string(),
            Ty::Var(index) => match self.slots[index].kind {
                Kind::Int => "i32".to_string(),
                Kind::Float | Kind::Whole => "f64".to_string(),
                Kind::Any => "()".to_string(),
            },
            Ty::Con(index) => {
                let con = &self.cons[index];
                // A lazy list inside a class type (`Take<P>` with `P impl Iterator<T>`) has no name: `rustc` finds it.
                let in_class = matches!(con.head, Head::Struct(_));
                let raw = raw || !Self::opens_up(con.head) && !matches!(con.head, Head::Fn { .. });
                let texts: Vec<String> = con
                    .args
                    .iter()
                    .map(|arg| if in_class && matches!(self.parts(*arg), Some((Head::Iter, _))) { "_".to_string() } else { self.rust_in(*arg, raw) })
                    .collect();
                match con.head {
                    Head::Tuple if texts.is_empty() => "CEmpty".to_string(),
                    Head::Tuple if texts.len() == 1 => format!("({},)", texts[0]),
                    Head::Tuple => format!("({})", texts.join(", ")),
                    Head::Optional => format!("Option<{}>", texts[0]),
                    Head::Range => format!("CRange<{}>", texts[0]),
                    Head::RangeFrom => format!("CRangeFrom<{}>", texts[0]),
                    Head::RangeTo => format!("CRangeTo<{}>", texts[0]),
                    Head::RangeFull => "CRangeFull".to_string(),
                    Head::DynIter => format!("Box<dyn Iterator<Item = {}>>", texts[0]),
                    Head::Own | Head::Unsigned => texts[0].clone(),
                    Head::Result => format!("Result<{}>", texts.join(", ")),
                    Head::Vec => format!("Vec<{}>", texts[0]),
                    Head::Array(n) => format!("[{}; {}]", texts[0], self.size_text(n, true)),
                    Head::Slice => format!("[{}]", texts[0]),
                    // Behind a borrow an object lives as long as the borrow: Rust reads `&dyn Tr_Shape` so.
                    Head::Ref | Head::RefMut => {
                        let front = if con.head == Head::Ref { "&" } else { "&mut " };
                        let any = matches!(self.parts(con.args[0]), Some((Head::AnyTrait(..) | Head::AnyClass(_), _)));
                        let inner = if any { texts[0].trim_end_matches(" + '_").trim_end_matches(" + 'y") } else { &texts[0] };
                        format!("{front}{inner}")
                    }
                    // Its text keys are literals (section 9), and a header has to say how long they live.
                    Head::FixedMap(Some(n)) if texts[0] == "&str" && !self.in_body.get() => format!("CFixed<&'static str, {}, {}>", texts[1], self.size_text(n, true)),
                    Head::FixedMap(Some(n)) => format!("CFixed<{}, {}, {}>", texts[0], texts[1], self.size_text(n, true)),
                    Head::FixedMap(None) => format!("dyn CFixedMap<{}, {}>", texts[0], texts[1]),
                    Head::Iter => "()".to_string(),
                    // A native class whose Rust type holds a borrow is written out: a Rust alias cannot hide the lifetime.
                    Head::Struct(id) if self.structs[id].native && crate::native::class_path(&self.structs[id].name).is_some_and(|path| path.contains("'_")) => {
                        let path = crate::native::class_path(&self.structs[id].name).expect("asked above");
                        path.replace("t_T", texts.first().map_or("()", String::as_str))
                    }
                    Head::Struct(id) => {
                        // A class that holds borrows has hidden lifetimes, written `'_` where it is used (step Db).
                        let mut all = self.used_lives(id, self.struct_lifetimes(id));
                        all.extend(texts.iter().cloned());
                        if all.is_empty() {
                            self.structs[id].rust.clone()
                        } else {
                            format!("{}<{}>", self.structs[id].rust, all.join(", "))
                        }
                    }
                    Head::Union(id) => {
                        let mut all = self.used_lives(usize::MAX - id, self.hidden_lifetimes(&Head::Union(id)));
                        all.extend(texts.iter().cloned());
                        if all.is_empty() { self.unions[id].rust.clone() } else { format!("{}<{}>", self.unions[id].rust, all.join(", ")) }
                    }
                    Head::Param(id) => self.param_rust(id),
                    Head::ConstArg(n) => n.to_string(),
                    Head::Broken => BROKEN.to_string(),
                    Head::Box => format!("Box<{}>", texts.join(", ")),
                    Head::AnyClass(id) => {
                        let mut all = self.used_lives(id, self.struct_lifetimes(id));
                        all.extend(texts.iter().cloned());
                        let life = self.dyn_life(self.any_lives.borrow().families.contains(&id));
                        if all.is_empty() { format!("dyn K{}{life}", self.structs[id].rust) } else { format!("dyn K{}<{}>{life}", self.structs[id].rust, all.join(", ")) }
                    }
                    Head::AnyTrait(id, _) => {
                        let life = self.dyn_life(self.any_lives.borrow().traits.contains(&id));
                        let args = if texts.is_empty() { String::new() } else { format!("<{}>", texts.join(", ")) };
                        format!("dyn {}{life}", for_each_life(&format!("{}{args}", self.traits[id].rust)))
                    }
                    Head::Fn { mutable, owned, lent, sent, .. } => {
                        let (ret, params) = texts.split_last().expect("a function type has a result");
                        // In a body Rust finds how long an object lives that the function gives. The same for a borrow, when
                        // no argument, or more than one, can be what it borrows from.
                        let borrows = |ty: &Ty| self.borrow_count(*ty, &mut Vec::new());
                        let found = self.in_body.get() && con.args.split_last().is_some_and(|(ret, params)| self.names_any_life(*ret) || borrows(ret) > 0 && params.iter().map(borrows).sum::<usize>() != 1);
                        // A result that comes from the one borrowed argument has a name for its lifetime, so nobody takes it for a
                        // borrow that the function holds.
                        let linked = con.args.split_last().is_some_and(|(ret, params)| borrows(ret) > 0 && params.iter().map(borrows).sum::<usize>() == 1);
                        let name = format!("'c{}", texts.iter().map(|text| text.matches("for<'c").count()).sum::<usize>());
                        let (each, params, ret) = if linked && !found {
                            (format!("for<{name}> "), params.iter().map(|param| with_lifetime(param, &name)).collect(), with_lifetime(ret, &name))
                        } else {
                            (String::new(), params.to_vec(), ret.clone())
                        };
                        let ret = if ret == "()" { String::new() } else if found { " -> _".to_string() } else { format!(" -> {ret}") };
                        if owned {
                            let held = if lent { " + '_" } else if sent { if mutable { " + Send" } else { " + Send + Sync" } } else { "" };
                            // A kept function that does not change what it holds is an `Rc`, so a class that holds one
                            // can be cloned (a `Heap` written in C*). One that changes its own copy cannot be shared.
                            if mutable {
                                return format!("Box<dyn {each}FnMut({}){ret}{held}>", params.join(", "));
                            }
                            return format!("{}<dyn {each}Fn({}){ret}{held}>", if sent { "std::sync::Arc" } else { "std::rc::Rc" }, params.join(", "));
                        }
                        let (kind, call) = if mutable { ("&mut dyn", "FnMut") } else { ("&dyn", "Fn") };
                        format!("{kind} {each}{call}({}){ret}", params.join(", "))
                    }
                }
            }
        }
    }
}

/// The Rust type with this lifetime in every borrow of it that has none yet. The arguments of a `Fn(&str)` stay as they are.
pub fn with_lifetime(text: &str, life: &str) -> String {
    let text = text.replace("'_", life);
    let chars: Vec<char> = text.chars().collect();
    let mut out = String::new();
    let mut inside_fn = 0usize;
    for (at, c) in chars.iter().enumerate() {
        match c {
            '(' if inside_fn > 0 || out.ends_with("Fn") || out.ends_with("FnMut") => inside_fn += 1,
            ')' if inside_fn > 0 => inside_fn -= 1,
            _ => {}
        }
        out.push(*c);
        if *c == '&' && inside_fn == 0 && chars.get(at + 1) != Some(&'\'') {
            out.push_str(&format!("{life} "));
        }
    }
    out
}

/// Is the lifetime `life` in this Rust text? `'y` is not in `'yes`.
pub fn has_life(text: &str, life: &str) -> bool {
    text.split(life).skip(1).any(|rest| !rest.starts_with(|c: char| c.is_alphanumeric() || c == '_'))
}

/// `Tr_Eats<&str>` as a bound or behind `dyn` is `for<'t0> Tr_Eats<&'t0 str>`: the type takes a text however long it lives (Plan D9).
pub fn for_each_life(bound: &str) -> String {
    let mut out = String::new();
    let mut names = Vec::new();
    // An `any` inside has its own names already.
    let taken = bound.matches("'t").count();
    let chars: Vec<char> = bound.chars().collect();
    // The arguments of `Fn(&T)` have lifetimes of their own.
    let mut inside_fn = 0usize;
    for (at, c) in chars.iter().enumerate() {
        match c {
            '(' if inside_fn > 0 || out.ends_with("Fn") || out.ends_with("FnMut") => inside_fn += 1,
            ')' if inside_fn > 0 => inside_fn -= 1,
            _ => {}
        }
        let next = chars.get(at + 1);
        if inside_fn == 0 && *c == '&' && next != Some(&'\'') {
            names.push(format!("'t{}", taken + names.len()));
            out.push_str(&format!("&{} ", names[names.len() - 1]));
        } else if inside_fn == 0 && *c == '_' && out.ends_with('\'') {
            names.push(format!("'t{}", taken + names.len()));
            out.pop();
            out.push_str(&names[names.len() - 1]);
        } else {
            out.push(*c);
        }
    }
    if names.is_empty() { out } else { format!("for<{}> {out}", names.join(", ")) }
}
