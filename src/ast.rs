//! The tree the parser builds. Every node remembers its line.
//! The checker fills in the `ty` fields, and the writer reads them.

/// A type that is fully known.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Prim {
    I8, I16, I32, I64, Isize,
    U8, U16, U32, U64, Usize,
    F32, F64,
    Bool, Char,
    /// `str`: owned text.
    Str,
    /// `&str`: borrowed text.
    RefStr,
    /// `ascii`: owned text of one byte per letter.
    Ascii,
    /// `&ascii`: borrowed text of one byte per letter.
    RefAscii,
    /// `achar`: one ascii letter.
    Achar,
    /// The error of `cast<T>(x)`. Built in until classes exist (slice 4).
    OutOfRange,
    /// The error of `cast<T>(text)`. Built in until classes exist (slice 4).
    NotANumber,
    /// The error of `cast<str>(bytes)`: the position of the first bad byte (`valid_up_to`).
    Utf8Error,
    /// The error of `read`: `Ended` or `WrongValue(text)`. Built in until unions exist.
    /// What `a.compare(b)` gives: `Less`, `Equal` or `Greater`. Built in until unions exist.
    Ordering,
    /// A position in a `str` (section 10): a byte offset that knows its text.
    StrPos,
    Void,
}

impl Prim {
    pub fn from_name(name: &str) -> Option<Prim> {
        Some(match name {
            "i8" => Prim::I8, "i16" => Prim::I16, "i32" => Prim::I32, "i64" => Prim::I64,
            "isize" => Prim::Isize, "u8" => Prim::U8, "u16" => Prim::U16, "u32" => Prim::U32,
            "u64" => Prim::U64, "usize" => Prim::Usize, "f32" => Prim::F32, "f64" => Prim::F64,
            "bool" => Prim::Bool, "char" => Prim::Char, "str" => Prim::Str, "void" => Prim::Void,
            "achar" => Prim::Achar,
            "OutOfRange" => Prim::OutOfRange,
            "NotANumber" => Prim::NotANumber,
            "Utf8Error" => Prim::Utf8Error,
            "Ordering" => Prim::Ordering,
            "StrPos" => Prim::StrPos,
            _ => return None,
        })
    }

    pub fn name(self) -> &'static str {
        match self {
            Prim::I8 => "i8", Prim::I16 => "i16", Prim::I32 => "i32", Prim::I64 => "i64",
            Prim::Isize => "isize", Prim::U8 => "u8", Prim::U16 => "u16", Prim::U32 => "u32",
            Prim::U64 => "u64", Prim::Usize => "usize", Prim::F32 => "f32", Prim::F64 => "f64",
            Prim::Bool => "bool", Prim::Char => "char", Prim::Str => "str", Prim::RefStr => "&str",
            Prim::Ascii => "ascii", Prim::RefAscii => "&ascii", Prim::Achar => "achar", Prim::Void => "void",
            Prim::OutOfRange => "OutOfRange", Prim::Ordering => "Ordering", Prim::StrPos => "StrPos", Prim::NotANumber => "NotANumber", Prim::Utf8Error => "Utf8Error",
        }
    }

    pub fn is_int(self) -> bool {
        use Prim::*;
        matches!(self, I8 | I16 | I32 | I64 | Isize | U8 | U16 | U32 | U64 | Usize)
    }

    pub fn is_float(self) -> bool {
        matches!(self, Prim::F32 | Prim::F64)
    }

    pub fn is_unsigned(self) -> bool {
        use Prim::*;
        matches!(self, U8 | U16 | U32 | U64 | Usize)
    }

    /// The width in bits. `usize` and `isize` count as 64.
    pub fn bits(self) -> u32 {
        use Prim::*;
        match self {
            I8 | U8 => 8,
            I16 | U16 => 16,
            I32 | U32 | F32 => 32,
            _ => 64,
        }
    }

    /// The smallest and largest value of a whole number type.
    pub fn range(self) -> (i128, i128) {
        let bits = self.bits();
        if self.is_unsigned() {
            (0, (1i128 << bits) - 1)
        } else {
            (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)
        }
    }
}

/// The type of an expression while checking. A `Var` is a literal whose type is not decided yet.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Ty {
    Prim(Prim),
    Var(usize),
    /// A type with arguments, such as `Option<i32>`. The number points into the table of `Types`.
    Con(usize),
    /// The type of `return`, `break` and `continue`. It fits everywhere.
    Never,
}

/// A type as the user wrote it: `i32`, `&str`, `Option<i32>` or `(i32, bool)`.
/// A tuple has the name `(`, and its parts are the `args`.
#[derive(Debug, Clone)]
pub struct TypeName {
    pub name: String,
    pub borrowed: bool,
    /// `&mut`, when `borrowed`.
    pub mutable: bool,
    pub args: Vec<TypeName>,
    /// For `[T; N]`, the size N. A `[T]` has none.
    pub size: Option<usize>,
    pub line: usize,
}

/// Which declaration this is. Two of them can stand on one line, so the line does not tell them apart. A copy of a declaration keeps
/// it: a copy means the same one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct DeclId(usize);

impl DeclId {
    /// One that no other declaration has.
    pub fn fresh() -> DeclId {
        static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(1);
        DeclId(NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
    }
}

#[derive(Debug)]
pub struct Program {
    pub consts: Vec<Const>,
    pub functions: Vec<Function>,
    /// Every `cat` of the program, by its full path such as `game.enemies` (section 4, "Scopes").
    pub cats: Vec<Cat>,
    /// `syn alias = real;` and `import a.b;`, in the order they are written (section 4, "Aliases").
    pub aliases: Vec<Alias>,
    /// Functions whose text had a syntax error, by full path. Calls of them make no new errors (step 3b).
    pub broken: Vec<String>,
    /// `struct Point { x: i32; y: i32; }` (section 5).
    pub structs: Vec<StructDecl>,
    /// `union Command { ... }` and `enum Direction { ... }` (section 7).
    pub unions: Vec<UnionDecl>,
    /// `trait Drawable { ... }` and `i32 impl Drawable { ... }` (section 6).
    pub traits: Vec<TraitDecl>,
    /// The folder of the C* file, for `file.embed` (LB13b). `main.rs` sets it.
    pub folder: std::path::PathBuf,
    pub impls: Vec<ImplBlock>,
    /// `native type Vec<T>;` in std text: the name of a type that the compiler makes, and how many type arguments it takes.
    pub native_types: Vec<(String, usize)>,
    /// `Stack<T impl Drawable> impl Drawable { ... }`: the traits that a class has under a condition (section 6).
    pub cond_impls: Vec<CondImpl>,
    /// The place where each dotted function (`fn sort.quick`) and its default is written. Without `pub` it is private to that place.
    pub written_in: std::collections::HashMap<String, Vec<String>>,
    /// The full names of the `trust fn`s of classes (section 5, "Algebra": `trust fn invertible?`).
    pub trust_fns: Vec<String>,
    /// `syn sorted = sort~;` in a class or a block (`src/twins.rs`).
    pub member_syns: Vec<MemberSyn>,
    /// `const assert(cond, text);` in a class (section 6).
    pub const_asserts: Vec<ConstAssert>,
    /// The type arguments written after a trait name in a list: `impl Holder<i32>` is kept under the name `Holder<i32>`.
    pub trait_args: std::collections::HashMap<String, Vec<TypeName>>,
    /// The constants that a helper program computes (`helper.rs`).
    pub plan: crate::helper::Plan,
    /// The sizes that are longer than a name or a number, by their text: the `(K * 2 - 1)` of `[i32; K * 2 - 1]`.
    pub sizes: std::collections::HashMap<String, Expr>,
    /// Every `#[...]` (section 8, "Labels").
    pub labels: Vec<Label>,
}

/// `const assert(prime?(p), f"{p} is not a prime");` in the class `class`.
#[derive(Debug, Clone)]
pub struct ConstAssert {
    pub class: String,
    pub cond: Expr,
    pub msg: Option<Expr>,
    pub line: usize,
    pub id: DeclId,
}

/// A `union`, or an `enum`, which is a union whose cases hold nothing (section 7).
#[derive(Debug, Clone)]
pub struct UnionDecl {
    /// The full path, such as `game.Command`.
    pub name: String,
    pub cases: Vec<CaseDecl>,
    pub line: usize,
    pub scope: Vec<String>,
    pub public: bool,
    pub is_enum: bool,
    /// `union Maybe<T>` (step Gb).
    pub generics: Vec<Generic>,
    /// `fn ^ => Done;`: the good case, with its line (step C18). More than one is an error.
    pub good: Vec<(String, usize)>,
}

/// One case: `Hit(target: usize, damage: i32)`, `Heal(i32)`, `Enrage`, or `Missing = 404` in an `enum`.
#[derive(Debug, Clone)]
pub struct CaseDecl {
    pub name: String,
    pub fields: Vec<(Option<String>, TypeName)>,
    pub value: Option<Expr>,
    pub line: usize,
}

/// A `struct`: only its data (section 5).
#[derive(Debug, Clone)]
pub struct StructDecl {
    /// The full path, such as `game.Point`.
    pub name: String,
    pub fields: Vec<FieldDecl>,
    pub line: usize,
    pub scope: Vec<String>,
    pub public: bool,
    /// A `class`: its fields are private unless marked, and nothing comes by itself (section 5).
    pub class: bool,
    /// A `struct` with functions or traits: a class whose parts everybody sees, and that gets `==`, `<`, `clone`, `as<str>` and
    /// copying by itself where its fields allow it.
    pub data: bool,
    /// The traits in the header, as written, each with its `!`: `class File impl Loader!` (section 6).
    pub traits: Vec<(String, bool)>,
    /// `class Stack<T>` (step Gb).
    pub generics: Vec<Generic>,
    /// `open class`: it may have children (section 5, "Inheritance").
    pub open: bool,
    /// `class Boss inher Entity`: the parent as written, with its line.
    pub parent: Option<(String, usize)>,
    /// `class IntBox inher Box2<i32>`: the type arguments of the parent.
    pub parent_args: Vec<TypeName>,
    /// `native class`: a type with signatures and no bodies; Rust supplies it (docs/native_plan.md, N2c).
    pub native: bool,
}

/// `x: i32 = 0;` in a `struct`.
#[derive(Debug, Clone)]
pub struct FieldDecl {
    pub name: String,
    pub ty: TypeName,
    /// The value it gets when it is left out.
    pub default: Option<Expr>,
    pub line: usize,
    /// Always true in a `struct`; in a `class` only with `pub`.
    pub public: bool,
    /// `prot`: also seen inside a child anywhere (section 5, "Privacy").
    pub prot: bool,
}

/// `x: 1` in `Point { x: 1, y: 2 }`.
#[derive(Debug, Clone)]
pub struct FieldInit {
    pub name: String,
    pub value: Expr,
    pub line: usize,
}

/// A part of a `struct` reached by its name, `p.x`, is kept as a tuple part with this added to its position, so
/// every rule for `p.0` holds for it too. A user's own `p.0` on a `struct` stays an error.
pub const STRUCT_FIELD: usize = 1 << 20;

/// What an alias names: a path such as `geometry.shapes`, or a type such as `(i32, i32)`.
#[derive(Debug, Clone)]
pub enum AliasTarget {
    Path(Vec<String>),
    Type(TypeName),
}

/// `syn alias = real;`, or an `import`, which is an alias with the last part of the path as its name.
#[derive(Debug, Clone)]
pub struct Alias {
    pub target: AliasTarget,
    /// The new name; nothing for `import a.b.*;`, which brings every member.
    pub name: Option<String>,
    pub line: usize,
    /// The `cat` where it is written, and if it is `pub` (an `import` never is).
    pub scope: Vec<String>,
    pub public: bool,
    /// `prot`, in a class.
    pub prot: bool,
    /// The names between `<` and `>` of `syn Names<T> = Map<str, T>;`.
    pub params: Vec<String>,
}

/// A scope made by `cat`. A `cat` that is opened again later has one entry for each time.
#[derive(Debug, Clone)]
pub struct Cat {
    pub path: String,
    pub public: bool,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct Const {
    /// The full path, such as `game.LIMIT`. A global constant has no dot.
    pub name: String,
    pub ty: Option<TypeName>,
    pub value: Expr,
    pub line: usize,
    /// The `cat` it is in, and if it has `pub` (section 5, "Privacy").
    pub scope: Vec<String>,
    pub public: bool,
    /// `prot`, in a class.
    pub prot: bool,
}

#[derive(Debug, Clone)]
pub struct Param {
    pub name: String,
    pub ty: TypeName,
    pub line: usize,
    /// `port: i32 = 80`: the value when the caller leaves the argument out (section 3).
    pub default: Option<Expr>,
    /// `@value: i32`: the argument can go before the dot at the call (section 3, "Calling with a dot").
    pub dot: bool,
    /// `numbers: i32...`: takes every argument from here on. `ty` is what the function gets: a `&[i32]`, or an array when the count
    /// is known, `i32...3` (section 3).
    pub many: bool,
    /// The type the checker found for `ty`.
    pub resolved: Ty,
}

#[derive(Debug, Clone)]
pub struct Function {
    /// With its `?` if it has one, and without its `!`.
    pub name: String,
    /// True when the name had a `!`: the function can panic.
    pub panics: bool,
    pub params: Vec<Param>,
    pub ret: Option<TypeName>,
    pub body: Block,
    pub line: usize,
    pub id: DeclId,
    /// The type the checker found for `ret`.
    pub ret_ty: Ty,
    /// A `test fn`: only `cstar test` runs it, and nobody can call it.
    pub test: bool,
    /// The name of this version among the functions with the same name: `area`, then `area#1`, `area#2`
    /// (section 3, "Overloading"). The checker sets it; calls are changed to it.
    pub key: String,
    /// The `cat` it is in, and if it has `pub` (sections 4 and 5). Then `name` is the full path, `game.spawn`.
    pub scope: Vec<String>,
    pub public: bool,
    /// `fn Boss(name: str) => default;`: a constructor whose body the checker writes (section 5).
    pub default_body: bool,
    /// `fn Circle => default;`: the free constructor. It takes every field (`classes::free_constructors`).
    pub all_fields: bool,
    /// `fn draw(&self);` in a trait: a method each class must write (section 6).
    pub no_body: bool,
    /// `const fn`: it may run while compiling (section 6).
    pub constant: bool,
    /// `var PRIMES = sieve(100);` outside every function (section 2, "Globals"): its value is the body, and `ret` is its type.
    pub global: bool,
    /// The work of a `memo fn` (`memo.rs`): the function that looks the answer up first.
    pub memo: Option<String>,
    /// It stands below a `trust;`, and its body is not written out: a global, or a constructor with `=> default`.
    pub trusted: bool,
    /// `native fn f(a: i32) -> i32;`: Rust supplies the body, from `native.rs`. Only std may write it (P7).
    pub native: bool,
    /// `fn show => Loud.show;`: the body of the trait `Loud` is taken (section 6).
    pub chooses: Option<String>,
    /// `fn show<T impl Drawable>`: the type arguments with their bounds, and `&impl A` as one more (section 6).
    pub generics: Vec<Generic>,
    /// The place in `Types::params` of each type argument. The checker sets it.
    pub generic_ids: Vec<usize>,
    /// A copy for known types: what each type argument is there (`checker/copies.rs`).
    pub fills: Vec<(usize, Ty)>,
    /// The type arguments among them that Rust has as a `&String`: a `&T` in the function that calls this copy, with a text as `T`.
    pub raw_fills: Vec<usize>,
    /// `prot fn`: also seen inside a child anywhere (section 5, "Privacy").
    pub prot: bool,
    /// `open fn`: a child may replace it. `over fn`: it replaces a parent's (step Ib).
    pub open: bool,
    pub over: bool,
    /// A version of a parent's method that the checker gave to a child, because the child has one more: it calls `super`.
    pub passes_on: bool,
    /// `fn next(&mut self) -> Option<&T> from .history`: the fields the result borrows from (step Dc4).
    pub from: Vec<String>,
    /// `fn add(&mut self, word: &str from .words)`: an argument that is kept in a field, as (argument, field) (section 13).
    pub arg_from: Vec<(String, String)>,
    /// A block `Matrix<T impl Ring, const size: usize> impl Sub { ... }` (step N6): the type arguments with the bounds that
    /// only this function asks for, in the order of the class. Empty for every other function.
    pub cond: Vec<Generic>,
    /// The block with a trait that it stands in: a type can have more than one, each for other type arguments.
    pub block: DeclId,
    /// `label level(n: i32);`: a label, kept as a function that never runs (`checker/labels.rs`).
    pub label: bool,
    /// The labels that stand on it, by their place in `Program::labels`.
    pub labels: Vec<usize>,
}

/// `#[level(3)]`: one label where it is used (section 8, "Labels").
#[derive(Debug, Clone)]
pub struct Label {
    /// The label as a call: `level(3)`.
    pub call: Expr,
    /// The `cat` it stands in.
    pub scope: Vec<String>,
    /// The lines it covers: from its own line to the end of what stands below it.
    pub line: usize,
    pub last: usize,
    /// `#[...];`: everything below, to the end of the scope.
    pub rest: bool,
    /// The full name of the class, union or enum that it stands on.
    pub on: Option<String>,
}

impl Param {
    /// A name with nothing else yet.
    pub fn plain(name: &str, line: usize) -> Param {
        let ty = TypeName { name: "void".to_string(), borrowed: false, mutable: false, args: Vec::new(), size: None, line };
        Param { name: name.to_string(), ty, line, default: None, dot: false, many: false, resolved: Ty::Prim(Prim::Void) }
    }
}

impl Function {
    /// The `cat var` of the class that the property of this `get` or `set` stands in: `stats` for `$get$stats.age`.
    pub fn group(&self) -> Option<&str> {
        let short = self.name.rsplit('.').next().unwrap_or_default();
        let name = ["$get$", "$set$", "$in$"].iter().find_map(|mark| short.strip_prefix(mark))?;
        name.rsplit_once(crate::own::GROUP).map(|(group, _)| group)
    }

    /// Where the names of the body are looked up: the scope of the function, and the `cat var` that its property stands in.
    pub fn body_scope(&self) -> Vec<String> {
        let mut scope = self.scope.clone();
        scope.extend(self.group().into_iter().flat_map(|group| group.split(crate::own::GROUP)).map(str::to_string));
        scope
    }

    /// A function with nothing in it yet.
    pub fn empty() -> Function {
        Function {
            name: String::new(), panics: false, params: Vec::new(), ret: None, body: Block { stmts: Vec::new(), tail: None, line: 0, level: None }, line: 0, id: DeclId::fresh(), ret_ty: Ty::Prim(Prim::Void), test: false,
            key: String::new(), scope: Vec::new(), public: false, default_body: false, all_fields: false, no_body: false, constant: false, global: false, trusted: false, memo: None, native: false, chooses: None,
            generics: Vec::new(), generic_ids: Vec::new(), fills: Vec::new(), raw_fills: Vec::new(), prot: false, open: false, over: false, passes_on: false, from: Vec::new(), arg_from: Vec::new(), cond: Vec::new(), block: DeclId::default(), label: false, labels: Vec::new(),
        }
    }
}

/// `syn sorted = sort~;`: a second name for a method of the type `scope`.
#[derive(Debug, Clone)]
pub struct MemberSyn {
    pub scope: Vec<String>,
    pub real: String,
    pub alias: String,
    pub line: usize,
    pub public: bool,
    pub prot: bool,
}

/// The header of a block for a class that names traits: the class has them when its type arguments fit the bounds.
#[derive(Debug, Clone)]
pub struct CondImpl {
    pub class: String,
    pub scope: Vec<String>,
    pub generics: Vec<Generic>,
    pub traits: Vec<(String, bool)>,
    pub line: usize,
    pub id: DeclId,
    /// The block wrote no function. Then an error of its header is reported here, and not on a function.
    pub empty: bool,
    /// The functions that the block wrote, by their full names.
    pub functions: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct Generic {
    pub name: String,
    pub bounds: Vec<(String, bool)>,
    pub line: usize,
    /// `const n: i64`: the type of the number.
    pub const_ty: Option<String>,
    /// `Option<i32> impl Named` and `(i32, str) impl Named`: the block is for this one type, and nothing is new here.
    pub is: Option<TypeName>,
}

/// A trait (section 6). Its functions are only patterns: each type that takes the trait gets a copy of the
/// ones with a body, with `Self` filled in.
#[derive(Debug, Clone)]
pub struct TraitDecl {
    /// The full path, such as `game.Drawable`.
    pub name: String,
    /// The traits it builds on, as written: `trait Shape impl Drawable`.
    pub parents: Vec<String>,
    pub functions: Vec<Function>,
    pub line: usize,
    pub id: DeclId,
    pub scope: Vec<String>,
    pub public: bool,
    /// `syn AddMonoid = impl Add, Zero;`: a name for a list of traits, with no functions of its own (section 5, "Algebra").
    pub structure: bool,
    /// The names in `trait Holder<T, U>`.
    pub params: Vec<String>,
    /// `syn Euclidean = impl Domain, Rem!;`: the parents that were written with a `!` (section 6, "A trait with `!`").
    pub marked_parents: Vec<String>,
    /// `syn VecSpace<F> = impl Module<F impl Field>;`: what a structure asks of its type arguments: the name, the trait, its `!`.
    pub param_bounds: Vec<(String, String, bool)>,
    /// `native trait Copy { }` in std text: Rust supplies the trait, and says which built-in types have it (`src/native.rs`).
    pub native: bool,
}

/// `i32 impl Drawable { ... }`: a trait added to a type that exists (section 6). Its functions are in
/// `Program::functions`, with the type's name as their `cat`.
#[derive(Debug, Clone)]
pub struct ImplBlock {
    pub ty: String,
    pub trait_name: String,
    pub marked: bool,
    /// The full names of its functions, such as `i32.draw`.
    pub functions: Vec<String>,
    pub line: usize,
    pub id: DeclId,
    pub scope: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    /// The last expression, when it has no `;`. It is the block's value.
    pub tail: Option<Box<Expr>>,
    pub line: usize,
    /// The level of the names that an `import` in this block brings, when it has one (`Parser::block_import`).
    pub level: Option<String>,
}

#[derive(Debug, Clone)]
pub enum Stmt {
    /// `constant`: `const N = 5;` inside a function. Each use is written as its value, so Rust gets no variable.
    Let { mutable: bool, constant: bool, name: String, ty: Option<TypeName>, init: Expr, line: usize, var_ty: Ty },
    /// `var (a, b) = pair;` or `var Some(x) = e else { ... };`
    LetPat { pat: Pattern, init: Expr, otherwise: Option<Block>, line: usize },
    /// `must_be_void` is true for `if`, `for` and the like with no `;`.
    Expr { expr: Expr, must_be_void: bool },
}

/// A lazy list in a variable. What `map` and `take` made of it goes with it, so `rev` and `find.binary` ask the same as before.
#[derive(Debug)]
pub struct KeptLoop {
    /// What `Types::walks_back` said of the value.
    pub back: (bool, bool, bool),
    /// It gives the item at any position (`Types::by_position`).
    pub places: bool,
    /// Something asks for its items by position, so the variable holds a `CWalk` of the runtime.
    pub walked: std::cell::Cell<bool>,
    /// How it was made (`Types::loop_shape`): Rust gives each way a type of its own.
    pub shape: String,
    /// The variables that it was made from.
    pub from: std::cell::RefCell<Vec<std::rc::Rc<KeptLoop>>>,
}

impl KeptLoop {
    /// From now on the variable holds its items by position, and so do those that it was made from.
    pub fn walk(&self) {
        if !self.walked.replace(true) {
            self.from.borrow().iter().for_each(|other| other.walk());
        }
    }
}

#[derive(Debug, Clone)]
pub struct Expr {
    pub kind: ExprKind,
    pub line: usize,
    pub ty: Ty,
    /// Checked for good: its type is `ty`, and a later check gives that at once (`checker/once.rs`).
    pub kept: bool,
    /// The line of std that the checker chose for this call of a method, by its key (`$Iter.max#1`). The writer puts its Rust here.
    pub line_key: Option<std::rc::Rc<str>>,
    /// On the name of a variable with a lazy list, and on the value that its `var` line gives it: what is known of that list.
    pub kept_loop: Option<std::rc::Rc<KeptLoop>>,
}

impl Expr {
    /// Is there a pattern in this row of `&&`?
    pub fn has_pattern(&self) -> bool {
        match &self.kind {
            ExprKind::PatCond { .. } => true,
            ExprKind::Binary(BinOp::And, left, right) => left.has_pattern() || right.has_pattern(),
            _ => false,
        }
    }

    pub fn new(kind: ExprKind, line: usize) -> Expr {
        Expr::typed(kind, line, Ty::Prim(Prim::Void))
    }

    pub fn typed(kind: ExprKind, line: usize, ty: Ty) -> Expr {
        Expr { kind, line, ty, kept: false, line_key: None, kept_loop: None }
    }
}

#[derive(Debug, Clone)]
pub struct Pattern {
    pub kind: PatKind,
    pub line: usize,
    pub ty: Ty,
}

impl Pattern {
    /// The names that the pattern makes.
    pub fn names(&self, names: &mut Vec<String>) {
        match &self.kind {
            PatKind::Bind { name, .. } | PatKind::Down { name, .. } => names.push(name.clone()),
            PatKind::Some(inner) | PatKind::Ok(inner) | PatKind::Err(inner) | PatKind::Repeat { item: inner, .. } => inner.names(names),
            PatKind::Tuple(items) | PatKind::Or(items) | PatKind::List { items, .. } | PatKind::Case { items, .. } => {
                for item in items {
                    item.names(names);
                }
            }
            PatKind::Rest(Some(name)) => names.push(name.clone()),
            PatKind::FStr { parts, .. } => names.extend(parts.iter().map(|part| part.name.clone())),
            _ => {}
        }
    }
}

#[derive(Debug, Clone)]
pub enum PatKind {
    /// `else` in a `match`: everything.
    Else,
    /// `var x`, or a plain name where names bind (`if var`, `var (a, b)`).
    /// `ty` is the type that is written on the name, as in `Ok(var n: i32)`.
    Bind { name: String, mutable: bool, ty: Option<Box<TypeName>> },
    /// A number, letter or `bool` that must be equal.
    Lit(Box<Expr>),
    Range { from: Box<Expr>, to: Box<Expr>, inclusive: bool, after: bool },
    /// A plain name in a `match` arm: the value must equal what it holds. The checker makes an `Equal` or a `Lit` of it.
    Same(String),
    /// The value gets this name, as this kind of borrow, and the test must be true (`checker/same.rs`).
    Equal(String, Ty, Box<Expr>),
    Some(Box<Pattern>),
    None,
    /// The nothing inside `Ok()` as a pattern.
    Nothing,
    Ok(Box<Pattern>),
    Err(Box<Pattern>),
    Tuple(Vec<Pattern>),
    Or(Vec<Pattern>),
    /// `f"let {var name} = {var rest}"`: the fixed texts (one more than the parts), and each part's name and type.
    /// `ascii` is true for `af"..."`, which takes apart only an `ascii`.
    FStr { texts: Vec<String>, parts: Vec<FPatPart>, ascii: bool },
    /// `Vec[a, b]`, `[a, rest...]` or `&[a, rest..., z]`. At most one item is a `Rest`.
    List { kind: ListPat, items: Vec<Pattern> },
    /// `Vec[0; N]`: this many times the same item. The checker makes it a `List` when it knows the count.
    Repeat { kind: ListPat, item: Box<Pattern>, count: Box<Expr> },
    /// `rest...` inside a list pattern: everything that is left, as a slice. `None` for `_...`.
    Rest(Option<String>),
    /// `Hit(target, var damage)` or `Command.Enrage`: a case of a union (section 7). The checker fills in
    /// `union` and `case`. A bare `Enrage` is read as `Same` and becomes this one when it names a case.
    Case { path: String, items: Vec<Pattern>, union: usize, case: usize },
    /// `var boss: &Boss`: matches when the object behind `any` is of that class (step Ab). The checker fills in
    /// `class`, the class of the value `root`, and `how`.
    Down { name: String, mutable: bool, ty: TypeName, class: usize, root: usize, how: DownHow },
}

/// How a pattern with a type goes down (step Ab).
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum DownHow {
    Ref,
    RefMut,
    Box,
    /// The same, to `any` of the class: the class or a child.
    RefAny,
    RefMutAny,
    BoxAny,
    /// `Err(e: A | B)` on `A | B | C`: the value of one case, put in the smaller joined error. `class` is that union.
    Joined,
}

impl Pattern {
    /// Is there a name for some of the joined errors in it?
    pub fn joins(&self) -> bool {
        match &self.kind {
            PatKind::Down { how, .. } => *how == DownHow::Joined,
            PatKind::Some(inner) | PatKind::Ok(inner) | PatKind::Err(inner) => inner.joins(),
            PatKind::Tuple(items) | PatKind::Or(items) | PatKind::List { items, .. } | PatKind::Case { items, .. } => items.iter().any(Pattern::joins),
            _ => false,
        }
    }
}

/// How a spread is looped over in Rust.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum SpreadHow {
    /// `f(xs...)` where `xs` is a `[T; n]` and `n` is a `const` argument: the array goes into a `T...` as it is.
    Whole,
    Unknown,
    /// `nums...`: used up.
    Owned,
    /// `&nums...`: read; items that can be copied are copied, text gives `&str`.
    Borrowed { copy: bool, text: bool },
    /// A range or a lazy list.
    Lazy,
    /// The borrowed items of a class with a `cat fn iter`, that can be copied: `&set...`.
    Copied,
    /// A text, as its letters (spec issue 39): `char`s, or `achar`s for `ascii`.
    Letters { ascii: bool },
    /// An array or a tuple of this size, inside a plain `[...]`.
    Fixed { size: usize, tuple: bool, borrowed: bool },
}

#[derive(Debug, Clone)]
pub struct FPatPart {
    pub name: String,
    /// `{var count: i32}`: the part must fit a `cast<i32>`.
    pub ty: Option<String>,
    /// `{target}` in a `match`: the part must be the text of the variable `target`.
    pub compare: bool,
}

#[derive(Debug, Clone)]
pub enum ListPat {
    /// `Deck[first, rest...]`: a class that wrote `fn as<&[T]>`. The checker makes it a slice.
    Class(String),
    /// The same inside another pattern: the name that holds the object, its class, and the call on it that gives the slice.
    Seen(String, Ty, Box<Expr>),
    Vec,
    Array,
    Slice,
}

impl Pattern {
    /// Can the whole value be looked at as a slice for these patterns? Not when one of them is a name or a value beside the lists: that one
    /// needs the value as it is, and each list then gets a place of its own, as inside a tuple.
    pub fn all_lists(pats: &[&Pattern]) -> bool {
        let slice = |pat: &Pattern| matches!(&pat.kind, PatKind::List { kind, .. } | PatKind::Repeat { kind, .. } if !matches!(kind, ListPat::Seen(..)));
        let side = |pat: &Pattern| slice(pat) && !matches!(&pat.kind, PatKind::List { kind: ListPat::Class(_), .. } | PatKind::Repeat { kind: ListPat::Class(_), .. });
        pats.iter().any(|pat| pat.is_list())
            && pats.iter().all(|pat| slice(pat) || matches!(&pat.kind, PatKind::Else) || matches!(&pat.kind, PatKind::Or(alts) if alts.iter().all(side)))
    }

    /// Is this a list pattern, or `a | b` of them? The value is looked at as a slice then.
    pub fn is_list(&self) -> bool {
        match &self.kind {
            PatKind::List { .. } | PatKind::Repeat { .. } => true,
            PatKind::Or(alts) => alts.iter().all(Pattern::is_list),
            _ => false,
        }
    }
}

impl ExprKind {
    /// `None`, `Vec[]`, and an array filled with one of these: a new one can be made for each place, so it needs no clone.
    pub fn empty(&self) -> bool {
        match self {
            ExprKind::None => true,
            ExprKind::VecLit(items) => items.is_empty(),
            ExprKind::ArrayFill { value, .. } => value.kind.empty(),
            _ => false,
        }
    }

    /// The values that a block, an `if` or a `match` can give: what stands at the end of each way. Nothing for the other kinds.
    pub fn ends(&self) -> Vec<&Expr> {
        match self {
            ExprKind::Block(block) | ExprKind::Trust(block) => block.tail.as_deref().into_iter().collect(),
            ExprKind::If { then, otherwise, .. } | ExprKind::IfVar { then, otherwise, .. } => then.tail.as_deref().into_iter().chain(otherwise.as_deref()).collect(),
            ExprKind::Match { arms, .. } => arms.iter().map(|arm| &arm.body).collect(),
            _ => Vec::new(),
        }
    }
}

#[derive(Debug, Clone)]
pub struct Arm {
    pub pat: Pattern,
    pub guard: Option<Expr>,
    pub body: Expr,
    pub line: usize,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum BinOp {
    Add, Sub, Mul, Div, Rem,
    Eq, Ne, Lt, Le, Gt, Ge,
    And, Or,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum UnOp {
    Neg,
    Not,
    Borrow,
    BorrowMut,
    /// `*a`, only on the left of `=`.
    Deref,
}

/// The start of the name that an argument has when it is a pattern: `fn((a, b)) => a` is `fn($arg1) { var (a, b) = $arg1; a }`.
pub const PATTERN_ARG: &str = "$arg";
/// The hidden names of the values that go to places that are there already: `(best, var index) = f();`.
pub const SET_PART: &str = "$set";
/// The hidden names of the parts of what a call spreads, `f(pair...)`.
pub const SPREAD_PART: &str = "$part";

/// How the panic of an `[]` ends that comes from the `get` of a class: the checker writes it as `get(i).unwrap!("...")`.
pub const INDEX_FROM_GET: &str = " gave `None` for this `[]`";

/// An argument of a lambda. Its type may be left out, and then comes from where the lambda is used.
#[derive(Debug, Clone)]
pub struct LambdaParam {
    pub name: String,
    pub ty: Option<TypeName>,
    pub line: usize,
    /// It gets a position inside this grid (the id of its variable): `grid.neighbors(..).map(fn((r, c)) => grid[r, c])`.
    pub inside: Option<usize>,
}

/// An entry of the list of what a lambda takes from outside: `name`, `&name`, `&mut name`, `mut name` or
/// `name.clone()`. `value` is worked out where the lambda is written, and inside it is called `name`.
#[derive(Debug, Clone)]
pub struct Capture {
    pub name: String,
    pub value: Expr,
    /// `mut name`: the lambda changes its own copy.
    pub mutable: bool,
    /// `var name = value` or `mut name = value`: a new name for any value.
    pub named: bool,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct Arg {
    /// With `...` at its end: all the arguments that a `T...` took, as one slice or array (`Checker::gather`).
    pub name: Option<String>,
    pub value: Expr,
}

impl Arg {
    /// The name of the argument of the function that this one says.
    pub fn place(&self) -> Option<&str> {
        self.name.as_deref().map(|name| name.trim_end_matches("..."))
    }

    pub fn gathered(&self) -> bool {
        self.name.as_ref().is_some_and(|name| name.ends_with("..."))
    }
}

#[derive(Debug, Clone)]
pub enum FPart {
    Text(String),
    Code(Box<Expr>),
    /// `{code:format}`, or `{name=}` with the format `=name`.
    Format(Box<Expr>, String),
}

/// What is worked out before a call through a bound, when its arguments are named in another order, or when a default uses the
/// arguments before it: what the call wrote, in that order, and then such defaults. The arguments of the call are these names.
#[derive(Debug, Clone)]
pub struct First {
    pub written: Vec<(String, Expr)>,
    pub defaults: Vec<(String, Expr)>,
}

/// What a call through a bound says for one type argument of the method.
#[derive(Debug, Clone)]
pub enum Fill {
    Type(Ty),
    /// The number of a `const` argument.
    Number(Box<Expr>),
}

/// The trait of a `BoundCall`. In a copy of a function for known types (`checker/copies.rs`) the type can have more traits than
/// its bounds say, so the call names the one that is meant.
#[derive(Debug, Clone)]
pub struct BoundBy {
    pub owner: Ty,
    pub trait_rust: String,
    pub trait_args: Vec<Ty>,
    /// `&` or `&mut` where the value before the dot is lent, else nothing.
    pub lend: &'static str,
}

#[derive(Debug, Clone)]
pub enum ExprKind {
    Int(i128),
    /// The digits as written, such as `2.5`.
    Float(String),
    Bool(bool),
    Char(char),
    Str(String),
    FStr(Vec<FPart>),
    /// `af"..."`: the same, and it gives an `ascii` (section 10).
    AFStr(Vec<FPart>),
    Name(String),
    Unary(UnOp, Box<Expr>),
    Binary(BinOp, Box<Expr>, Box<Expr>),
    /// `target = value`, or `target += value` with `op` set.
    Assign { op: Option<BinOp>, target: Box<Expr>, value: Box<Expr> },
    Cast(Box<Expr>, TypeName),
    /// A case of a union with its values, in the order of the declaration (section 7). The checker makes it
    /// from a call or a name.
    CaseLit { union: usize, case: usize, args: Vec<Expr> },
    /// `Direction.all()`: every case of an `enum`, in order.
    EnumAll(usize),
    /// `x.draw()` where `x` is a `T`: a method of a Rust trait (section 6). The checker makes it.
    BoundCall { target: Box<Expr>, method: String, fills: Vec<Fill>, args: Vec<Expr>, by: Option<BoundBy> },
    /// `T.zero()` where `T` is a type argument: a function without `self` of one of its traits (section 6).
    BoundStatic { owner: Ty, trait_rust: String, trait_args: Vec<Ty>, method: String, fills: Vec<Fill>, args: Vec<Expr>, first: Option<Box<First>> },
    /// `5u8` and `2.5f32`: a number whose type is written at its end (section 2, Literals).
    Suffixed(Box<Expr>, TypeName),
    /// `name(args)`, or `name!(args)` when `marked`. The checker sets `opens` when the `!` opens an
    /// `Option` or `Result` that the function gives, so the value comes out or the program panics.
    /// `fills` is what the call gave to the type arguments of the function, for `checker/copies.rs`.
    Call { name: String, marked: bool, args: Vec<Arg>, opens: bool, fills: Vec<Ty> },
    /// `target.name`, which has no meaning yet
    Dot(Box<Expr>, String),
    /// `timer.on_end(3)`: the function in a field, called (B1, spec issue 83). `field` is the `Dot`.
    CallField { field: Box<Expr>, marked: bool, args: Vec<Arg> },
    /// The value of a `var` whose statement had a syntax error. Its name makes no new errors (step 3b).
    Broken,
    /// `Point { x: 1, y: 2 }`, and `Point(1, 2)` once the checker knows that `Point` is a `struct`. The checker
    /// sets `id` and `own` (the type of the object), puts the fields in the order they are written, and adds the ones with a value that are left out.
    StructLit { name: String, fields: Vec<FieldInit>, id: usize, spread: Option<Box<Expr>>, own: Ty },
    /// The `default()` of the type that is expected: a field that `=> default` fills (section 5).
    DefaultOf,
    /// `(a, b)`
    Tuple(Vec<Expr>),
    /// `pair.0`
    Field(Box<Expr>, usize),
    /// A child given where a method of a parent, `levels` steps up, wants `self` (step I).
    Upcast(Box<Expr>, usize),
    /// The same for `super.f()`: the parent's own function is called, never a child's version (step Ib).
    Super(Box<Expr>, usize),
    /// What a `Box` holds, behind any number of borrows: `b.x` and `b.f()` reach through it (step A).
    Unbox(Box<Expr>),
    /// A class, or a child of it, given where `&any`, `&mut any` or `Box<any>` is expected (step A).
    AnyUp(Box<Expr>),
    /// An `Option`, `Result` or tuple whose parts are made into the wanted types (`Checker::fit_inside`): the value, and each
    /// part as an expression with the name that the writer gives it.
    Fit(Box<Expr>, Vec<Expr>),
    /// `cast<&Boss>(enemy)`: the object, if it is of that class (step Ab).
    DownCast { value: Box<Expr>, class: usize, root: usize, how: DownHow },
    Some(Box<Expr>),
    None,
    Ok(Box<Expr>),
    Err(Box<Expr>),
    /// `value^`: the good value, or the function returns the rest to its caller.
    HandUp(Box<Expr>),
    /// `name#(...)`: what the call gives is thrown away on purpose (section 3).
    Discard(Box<Expr>),
    /// `fn(x) => e`, `mut fn!(x) { ... }` and the like.
    /// `captures` is the list after `;`, or None when the lambda has no list and borrows what it uses.
    Lambda { params: Vec<LambdaParam>, captures: Option<Vec<Capture>>, panics: bool, mutable: bool, body: Block },
    /// A function of the program used as a value, as in `apply(3, double)`. Made by the checker from a `Name`.
    FnName(String),
    /// `action(x)` where `action` is a variable that holds a function. Made by the checker from a `Call`.
    CallValue { name: String, marked: bool, args: Vec<Arg>, opens: bool },
    /// The value `OutOfRange`.
    OutOfRange,
    /// The value `NotANumber`.
    NotANumber,
    /// The nothing inside `Ok()` and `Some()`.
    Unit,
    /// `Less`, `Equal` or `Greater`.
    Order(String),
    /// `cast<T>(value)`, `value.cast<T>()`, and `cast!<T>(value)` when `marked`.
    CheckedCast { value: Box<Expr>, to: TypeName, marked: bool },
    /// `Heap<T>.by(f)` and `Heap<T>.by_key(f)`: an empty collection that keeps its order (section 9).
    /// A kept `Range<T>` run as a lazy list (the checker puts it around a range that is looped over).
    RangeIter(Box<Expr>),
    /// A lazy list kept as an `Iterator<T>` (spec issue 114).
    KeepIter(Box<Expr>),
    /// `r.start` and `r.end` of a kept `Range<T>`.
    RangeField(Box<Expr>, String),
    /// `(a..b)` or `(a..=b)` used as a value: a lazy list of whole numbers.
    Range { from: Box<Expr>, to: Box<Expr>, inclusive: bool, after: bool },
    /// `1..`, `..3` or `..=3`: a range with an end left out, for slices (section 9).
    OpenRange { from: Option<Box<Expr>>, to: Option<Box<Expr>>, inclusive: bool, after: bool },
    /// `Stack<str>(3)`: a call with the type it must have written on it (step Dc). `make<i32>()` and `x.read<i32>()`: a call
    /// with the type arguments of the function; the checker puts them in the list, `None` for one that was not written.
    Typed(Box<Expr>, TypeName, Vec<Option<Ty>>),
    /// `nums...` or `&nums...` inside a list or a map. The checker fills in how it is looped over.
    Spread { value: Box<Expr>, how: SpreadHow },
    /// `Deck[a, b, more...]`, `Map["a": 1, more...]` or `Grid[0; rows; cols]`: a class builds itself with its `fn [,]`,
    /// `fn [:]` or `fn [;]` (section 5, "Brackets"). With `values` the items are keys, and a spread has no value. With
    /// `counts` the one item is the value that is repeated.
    ClassLit { class: String, items: Vec<Expr>, values: Option<Vec<Option<Expr>>>, counts: Option<Vec<Expr>> },
    /// `["a": 1]`: a fixed map, or the class that is expected when that class wrote `fn [:]`.
    MapLit { keys: Vec<Expr>, values: Vec<Option<Expr>> },
    /// `0 <= r < rows`: several comparisons in a row (section 2). One more item than operators.
    Chain { ops: Vec<BinOp>, items: Vec<Expr> },
    /// `i32.MAX`, `f64.INFINITY`: a limit of a number type (section 1).
    Limit { prim: Prim, name: String },
    /// The `n` of `class Mod<const n: i64>`, inside the class: its Rust name and its place in `Types::params`.
    ConstParam { id: usize, name: String },
    /// `const assert(cond, text);` in a function. The checker takes it out.
    ConstAssert { cond: Box<Expr>, msg: Option<Box<Expr>>, id: DeclId },
    /// `[a, b, c]`
    ArrayLit(Vec<Expr>),
    /// `[value; len]`
    ArrayFill { value: Box<Expr>, len: Box<Expr> },
    /// `Vec[a, b, c]`
    VecLit(Vec<Expr>),
    /// `Vec[value; count]`
    VecFill { value: Box<Expr>, count: Box<Expr> },
    /// `items[i]`
    Index(Box<Expr>, Box<Expr>),
    /// `grid[r, c]`
    IndexMany(Box<Expr>, Vec<Expr>),
    /// `a"..."`: always `&ascii`.
    AsciiStr(String),
    /// `a'x'`: always `achar`.
    AsciiChar(char),
    /// `target.name(args)`, or `target.name.variant(args)`. `path` is `[name, variant]`.
    /// `opens` is set by the checker, as for `Call`.
    Method { target: Box<Expr>, path: Vec<String>, marked: bool, args: Vec<Arg>, opens: bool },
    /// `trust { ... }`
    Trust(Block),
    /// `for pat in items { ... }`
    ForEach { id: usize, pat: Pattern, iter: Box<Expr>, body: Block },
    Match { scrutinee: Box<Expr>, arms: Vec<Arm> },
    /// `var Some(x) = value` in a row of `&&`, in the condition of an `if`, a `while` or a match line (section 7).
    PatCond { pat: Pattern, value: Box<Expr> },
    /// `if var Some(x) = value { ... } else { ... }`
    IfVar { pat: Pattern, value: Box<Expr>, then: Block, otherwise: Option<Box<Expr>> },
    WhileVar { id: usize, pat: Pattern, value: Box<Expr>, body: Block },
    If { cond: Box<Expr>, then: Block, otherwise: Option<Box<Expr>> },
    Block(Block),
    While { id: usize, cond: Box<Expr>, body: Block },
    Loop { id: usize, body: Block },
    For { id: usize, name: String, mutable: bool, from: Box<Expr>, to: Box<Expr>, inclusive: bool, after: bool, body: Block, var_ty: Ty },
    Break { target: usize },
    Continue { target: usize },
    Return(Option<Box<Expr>>),
}

impl Expr {
    /// Calls `visit` on this expression and every expression inside it. `visit` gives false to skip the inside.
    pub fn walk(&self, visit: &mut dyn FnMut(&Expr) -> bool) {
        if !visit(self) {
            return;
        }
        let block = |block: &Block, visit: &mut dyn FnMut(&Expr) -> bool| block.walk(visit);
        match &self.kind {
            ExprKind::FStr(parts) | ExprKind::AFStr(parts) => {
                for part in parts {
                    if let FPart::Code(code) | FPart::Format(code, _) = part {
                        code.walk(visit);
                    }
                }
            }
            ExprKind::Unary(_, inner) | ExprKind::Cast(inner, _) | ExprKind::Dot(inner, _)
            | ExprKind::Field(inner, _) | ExprKind::Upcast(inner, _) | ExprKind::Super(inner, _) | ExprKind::Unbox(inner) | ExprKind::AnyUp(inner) | ExprKind::DownCast { value: inner, .. } | ExprKind::Some(inner) | ExprKind::Ok(inner) | ExprKind::Err(inner)
            | ExprKind::HandUp(inner) | ExprKind::Discard(inner) | ExprKind::CheckedCast { value: inner, .. }
            | ExprKind::Typed(inner, _, _) => inner.walk(visit),
            ExprKind::Fit(value, parts) => {
                value.walk(visit);
                parts.iter().for_each(|part| part.walk(visit));
            }
            ExprKind::IndexMany(base, at) => {
                base.walk(visit);
                at.iter().for_each(|at| at.walk(visit));
            }
            ExprKind::ClassLit { items, values, counts, .. } => {
                items.iter().for_each(|item| item.walk(visit));
                values.iter().flatten().flatten().for_each(|value| value.walk(visit));
                counts.iter().flatten().for_each(|count| count.walk(visit));
            }
            ExprKind::OpenRange { from, to, .. } => {
                if let Some(from) = from {
                    from.walk(visit);
                }
                if let Some(to) = to {
                    to.walk(visit);
                }
            }
            ExprKind::RangeIter(inner) | ExprKind::KeepIter(inner) | ExprKind::RangeField(inner, _) => inner.walk(visit),
            ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) | ExprKind::Range { from: left, to: right, .. } => {
                left.walk(visit);
                right.walk(visit);
            }
            ExprKind::Assign { target, value, .. } => {
                target.walk(visit);
                value.walk(visit);
            }
            ExprKind::Call { args, .. } | ExprKind::CallValue { args, .. } => {
                args.iter().for_each(|arg| arg.value.walk(visit))
            }
            ExprKind::Lambda { body, captures, .. } => {
                for capture in captures.iter().flatten() {
                    capture.value.walk(visit);
                }
                block(body, visit)
            }
            ExprKind::Method { target, args, .. } => {
                target.walk(visit);
                args.iter().for_each(|arg| arg.value.walk(visit));
            }
            ExprKind::Spread { value, .. } => value.walk(visit),
            ExprKind::StructLit { fields, spread, .. } => {
                for field in fields {
                    field.value.walk(visit);
                }
                if let Some(spread) = spread {
                    spread.walk(visit);
                }
            }
            ExprKind::Chain { items, .. } => {
                for item in items {
                    item.walk(visit);
                }
            }
            ExprKind::MapLit { keys, values, .. } => {
                for key in keys {
                    key.walk(visit);
                }
                for value in values.iter().flatten() {
                    value.walk(visit);
                }
            }
            ExprKind::BoundStatic { args, first, .. } => {
                for (_, value) in first.iter().flat_map(|first| first.written.iter().chain(&first.defaults)) {
                    value.walk(visit);
                }
                for arg in args {
                    arg.walk(visit);
                }
            }
            ExprKind::BoundCall { target, args, .. } => {
                target.walk(visit);
                for arg in args {
                    arg.walk(visit);
                }
            }
            ExprKind::CaseLit { args: items, .. } | ExprKind::Tuple(items) | ExprKind::ArrayLit(items) | ExprKind::VecLit(items) => {
                items.iter().for_each(|item| item.walk(visit))
            }
            ExprKind::ArrayFill { value, len: other } | ExprKind::VecFill { value, count: other } => {
                value.walk(visit);
                other.walk(visit);
            }
            ExprKind::If { cond, then, otherwise } => {
                cond.walk(visit);
                block(then, visit);
                if let Some(otherwise) = otherwise {
                    otherwise.walk(visit);
                }
            }
            ExprKind::PatCond { value, .. } => value.walk(visit),
            ExprKind::IfVar { value, then, otherwise, .. } => {
                value.walk(visit);
                block(then, visit);
                if let Some(otherwise) = otherwise {
                    otherwise.walk(visit);
                }
            }
            ExprKind::Block(inner) | ExprKind::Trust(inner) | ExprKind::Loop { body: inner, .. } => block(inner, visit),
            ExprKind::While { cond, body, .. } => {
                cond.walk(visit);
                block(body, visit);
            }
            ExprKind::WhileVar { value, body, .. } => {
                value.walk(visit);
                block(body, visit);
            }
            ExprKind::For { from, to, body, .. } => {
                from.walk(visit);
                to.walk(visit);
                block(body, visit);
            }
            ExprKind::ForEach { iter, body, .. } => {
                iter.walk(visit);
                block(body, visit);
            }
            ExprKind::Match { scrutinee, arms } => {
                scrutinee.walk(visit);
                for arm in arms {
                    if let Some(guard) = &arm.guard {
                        guard.walk(visit);
                    }
                    arm.body.walk(visit);
                }
            }
            ExprKind::Return(Some(value)) => value.walk(visit),
            ExprKind::CallField { field, args, .. } => {
                field.walk(visit);
                args.iter().for_each(|arg| arg.value.walk(visit));
            }
            _ => {}
        }
    }
}

impl Block {
    pub fn walk(&self, visit: &mut dyn FnMut(&Expr) -> bool) {
        for stmt in &self.stmts {
            match stmt {
                Stmt::Let { init, .. } => init.walk(visit),
                Stmt::LetPat { init, otherwise, .. } => {
                    init.walk(visit);
                    if let Some(otherwise) = otherwise {
                        otherwise.walk(visit);
                    }
                }
                Stmt::Expr { expr, .. } => expr.walk(visit),
            }
        }
        if let Some(tail) = &self.tail {
            tail.walk(visit);
        }
    }
}

/// Does this only look at names and numbers? Then it may be written twice.
pub fn still(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Name(_) | ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Char(_) | ExprKind::Str(_) | ExprKind::AsciiStr(_) | ExprKind::ConstParam { .. } => true,
        ExprKind::Dot(inner, _) | ExprKind::Field(inner, _) | ExprKind::Unary(_, inner) | ExprKind::Cast(inner, _) | ExprKind::Suffixed(inner, _) => still(inner),
        ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => still(left) && still(right),
        _ => false,
    }
}

/// `X[value; a; b]` is `X[X[value; b]; a]` (section 5, "Brackets"). `one` writes the brackets with one size. The value and the sizes run
/// in the order in which they are written, so when a size runs something, they get names first. A value that runs nothing stays where it
/// is: a `None` or an empty list is made new for each place, and a number still learns its type.
pub fn nested_fill(value: Expr, mut counts: Vec<Expr>, line: usize, one: impl Fn(Expr, Expr) -> ExprKind) -> Expr {
    fn quiet(value: &Expr) -> bool {
        match &value.kind {
            ExprKind::None => true,
            ExprKind::VecLit(items) | ExprKind::ArrayLit(items) | ExprKind::Tuple(items) => items.iter().all(quiet),
            _ => still(value),
        }
    }
    let mut value = value;
    let mut first = Vec::new();
    if counts.len() > 1 && !counts.iter().all(still) {
        let mut named = |name: String, expr: &mut Expr, ty: Option<TypeName>| {
            let init = std::mem::replace(expr, Expr::new(ExprKind::Name(name.clone()), expr.line));
            let line = init.line;
            first.push(Stmt::Let { mutable: false, constant: false, name, ty, init, line, var_ty: Ty::Prim(Prim::Void) });
        };
        if !quiet(&value) {
            named("__value".to_string(), &mut value, None);
        }
        for (at, count) in counts.iter_mut().enumerate() {
            let ty = TypeName { name: "usize".to_string(), borrowed: false, mutable: false, args: Vec::new(), size: None, line: count.line };
            named(format!("__size{at}"), count, Some(ty));
        }
    }
    for count in counts.into_iter().rev() {
        value = Expr::new(one(value, count), line);
    }
    if first.is_empty() {
        return value;
    }
    Expr::new(ExprKind::Block(Block { stmts: first, tail: Some(Box::new(value)), line, level: None }), line)
}
