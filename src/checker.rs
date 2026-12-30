//! Step 3 of compiling: what does each name mean, and do the types fit?
//!
//! Literals have no type until they are used. Each one gets a type variable, and using it where a type is
//! known decides it. At the end of a function the variables that nothing decided become `i32` or `f64`.

use crate::ast::*;
use crate::error::{Error, Result};
use crate::matching;
use crate::asks::{bound_asks, Ask, Lack};
use crate::types::{Head, Kind, StructInfo, Types, UnifyError, K};

mod blocks;
mod methods;
mod names;
mod same;
mod numbers;
mod unions;
mod lazy;
mod lists;
mod spots;
mod cases;
mod traits;
mod stdlib;
mod generics;
pub(crate) mod classes;
mod errors;
mod shared;
mod ops;
pub(crate) use ops::op_symbol;
pub(crate) use ops::still;
mod props;
mod kept;
mod constfn;
// Not every method of the shared text is used by a constant.
#[allow(dead_code, deprecated, unused_comparisons)]
mod const_native;
mod chain;
mod copies;
mod once;
mod endless;
mod globals;
mod order;
mod memo;
mod labels;
mod sizes;
use names::Meaning;
use std::collections::{HashMap, HashSet};

/// True when `as` loses nothing.
fn lossless(from: Prim, to: Prim) -> bool {
    use Prim::*;
    if from == to {
        return true;
    }
    if from.is_int() && to.is_int() {
        // `usize` and `isize` count as 64-bit, and `usize` to `i64` is allowed, as in Rust.
        if matches!((from, to), (Usize, I64 | Isize | U64) | (U64, Usize) | (Isize, I64) | (I64, Isize)) {
            return true;
        }
        return match (from.is_unsigned(), to.is_unsigned()) {
            (false, true) => false,
            _ => from.bits() < to.bits(),
        };
    }
    if from.is_int() && to.is_float() {
        if from == Usize || from == Isize {
            return false;
        }
        return from.bits() < to.bits() || (to == F64 && from.bits() <= 32) || (to == F32 && from.bits() <= 16);
    }
    from == F32 && to == F64
}

// -- Constants -----------------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum Value {
    Int(i128),
    Float(f64),
    Bool(bool),
    Char(char),
    Str(String),
    /// A literal of a bigger type: `['I': 1, 'V': 5]`, `Some(3)`, `[1, 2]`. Each use writes the code of the constant again, so only
    /// the check is kept.
    Written,
    /// What a `const fn` that gives nothing leaves. No constant holds it.
    Void,
}

#[derive(Debug, Clone)]
enum ConstState {
    Todo,
    Running,
    /// This program is the helper that computes it (`helper.rs`): it is a function here.
    Computed,
    /// Its value had an error. Its uses make no new errors (step 3b).
    Failed,
    Done(Value, Option<Prim>),
}

// -- The checker ---------------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct Sig {
    /// The key of the function in `fns`. Empty for the values of a new object.
    key: String,
    /// The line of the declaration, for messages about versions.
    line: usize,
    id: DeclId,
    params: Vec<Ty>,
    /// The names of the arguments, and if each has a default (section 3).
    names: Vec<String>,
    defaults: Vec<bool>,
    /// Which arguments have `@`, so that they can go before the dot (section 3).
    dots: Vec<bool>,
    /// The place of the `T...` argument, which takes every argument from there on.
    many: Option<usize>,
    /// Which arguments are functions that a thread runs, once: `$sent fn` (`Some(true)`) or `$shared fn`.
    threads: Vec<Option<bool>>,
    ret: Ty,
    panics: bool,
    /// The type arguments of a generic function, by their place in `Types::params` (section 6).
    generics: Vec<usize>,
    /// The ones that a call can write (`make<i32>()`, `zeros<3>()`): not those of the class around, and no `const` argument.
    asks: Vec<usize>,
}

/// One trait of a class that holds under a condition. `params` are the type arguments of the block, in the order of the
/// class: each is a copy of the argument of the class with the bounds of the block added.
#[derive(Debug, Clone)]
struct CondTrait {
    class: String,
    name: String,
    marked: bool,
    params: Vec<usize>,
    /// A trait on `Vec` with a method that takes `&mut self`: a list with a fixed size cannot grow, so it does not have it.
    needs_vec: bool,
    /// Which block it is.
    id: DeclId,
}

/// One set of type arguments that a type gives to a trait: `Eats<i32>` of `class Cat impl Eats<i32>, Eats<str>` (Plan D7).
#[derive(Debug, Clone)]
struct Given {
    /// As written, and where. A trait that comes from a parent class has only the types.
    args: Vec<TypeName>,
    scope: Vec<String>,
    line: usize,
    marked: bool,
    /// The block with a condition that gives it.
    block: Option<DeclId>,
    /// The type arguments that the block of a built-in type names.
    params: Vec<usize>,
    /// The same as types, with the type arguments of the type itself. Known in `trait_impls`.
    tys: Vec<Ty>,
    /// It stands in a header itself, so it does not come through a trait that builds on it.
    direct: bool,
    /// It comes from the parent class.
    above: bool,
}

#[derive(Debug, Clone, Copy)]
struct Local {
    ty: Ty,
    mutable: bool,
    /// Tells two variables with the same name apart.
    id: usize,
    /// `const N = 5;` inside a function: its place in `const_decls`. It is no variable, so `lookup` does not find it.
    constant: Option<usize>,
    /// An argument of a function or a lambda.
    argument: bool,
}

/// A loop `for i in 0..n` where every `i` is a good position, so `items[i]` needs no `!`.
#[derive(Debug, Clone, Copy)]
struct SafeLoop {
    var_id: usize,
    kind: SafeKind,
}

#[derive(Debug, Clone, Copy, PartialEq)]
enum SafeKind {
    /// `0..items.len()`: safe for the variable with this id, while nothing changes its length.
    Len(usize),
    /// `0..n` with `n` known: safe for every array of at least that size.
    Upto(i128),
    /// `0..size` where `size` is a `const` argument: safe for every array of that size (id of the argument).
    Size(usize),
    /// `0..g.rows()` and `0..g.cols()`: a row or a column of the grid with this id, while nothing puts another grid there.
    Rows(usize),
    Cols(usize),
}

/// What a place (the left side of `=`, or the receiver of `push`) is.
struct Place {
    ty: Ty,
    /// Can the data in it change?
    data_mutable: bool,
    /// Can the variable itself get a new value?
    own_mutable: bool,
    name: String,
    /// It is reached through a shared `&` borrow.
    shared: bool,
    /// The variable itself holds a borrow, so `r = 5` is wrong and `*r = 5` is meant.
    pointer: bool,
}

impl Place {
    fn not_mutable(&self, line: usize) -> Error {
        let name = &self.name;
        let message = if let Some(name) = name.strip_prefix(GLOBAL_PLACE) {
            format!("`{name}` is a global, so it never changes; pass the value as an argument, or use a type with a lock, such as `Atomic(0)` or `Lock(..)`")
        } else if self.shared {
            format!("`{name}` is reached through a shared borrow `&`, so it cannot be changed; borrow with `&mut` instead")
        } else if self.pointer {
            format!("`{name}` holds a borrow, so `{name} = ...` would point it somewhere else; write `*{name} = ...` to change what it points to")
        } else {
            format!("`{name}` cannot change, write `mut {name} = ...` where it is made")
        };
        Error::new(line, "not-mutable", message)
    }
}

/// The name of a `Place` that is a global starts with this.
const GLOBAL_PLACE: &str = "glob.";

/// What the checker knows about the lambda it is inside.
#[derive(Clone)]
struct LambdaCtx {
    /// The scopes from this one on belong to the lambda. A variable in an earlier scope is outside it.
    scope_base: usize,
    mutable: bool,
    /// The first thing in the lambda that can panic, other than a call of a `fn!` argument of the function.
    other_panic: Option<(usize, String)>,
    /// The first call of a `fn!` argument of the function around the lambda.
    arg_panic: Option<(usize, String)>,
    /// When the lambda has a list after `;`: the scope of the list. Every variable it uses from an earlier
    /// scope must be in the list.
    list_base: Option<usize>,
    /// The first variable from outside that the lambda uses, and where: it borrows it (B1).
    outside: Option<(String, usize)>,
    /// A lambda that runs once (`thread.spawn`): it may give away what its list took (LB14a, Rust's `FnOnce`).
    once: bool,
    /// The types of the variables from outside that the lambda uses (LB14b: a scoped thread may share them).
    used: Vec<Ty>,
}

/// What a name in a path stands for (section 4, "Finding a name").
#[derive(Clone, Copy, PartialEq)]
enum Found {
    Cat,
    Fn,
    Const,
}

/// A rule that can only be checked when the types of the whole function are known.
#[derive(Clone)]
enum Check {
    Fits { value: i128, ty: Ty, line: usize },
    Cast { from: Ty, to: Prim, line: usize },
    Neg { ty: Ty, line: usize },
    /// A decimal literal must fit its type: `1e39` is too big for `f32`.
    FloatFits { text: String, ty: Ty, line: usize },
    /// The type that filled a type argument at a call has its bounds (section 6).
    Bound { ty: Ty, param: usize, line: usize },
    /// What a call gave to the `const` arguments of a function or a class (`checker/sizes.rs`).
    Numbers { params: Vec<usize>, fills: Vec<Ty>, line: usize },
}

/// With `tests` (`cstar test`), a program that has only tests needs no `main` (decision on spec issue 44).
/// The types, and every error. Checking goes on after an error (step 3b).
pub fn check(program: &mut Program, tests: bool) -> (Types, Vec<Error>) {
    classes::auto_traits(program);
    let mut twice = Vec::new();
    labels::unique(program, &mut twice);
    let mut checker = Checker {
        types: Types::default(),
        fns: HashMap::new(),
        const_decls: program.consts.clone(),
        const_defs: Default::default(),
        const_index: HashMap::new(),
        globals: HashMap::new(),
        const_imports: HashSet::new(),
        const_state: program.consts.iter().map(|item| if program.plan.compute.contains(&item.name) || program.plan.wait.contains(&item.name) { ConstState::Computed } else { ConstState::Todo }).collect(),
        plan: std::mem::take(&mut program.plan),
        const_beyond: std::cell::Cell::new(false),
        scopes: Vec::new(),
        unknowns: Vec::new(),
        never_back: Vec::new(),
        call_gives: None,
        fill_values: Vec::new(),
        safe_loops: Vec::new(),
        trusting: 0,
        place_ok: false,
        method_depth: 0,
        line_chosen: None,
        iter_ok: false,
        iter_vars: Vec::new(),
        bound_vars: Vec::new(),
        trait_args: program.trait_args.clone(),
        sizes: program.sizes.clone(),
        trait_given: HashMap::new(),
        native_headers: Vec::new(),
        outside: HashMap::new(),
        conversions_done: 0,
        bad_defaults: HashSet::new(),
        trait_defaults: Vec::new(),
        default_scopes: HashMap::new(),
        lazy_owned: false,
        folder: program.folder.clone(),
        list_parts: 0,
        keeping: kept::keeping_methods(program),
        kept: kept::kept_params(program).kept,
        sent: HashSet::new(),
        kept_locals: HashMap::new(),
        next_fn_kept: None,
        lent_fields: program.functions.iter().flat_map(|function| function.arg_from.iter().map(|(_, field)| (function.name.clone(), field.clone()))).collect(),
        next_lambda_once: false,
        next_lambda_lists: false,
        lists_tail: false,
        given_types: None,
        given_owner: Vec::new(),
        given_all: Vec::new(),
        last_fills: Vec::new(),
        counts: Default::default(),
        last_lambda_used: Vec::new(),
        next_local: 0,
        copied_part: false,
        may_split: false,
        copied_names: HashSet::new(),
        ret: Ty::Prim(Prim::Void),
        first_panic: None,
        follows: false,
        checks: Vec::new(),
        broken: HashSet::new(),
        nonzero: Vec::new(),
        safe_grids: Vec::new(),
        inside: HashMap::new(),
        discard_ok: false,
        lambdas: Vec::new(),
        param_ids: HashSet::new(),
        memo: None,
        picked: HashMap::new(),
        fixed_locals: HashMap::new(),
        peekable_locals: HashSet::new(),
        lazy_locals: HashMap::new(),
        loop_changes: HashSet::new(),
        versions: HashMap::new(),
        over_beats: HashMap::new(),
        marks: HashMap::new(),
        over_free: Vec::new(),
        over_keys: HashSet::new(),
        chain_failed: HashSet::new(),
        copy_version: false,
        letter_ok: false,
        part_ok: false,
        by_type: HashSet::new(),
        chain_later: Vec::new(),
        scope: Vec::new(),
        cats: HashMap::new(),
        written_in: program.written_in.clone(),
        working_sets: HashSet::new(),
        plain_gets: HashSet::new(),
        item_pub: HashMap::new(),
        type_aliases: HashMap::new(),
        type_imports: HashMap::new(),
        block_types: HashMap::new(),
        trait_imports: HashMap::new(),
        alias_params: HashMap::new(),
        cat_canon: HashMap::new(),
        errors: twice,
        meaning: labels::Meaning::new(program),
        late_headers: Vec::new(),
        parent_first: HashMap::new(),
        free_headers: Vec::new(),
        poisoned_ids: HashSet::new(),
        poisoned_items: program.broken.iter().cloned().collect(),
        block_methods: program
            .functions
            .iter()
            .filter(|function| !function.native && crate::mode::std_line(function.line) && matches!(function.scope.as_slice(), [only] if crate::native::built_in_block(only).is_some()))
            .map(|function| function.name.clone())
            .collect(),
        struct_ids: HashMap::new(),
        struct_decls: program.structs.clone(),
        struct_defaults: Vec::new(),
        groups: Vec::new(),
        group_names: HashSet::new(),
        starts_known: HashSet::new(),
        parents: Vec::new(),
        prot_items: HashSet::new(),
        self_methods: HashSet::new(),
        spread_base: false,
        no_body: HashSet::new(),
        union_ids: HashMap::new(),
        union_decls: program.unions.clone(),
        trait_decls: HashMap::new(),
        generic_traits: HashMap::new(),
        parent_tys: Vec::new(),
        impl_types: program.impls.iter().map(|block| block.ty.clone()).chain(crate::native::TEXT_TYPES.iter().map(|name| name.to_string())).collect(),
        trait_only: HashMap::new(),
        owner_traits: HashMap::new(),
        cond_traits: Vec::new(),
        trait_block_fns: HashSet::new(),
        block_params: HashMap::new(),
        fn_blocks: HashMap::new(),
        header_errors: 0,
        promised: HashMap::new(),
        pattern_fns: program.functions.iter().filter(|function| function.params.iter().any(|param| param.ty.name == "$Pattern")).map(|function| function.name.clone()).collect(),
        native_types: program.native_types.iter().map(|(name, count)| (name.clone(), (crate::native::native_type(name).expect("a row in native.rs"), *count))).chain(crate::native::tuple_types()).collect(),
        chain_names: Default::default(),
        op_defaults: HashMap::new(),
        shared_bodies: Vec::new(),
        open_results: Vec::new(),
        structure_questions: Vec::new(),
        joins_asked: Vec::new(),
        asking_cases: Default::default(),
        case_traits: Default::default(),
        case_children: Vec::new(),
        trait_sigs: HashMap::new(),
        type_params: Vec::new(),
    };
    for cat in &program.cats {
        *checker.cats.entry(cat.path.clone()).or_insert(false) |= cat.public;
    }
    for (index, item) in program.consts.iter().enumerate() {
        checker.item_pub.insert(item.name.clone(), item.public);
        if item.prot {
            checker.prot_items.insert(item.name.clone());
        }
        if checker.const_index.insert(item.name.clone(), index).is_some() {
            let message = format!("there is already a constant called `{}`", item.name);
            checker.errors.push(Error::new(item.line, "name-taken", message));
        }
    }
    // The names of the `struct`s come first: type aliases and other `struct`s may use them.
    // The traits that Rust supplies are known first: a type argument of a class may have one as a bound.
    checker.predeclare_native_traits(program);
    checker.lazy_arguments(program);
    checker.struct_names();
    checker.union_names();
    // `import zoo.Lion;` makes `Lion` a type name too, so the types of the fields and signatures and a parent may use it.
    checker.type_import_names(&program.aliases);
    checker.class_parents(program);
    checker.free_constructors(program);
    // Those constructors have their arguments now, and each argument is stored in its field.
    let kept::Kept { kept, sent, locals } = kept::kept_params(program);
    checker.kept.extend(kept);
    checker.sent = sent;
    checker.kept_locals = locals;
    checker.const_defs = Checker::const_defs_from(program);
    checker.conversion_names(program);
    checker.const_import_names(&program.aliases);
    // Type aliases first: the types of the constants and the functions may use them (section 4, "Aliases").
    let paths = match checker.type_aliases(&program.aliases) {
        Ok(paths) => paths,
        Err(error) => {
            checker.errors.push(error);
            Vec::new()
        }
    };
    // The constants: a private one of a class is seen in the `cat` of the class, so the names of the classes are known first.
    for index in 0..program.consts.len() {
        if matches!(checker.const_state[index], ConstState::Computed) {
            continue;
        }
        if let Err(error) = checker.eval_const(index) {
            // One that waits for the helper program has no error of its own.
            if error.code != "poisoned" {
                checker.errors.push(error);
            }
        }
    }
    // A helper program computes the others first, and then this program is read again.
    if !checker.plan.later.is_empty() && !checker.plan.off && checker.errors.is_empty() {
        program.plan = checker.plan;
        return (checker.types, checker.errors);
    }
    // The traits are known before the fields of the classes, so a field can hold `Box<any Trait>`.
    checker.predeclare_traits(program);
    checker.trait_cycles(program);
    checker.struct_fields();
    checker.inherited_field_checks();
    checker.collect_groups();
    checker.union_cases();
    checker.endless_sizes();
    // The bodies that come with traits become methods of the types that take them (section 6).
    checker.expand_traits(program);
    checker.default_ops(program);
    checker.collect_props(program);
    checker.generic_type_bounds(program);
    program.functions.retain(|function| function.chooses.is_none());
    checker.trait_signatures();
    // A function whose header has an error is gone from the program: everything after this may trust that a header is there
    // (docs/critic_fix_plan.md, F1). Calls of it make no new errors.
    program.functions.retain_mut(|function| {
        checker.scope = function.scope.clone();
        checker.plan.by = crate::helper::By::Function(function.id);
        let _file = crate::files::at(function.line);
        let Err(error) = checker.declare(function) else { return true };
        // The twin of a constructor has the errors of the constructor.
        if !function.name.ends_with(classes::LEFT_OUT) {
            checker.errors.push(error);
        }
        checker.poisoned_items.insert(function.name.clone());
        false
    });
    checker.global_names();
    checker.const_defs_keys(program);
    // `C.sort.sort`, the default of a catalog, is also the `sort` that a trait asks for.
    let asked: HashSet<String> = checker.trait_decls.values().flat_map(|decl| decl.functions.iter().map(|method| method.name.clone())).collect();
    for (name, keys) in checker.versions.clone() {
        let short = crate::parser::method_name(&name);
        if short != name && short.rsplit('.').next().is_some_and(|last| asked.contains(last)) {
            let public = checker.item_pub.get(&name).copied().unwrap_or(false);
            checker.item_pub.entry(short.clone()).or_insert(public);
            checker.versions.entry(short).or_insert(keys);
        }
    }
    checker.versions_of_parents(program);
    checker.trait_impls();
    checker.over_partners();
    checker.inherited_method_checks(program);
    checker.unfinished_types(program);
    checker.property_function_clashes(program);
    checker.operator_checks(program);
    checker.parent_bounds();
    checker.free_header_checks();
    if let Err(error) = checker.path_aliases(&program.aliases, &paths) {
        checker.errors.push(error);
    }
    // A `cat` and a function or a constant with the same full path would make a path mean two things.
    for cat in &program.cats {
        // A class is a `cat` of its own functions, so its own name is no clash.
        let other_struct = checker.struct_ids.get(&cat.path).is_some_and(|id| !checker.types.structs[*id].class);
        // The default of the catalog itself is known by the short name too.
        let inside = format!("{}.", cat.path);
        let taken = checker.versions.get(&cat.path).is_some_and(|keys| keys.iter().any(|key| !key.starts_with(&inside)));
        if taken || checker.const_index.contains_key(&cat.path) || other_struct {
            let message = format!("there is already a function or a constant called `{}`", cat.path);
            checker.errors.push(Error::new(cat.line, "name-taken", message));
        }
    }
    checker.memo_headers(program);
    checker.labels(program);
    checker.types.asked.settled.set(true);
    checker.trait_defaults_check();
    checker.check_parts(program);
    checker.joins_answers();
    checker.asked_conversions();
    checker.scope.clear();
    checker.const_runs_check(program);
    checker.const_literals_check(program);
    checker.trust_check(program);
    checker.const_numbers_check(program);
    checker.late_headers_check();
    checker.labels_done(program);
    let main_known = checker.fns.contains_key("main") || checker.poisoned_items.contains("main");
    if !main_known && !(tests && program.functions.iter().any(|function| function.test)) {
        checker.errors.push(Error::new(1, "no-main", "a program needs a `fn main()`"));
    }
    if let Some(main) = checker.fns.get("main").cloned() {
        if !main.params.is_empty() {
            checker.errors.push(Error::not_supported(main.line, "a `main` with arguments is"));
        }
        if !main.generics.is_empty() {
            checker.errors.push(Error::new(main.line, "wrong-kind", "nobody calls `main` with a type, so it has no type arguments"));
        }
        // An error that reaches the end is printed (section 5, "`^`"), so it must have a text.
        match checker.types.parts(main.ret) {
            Some((Head::Result, parts)) => {
                if let Err(error) = checker.can_show(parts[1], main.line) {
                    checker.errors.push(Error::new(main.line, error.code, format!("an error that `main` gives back is printed: {}", error.message)));
                }
            }
            _ if matches!(checker.types.resolved(main.ret), VOID | Ty::Never) || checker.types.broken(main.ret) => {}
            _ => checker.errors.push(Error::new(main.line, "wrong-kind", format!("`main` gives back nothing or a `Result`, not {}", checker.types.describe(main.ret)))),
        }
    }
    if checker.errors.is_empty() {
        if let Err(error) = checker.default_cycles(program) {
            checker.errors.push(error);
        }
    }
    checker.growing_fields();
    checker.lazy_cycles(program);
    // What names a type whose declaration has an error only follows from that error.
    checker.errors.retain(|error| !error.message.contains(crate::types::BROKEN));
    checker.results_from_bodies(program);
    checker.case_impls();
    // Which version a generic function calls for each type (Plan D8).
    if checker.errors.is_empty() {
        checker.text_functions(program);
        checker.copies(program);
    }
    checker.global_circles(program);
    checker.memo_output(program);
    if checker.errors.is_empty() {
        checker.growing_calls(program);
        checker.lent_texts_inside(program);
    }
    program.plan = checker.plan;
    (checker.types, checker.errors)
}

/// `(old name, name now)` of a library type: the hint of an unknown type. A type of the program with the old name wins.
const OLD_TYPE_NAMES: &[(&str, &str)] = &[("Optional", "Option")];

/// A key that is written out, as text that tells keys apart: `'a'`, `"red"`, `5`, `-1`, `true`.
fn literal_key(expr: &Expr) -> Option<String> {
    Some(match &expr.kind {
        ExprKind::Int(v) => v.to_string(),
        // `1i64` is written out as `1` is.
        ExprKind::Suffixed(number, _) => literal_key(number)?,
        ExprKind::Unary(UnOp::Neg, inner) => match &inner.kind {
            ExprKind::Int(v) => (-v).to_string(),
            ExprKind::Suffixed(number, _) => match number.kind {
                ExprKind::Int(v) => (-v).to_string(),
                _ => return None,
            },
            _ => return None,
        },
        ExprKind::Char(c) | ExprKind::AsciiChar(c) => format!("{c:?}"),
        ExprKind::Str(s) => format!("{s:?}"),
        ExprKind::Bool(b) => b.to_string(),
        _ => return None,
    })
}

/// `name.len()` in a default becomes `(&name).len()`: the call still needs the argument, so the default only looks at it.
/// A visitor for `walk_mut`.
fn lend_names(inner: &mut Expr, names: &[String]) -> bool {
    let line = inner.line;
    match &mut inner.kind {
        ExprKind::Unary(UnOp::Borrow, value) if matches!(value.kind, ExprKind::Name(_)) => false,
        ExprKind::Name(name) if names.contains(name) => {
            let name = Expr::new(ExprKind::Name(name.clone()), line);
            inner.kind = ExprKind::Unary(UnOp::Borrow, Box::new(name));
            false
        }
        // An argument of a lambda with the same name is another one.
        ExprKind::Lambda { params, body, .. } if params.iter().any(|param| names.contains(&param.name)) => {
            let left: Vec<String> = names.iter().filter(|name| params.iter().all(|param| param.name != **name)).cloned().collect();
            body.walk_mut(&mut |inside| lend_names(inside, &left));
            false
        }
        _ => true,
    }
}

/// The names of the arguments of a function that a default may use: the ones before it.
fn names_in(expr: &Expr, names: &[String]) -> Vec<String> {
    let mut found = Vec::new();
    expr.walk(&mut |inner| {
        if let ExprKind::Name(name) = &inner.kind {
            if names.contains(name) && !found.contains(name) {
                found.push(name.clone());
            }
        }
        true
    });
    found
}

/// Where a `test fn` is kept among the functions. No call can name it, because of the space.
fn test_key(name: &str) -> String {
    format!("test {name}")
}

/// What a trial of a version may change, so that it can be put back (section 3, "Overloading").
struct Snapshot {
    fill_values: Vec<Ty>,
    types: crate::types::TypesBefore,
    scopes: Vec<HashMap<String, Local>>,
    unknowns: Vec<(Ty, usize)>,
    never_back: usize,
    safe_loops: Vec<SafeLoop>,
    trusting: usize,
    place_ok: bool,
    iter_ok: bool,
    /// Set while the lazy list of a kept `Iterator<T>` is checked: its lambdas must own what they use (spec issue 114).
    lazy_owned: bool,
    first_panic: Option<(usize, String)>,
    /// An error in this function was not shown, because it follows from an earlier one.
    follows: bool,
    checks: Vec<Check>,
    broken: HashSet<usize>,
    nonzero: Vec<(usize, String)>,
    safe_grids: Vec<(usize, usize, usize)>,
    lambdas: Vec<LambdaCtx>,
    param_ids: HashSet<usize>,
    fixed_locals: HashMap<usize, Vec<String>>,
    /// How many there were: a type that a trial made is gone after it.
    iter_vars: usize,
    bound_vars: usize,
}

struct Checker {
    /// The folder of the C* file, for `file.embed` (LB13b).
    folder: std::path::PathBuf,
    /// The arguments of function type that their function keeps, by its full name and their place (B1).
    /// How many objects inside a pattern were looked at as a list (`Some(Deck[a, b])`).
    list_parts: usize,
    keeping: kept::Keeping,
    kept: HashSet<(String, usize)>,
    /// The kept arguments that go on to another thread, in the same way.
    sent: HashSet<(String, usize)>,
    /// The variables with a function that is kept somewhere, by name and line, and if it goes to another thread.
    kept_locals: HashMap<(String, usize), bool>,
    /// The next lambda or name of a function starts such a variable: it owns what it uses, if it can.
    next_fn_kept: Option<bool>,
    /// The fields that an argument is kept in with `from .field`, each with the full name of that function (section 13).
    lent_fields: HashSet<(String, String)>,
    /// The next lambda runs once (LB14a): set by `thread.spawn` just before its argument is checked.
    next_lambda_once: bool,
    /// The next lambda gives many items (`map.flat`), and the end of the next block does: what a `for` takes becomes a list there.
    next_lambda_lists: bool,
    lists_tail: bool,
    /// The types written on the call that is checked next: `make<i32>()`.
    given_types: Option<Vec<Ty>>,
    /// The types written on the class in front of the call that is checked next, `Dice<6>.most()`: its type arguments and what they are.
    given_owner: Vec<(usize, Ty)>,
    /// The same for the writer, when the call is checked: one place for each type argument of the function.
    given_all: Vec<Option<Ty>>,
    /// What the last `instantiate` made for the type arguments of the function, in their order.
    last_fills: Vec<Ty>,
    /// What the numbers of `const` arguments must keep to, and who gives them (`checker/sizes.rs`).
    counts: sizes::Sizes,
    /// The outside variables the last lambda used, kept when it is done (LB14b).
    last_lambda_used: Vec<Ty>,
    /// The versions of each function name, as keys of `fns`: `area`, `area#1`, ... (section 3).
    versions: HashMap<String, Vec<String>>,
    /// For each `over fn`: the less specific versions it beats, by key (spec issue 107).
    over_beats: HashMap<String, Vec<String>>,
    /// Methods with an `@` on an argument, by the name a call writes: `draw` has `Circle.draw` (section 3).
    marks: HashMap<String, Vec<String>>,
    /// The free functions written with `over fn`, by key, with their lines.
    over_free: Vec<(String, usize)>,
    /// Every function written with `over fn`, also in a class, and those that cannot stand beside an earlier version.
    over_keys: HashSet<String>,
    chain_failed: HashSet<String>,
    /// The `over fn`s whose parent has no written result type, in a class with type arguments: both keys, the arguments, the line.
    late_headers: Vec<(String, String, HashMap<usize, Ty>, usize)>,
    /// The classes that get something of a native trait in their header for free: the class, the trait, the line, and the type
    /// arguments of the block when it holds under a condition.
    free_headers: Vec<(String, String, usize, Option<Vec<usize>>)>,
    /// The `over fn`s that take their result type from the body of a parent, by key: that body is checked first.
    parent_first: HashMap<String, String>,
    /// What the labels of std ask for (`labels.rs`).
    meaning: labels::Meaning,
    /// The function is a copy version of std (`$first_copy`): a `first()` in it is the plain one.
    copy_version: bool,
    /// The place is the target of a plain `=`: one letter of an `ascii` can be such a target, and nothing else that needs a place.
    letter_ok: bool,
    /// `&mut` stands in front, so a part of a list may follow (`&mut arr[1..4]`).
    part_ok: bool,
    /// The types, with a trait, that take it with two sets of type arguments that can become the same (Plan D8).
    by_type: HashSet<(String, String)>,
    /// The versions of free functions, to be compared with the ones before them: the name, the key, its `over`, the earlier keys.
    chain_later: Vec<(String, String, bool, Vec<String>)>,
    /// The `cat` around the code being checked, the innermost last (section 4, "Scopes").
    scope: Vec<String>,
    /// Every `cat` by its full path, and if it is `pub`.
    cats: HashMap<String, bool>,
    /// The place where a dotted function (`fn sort.quick`) or its default is written: it is private to that place, not to its catalog.
    written_in: HashMap<String, Vec<String>>,
    /// The `set` of each property that does more than keep the value, by its full name (`Person.$set$age`).
    working_sets: HashSet<String>,
    /// The `get` of a property that gives the stored value itself: its full name.
    plain_gets: HashSet<String>,
    /// If each function and constant in a `cat` is `pub`, by its full path (section 5, "Privacy").
    item_pub: HashMap<String, bool>,
    /// `syn Point = (i32, i32);`: each type alias by its full path, with the `cat` it is written in.
    type_aliases: HashMap<String, (TypeName, Vec<String>)>,
    /// `import zoo.Lion;` makes `Lion` a type name too: the alias's full name, and the full name of the class it means.
    type_imports: HashMap<String, String>,
    /// `cat zoo { Pair<T> impl Named { .. } }` for a `Pair` of another `cat`: the place of the block (`zoo.Pair`), and the type.
    block_types: HashMap<String, String>,
    /// `import zoo.Named;` of a trait: where the name stands, and the trait.
    trait_imports: HashMap<String, String>,
    /// The type argument names of the aliases that have them, by full name: `Names` of `syn Names<T> = Map<str, T>`.
    alias_params: HashMap<String, Vec<String>>,
    /// `syn sh = geometry.shapes;`: an alias of a `cat`, and the real `cat`.
    cat_canon: HashMap<String, String>,
    /// Every error so far. Checking goes on after an error in a statement or an item (step 3b).
    errors: Vec<Error>,
    /// Variables, and functions and constants by full path, whose making had an error. A later error in a
    /// statement that uses one may only follow from the first, so it is not shown.
    poisoned_ids: HashSet<usize>,
    poisoned_items: HashSet<String>,
    /// The methods that std wrote in C* in a block for `Option` or `Result` (`src/std/core_blocks.cst`), as `Option.map`. They
    /// are known before any function is declared, so a program cannot give the type a second one.
    block_methods: HashSet<String>,
    /// Every `struct` by its full path, its declaration, and the checked values of its fields (section 5).
    struct_ids: HashMap<String, usize>,
    struct_decls: Vec<StructDecl>,
    struct_defaults: Vec<Vec<Option<Expr>>>,
    /// The `cat var`s with fields of each class, and the last names of all of them (`props.rs`).
    groups: Vec<Vec<String>>,
    group_names: HashSet<String>,
    /// The classes whose field values are checked already.
    starts_known: HashSet<usize>,
    /// The parent of each class, by its place in `types.structs` (step I).
    parents: Vec<Option<usize>>,
    /// The full names of the `prot` fields and functions.
    prot_items: HashSet<String>,
    /// The full names of the methods that mention `Self`, which a child does not get.
    self_methods: HashSet<String>,
    /// The expression being checked is the object of a spread, where an unfinished class may be built.
    spread_base: bool,
    /// The keys of the methods without a body that unfinished classes leave (step Ib).
    no_body: HashSet<String>,
    /// Every `union` and `enum` by its full path, and its declaration (section 7).
    union_ids: HashMap<String, usize>,
    union_decls: Vec<UnionDecl>,
    /// Every trait by its full path (section 6), and the types that got one with `i32 impl Drawable`.
    trait_decls: HashMap<String, TraitDecl>,
    /// The traits with type arguments, taken out of `trait_decls` once their bodies are copied into the classes.
    generic_traits: HashMap<String, TraitDecl>,
    /// The type of the parent of each class, with its type arguments: `Box2<i32>` for `class IntBox inher Box2<i32>`.
    parent_tys: Vec<Option<Ty>>,
    impl_types: HashSet<String>,
    /// The functions of std whose argument is a `$Pattern`.
    pattern_fns: HashSet<String>,
    /// The types of the `native type` lines of std: the head, and how many type arguments.
    native_types: HashMap<String, (Head, usize)>,
    /// The traits of each class and of each type with `i32 impl ...`, with the ones they build on and the `!`
    /// of the header; and the methods where a class promises more, with `Some` or `Ok` (section 6).
    owner_traits: HashMap<String, Vec<(String, bool)>>,
    /// The traits a class has under a condition: `Stack<T impl Drawable> impl Drawable { ... }` (section 6).
    cond_traits: Vec<CondTrait>,
    /// The functions of a block that gives a trait to a built-in type with type arguments (`Vec<T impl X> impl X { .. }`).
    trait_block_fns: HashSet<String>,
    /// A method that a program gives a text type in a trait block, with the name and the arguments of a library method: the
    /// name of it, and the key of the function. A call `t.trim()` means the library method, the trait has this one.
    trait_only: HashMap<String, String>,
    /// The type arguments that such a block named, by the type and the trait: `T` of `Vec<T> impl Holder<T>`.
    block_params: HashMap<(String, String), Vec<usize>>,
    /// The block with a trait that a function stands in, by the key of the function.
    fn_blocks: HashMap<String, DeclId>,
    /// How many headers of such blocks had an error that the functions of the block report too.
    header_errors: usize,
    promised: HashMap<(String, String, usize), &'static str>,
    /// The functions inside a `cat fn` of a class, for `desugar_chain`.
    chain_names: std::cell::RefCell<(usize, std::rc::Rc<HashSet<String>>)>,
    /// The bodies of the traits for operators (`operator_defaults`): the trait and its method, with the key of the function and
    /// whether it may panic.
    op_defaults: HashMap<(String, String), (String, bool)>,
    /// The bodies of traits that are one function for every type with the trait (`one_for_all`).
    shared_bodies: Vec<Function>,
    /// The methods of traits that do not say what they give, and the bodies that tell it (`results.rs`).
    open_results: Vec<(crate::results::Place, DeclId)>,
    /// What a structure asks of a type argument: the type, the trait, its `!`, the structure and the line.
    structure_questions: Vec<(Ty, String, bool, String, usize)>,
    /// The types that stand in a `|`, each with its line (`errors.rs`).
    joins_asked: Vec<(Ty, usize)>,
    /// The unions whose cases are looked at just now, so that one that holds itself has an end (`checker/shared.rs`).
    asking_cases: std::cell::RefCell<Vec<(String, Vec<String>)>>,
    /// The traits that a union was asked for and has from its cases. `None` is `Result`.
    case_traits: std::cell::RefCell<std::collections::BTreeSet<(Option<usize>, String)>>,
    /// The unions that were used as a child of a class, with the line.
    case_children: Vec<(Ty, usize)>,
    trait_sigs: HashMap<String, generics::TraitSig>,
    /// The names of the type arguments that can be seen here: `T` in a generic function, `Self` in a trait.
    type_params: Vec<HashMap<String, Ty>>,
    /// The version that a call with a lambda means, or why there is none, by `call_site`, in the function that is checked now.
    picked: HashMap<String, Result<String>>,
    /// The keys of `var m = ['a': 1]`, by the id of the variable: `m['a']` then needs no `!`.
    fixed_locals: HashMap<usize, Vec<String>>,
    /// The variables that keep a lazy list made with `peekable()` (LB4b).
    peekable_locals: HashSet<usize>,
    /// The variables with a lazy list, by their `id`, and what is known of that list.
    lazy_locals: HashMap<usize, std::rc::Rc<crate::ast::KeptLoop>>,
    /// The lines of `$Iter` with `&mut self`.
    loop_changes: HashSet<String>,
    types: Types,
    fns: HashMap<String, Sig>,
    /// The `const fn`s of the program, for the calls that run while compiling.
    const_defs: constfn::ConstDefs,
    const_decls: Vec<Const>,
    const_index: HashMap<String, usize>,
    /// `var PRIMES = sieve(100);` outside every function, by its full path and by the names of its imports.
    globals: HashMap<String, globals::Global>,
    /// The names that an `import` gave to a constant, before `path_aliases` has checked the line.
    const_imports: HashSet<String>,
    const_state: Vec<ConstState>,
    /// What the helper program and the checker tell each other (`helper.rs`).
    plan: crate::helper::Plan,
    /// The last constant failed because the evaluator cannot run its code, so a helper program can try.
    const_beyond: std::cell::Cell<bool>,
    scopes: Vec<HashMap<String, Local>>,
    /// Types made for `None` and the like: they must be known at the end of the function.
    /// The repeated values of the `fn [;]` calls: the language clones such a value, as in `Vec[x; n]`, so its type is not
    /// asked for `Clone`.
    fill_values: Vec<Ty>,
    unknowns: Vec<(Ty, usize)>,
    /// The results of lambdas that never come back, each with its line. What nothing else decides gives nothing.
    never_back: Vec<(Ty, usize)>,
    /// What the next method call must give, when that is known: its arguments may need it.
    call_gives: Option<Ty>,
    safe_loops: Vec<SafeLoop>,
    /// More than 0 inside `trust { }`.
    trusting: usize,
    /// How many calls of methods are being checked around this place, and the line of std that the last one means (`Expr::line_key`).
    method_depth: usize,
    line_chosen: Option<(usize, String)>,
    /// Set just before checking an expression whose value is used in place, not moved out:
    /// the inside of `&`, the receiver of a method, an argument of `print`.
    place_ok: bool,
    /// Set just before checking the list of a `for`, where `enumerate()` may stand.
    /// The fresh types of a call for a type argument `P impl Iterator<T>`: a lazy list may fill them, as it may fill `impl Iterator<T>`.
    iter_vars: Vec<(Ty, Ty)>,
    /// The fresh types of a call for a type argument whose bound has type arguments, as `H impl Holder<T>`: the type, the
    /// trait, and the type arguments the call asks for (step GB1).
    bound_vars: Vec<(Ty, String, Vec<Ty>)>,
    /// The type arguments of the traits, by the text of the trait in the program: `Holder<Vec<i32>>`.
    trait_args: HashMap<String, Vec<TypeName>>,
    /// The sizes that are longer than a name or a number, by their text (`Program::sizes`).
    sizes: HashMap<String, Expr>,
    /// What a class gave to a trait with type arguments in its header, as written, with the scope of the class.
    trait_given: HashMap<(String, String), Vec<Given>>,
    /// The traits that a class gets from blocks outside its header, by the name of the class.
    outside: HashMap<String, Vec<traits::Wanted>>,
    /// `class Deg impl As<f64>`: owner, key of the trait (`src/native.rs`), the type written, scope, line, and the text.
    native_headers: Vec<(String, &'static str, TypeName, Vec<String>, usize, String, Option<Vec<usize>>)>,
    /// How many of `types.conv_targets` the declarations named; the rest came from calls (`asked_conversions`).
    conversions_done: usize,
    /// The methods of traits with a default that has an error: a call that needs it makes no new one.
    bad_defaults: HashSet<(String, String)>,
    /// A method that a type writes for a trait whose method has defaults: the declaration, the trait, and its method.
    trait_defaults: Vec<(DeclId, String, Function)>,
    /// Where to read a default (function, place) that was taken from a trait or a parent.
    default_scopes: HashMap<(DeclId, usize), Vec<String>>,
    iter_ok: bool,
    /// Set while the lazy list of a kept `Iterator<T>` is checked: its lambdas must own what they use (spec issue 114).
    lazy_owned: bool,
    next_local: usize,
    /// The part that `through_borrow` gave last was copied out of a borrow, and the names that hold such a part.
    copied_part: bool,
    /// Can the sides of an `a | b` become lines of their own here (`sides`)? In a `match` and an `if` they can.
    may_split: bool,
    copied_names: HashSet<usize>,
    ret: Ty,
    /// The first line in this function that can panic, and why.
    first_panic: Option<(usize, String)>,
    follows: bool,
    checks: Vec<Check>,
    /// The loops that have a `break`.
    broken: HashSet<usize>,
    /// Variables that a check of section 8 has shown are not 0 here, so dividing by them needs no `!`.
    nonzero: Vec<(usize, String)>,
    /// Loops `for (r, c) in g.neighbors(...)`: the ids of `g`, `r` and `c`. `g[r, c]` needs no `!` there.
    safe_grids: Vec<(usize, usize, usize)>,
    /// The arguments of lambdas that get a position inside a grid: the id of the argument, and of the grid.
    inside: HashMap<usize, usize>,
    /// The next expression may be an `f#(x)`: nobody needs its value.
    discard_ok: bool,
    /// The lambdas around the code being checked, the innermost last.
    lambdas: Vec<LambdaCtx>,
    /// The ids of the arguments of the function being checked.
    /// Inside a `memo fn`: the function as it is called from outside, and the one that looks the answer up first.
    memo: Option<(String, String)>,
    param_ids: HashSet<usize>,
}

const VOID: Ty = Ty::Prim(Prim::Void);
const BOOL: Ty = Ty::Prim(Prim::Bool);
const REF_STR: Ty = Ty::Prim(Prim::RefStr);
const STR: Ty = Ty::Prim(Prim::Str);
const CHAR: Ty = Ty::Prim(Prim::Char);
const ACHAR: Ty = Ty::Prim(Prim::Achar);
const REF_ASCII: Ty = Ty::Prim(Prim::RefAscii);
const ASCII: Ty = Ty::Prim(Prim::Ascii);

/// The names that a message lists, or that there are none.
fn said_names<S: AsRef<str>>(names: &[S]) -> String {
    if names.is_empty() { "no arguments".to_string() } else { names.iter().map(AsRef::as_ref).collect::<Vec<_>>().join(", ") }
}

/// A class that means to point at another object of its kind holds it instead, as in C# or Java. So the message names both ways out.
fn endless_message(name: &str) -> String {
    format!("`{name}` holds a `{name}` inside itself, so it would never end in size; if it owns the other one, put a `Box` or a `Vec` around it; if it only points at it, store a `Spot` into a `Pool`, or a `Weak`")
}

impl Checker {
    // -- Types and unifying ----------------------------------------------------------------------

    fn mismatch(&mut self, expected: Ty, found: Ty, line: usize, what: &str) -> Error {
        // `[usize; 3]`, not `[usize; n]`, once the call knows its `n`.
        let (expected, found) = (self.types.with_consts(expected), self.types.with_consts(found));
        let (e, f) = (self.types.resolved(expected), self.types.resolved(found));
        let hint = match (e, f, self.types.kind(e), self.types.kind(f)) {
            (Ty::Prim(Prim::RefStr), Ty::Prim(Prim::Str), _, _) => " (write `&` in front to borrow it)".to_string(),
            (Ty::Prim(_), Ty::Var(_), K::Float, K::Int) => " (a whole number never becomes a decimal, write `5.0`)".to_string(),
            (Ty::Prim(_), Ty::Var(_), K::Int, K::Float) => " (a decimal never becomes a whole number)".to_string(),
            (Ty::Prim(to), Ty::Prim(from), _, _) if lossless(from, to) && from != to => {
                format!(" (write `as {}`)", to.name())
            }
            _ => self.any_mark_hint(expected, found),
        };
        let message =
            format!("{what}: expected {}, found {}{hint}", self.types.describe(expected), self.types.describe(found));
        Error::new(line, "type-mismatch", message)
    }

    /// `&any Loader` never panics, so a class with `impl Loader!` does not fit.
    fn any_mark_hint(&self, expected: Ty, found: Ty) -> String {
        let inside = |ty: Ty| self.types.parts(ty).filter(|(head, _)| matches!(head, Head::Ref | Head::RefMut | Head::Box)).map(|(_, parts)| parts[0]);
        let (Some(wanted), Some(given)) = (inside(expected), inside(found)) else { return String::new() };
        if matches!((self.types.parts(expected), self.types.parts(wanted), self.types.parts(given)), (Some((Head::Box, _)), Some((Head::AnyTrait(..), _)), Some((Head::Param(_), _)))) {
            return format!(" ({} may hold a borrow, and this box may not; take a {} as the argument)", self.types.describe(given), self.types.describe(expected).trim_matches('`'));
        }
        let Some((Head::AnyTrait(index, false), _)) = self.types.parts(wanted) else { return String::new() };
        let info = &self.types.traits[index];
        let marked = matches!(self.types.parts(given), Some((Head::AnyTrait(from, true), _)) if from == index) || self.traits_of(given).iter().any(|(name, marked)| *marked && *name == info.name);
        if marked { format!(" ({} may panic, and `any {}!` is the type that takes it)", self.types.describe(given), info.name) } else { String::new() }
    }

    fn decided(&self, bound: (Prim, usize), wanted: Prim, line: usize, what: &str) -> Error {
        // `for code in ["a", "b"] { run(code); }`: the text is owned, and `run` only reads it.
        let hint = match (bound.0, wanted) {
            (Prim::Str, Prim::RefStr) | (Prim::Ascii, Prim::RefAscii) => " (borrow it with `&`)",
            _ => "",
        };
        let message = format!(
            "{what}: the type was decided as `{}` on line {}, but here it must be `{}`{hint}",
            bound.0.name(),
            crate::files::line(bound.1),
            wanted.name()
        );
        Error::new(line, "type-decided", message)
    }

    /// Makes two types the same, or says why that cannot be. `expected` comes first.
    fn unify(&mut self, expected: Ty, found: Ty, line: usize, what: &str) -> Result<Ty> {
        if let Some(ty) = self.coerce_to_slice(expected, found, line)? {
            return Ok(ty);
        }
        // A `&mut T` is lent on as a shared `&T` where one is expected (section 3).
        if let (Some((Head::Ref, wanted)), Some((Head::RefMut, given))) = (self.types.parts(expected), self.types.parts(found)) {
            self.unify(wanted[0], given[0], line, what)?;
            return Ok(expected);
        }
        // The same for a text: `&str` is a type of its own here.
        if let (K::RefStr | K::RefAscii, Some((Head::RefMut, given))) = (self.kind(expected), self.types.parts(found)) {
            if self.owned_text(expected).is_some_and(|(kind, _)| kind == self.kind(given[0])) {
                return Ok(expected);
            }
        }
        if let Some(ty) = self.fit_function(expected, found, line, what)? {
            return Ok(ty);
        }
        match self.types.unify(expected, found, line) {
            Ok(ty) => Ok(ty),
            Err(UnifyError::Decided { bound, wanted }) => Err(self.decided(bound, wanted, line, what)),
            Err(UnifyError::Mismatch) => Err(self.mismatch(expected, found, line, what)),
        }
    }

    /// `&Vec<T>` and `&[T; N]` fit where `&[T]` is asked for, and `&mut` ones where `&mut [T]` is.
    fn coerce_to_slice(&mut self, expected: Ty, found: Ty, line: usize) -> Result<Option<Ty>> {
        let (Some((expected_head, expected_args)), Some((found_head, found_args))) =
            (self.types.parts(expected), self.types.parts(found))
        else {
            return Ok(None);
        };
        let wants_mut = match expected_head {
            Head::Ref => false,
            Head::RefMut => true,
            _ => return Ok(None),
        };
        let has_mut = match found_head {
            Head::Ref => false,
            Head::RefMut => true,
            _ => return Ok(None),
        };
        if wants_mut && !has_mut {
            return Ok(None);
        }
        if let (Some((Head::FixedMap(None), wanted)), Some((Head::FixedMap(_), have))) =
            (self.types.parts(expected_args[0]), self.types.parts(found_args[0]))
        {
            self.unify(wanted[0], have[0], line, "the keys of the fixed map")?;
            self.unify(wanted[1], have[1], line, "the values of the fixed map")?;
            return Ok(Some(expected));
        }
        let (Some((Head::Slice, wanted)), Some((inner, have))) =
            (self.types.parts(expected_args[0]), self.types.parts(found_args[0]))
        else {
            return Ok(None);
        };
        if !matches!(inner, Head::Vec | Head::Array(_) | Head::Slice) {
            return Ok(None);
        }
        self.unify(wanted[0], have[0], line, "the items of the list")?;
        Ok(Some(expected))
    }

    /// `fn` fits where `fn!` or `mut fn` is asked for, but not the other way round (section 3).
    fn fit_function(&mut self, expected: Ty, found: Ty, line: usize, what: &str) -> Result<Option<Ty>> {
        let (Some((Head::Fn { panics: ep, mutable: em, owned: eo, lent: el, sent: es }, wanted)), Some((Head::Fn { panics: fp, mutable: fm, owned: fo, lent: fl, sent: fs }, have))) =
            (self.types.parts(expected), self.types.parts(found))
        else {
            return Ok(None);
        };
        if wanted.len() == have.len() && wanted.iter().zip(&have).take(have.len() - 1).any(|(a, b)| self.is_kept_fn(*a) && self.is_fn(*b) && !self.is_kept_fn(*b)) {
            return Err(Error::not_supported(line, "a function from a variable, where the function that it takes is kept; give the function by its name; this is"));
        }
        if (ep, em, eo, el, es) == (fp, fm, fo, fl, fs) {
            return Ok(None);
        }
        // A kept function can be lent where a borrowed one is wanted, but a borrowed one cannot be kept (B1).
        if eo && (!fo || fl && !el) {
            let message = format!("{what}: this is kept, so it must own what it uses, but this function only borrows; give a lambda with a list, as in `fn(x; name) => ...`");
            return Err(Error::new(line, "not-owned", message));
        }
        if eo && es != fs {
            let message = if es { "a function from a variable or a field, where it goes to another thread," } else { "keeping a function that also goes to another thread" };
            return Err(Error::not_supported(line, &format!("{message} is")));
        }
        if wanted.len() != have.len() || (fp && !ep) || (fm && !em) {
            let why = if fp && !ep {
                " (it can panic, but this place promised not to)"
            } else if fm && !em {
                " (it changes things outside, but this place promised not to)"
            } else {
                ""
            };
            let message = format!("{what}: expected {}, found {}{why}", self.types.describe(expected), self.types.describe(found));
            return Err(Error::new(line, "type-mismatch", message));
        }
        for (a, b) in wanted.iter().zip(&have) {
            self.unify(*a, *b, line, what)?;
        }
        Ok(Some(expected))
    }

    /// Does this type hold a function anywhere?
    fn has_fn(&self, ty: Ty) -> bool {
        match self.types.parts(ty) {
            Some((Head::Fn { .. }, _)) => true,
            Some((_, parts)) => parts.iter().any(|part| self.has_fn(*part)),
            None => false,
        }
    }

    /// The items of a kept range or `Iterator<T>`, or of a range behind `&mut`: what the loop does not reach stays in it.
    fn kept_items(&self, ty: Ty) -> Option<Ty> {
        match self.types.parts(ty) {
            Some((Head::Range | Head::RangeFrom | Head::DynIter, parts)) => Some(parts[0]),
            Some((Head::RefMut, whole)) => match self.types.parts(whole[0]) {
                Some((Head::Range | Head::RangeFrom, parts)) => Some(parts[0]),
                _ => None,
            },
            _ => None,
        }
    }

    /// A kept range or `Iterator<T>` where a lazy list is wanted: the same value, seen as the lazy list of its items.
    pub(super) fn lazy_view(&mut self, expr: &mut Expr, ty: Ty) -> Ty {
        // Your own iterator, not borrowed, is a lazy list as it is (section 9).
        if matches!(self.types.parts(ty), Some((Head::Struct(_), _))) {
            if let Some(item) = self.class_items(ty) {
                let view = self.types.con(Head::Iter, vec![item]);
                expr.ty = view;
                return view;
            }
        }
        let Some((Head::Range | Head::RangeFrom | Head::DynIter, parts)) = self.types.parts(self.peel(ty).0) else { return ty };
        let (line, item) = (expr.line, parts[0]);
        let view = self.types.con(Head::Iter, vec![item]);
        let inner = std::mem::replace(expr, Expr::new(ExprKind::Unit, line));
        *expr = Expr::typed(ExprKind::RangeIter(Box::new(inner)), line, view);
        view
    }

    fn is_fn(&self, ty: Ty) -> bool {
        matches!(self.types.parts(self.peel(ty).0), Some((Head::Fn { .. }, _)))
    }

    /// A function that owns what it uses (B1).
    fn is_kept_fn(&self, ty: Ty) -> bool {
        matches!(self.types.parts(ty), Some((Head::Fn { owned: true, .. }, _)))
    }

    /// A function that only borrows what it uses, anywhere in this type (B1).
    fn has_borrowed_fn(&self, ty: Ty) -> bool {
        match self.types.parts(ty) {
            Some((Head::Fn { owned, .. }, _)) => !owned,
            Some((_, parts)) => parts.iter().any(|part| self.has_borrowed_fn(*part)),
            None => false,
        }
    }

    /// The same type, with functions that may borrow what they use: `fn(i32) from .on_end`, and the field with that name (section 13).
    fn lent_fn(&mut self, ty: Ty) -> Ty {
        match self.types.parts(ty) {
            Some((Head::Fn { panics, mutable, .. }, parts)) => self.types.con(Head::Fn { panics, mutable, owned: true, lent: true, sent: false }, parts),
            Some((head, parts)) if !parts.is_empty() => {
                let parts = parts.into_iter().map(|part| self.lent_fn(part)).collect();
                self.types.con(head, parts)
            }
            _ => ty,
        }
    }

    /// The same type, with the functions inside it owned, and the outer one too when `top` (B1). A field, a result
    /// and a function inside another type keep it; a kept argument too.
    fn owned_fn(&mut self, ty: Ty, top: bool) -> Ty {
        match self.types.parts(ty) {
            Some((Head::Fn { panics, mutable, lent, sent, .. }, parts)) => self.types.con(Head::Fn { panics, mutable, owned: top, lent: lent && top, sent: sent && top }, parts),
            Some((head, parts)) if !parts.is_empty() => {
                let parts = parts.into_iter().map(|part| self.owned_fn(part, true)).collect();
                self.types.con(head, parts)
            }
            _ => ty,
        }
    }

    /// `timer.on_end`: a field of a struct that holds a function, and no method with that name (B1).
    fn field_fn(&mut self, target: &Expr, name: &str) -> bool {
        let Some(ty) = self.peek_type(target) else { return false };
        let Some((Head::Struct(id) | Head::AnyClass(id), _)) = self.types.parts(self.peel(ty).0) else { return false };
        let class = self.types.structs[id].name.clone();
        if self.versions.contains_key(&format!("{class}.{name}")) || self.inherited_method(&class, name).is_some() {
            return false;
        }
        match self.find_field(id, name) {
            Some((at, _, index)) => self.is_fn(self.types.structs[at].fields[index].1),
            None => false,
        }
    }

    /// A variable and the number of the scope it is in.
    fn lookup_depth(&self, name: &str) -> Option<(Local, usize)> {
        self.scopes.iter().enumerate().rev().find_map(|(depth, scope)| scope.get(name).map(|local| (*local, depth))).filter(|(local, _)| local.constant.is_none())
            .or_else(|| self.global_local(name).map(|local| (local, usize::MAX)))
    }

    /// A lambda with a list after `;` may use only what the list names from outside (section 3).
    fn listed(&mut self, name: &str, depth: usize, line: usize) -> Result<()> {
        // A lambda without a list borrows what it uses from outside (B1).
        let ty = self.scopes.get(depth).and_then(|scope| scope.get(name)).map(|local| local.ty);
        for lambda in self.lambdas.iter_mut() {
            if lambda.list_base.is_none() && depth < lambda.scope_base && lambda.outside.is_none() {
                lambda.outside = Some((name.to_string(), line));
            }
            if depth < lambda.scope_base {
                lambda.used.extend(ty);
            }
        }
        if self.lambdas.iter().any(|lambda| lambda.list_base.is_some_and(|base| depth < base)) {
            let message = format!("`{name}` is not in the list of this lambda; add it after the `;`, as `{name}` or `&{name}`");
            return Err(Error::new(line, "not-in-list", message));
        }
        Ok(())
    }

    /// A lambda that changes a variable from outside, or calls an outside `mut fn`, must be a `mut fn` itself.
    fn changes_outside(&self, name: &str, depth: usize, calls: bool, line: usize) -> Result<()> {
        if self.lambdas.iter().any(|lambda| depth < lambda.scope_base && !lambda.mutable) {
            let what = if calls { format!("calls `{name}`, a `mut fn` from outside it") } else { format!("changes `{name}`, which is outside it") };
            let message = format!("this lambda {what}, so it must be written `mut fn(...)`");
            return Err(Error::new(line, "needs-mut-fn", message));
        }
        Ok(())
    }

    /// A call of a `fn!` argument of this function: the caller already has the mark. In a lambda, the lambda needs `!`.
    fn note_arg_panic(&mut self, line: usize, why: &str) {
        if self.trusting > 0 {
            return;
        }
        if let Some(lambda) = self.lambdas.last_mut() {
            lambda.arg_panic.get_or_insert((line, why.to_string()));
        }
    }

    /// Passing a `fn!` value on marks the function, unless it is an argument of this function (section 3).
    fn passed_on(&mut self, value: &Expr) {
        if !matches!(self.types.parts(value.ty), Some((Head::Fn { panics: true, .. }, _))) {
            return;
        }
        // A kept one is copied, so its name may stand in a `clone` (`shares`).
        let whole = match &value.kind {
            ExprKind::Method { target, path, .. } if path.len() == 1 && path[0] == "clone" => target,
            _ => value,
        };
        match &whole.kind {
            ExprKind::Lambda { .. } => {}
            ExprKind::Name(name) if self.lookup(name).is_some_and(|local| self.param_ids.contains(&local.id)) => {
                let why = format!("it passes on `{name}!`");
                self.note_arg_panic(value.line, &why);
            }
            _ => self.note_panic(value.line, "it passes on a `fn!` value"),
        }
    }

    fn local(&mut self, ty: Ty, mutable: bool) -> Local {
        self.next_local += 1;
        Local { ty, mutable, id: self.next_local, constant: None, argument: false }
    }

    /// Takes the borrows off a type. Also says how it was borrowed: not at all, shared (`false`) or `&mut` (`true`).
    fn peel(&self, mut ty: Ty) -> (Ty, Option<bool>) {
        let mut how = None;
        while let Some((head, parts)) = self.types.parts(ty) {
            match head {
                Head::Ref => how = how.or(Some(false)),
                Head::RefMut => how = how.or(Some(true)),
                _ => break,
            }
            ty = parts[0];
        }
        (ty, how)
    }

    /// A borrow of a list item, as the user writes it: `&str` for text, else `&T`.
    fn ref_to(&mut self, ty: Ty) -> Ty {
        if self.kind(ty) == K::Str { REF_STR } else { self.types.con(Head::Ref, vec![ty]) }
    }

    /// A fresh type that must be decided by the end of the function.
    fn unknown(&mut self, line: usize) -> Ty {
        let ty = self.types.new_var(Kind::Any);
        self.unknowns.push((ty, line));
        ty
    }

    /// Makes `expected` have the shape `head<...>` with `count` parts, and gives the parts.
    fn shape(&mut self, expected: Ty, head: Head, count: usize, line: usize, what: &str) -> Result<Vec<Ty>> {
        let args: Vec<Ty> = (0..count).map(|_| self.types.new_var(Kind::Any)).collect();
        let shape = self.types.con(head, args.clone());
        self.unify(expected, shape, line, what)?;
        Ok(args)
    }

    fn kind(&self, ty: Ty) -> K {
        self.types.kind(ty)
    }

    fn is_number(&self, ty: Ty) -> bool {
        matches!(self.kind(ty), K::Int | K::Float)
    }

    fn resolve_type(&mut self, name: &TypeName) -> Result<Ty> {
        let _file = crate::files::at(name.line);
        let ty = self.resolve_type_inside(name)?;
        if let Some((head, parts)) = self.types.parts(ty) {
            // A function inside another type is kept, so it owns what it uses (B1). So is one that a function of an unknown body
            // takes or gives: `fn(i32) -> fn(i32) -> i32`.
            if parts.iter().any(|part| self.has_fn(*part)) {
                let parts = parts.into_iter().map(|part| self.owned_fn(part, true)).collect();
                return Ok(self.types.con(head, parts));
            }
        }
        Ok(ty)
    }

    fn resolve_type_inside(&mut self, name: &TypeName) -> Result<Ty> {
        // The result of a library function that never gives one back, such as `exit`. Only std text can write a `$`.
        if name.name == "$never" {
            return Ok(Ty::Never);
        }
        // `Missing | BadNumber`: errors joined in a union (step Eb).
        if name.name == "|" {
            return self.joined_union(&name.args, name.line);
        }
        // `&any Entity` and `Box<any Entity>` (step A). `any` alone has no size.
        if name.name == "any" && !name.args.is_empty() {
            if !name.borrowed {
                let message = format!("`any {}` works only behind `&`, `&mut`, `Box`, `Shared` or `Weak`, because each class has its own size: write `Box<any {}>`", name.args[0].name, name.args[0].name);
                return Err(Error::new(name.line, "wrong-kind", message));
            }
            let inner = self.resolve_any(&name.args[0])?;
            return Ok(self.types.con(if name.mutable { Head::RefMut } else { Head::Ref }, vec![inner]));
        }
        // `impl Iterator<i32>` of an argument: a lazy list of its items (step Gc).
        if let Some(base) = name.name.strip_prefix("impl ") {
            if !self.gives_items(&[], base) {
                return Err(Error::not_supported(name.line, "`impl` as a type here (it works for an argument) is"));
            }
            if name.args.len() != 1 {
                return Err(Error::new(name.line, "wrong-argument-count", format!("`impl {base}<T>` takes the type of its items")));
            }
            let item = self.resolve_type(&name.args[0])?;
            return Ok(self.types.con(Head::Iter, vec![item]));
        }
        // `T` of a generic function, or `Self` in a trait (section 6).
        if name.args.is_empty() {
            if let Some(ty) = self.type_params.iter().rev().find_map(|map| map.get(&name.name).copied()) {
                return Ok(match (name.borrowed, name.mutable) {
                    (false, _) => ty,
                    (true, false) => self.types.con(Head::Ref, vec![ty]),
                    (true, true) => self.types.con(Head::RefMut, vec![ty]),
                });
            }
            // A trait is not a type (section 5, "`any`").
            if self.means_a_trait(&name.name) {
                let message = format!("`{}` is a trait; as a type it needs `any` (`&any {}`), or take a `T impl {}`", name.name, name.name, name.name);
                return Err(Error::new(name.line, "needs-any", message));
            }
        }
        // `Point` where `struct Point { ... }`, the nearest one (section 4, "Finding a name"). `Ordering` in std text is the
        // built-in type, also in a program with a class of that name.
        if !(crate::mode::std_line(name.line) && Prim::from_name(&name.name).is_some()) {
            let found = match self.struct_named(&name.name) {
                Some(id) => Some((Head::Struct(id), self.types.structs[id].params.clone())),
                None => self.union_named(&name.name).map(|id| (Head::Union(id), self.types.unions[id].params.clone())),
            };
            if let Some((head, params)) = found {
                self.type_is_named(&head, name.line);
                // `Shared<any Shape>` and `Weak<any Shape>` (section 5, "`any`"): a pointer of std. Another native class has no such thing.
                if let ([arg], Head::Struct(id)) = (name.args.as_slice(), &head) {
                    if arg.name == "any" && !arg.borrowed && self.struct_decls[*id].native && crate::native::pointer(&self.types.structs[*id].name).is_some() {
                        let inner = self.resolve_any(&arg.args[0])?;
                        let ty = self.types.con(head, vec![inner]);
                        return Ok(match (name.borrowed, name.mutable) {
                            (false, _) => ty,
                            (true, false) => self.types.con(Head::Ref, vec![ty]),
                            (true, true) => self.types.con(Head::RefMut, vec![ty]),
                        });
                    }
                }
                if let (Head::Struct(id), Some(arg)) = (&head, name.args.iter().find(|arg| arg.name == "any" && !arg.borrowed)) {
                    if crate::mode::std_line(self.struct_decls[*id].line) && self.struct_decls[*id].native {
                        return Err(Error::bug(arg.line, &format!("an `any` in a `{}`", name.name)));
                    }
                }
                let args = self.type_args_for(name, &params)?;
                let ty = self.types.con(head, args);
                return Ok(match (name.borrowed, name.mutable) {
                    (false, _) => ty,
                    (true, false) => self.types.con(Head::Ref, vec![ty]),
                    (true, true) => self.types.con(Head::RefMut, vec![ty]),
                });
            }
        }
        // `Point` where `syn Point = (i32, i32);`: the type it names, read in the `cat` of the alias.
        // `Names<i32>` where `syn Names<T> = Map<str, T>;`: the same, with the arguments put in for `T`.
        let alias_params = self.type_alias_params(&name.name);
        if name.args.is_empty() || alias_params.is_some() {
            if let Some((target, scope)) = self.type_alias(&name.name) {
                let params = alias_params.unwrap_or_default();
                if params.len() != name.args.len() {
                    let message = format!("`{}` takes {} type arguments, but got {}", name.name, params.len(), name.args.len());
                    return Err(Error::new(name.line, "wrong-argument-count", message));
                }
                let mut target = if params.is_empty() { target } else { Self::put_in_arguments(&target, &params, &name.args) };
                if name.borrowed {
                    if target.borrowed {
                        return Err(Error::not_supported(name.line, "a borrow of an alias that is a borrow is"));
                    }
                    target.borrowed = true;
                    target.mutable = name.mutable;
                }
                target.line = name.line;
                let outer = std::mem::replace(&mut self.scope, scope);
                let ty = self.resolve_type_inside(&target);
                self.scope = outer;
                return ty;
            }
        }
        let plain = kept::plain_fn(&name.name);
        if let Some(kind) = plain.strip_suffix('!').unwrap_or(plain).strip_suffix("fn") {
            if matches!(kind, "" | "mut ") {
                let mut parts = Vec::new();
                for arg in &name.args {
                    parts.push(self.resolve_type(arg)?);
                }
                let head = Head::Fn { panics: name.name.ends_with('!'), mutable: kind == "mut ", owned: false, lent: false, sent: false };
                let ty = self.types.con(head, parts);
                if !self.fn_borrow_ok(ty) {
                    return Err(Error::not_supported(name.line, "a function type whose result is a borrow from more or less than one argument is"));
                }
                return Ok(ty);
            }
        }
        // `--core-only`: a std name is unknown, as if it was never written.
        if crate::mode::hidden(&name.name) {
            let message = format!("there is no type called `{}`", name.name);
            return Err(Error::new(name.line, "unknown-name", message));
        }
        if let Some((head, wanted)) = self.native_types.get(&name.name).copied() {
            // `FixedMap<K, V, 2>` has its size as an array has. `&FixedMap<K, V>` takes one of any size (section 9).
            let sized = matches!(head, Head::FixedMap(_)) && name.args.len() == wanted + 1;
            if name.args.len() != wanted && !sized {
                let message = format!("`{}` takes {wanted} type{}, but got {}", name.name, if wanted == 1 { "" } else { "s" }, name.args.len());
                return Err(Error::new(name.line, "wrong-argument-count", message));
            }
            if matches!(head, Head::FixedMap(_)) && !name.borrowed && !sized {
                let message = format!("the size of the `{0}` is missing, write it as in `{0}<str, i32, 2>`; only `&{0}<str, i32>` takes any size", name.name);
                return Err(Error::new(name.line, "wrong-argument-count", message));
            }
            let head = if sized { Head::FixedMap(Some(self.size_argument(&name.args[wanted])?)) } else { head };
            let mut args = Vec::new();
            for arg in &name.args[..wanted] {
                // `Box<any Shape>` (section 5): a `Box` holds a value of any size.
                let any = head == Head::Box && arg.name == "any" && !arg.borrowed;
                args.push(if any { self.resolve_any(&arg.args[0])? } else { self.resolve_type(arg)? });
            }
            // The text keys of a fixed map are literals, so `&str`.
            if matches!(head, Head::FixedMap(_)) && args[0] == STR {
                args[0] = REF_STR;
            }
            if head == Head::DynIter && self.has_borrow(args[0]) {
                let message = format!("an `{}` is kept, so its items must be owned, but {} is borrowed", name.name, self.types.describe(args[0]));
                return Err(Error::new(name.line, "not-owned", message));
            }
            let ty = self.types.con(head, args);
            return Ok(match (name.borrowed, name.mutable) {
                (false, _) => ty,
                (true, false) => self.types.con(Head::Ref, vec![ty]),
                (true, true) => self.types.con(Head::RefMut, vec![ty]),
            });
        }
        if name.name == "[" {
            let wanted = if name.args.get(1).is_some_and(|arg| arg.name.starts_with("#size:")) { 2 } else { 1 };
            if name.args.len() != wanted {
                return Err(Error::new(name.line, "wrong-argument-count", format!("a list takes one type, but got {}", name.args.len())));
            }
        }
        // `$Pattern` in std text: a `&str` that is a pattern of `Regex`, checked while compiling (`pattern_fns`).
        if name.name == "$Pattern" {
            return Ok(REF_STR);
        }
        if name.name == "ascii" {
            return match (name.borrowed, name.mutable) {
                (false, _) => Ok(ASCII),
                (true, false) => Ok(REF_ASCII),
                (true, true) => Ok(self.types.con(Head::RefMut, vec![ASCII])),
            };
        }
        if name.name == "(" {
            let mut args = Vec::new();
            for arg in &name.args {
                args.push(self.resolve_type(arg)?);
            }
            // `&mut (i32, str)`.
            let ty = self.tuple_of(args, name.line)?;
            return Ok(match (name.borrowed, name.mutable) {
                (false, _) => ty,
                (true, false) => self.types.con(Head::Ref, vec![ty]),
                (true, true) => self.types.con(Head::RefMut, vec![ty]),
            });
        }
        if name.name == "[" {
            let elem = self.resolve_type(&name.args[0])?;
            // `[T; size]` where `size` is a `const` argument of the class (spec section 6).
            if let Some(word) = name.args.get(1).and_then(|arg| arg.name.strip_prefix("#size:")) {
                let size = self.named_size(word, "an array", name.line)?;
                let array = self.types.con(Head::Array(size), vec![elem]);
                return Ok(match (name.borrowed, name.mutable) {
                    (false, _) => array,
                    (true, false) => self.types.con(Head::Ref, vec![array]),
                    (true, true) => self.types.con(Head::RefMut, vec![array]),
                });
            }
            return match name.size {
                Some(size) if size > 1 << 32 => Err(Error::not_supported(name.line, "an array this big is")),
                Some(size) => {
                    let array = self.types.con(Head::Array(size), vec![elem]);
                    Ok(match (name.borrowed, name.mutable) {
                        (false, _) => array,
                        (true, false) => self.types.con(Head::Ref, vec![array]),
                        (true, true) => self.types.con(Head::RefMut, vec![array]),
                    })
                }
                // `iter(self)` and `items: [T]` in a line of std: any list, as a value.
                None if !name.borrowed && crate::mode::std_line(name.line) => {
                    let elem = self.resolve_type(&name.args[0])?;
                    Ok(self.types.con(Head::Slice, vec![elem]))
                }
                None if !name.borrowed => {
                    let message = "`[T]` alone cannot be a type, a list that is borrowed is `&[T]`";
                    Err(Error::new(name.line, "slice-needs-borrow", message))
                }
                None => {
                    let slice = self.types.con(Head::Slice, vec![elem]);
                    Ok(self.types.con(if name.mutable { Head::RefMut } else { Head::Ref }, vec![slice]))
                }
            };
        }
        if name.name == "$Own" && crate::mode::std_line(name.line) {
            let inner = self.resolve_type(&name.args[0])?;
            return Ok(self.types.con(Head::Own, vec![inner]));
        }
        if name.name == "$Unsigned" && crate::mode::std_line(name.line) {
            let inner = self.resolve_type(&name.args[0])?;
            return Ok(self.types.con(Head::Unsigned, vec![inner]));
        }
        let Some(prim) = Prim::from_name(&name.name) else {
            // A second name that leads back to itself: its own line has the error.
            if self.poisoned_fn(&name.name) {
                return Err(Error::poisoned(name.line));
            }
            let mut message = format!("there is no type called `{}`", name.name);
            // A name that an older draft gave to a library type.
            if let Some((_, now)) = OLD_TYPE_NAMES.iter().find(|(old, _)| *old == name.name) {
                message.push_str(&format!("; it is called `{now}`"));
            }
            // `Box<..>` where the program has a trait called `Box`: the name of the program is nearer than the one of std.
            if self.trait_named(&self.scope.clone(), &name.name).is_some() {
                let message = format!("`{}` is a trait here, not a type; a borrow of any type that has it is `&any {}`", name.name, name.name);
                return Err(Error::new(name.line, "wrong-kind", message));
            }
            if name.name == "any" {
                message.push_str("; `any` stands before the name of an open class or a trait, as in `&any Entity`");
            }
            return Err(Error::new(name.line, "unknown-name", message));
        };
        if !name.args.is_empty() && !crate::mode::std_line(name.line) {
            return Err(Error::new(name.line, "wrong-argument-count", format!("`{}` takes no type arguments", name.name)));
        }
        if name.borrowed {
            // `&i32` and `&mut usize`: a borrow of a plain value (section 3).
            if prim.is_int() || prim.is_float() || matches!(prim, Prim::Bool | Prim::Char | Prim::Achar) {
                let head = if name.mutable { Head::RefMut } else { Head::Ref };
                return Ok(self.types.con(head, vec![Ty::Prim(prim)]));
            }
            if prim == Prim::Str && name.mutable {
                return Ok(self.types.con(Head::RefMut, vec![STR]));
            }
            if matches!(prim, Prim::Ordering | Prim::StrPos | Prim::OutOfRange | Prim::NotANumber | Prim::Utf8Error) {
                return Ok(self.types.con(if name.mutable { Head::RefMut } else { Head::Ref }, vec![Ty::Prim(prim)]));
            }
            if prim != Prim::Str {
                return Err(Error::bug(name.line, "a borrowed text of a kind that does not exist"));
            }
            return Ok(REF_STR);
        }
        Ok(Ty::Prim(prim))
    }

    /// The size in `[T; size]` that is a name or a calculation: a number, or the `const` argument of the class around.
    fn named_size(&mut self, word: &str, what: &str, line: usize) -> Result<usize> {
        let Some(ty) = self.type_params.iter().rev().find_map(|map| map.get(word).copied()) else {
            let size = if self.sizes.contains_key(word) { self.long_size(word, line)? } else { self.const_called(word, Prim::Usize, line)? };
            return Self::size_fits(size, what, line);
        };
        let Some((Head::Param(id), _)) = self.types.parts(ty) else {
            return Err(Error::new(line, "type-mismatch", format!("`{word}` is not a number, so it is not a size")));
        };
        if self.types.params[id].const_ty.is_none() {
            return Err(Error::new(line, "type-mismatch", format!("`{word}` is a type, not a number, so it is not a size")));
        }
        if let Some(prim) = self.types.params[id].const_ty.filter(|prim| *prim != Prim::Usize) {
            let message = format!("the size of {what} is a `usize`, but `{word}` is {}: write `const {word}: usize`", self.types.describe(Ty::Prim(prim)));
            return Err(Error::new(line, "type-mismatch", message));
        }
        Ok(crate::types::SIZE_PARAM + id)
    }

    /// The size that is written as a type argument: `FixedMap<str, i32, 2>`.
    fn size_argument(&mut self, arg: &TypeName) -> Result<usize> {
        if let Some(text) = arg.name.strip_prefix("#const:") {
            return Self::size_fits(text.parse().unwrap_or(i128::MAX), "a fixed map", arg.line);
        }
        let known = self.type_params.iter().any(|map| map.contains_key(&arg.name));
        if arg.borrowed || !arg.args.is_empty() || !known && (Prim::from_name(&arg.name).is_some() || self.declared_type(&self.full_of(&arg.name))) {
            return Err(Error::new(arg.line, "type-mismatch", format!("`{}` is a type, not a number, so it is not a size", arg.name)));
        }
        self.named_size(&arg.name, "a fixed map", arg.line)
    }

    fn size_fits(size: i128, what: &str, line: usize) -> Result<usize> {
        match usize::try_from(size) {
            Ok(size) if size <= 1 << 32 => Ok(size),
            Ok(_) => Err(Error::not_supported(line, &format!("{what} this big is"))),
            Err(_) => Err(Error::new(line, "type-mismatch", format!("a size is a `usize`, but this is {size}"))),
        }
    }

    // -- Constants -------------------------------------------------------------------------------

    /// A constant's value. An error marks it as failed, so its uses make no new errors (step 3b).
    fn eval_const(&mut self, index: usize) -> Result<(Value, Option<Prim>)> {
        let running = matches!(self.const_state[index], ConstState::Todo);
        self.const_beyond.set(self.const_beyond.get() && !running);
        let result = self.eval_const_inner(index);
        if result.is_err() && matches!(self.const_state[index], ConstState::Running) {
            self.const_state[index] = ConstState::Failed;
            let name = self.const_decls[index].name.clone();
            self.poisoned_items.insert(name.clone());
            // A helper program can run it. Until then its uses make no errors.
            if self.const_beyond.get() && !matches!(&result, Err(error) if error.code == "cycle") {
                self.plan.later.push(name);
                return Err(Error::poisoned(self.const_decls[index].line));
            }
        }
        result
    }

    fn eval_const_inner(&mut self, index: usize) -> Result<(Value, Option<Prim>)> {
        match &self.const_state[index] {
            ConstState::Done(value, prim) => return Ok((value.clone(), *prim)),
            ConstState::Failed => {
                // A constant that uses one that waits for the helper waits too.
                self.const_beyond.set(self.plan.later.contains(&self.const_decls[index].name));
                return Err(Error::poisoned(self.const_decls[index].line));
            }
            // Its value is not known in the helper. The helper is made again when this matters (`helper::compute`).
            ConstState::Computed => {
                self.plan.need(&self.const_decls[index].name);
                return Ok((Value::Int(1), None));
            }
            ConstState::Running => {
                let item = &self.const_decls[index];
                let message = format!("`{}` needs itself to get its value", item.name);
                return Err(Error::new(item.line, "cycle", message));
            }
            ConstState::Todo => {}
        }
        self.const_state[index] = ConstState::Running;
        let item = self.const_decls[index].clone();
        // The value is read in the `cat` of the constant, not where it is used.
        let outer = std::mem::replace(&mut self.scope, item.scope.clone());
        let known = self.const_value(item.ty.as_ref(), &item.value, item.line);
        self.scope = outer;
        let (value, prim) = known?;
        self.const_state[index] = ConstState::Done(value.clone(), prim);
        Ok((value, prim))
    }

    /// The value of a `const` with the type that is written, if there is one.
    fn const_value(&mut self, ty: Option<&TypeName>, value: &Expr, line: usize) -> Result<(Value, Option<Prim>)> {
        // `const C: Color = Green;`: a name that only the type explains.
        let known = self.eval_known(value);
        let case = match &value.kind {
            ExprKind::Name(_) => true,
            ExprKind::Call { .. } if matches!(&known, Err(error) if error.code == "unknown-name") => true,
            // `Some(Green)`, `[Green, Red]`: the same name deeper in the value.
            _ => {
                let mut found = false;
                value.walk(&mut |inner| {
                    if let ExprKind::Name(name) | ExprKind::Call { name, .. } = &inner.kind {
                        found |= self.union_decls.iter().any(|decl| decl.cases.iter().any(|one| one.name == *name));
                    }
                    !found
                });
                found && matches!(&known, Err(error) if matches!(error.code, "unknown-name" | "not-const"))
            }
        };
        if known.is_err() && case && ty.is_some_and(|name| !matches!(self.resolve_type(name), Ok(Ty::Prim(_)) | Err(_))) {
            self.const_beyond.set(true);
        }
        let mut known = known?;
        // A limit, a suffix and a function have their type already (section 1): `const A: i64 = i32.MAX` is an error.
        if let Some(name) = ty {
            let ty = self.resolve_type(name)?;
            let Ty::Prim(want) = ty else {
                // The literal is checked with this type at each use, and once at the end (`const_literals_check`).
                if matches!(known.value, Value::Written) {
                    return Ok((known.value, None));
                }
                return Err(Error::new(line, "type-mismatch", format!("this is not a value of the type {}", self.types.describe(ty))));
            };
            known = self.known_as(value, known, want)?;
            known.prim = Some(want);
        }
        Ok((known.value, known.prim))
    }

    fn const_fits(&self, value: &Value, prim: Prim, line: usize) -> Result<()> {
        let ok = match value {
            Value::Int(v) if prim.is_int() => {
                let (low, high) = prim.range();
                if *v < low || *v > high {
                    let message = format!("`{v}` does not fit in `{}`", prim.name());
                    return Err(Error::new(line, "literal-too-big", message));
                }
                true
            }
            Value::Float(_) => prim.is_float(),
            Value::Bool(_) => prim == Prim::Bool,
            Value::Char(_) => prim == Prim::Char,
            Value::Str(_) => matches!(prim, Prim::Str | Prim::RefStr),
            Value::Int(_) | Value::Written | Value::Void => false,
        };
        if ok {
            Ok(())
        } else {
            let message = format!("this value does not fit the type `{}`", prim.name());
            Err(Error::new(line, "type-mismatch", message))
        }
    }

    fn eval_binary(&self, op: BinOp, left: Value, right: Value, line: usize) -> Result<Value> {
        let too_big = || Error::new(line, "literal-too-big", "this value is too big");
        let mismatch = || Error::new(line, "type-mismatch", "both sides of this must have the same type");
        Ok(match (left, right) {
            (Value::Int(a), Value::Int(b)) => match op {
                BinOp::Add => Value::Int(a.checked_add(b).ok_or_else(too_big)?),
                BinOp::Sub => Value::Int(a.checked_sub(b).ok_or_else(too_big)?),
                BinOp::Mul => Value::Int(a.checked_mul(b).ok_or_else(too_big)?),
                BinOp::Div | BinOp::Rem if b == 0 => {
                    return Err(Error::new(line, "divide-by-zero", "dividing by zero always panics"));
                }
                BinOp::Div => Value::Int(a / b),
                BinOp::Rem => Value::Int(a % b),
                BinOp::Eq => Value::Bool(a == b),
                BinOp::Ne => Value::Bool(a != b),
                BinOp::Lt => Value::Bool(a < b),
                BinOp::Le => Value::Bool(a <= b),
                BinOp::Gt => Value::Bool(a > b),
                BinOp::Ge => Value::Bool(a >= b),
                _ => return Err(mismatch()),
            },
            (Value::Float(a), Value::Float(b)) => match op {
                BinOp::Add => Value::Float(a + b),
                BinOp::Sub => Value::Float(a - b),
                BinOp::Mul => Value::Float(a * b),
                BinOp::Div => Value::Float(a / b),
                BinOp::Rem => Value::Float(a % b),
                BinOp::Eq => Value::Bool(a == b),
                BinOp::Ne => Value::Bool(a != b),
                BinOp::Lt => Value::Bool(a < b),
                BinOp::Le => Value::Bool(a <= b),
                BinOp::Gt => Value::Bool(a > b),
                BinOp::Ge => Value::Bool(a >= b),
                _ => return Err(mismatch()),
            },
            (Value::Bool(a), Value::Bool(b)) => match op {
                BinOp::And => Value::Bool(a && b),
                BinOp::Or => Value::Bool(a || b),
                BinOp::Eq => Value::Bool(a == b),
                BinOp::Ne => Value::Bool(a != b),
                _ => return Err(mismatch()),
            },
            (Value::Char(a), Value::Char(b)) => compared(op, a.cmp(&b)).ok_or_else(mismatch)?,
            (Value::Str(a), Value::Str(b)) => compared(op, a.cmp(&b)).ok_or_else(mismatch)?,
            _ => return Err(mismatch()),
        })
    }

    /// Turns the name of a constant into the literal it stands for.
    fn const_use(&mut self, name: &str, line: usize, expect: Option<Ty>) -> Result<Option<(ExprKind, Ty)>> {
        let Some(index) = self.const_at(name) else { return Ok(None) };
        // This one is worked out in a later round, so no code that this round runs can use it.
        if self.plan.wait.contains(&self.const_decls[index].name) {
            self.plan.waited.push((self.const_decls[index].name.clone(), self.plan.by.clone()));
            let mut never = crate::helper::never(line);
            let ty = self.expr(&mut never, expect)?;
            return Ok(Some((never.kind, expect.unwrap_or(ty))));
        }
        if matches!(self.const_state[index], ConstState::Computed) {
            let full = crate::helper::function_name(&self.const_decls[index].name);
            // The value of a field is checked before there are functions. When the code of a constant uses that field, this constant
            // goes first (`helper::compute`), and then its value is written here. If not, nothing runs this.
            if !self.versions.contains_key(&full) {
                self.plan.need(&self.const_decls[index].name);
                let mut never = crate::helper::never(line);
                let ty = self.expr(&mut never, expect)?;
                return Ok(Some((never.kind, expect.unwrap_or(ty))));
            }
            let mut call = Expr::new(ExprKind::Call { name: format!("glob.{full}"), marked: false, args: Vec::new(), opens: false, fills: Vec::new() }, line);
            let ty = self.expr(&mut call, expect)?;
            return Ok(Some((call.kind, ty)));
        }
        let (value, prim) = self.eval_const(index)?;
        Ok(Some(match value {
            Value::Int(v) => {
                let ty = match prim {
                    Some(prim) => Ty::Prim(prim),
                    None => self.types.new_var(Kind::Int),
                };
                self.checks.push(Check::Fits { value: v, ty, line });
                (ExprKind::Int(v), ty)
            }
            Value::Float(v) => {
                let ty = match prim {
                    Some(prim) => Ty::Prim(prim),
                    None => self.types.new_var(Kind::Float),
                };
                // Infinity and NaN have no literal, so they are written as limits.
                let float = prim.filter(|prim| prim.is_float()).unwrap_or(Prim::F64);
                let limit = |name: &str| ExprKind::Limit { prim: float, name: name.to_string() };
                let kind = if v.is_nan() {
                    limit("NAN")
                } else if v == f64::INFINITY {
                    limit("INFINITY")
                } else if v == f64::NEG_INFINITY {
                    ExprKind::Unary(UnOp::Neg, Box::new(Expr::typed(limit("INFINITY"), line, Ty::Prim(float))))
                } else {
                    ExprKind::Float(format!("{v:?}"))
                };
                (kind, ty)
            }
            Value::Bool(v) => (ExprKind::Bool(v), BOOL),
            Value::Char(v) => (ExprKind::Char(v), Ty::Prim(Prim::Char)),
            Value::Str(v) => (ExprKind::Str(v), if expect == Some(REF_STR) { REF_STR } else { STR }),
            Value::Void => unreachable!("a constant has a value"),
            // A fixed map is written out where it is used, as it is written in the constant, so a value that is
            // another constant keeps that constant's type.
            Value::Written => {
                let item = self.const_decls[index].clone();
                let mut literal = item.value;
                literal.line = line;
                // The names in it are read where the constant stands, not where it is used.
                let global = self.const_index.get(&item.name) == Some(&index);
                let around = global.then(|| (std::mem::replace(&mut self.scope, item.scope), std::mem::replace(&mut self.scopes, vec![HashMap::new()])));
                let ty = match &item.ty {
                    Some(name) => self.resolve_type(name).and_then(|want| {
                        let have = self.expr(&mut literal, Some(want))?;
                        self.unify(want, have, line, "the value of this constant")?;
                        Ok(want)
                    }),
                    None => self.expr(&mut literal, expect),
                };
                if let Some((scope, scopes)) = around {
                    (self.scope, self.scopes) = (scope, scopes);
                }
                (literal.kind, ty?)
            }
        }))
    }

    // -- Functions -------------------------------------------------------------------------------

    fn declare(&mut self, function: &mut Function) -> Result<()> {
        // What a call can write between `<` and `>`: the type arguments of the function itself, not those of the block or class.
        // A `const` that is an argument stands between the brackets of the call.
        let written: Vec<String> = function.generics.iter().filter(|generic| !(generic.const_ty.is_some() && function.params.iter().any(|param| param.name == generic.name)) && !generic.name.starts_with("impl#")).map(|generic| generic.name.clone()).collect();
        if function.test {
            return self.declare_test(function);
        }
        if function.global {
            return self.declare_global(function);
        }
        if function.name == "print" {
            return Err(Error::new(function.line, "name-taken", "`print` is built in"));
        }
        let block = self.block_header(function)?;
        if self.struct_ids.contains_key(&function.name) {
            let message = format!("`{}` is a `struct`, so its name already builds one", function.name);
            return Err(Error::new(function.line, "name-taken", message));
        }
        // `fn show<T impl Drawable>`: the type arguments can be used in the header (section 6).
        // A method may not take the name of a type argument of its class.
        if !function.generics.is_empty() {
            let around = self.type_around(&function.scope, &self.struct_ids);
            for generic in &function.generics {
                let taken = around.is_some_and(|id| self.types.structs[id].params.iter().any(|param| self.types.params[*param].name == generic.name));
                if taken {
                    let message = format!("`{}` is already a type argument of the class, so the method cannot take it again", generic.name);
                    return Err(Error::new(function.line, "name-taken", message));
                }
            }
        }
        // `class A { fn pick<A>(&self, a: A) .. }`: `self` is still the class.
        let in_class = self.struct_ids.contains_key(&self.block_type(&function.scope));
        if let Some(own) = function.params.first_mut().filter(|param| in_class && param.name == "self" && function.generics.iter().any(|generic| generic.name == param.ty.name)) {
            own.ty.name = "Self".to_string();
            own.ty.args.clear();
        }
        let mut generic_map = self.generic_params(function)?;
        let own: Vec<usize> = function.generics.iter().map(|generic| match self.types.parts(generic_map[&generic.name]) {
            Some((Head::Param(id), _)) => id,
            _ => unreachable!("a type argument is a Param"),
        }).collect();
        // A function of `class Stack<T>` can use `T`, and is generic over it (step Gb).
        // A function in a catalog of the class (`cat fn iter { ... }`) has the class's type arguments too (step Dc4).
        let class_id = self.type_around(&function.scope, &self.struct_ids);
        // A block for a union of the program: `Maybe<T impl Named> impl Named { ... }` (section 6).
        let union_id = if class_id.is_some() { None } else { self.type_around(&function.scope, &self.union_ids) };
        let class_params = match (class_id, union_id) {
            (Some(id), _) => self.types.structs[id].params.clone(),
            (None, Some(id)) => self.types.unions[id].params.clone(),
            (None, None) => Vec::new(),
        };
        // `Matrix<T impl Ring, ...> impl Sub { ... }`: the type arguments of this function have more bounds (step N6).
        let class_params = if function.cond.is_empty() { class_params } else { self.widen_params(function, class_id.is_some() || union_id.is_some(), class_params)? };
        for (key, value) in self.params_map(&class_params) {
            generic_map.entry(key).or_insert(value);
        }
        // In a block for `Vec<T>` or `Result<T, E>`, `Self` is that type.
        if let Some((name, written)) = block.clone() {
            self.type_params.push(generic_map.clone());
            let args: Result<Vec<Ty>> = written.iter().map(|arg| self.resolve_type(arg)).collect();
            self.type_params.pop();
            let head = self.native_types[&name].0;
            generic_map.entry("Self".to_string()).or_insert(self.types.con(head, args?));
        }
        // `Self` is the class itself, with its own type arguments (spec section 5).
        if let Some(id) = class_id {
            let args: Vec<Ty> = class_params.iter().map(|param| self.types.con(Head::Param(*param), Vec::new())).collect();
            let own_class = self.types.con(Head::Struct(id), args);
            generic_map.entry("Self".to_string()).or_insert(own_class);
        }
        if let Some(id) = union_id {
            let args: Vec<Ty> = class_params.iter().map(|param| self.types.con(Head::Param(*param), Vec::new())).collect();
            let own_union = self.types.con(Head::Union(id), args);
            generic_map.entry("Self".to_string()).or_insert(own_union);
        }
        // `i32 impl Mk { .. }`: `Self` is the type of the block.
        if let Some(own) = function.scope.last().filter(|own| class_id.is_none() && union_id.is_none() && block.is_none() && Prim::from_name(own).is_some()) {
            let own = TypeName { name: own.clone(), borrowed: false, mutable: false, args: Vec::new(), size: None, line: function.line };
            if let Ok(own) = self.resolve_type(&own) {
                generic_map.entry("Self".to_string()).or_insert(own);
            }
        }
        // A field and a method may not have the same name (section 3), also when a parent has the field.
        if let Some(id) = class_id.filter(|id| self.types.structs[*id].name == function.scope.join(".") && !crate::mode::std_line(function.line))
            // `class_name`, which every type gets, gives way to a field.
            .filter(|_| !function.params.first().is_some_and(|param| crate::mode::std_line(param.line))) {
            let short = function.name.rsplit('.').next().unwrap_or(&function.name);
            if self.find_field(id, short).is_some() {
                let message = format!("`{}` has a field called `{short}`, so a method cannot have this name", crate::own::plain(self.types.structs[id].name.rsplit('.').next().unwrap_or_default()));
                return Err(Error::new(function.line, "name-taken", message));
            }
        }
        // `from .history` needs a field of the class that holds a borrow (step Dc4).
        for name in function.from.iter().filter(|name| !name.starts_with('=')) {
            let found = class_id.and_then(|id| self.types.structs[id].fields.iter().find(|(field, _)| field == name).map(|(_, ty)| *ty));
            match found {
                Some(ty) if self.holds_borrow(ty) => {}
                Some(_) => {
                    let message = format!("`from .{name}` needs a field that holds a borrow, and `{name}` holds none");
                    return Err(Error::new(function.line, "wrong-kind", message));
                }
                None => {
                    let message = format!("`from .{name}` names a field of the class, but there is none called `{name}`");
                    return Err(Error::new(function.line, "no-field", message));
                }
            }
        }
        self.arg_from_checks(function, class_id)?;
        function.generic_ids = class_params.into_iter().chain(own).collect();
        self.type_params.push(generic_map);
        // `fn get => default;` of a property gives what a look gives: a copy of what can be copied, a borrow of the rest.
        // `fn get.& => default;` always gives the borrow (`#borrow`).
        if let Some((inner, copies)) = function.ret.as_ref().filter(|ret| ret.name == "#look" || ret.name == "#borrow").map(|ret| (ret.args[0].clone(), ret.name == "#look")) {
            match self.resolve_type(&inner) {
                Ok(ty) if copies && self.types.copyable(ty) => {
                    if let Some(tail) = function.body.tail.take() {
                        function.body.tail = Some(match tail.kind {
                            ExprKind::Unary(UnOp::Borrow, field) => field,
                            _ => tail,
                        });
                    }
                    function.ret = Some(inner);
                }
                Ok(_) => function.ret = Some(TypeName { borrowed: true, ..inner }),
                Err(error) => {
                    self.type_params.pop();
                    return Err(error);
                }
            }
        }
        let header = (|| -> Result<(Vec<Ty>, Ty)> {
            let mut params = Vec::new();
            let mut seen = HashSet::new();
            // The free constructor takes the fields with the types that they have, also those of a parent somewhere else.
            let fields = class_id.filter(|_| function.all_fields).map(|id| self.flat_fields(id)).unwrap_or_default();
            for param in &function.params {
                if !seen.insert(param.name.as_str()) {
                    let message = format!("there is already an argument called `{}`", param.name);
                    return Err(Error::new(param.line, "name-taken", message));
                }
                // A kept argument owns its function; one that is only called borrows it (B1).
                let ty = match fields.iter().find(|field| field.name.trim_start_matches('#') == param.name) {
                    Some(field) => field.ty,
                    None => self.resolve_type(&param.ty)?,
                };
                // A native function is Rust code that may keep the function (a tree that orders by it): it is owned too.
                let top = kept::native_keeps(&param.ty.name) || self.kept.contains(&(function.name.clone(), params.len()));
                let ty = self.owned_fn(ty, top);
                let lent = function.arg_from.iter().any(|(arg, _)| *arg == param.name);
                let sent = self.sent.contains(&(function.name.clone(), params.len()));
                params.push(match self.types.parts(ty) {
                    _ if lent => self.lent_fn(ty),
                    Some((Head::Fn { panics, mutable, .. }, parts)) if sent => self.types.con(Head::Fn { panics, mutable, owned: true, lent: false, sent: true }, parts),
                    _ => ty,
                });
            }
            let ret = match &function.ret {
                // `fn zero() => Money(0)`: the type of the body is the return type, known when the body is checked.
                // `fn adder(n: i32) => fn(x: i32; n) => x + n;` gives a function that owns what it uses.
                Some(name) if name.name == "#infer" => match function.body.tail.as_deref().map(|tail| &tail.kind) {
                    Some(ExprKind::Lambda { params, panics, mutable, .. }) => {
                        let parts = (0..=params.len()).map(|_| self.types.new_var(Kind::Any)).collect();
                        self.types.con(Head::Fn { panics: *panics, mutable: *mutable, owned: true, lent: false, sent: false }, parts)
                    }
                    _ => self.types.new_var(Kind::Any),
                },
                Some(name) => {
                    let ty = self.resolve_type(name)?;
                    self.owned_fn(ty, true)
                }
                None => VOID,
            };
            Ok((params, ret))
        })();
        self.type_params.pop();
        let (params, ret) = header?;
        for (param, ty) in function.params.iter().zip(&params) {
            if param.name.ends_with('?') && self.kind(self.peel(*ty).0) != K::Bool && !crate::mode::std_line(function.line) {
                let message = format!("`{}` has a `?`, so it must be a `bool`", param.name);
                return Err(Error::new(param.line, "question-needs-bool", message));
            }
        }
        if function.name.ends_with('?') && ret != BOOL {
            let message = format!("`{}` has a `?`, so it must return `bool`", function.name);
            return Err(Error::new(function.line, "question-needs-bool", message));
        }
        if self.has_borrowed_fn(ret) {
            return Err(Error::bug(function.line, "a borrowed function as a result"));
        }
        // The constructor that the class gets by itself holds what each argument borrows.
        if function.all_fields && function.from.is_empty() && self.has_borrow(ret) {
            let holding = function.params.iter().zip(&params).filter(|(_, ty)| self.borrow_count(**ty) > 0).map(|(param, _)| format!("={}", param.name));
            function.from = holding.collect::<Vec<_>>();
        }
        // With one borrowed argument the result comes from it, also when what it lends holds borrows itself (section 13). A
        // value that holds several, such as a pair of borrows, is no borrowed argument: there `from` says it.
        // A constructor that keeps its arguments in fields that borrow (`a: &str from .a`) gives an object that holds them all.
        if function.from.is_empty() && self.has_borrow(ret) && function.params.first().is_none_or(|param| param.name != "self") {
            function.from = function.arg_from.iter().filter(|(_, field)| !field.starts_with('=')).map(|(arg, _)| format!("={arg}")).collect();
        }
        if function.from.is_empty() && self.has_borrow(ret) {
            // The answers that a `memo fn` hands on are never what the result borrows from: they borrow from the same place.
            let memo = function.params.iter().any(|param| param.name == crate::memo::MEMO);
            let mut holding = function.params.iter().zip(&params).filter(|(param, ty)| param.name != crate::memo::MEMO && self.borrow_count(**ty) > 0);
            if let (Some((param, ty)), None) = (holding.next(), holding.next()) {
                let lent = matches!(self.types.parts(*ty), Some((Head::Ref | Head::RefMut, _)));
                // Rust counts a borrowed function (`f: fn(&i32) -> &i32`) as one more place that the result can borrow from.
                let beside = params.iter().any(|ty| self.has_borrowed_fn(*ty)) && param.name != "self" && !param.name.starts_with(PATTERN_ARG);
                if memo || beside {
                    function.from = vec![format!("={}", param.name)];
                } else if lent && self.borrow_count(*ty) > 1 && param.name != "self" && !param.name.starts_with(PATTERN_ARG) {
                    function.from = vec![format!("={}", param.name)];
                }
            }
        }
        // `from a | b` names arguments that hold a borrow, and then the result holds one too (spec section 13).
        for name in function.from.iter().filter_map(|name| name.strip_prefix('=')) {
            let Some(at) = function.params.iter().position(|param| param.name == name) else {
                let message = format!("`from {name}` names an argument, but there is none called `{name}`");
                return Err(Error::new(function.line, "no-field", message));
            };
            if self.borrow_count(params[at]) == 0 {
                let message = format!("`from {name}` needs an argument that holds a borrow, and `{name}` holds none");
                return Err(Error::new(function.line, "wrong-kind", message));
            }
            if !self.has_borrow(ret) && !self.types.keeps_any(ret, &mut Vec::new()) {
                let message = format!("`from {name}` is for a result that holds a borrow, and this result holds none");
                return Err(Error::new(function.line, "wrong-kind", message));
            }
        }
        // Rust can tell where a returned borrow comes from only when exactly one argument holds a borrow.
        // A method of a class that holds borrows says where the result comes from itself: from `self` (step Db).
        let self_with_lifetimes = function.params.first().is_some_and(|param| param.name == "self")
            && params.first().is_some_and(|ty| match self.types.parts(*ty) {
                Some((Head::Ref | Head::RefMut, inner)) => self.types.parts(inner[0]).is_some_and(|(head, _)| self.types.hidden_lifetimes(&head) > 0),
                _ => false,
            });
        // A native method with `self` gives the result a borrow from `self`, as Rust does (N2c).
        let native_self = function.native && function.params.first().is_some_and(|param| param.name == "self");
        // With `&self` or `&mut self` the result comes from `self`, also when other arguments hold borrows (spec 13).
        let borrowed_self = function.params.first().is_some_and(|param| param.name == "self")
            && params.first().is_some_and(|ty| matches!(self.types.parts(*ty), Some((Head::Ref | Head::RefMut, _))) || self.owned_text(*ty).is_some());
        // `fn Names() => Names { all: Vec[] }`: no argument holds a borrow, so what is in the object borrows from none of them.
        let mut words = function.name.rsplit('.');
        let constructor = class_id.is_some() && words.next() == words.next();
        let starts_empty = (function.default_body || constructor) && params.iter().all(|param| self.borrow_count(*param) == 0);
        if self.has_borrow(ret) && function.from.is_empty() && !starts_empty && !self_with_lifetimes && !native_self && !borrowed_self && params.iter().map(|param| self.borrow_count(*param)).sum::<usize>() != 1 {
            let mut message = "it is not clear which argument this result borrows from: write it, as in `-> &str from a | b`".to_string();
            if function.params.iter().any(|param| param.name.starts_with(PATTERN_ARG)) {
                message.push_str("; an argument needs a name for that, so open it in the body");
            }
            return Err(Error::new(function.line, "needs-from", message));
        }
        // `xs: i32...0`: a `...` takes at least one.
        if let Some((param, _)) = function.params.iter().zip(&params).find(|(param, ty)| param.many && matches!(self.types.parts(**ty), Some((Head::Array(0), _)))) {
            return Err(Error::new(param.line, "bad-count", format!("`{}` takes 0 values, but a `...` takes at least one", param.name)));
        }
        let names = function.params.iter().map(|param| param.name.clone()).collect();
        let defaults = function.params.iter().map(|param| param.default.is_some()).collect();
        let dots: Vec<bool> = function.params.iter().map(|param| param.dot).collect();
        // Marked arguments of one function may not overlap, or `x.f(y)` could mean two things (section 3).
        let marked: Vec<usize> = (0..dots.len()).filter(|at| dots[*at]).collect();
        for (index, a) in marked.iter().enumerate() {
            for b in &marked[index + 1..] {
                if self.place_overlaps(params[*a], params[*b]) {
                    let message = format!(
                        "`@{}` and `@{}` have types that overlap, so `x.{}(...)` could put `x` in either place",
                        function.params[*a].name, function.params[*b].name, function.name
                    );
                    return Err(Error::new(function.params[*b].line, "overlap", message));
                }
            }
        }
        // A mark gives the type one more method; it may not take the name of a library method.
        // In a catalog, every name a call can write counts: `sort.by` may not be added to a list (rule 4).
        for at in &marked {
            for method in Self::call_names(&function.name) {
                // A `native fn` in a block of std is the library method itself, and so is a method that std wrote there in C*.
                let own = function.native || crate::mode::std_line(function.line) && self.block_methods.contains(&function.name);
                if !own && self.library_method(params[*at], &method) {
                    let message = format!(
                        "{} already has a library method `{}`, so `@{}` cannot give it a second one",
                        self.types.describe(params[*at]), method, function.params[*at].name
                    );
                    return Err(Error::new(function.params[*at].line, "name-taken", message));
                }
            }
        }
        // `fn &` takes `&T` and hands out `&T`; `fn &mut` the same with `&mut` (section 4).
        let last = function.name.rsplit('.').next().expect("a name");
        // `iter.&` of `$Iter<T>`: what a loop gives is the borrow already.
        let of_loop = function.native && function.scope.last().is_some_and(|last| last == "$Iter");
        if !of_loop && (last == "&" || last == "&mut") {
            let head = if last == "&" { Head::Ref } else { Head::RefMut };
            let takes = marked.iter().any(|at| matches!(self.types.parts(params[*at]), Some((found, _)) if found == head));
            if !takes {
                let message = format!("a `fn {last}` takes its `@` argument as `{last}T`");
                return Err(Error::new(function.line, "bad-variant", message));
            }
            if !self.hands_out(ret, head) {
                let message = format!("a `fn {last}` must hand out a borrow, `{last}T`, maybe inside a type such as `Option<{last}T>`");
                return Err(Error::new(function.line, "bad-variant", message));
            }
        }
        if !function.native {
            let own: Vec<usize> = function.generic_ids.iter().copied().filter(|id| !class_id.is_some_and(|class| self.types.structs[class].params.contains(id))).collect();
            self.lent_params(&own, &params, ret);
        }
        let asks = function.generic_ids.iter().copied().filter(|id| written.contains(&self.types.params[*id].name)).collect();
        let mut sig = Sig { key: String::new(), line: function.line, id: function.id, params, names, defaults, dots, many: function.params.iter().position(|param| param.many), threads: function.params.iter().enumerate().map(|(at, param)| kept::for_thread(&param.ty.name).or(self.sent.contains(&(function.name.clone(), at)).then_some(true))).collect(), ret, panics: function.panics, generics: function.generic_ids.clone(), asks };
        let mut earlier = self.versions.get(&function.name).cloned().unwrap_or_default();
        if function.name == "main" && !earlier.is_empty() {
            return Err(Error::new(function.line, "name-taken", "a program has one `main`, so it has no versions"));
        }
        // Versions of one name may never overlap (section 3, rules 1 and 6). `get` and `get!` are a panic
        // overload: the call writes the mark, so they never meet, even with the same types (spec issue 50).
        let library = crate::mode::std_line(function.line);
        let mut hidden = self.trait_only.contains_key(&function.name) as usize;
        // Lines of one name in the blocks for `$Iter` are chosen by what a loop gives, in the order of the text (`lines_for`),
        // and those in the blocks for lists by the items and by the arguments (`list_line`).
        let loop_line = function.native && function.scope.last().is_some_and(|last| last != "Vec" && crate::native::at_call(last));
        for key in earlier.clone() {
            let other = &self.fns[&key];
            if !loop_line && other.panics == sig.panics && self.overlaps(other, &sig) {
                // One of the two is of the library and the other of a trait block of the program: the library one is called.
                if crate::mode::std_line(other.line) != library {
                    hidden += 1;
                    if library {
                        earlier.retain(|kept| *kept != key);
                        self.versions.insert(function.name.clone(), earlier.clone());
                        self.trait_only.insert(function.name.clone(), key);
                        continue;
                    }
                    function.key = format!("{}#{}", function.name, earlier.len() + hidden);
                    self.trait_only.insert(function.name.clone(), function.key.clone());
                    sig.key = function.key.clone();
                    self.fns.insert(function.key.clone(), sig);
                    return Ok(());
                }
                let message = format!(
                    "this version of `{}` takes the same arguments as the one on line {}; versions must differ in the number or the types of their arguments",
                    function.name, crate::files::line(other.line)
                );
                // A block holds the methods of a trait, so here two traits have the same method.
                let block = function.scope.last().filter(|last| Prim::from_name(last).is_some() || crate::native::block_self(last).is_some() || crate::native::TEXT_TYPES.contains(&last.as_str()));
                let more = block.map_or(String::new(), |ty| format!(". Two traits cannot both give `{ty}` this method, so put one of them on a small class that holds the `{ty}` (section 6)"));
                return Err(Error::new(function.line, "overlap", message + &more));
            }
        }
        let count = earlier.len() + hidden;
        function.key = if count == 0 { function.name.clone() } else { format!("{}#{count}", function.name) };
        sig.key = function.key.clone();
        if function.block != DeclId::default() {
            self.fn_blocks.insert(function.key.clone(), function.block);
        }
        // Overloading by bound: `over fn` marks the more specific version (spec issue 107).
        if !loop_line {
            self.chain_later.push((function.name.clone(), function.key.clone(), function.over, earlier.clone()));
            if function.over {
                self.over_keys.insert(function.key.clone());
            }
            // In a class, `over` can also mean a method of a parent (`inherited_method_checks`).
            if function.over && class_id.is_none() {
                self.over_free.push((function.key.clone(), function.line));
            }
        }
        self.versions.entry(function.name.clone()).or_default().push(function.key.clone());
        // Writing an operator or a conversion satisfies its trait, and what a trait asks for is visible wherever the trait is (section 5).
        *self.item_pub.entry(function.name.clone()).or_insert(false) |= function.public || ops::is_operator(function.name.rsplit('.').next().unwrap_or_default());
        self.fns.insert(function.key.clone(), sig);
        Ok(())
    }

    /// Can one call fit both versions? Some number of arguments fits both, and every place overlaps.
    fn overlaps(&self, a: &Sig, b: &Sig) -> bool {
        // A `T...` takes any number from its place on. One more than the other one can name is enough to compare.
        // A known count, `T...3`, takes just that many.
        let counts = (self.many_count(a), self.many_count(b));
        let most = a.params.len().max(b.params.len()) + counts.0.unwrap_or(0).max(counts.1.unwrap_or(0)) + 1;
        let takes = |sig: &Sig, count: Option<usize>| {
            let low = sig.defaults.iter().filter(|default| !**default).count();
            match (sig.many, count) {
                (Some(from), Some(count)) => (low - 1 + count, from + count),
                (Some(_), None) => (low, most),
                (None, _) => (low, sig.params.len()),
            }
        };
        let ((a_low, a_high), (b_low, b_high)) = (takes(a, counts.0), takes(b, counts.1));
        let same = |at: usize| match (self.place_type(a, at), self.place_type(b, at)) {
            (Some(x), Some(y)) => self.place_overlaps(x, y),
            _ => false,
        };
        if (a_low.max(b_low)..=a_high.min(b_high)).any(|count| (0..count).all(same)) {
            return true;
        }
        // A call with only names: the names that one of them needs must exist in both, with types that overlap.
        let needed: Vec<&String> = a.names.iter().zip(&a.defaults).chain(b.names.iter().zip(&b.defaults)).filter(|(_, default)| !**default).map(|(name, _)| name).collect();
        let place = |sig: &Sig, name: &str| sig.names.iter().position(|other| other == name);
        needed.iter().all(|name| match (place(a, name), place(b, name)) {
            (Some(x), Some(y)) => self.place_overlaps(a.params[x], b.params[y]),
            _ => false,
        })
    }

    /// The `i32` of `numbers: i32...`, also with a count.
    fn many_item(&self, sig: &Sig) -> Ty {
        let list = self.peel(sig.params[sig.many.expect("asked for a `T...`")]).0;
        self.types.parts(list).expect("a list").1[0]
    }

    /// The 3 of `numbers: i32...3`. None for any count, and for one that is a `const` argument.
    fn many_count(&self, sig: &Sig) -> Option<usize> {
        match self.types.parts(sig.params[sig.many?]) {
            Some((Head::Array(size), _)) if size < crate::types::SIZE_PARAM => Some(size),
            _ => None,
        }
    }

    /// `xs: i32...3`: as many values as it asks for. The `n` of `i32...n` may come from an argument before it.
    fn right_count(&mut self, name: &str, value: &Expr, param: Ty) -> Result<()> {
        let ExprKind::ArrayLit(items) = &value.kind else { return Ok(()) };
        let whole = self.types.with_consts(param);
        match self.types.parts(whole) {
            Some((Head::Array(size), _)) if size < crate::types::SIZE_PARAM && size != items.len() => {
                let message = format!("`{name}` takes {size} value{} here, but got {}", if size == 1 { "" } else { "s" }, items.len());
                Err(Error::new(value.line, "wrong-argument-count", message))
            }
            _ => Ok(()),
        }
    }

    /// The type that the argument at this position goes to.
    fn place_type(&self, sig: &Sig, at: usize) -> Option<Ty> {
        match sig.many {
            Some(from) if at >= from => Some(self.many_item(sig)),
            _ => sig.params.get(at).copied(),
        }
    }

    /// The same for the method of a child and one of its parent: `self` fits both.
    fn overlaps_after_self(&self, a: &Sig, b: &Sig) -> bool {
        let rest = |sig: &Sig| Sig { params: sig.params[1..].to_vec(), names: sig.names[1..].to_vec(), defaults: sig.defaults[1..].to_vec(), many: sig.many.map(|at| at - 1), ..sig.clone() };
        self.overlaps(&rest(a), &rest(b))
    }

    /// Two argument types that one value could fit (section 3, rule 6).
    fn place_overlaps(&self, a: Ty, b: Ty) -> bool {
        if self.same_type(a, b) {
            return true;
        }
        let (a_parts, b_parts) = (self.types.parts(a), self.types.parts(b));
        match (&a_parts, &b_parts) {
            // A copyable value and its borrow stand in for each other.
            (Some((Head::Ref | Head::RefMut, inner)), _) if self.types.copyable(b) && self.same_type(inner[0], b) => true,
            (_, Some((Head::Ref | Head::RefMut, inner))) if self.types.copyable(a) && self.same_type(inner[0], a) => true,
            // `&T` and `&mut T`.
            (Some((Head::Ref | Head::RefMut, x)), Some((Head::Ref | Head::RefMut, y))) if self.same_type(x[0], y[0]) => true,
            // A `Vec` and a list with a fixed size can be passed as a slice.
            (Some((Head::Ref | Head::RefMut, x)), Some((Head::Ref | Head::RefMut, y))) => match (self.types.parts(x[0]), self.types.parts(y[0])) {
                (Some((Head::Slice, p)), Some((Head::Vec | Head::Array(_), q))) | (Some((Head::Vec | Head::Array(_), p)), Some((Head::Slice, q))) => self.same_type(p[0], q[0]),
                _ => false,
            },
            // Function types where one fits the other, such as `fn(i32)` and `fn!(i32)`.
            (Some((Head::Fn { .. }, x)), Some((Head::Fn { .. }, y))) => {
                x.len() == y.len() && x.iter().zip(y).all(|(p, q)| self.same_type(*p, *q))
            }
            _ => false,
        }
    }

    /// The same type, part by part.
    fn same_type(&self, a: Ty, b: Ty) -> bool {
        let (a, b) = (self.types.resolved(a), self.types.resolved(b));
        if a == b {
            return true;
        }
        // `&T` with `T` filled by `str` is a `&str`.
        if let Some((text, other)) = self.lent_text(a).map(|text| (text, b)).or(self.lent_text(b).map(|text| (text, a))) {
            return self.lent_text(other).unwrap_or(other) == text;
        }
        match (self.types.parts(a), self.types.parts(b)) {
            (Some((x, xs)), Some((y, ys))) => x == y && xs.len() == ys.len() && xs.iter().zip(&ys).all(|(p, q)| self.same_type(*p, *q)),
            _ => false,
        }
    }

    /// How a version is shown in a message: `describe(i32, bool)`.
    fn version_text(&self, name: &str, key: &str) -> String {
        let sig = &self.fns[key];
        let params: Vec<String> = sig.params.iter().enumerate().map(|(at, ty)| if sig.many == Some(at) { format!("{}...", self.types.type_text(self.many_item(sig))) } else { self.types.type_text(*ty) }).collect();
        format!("{name}({})", params.join(", "))
    }

    /// Which version of `name` a call means (section 3, rules 2 and 5). With one version, that one.
    /// It also says which arguments it has already checked for good (see `checked_once`).
    /// The mark of the call picks among the versions with that mark, when there are any: `get(x)` never calls
    /// `get!` (decision on spec issue 50). With none, the old rules give `missing-mark` or `wrong-mark`.
    fn pick_version(&mut self, name: &str, marked: bool, args: &mut [Arg], line: usize) -> Result<(String, Vec<bool>)> {
        let none = vec![false; args.len()];
        let mut keys = self.versions.get(name).cloned().unwrap_or_else(|| vec![name.to_string()]);
        let mut other_mark = false;
        if keys.iter().any(|key| self.fns[key].panics == marked) {
            other_mark = keys.iter().any(|key| self.fns[key].panics != marked);
            keys.retain(|key| self.fns[key].panics == marked);
        }
        let all: Vec<String> = keys.iter().map(|key| self.version_text(name, key)).collect();
        let hint = if !other_mark {
            String::new()
        } else if marked {
            format!("; the versions of `{name}` without `!` are called as `{name}(...)`")
        } else {
            format!("; the versions of `{name}!` are called as `{name}!(...)`")
        };
        let no_match = |all: &[String]| {
            let message = format!("no version of `{name}` takes these arguments; there are {}{hint}", all.join(", "));
            Err(Error::new(line, "no-match", message))
        };
        if keys.len() == 1 {
            if other_mark && Self::fill_arguments(name, &self.fns[&keys[0]], args, line).is_err() {
                return no_match(&all);
            }
            // The call checks it for real. With a panic overload, a type that does not fit is `no-match` there.
            return Ok((keys[0].clone(), none));
        }
        // The versions below ask for the call inside a lambda once each. It gives the same answer each time.
        let site = self.call_site(name, marked, args, line);
        if let Some(answer) = site.as_ref().and_then(|site| self.picked.get(site)) {
            return answer.clone().map(|key| (key, none));
        }
        let picked = self.pick_among(name, keys, args, line, &all, &hint);
        if let Some(site) = site {
            self.picked.insert(site, picked.clone().map(|(key, _)| key));
        }
        picked
    }

    /// The versions with the right mark are tried one by one.
    fn pick_among(&mut self, name: &str, keys: Vec<String>, args: &mut [Arg], line: usize, all: &[String], hint: &str) -> Result<(String, Vec<bool>)> {
        let none = vec![false; args.len()];
        let no_match = |all: &[String]| {
            let message = format!("no version of `{name}` takes these arguments; there are {}{hint}", all.join(", "));
            Err(Error::new(line, "no-match", message))
        };
        let counted: Vec<String> = keys.iter().filter(|key| Self::fill_arguments(name, &self.fns[*key], args, line).is_ok()).cloned().collect();
        if counted.len() == 1 {
            return Ok((counted[0].clone(), none));
        }
        let shaped: Vec<String> = counted.iter().filter(|key| self.forms_fit(name, key, args, line)).cloned().collect();
        if shaped.len() == 1 && counted.len() > 1 {
            return Ok((shaped[0].clone(), none));
        }
        let counted = if shaped.is_empty() { counted } else { shaped };
        // An argument whose type does not depend on the version is checked once, here, and kept. Otherwise each
        // level of `d(d(d(...)))` would check the level below once per version, which grows exponentially.
        self.settle_args(args)?;
        let mut checked = Vec::new();
        for arg in args.iter_mut() {
            let once = arg.value.kept || self.checked_once(&arg.value);
            if once {
                self.expr(&mut arg.value, None)?;
                arg.value.kept |= !matches!(arg.value.kind, ExprKind::Name(_));
            }
            checked.push(once);
        }
        let mut fit = Vec::new();
        let mut errors = Vec::new();
        for key in counted {
            match self.try_version(name, &key, args, line, &checked) {
                Ok(()) => fit.push(key),
                Err(error) => errors.push(error),
            }
        }
        // The same mistake in every version is a mistake in the arguments themselves, such as an unknown name.
        if fit.is_empty() {
            if let Some(first) = errors.first() {
                if errors.iter().all(|error| error.code == first.code && error.line == first.line && error.message == first.message) {
                    return Err(errors.swap_remove(0));
                }
            }
        }
        // `kind(&b)` for a `b: Box<i32>`: only an exact match counts, so the version that takes any `&T` or a `&Box<T>` comes before one
        // that takes what is in the box. It is the same answer as in a generic function whose `T` is that box.
        if fit.len() > 1 {
            let exact: Vec<String> = fit.iter().filter(|key| !self.opens_box(&self.fns[*key], args, line)).cloned().collect();
            if !exact.is_empty() {
                fit = exact;
            }
        }
        // Overloading by bound: the version that is more specific than all the others wins (spec issue 107).
        if fit.len() > 1 {
            if let Some(winner) = self.chain_winner(&fit) {
                fit = vec![winner];
            }
        }
        // Rule 5: for a number literal, the version with its default type wins.
        if fit.len() > 1 {
            for lent in [false, true] {
                let default_types: Vec<String> = fit.iter().filter(|key| self.literals_default(&self.fns[*key], args, lent)).cloned().collect();
                if default_types.len() == 1 {
                    fit = default_types;
                    break;
                }
            }
        }
        // std clones borrowed items for a version that keeps them (`check_arguments`): a version that takes the borrows comes first.
        if fit.len() > 1 && fit.iter().all(|key| crate::mode::std_line(self.fns[key].line)) {
            let lent = |ty: &Ty| match self.types.parts(*ty) {
                Some((Head::Iter, parts)) => matches!(self.kind(parts[0]), K::RefStr | K::RefAscii) || matches!(self.types.parts(parts[0]), Some((Head::Ref, _))),
                _ => false,
            };
            let takes: Vec<String> = fit.iter().filter(|key| self.fns[*key].params.iter().any(lent)).cloned().collect();
            if takes.len() == 1 {
                fit = takes;
            }
        }
        // `power(2, 10)` after `import std.math.*;`: what the program imports or writes comes before what std gives every
        // program (`power` for each type with `*`).
        if fit.len() > 1 {
            let nearer: Vec<String> = fit.iter().filter(|key| key.contains('.') || !crate::mode::std_line(self.fns[*key].line)).cloned().collect();
            if nearer.len() == 1 {
                fit = nearer;
            }
        }
        match fit.len() {
            0 => no_match(all),
            1 => Ok((fit.remove(0), checked)),
            _ => {
                let texts: Vec<String> = fit.iter().map(|key| self.version_text(name, key)).collect();
                let message = format!("these arguments fit more than one version of `{name}`: {}; {}", texts.join(", "), args.iter().find_map(|arg| type_hint(&arg.value)).unwrap_or("say the types, such as `var x: i64 = ...` before the call"));
                Err(Error::new(line, "ambiguous", message))
            }
        }
    }

    /// Does a call of this version open a `Box`, because an argument is a `&Box<i32>` where a `&i32` is asked for?
    fn opens_box(&self, sig: &Sig, args: &[Arg], line: usize) -> bool {
        let Ok(slots) = Self::fill_arguments("", sig, args, line) else { return false };
        let boxed = |ty: Ty| matches!(self.types.parts(ty), Some((Head::Ref | Head::RefMut, parts)) if matches!(self.types.parts(parts[0]), Some((Head::Box, _))));
        args.iter().zip(slots).any(|(arg, at)| {
            let given = match &arg.value.kind {
                ExprKind::Unary(UnOp::Borrow | UnOp::BorrowMut, inner) => self.peek_type(inner).is_some_and(|ty| boxed(ty) || matches!(self.types.parts(ty), Some((Head::Box, _)))),
                _ => self.peek_type(&arg.value).is_some_and(boxed),
            };
            let whole = matches!(self.types.parts(sig.params[at]), Some((Head::Ref | Head::RefMut, parts)) if matches!(self.types.parts(parts[0]), Some((Head::Box | Head::Param(_), _))));
            given && !whole
        })
    }

    /// A function used as a value: with several versions, the one whose argument types are asked for.
    fn version_as_value(&mut self, name: &str, expect: Option<Ty>, line: usize) -> Result<String> {
        let mut keys = self.versions.get(name).cloned().unwrap_or_else(|| vec![name.to_string()]);
        // A value is written without `!`, so with a panic overload it is one of the versions without the mark.
        if keys.iter().any(|key| !self.fns[key].panics) {
            keys.retain(|key| !self.fns[key].panics);
        }
        if keys.len() == 1 {
            return Ok(keys[0].clone());
        }
        let wanted = match expect.and_then(|ty| self.types.parts(ty)) {
            Some((Head::Fn { .. }, parts)) => Some(parts[..parts.len() - 1].to_vec()),
            _ => None,
        };
        let mut fit: Vec<String> = Vec::new();
        // A number that nothing decided yet is an `i32` or an `f64` first, as at a call (section 3, "Overloading").
        if let Some(wanted) = &wanted {
            let start = self.snapshot();
            wanted.iter().for_each(|ty| self.types.settle_numbers(*ty));
            fit = keys.iter().filter(|key| self.version_takes(key, wanted, line)).cloned().collect();
            if fit.is_empty() {
                self.restore(start);
                fit = keys.iter().filter(|key| self.version_takes(key, wanted, line)).cloned().collect();
            }
        }
        // Overloading by bound, as for a call.
        if fit.len() > 1 {
            fit = self.chain_winner(&fit).map_or(fit, |winner| vec![winner]);
        }
        if fit.len() == 1 {
            return Ok(fit[0].clone());
        }
        let texts: Vec<String> = keys.iter().map(|key| self.version_text(name, key)).collect();
        if wanted.is_some() && fit.is_empty() {
            let message = format!("no version of `{name}` has the function type that is asked for here; there are {}", texts.join(", "));
            return Err(Error::new(line, "no-match", message));
        }
        let message = format!(
            "`{name}` has several versions ({}), so it is not clear which one this is; use it where a function type says which",
            texts.join(", ")
        );
        Err(Error::new(line, "ambiguous", message))
    }

    /// Is everything in this type known, but for the kind of a number?
    fn only_numbers_open(&self, ty: Ty) -> bool {
        match self.types.parts(ty) {
            Some((_, parts)) => parts.iter().all(|part| self.only_numbers_open(*part)),
            None => !self.types.is_unbound_any(ty),
        }
    }

    /// Does this version take exactly these types? A generic one takes them when its bounds hold.
    fn version_takes(&mut self, key: &str, wanted: &[Ty], line: usize) -> bool {
        let sig = self.fns[key].clone();
        if sig.params.len() != wanted.len() {
            return false;
        }
        if sig.generics.is_empty() {
            if wanted.iter().zip(&sig.params).all(|(a, b)| self.same_type(*a, *b)) {
                return true;
            }
            // `Some(1).map(f)` with an `f(i64)` and no `f(i32)`: a number that nothing decided yet can still be an `i64`.
            if !wanted.iter().all(|ty| self.only_numbers_open(*ty)) {
                return false;
            }
            let start = self.snapshot();
            let fits = wanted.iter().zip(&sig.params).all(|(a, b)| self.types.unify(*a, *b, line).is_ok());
            self.restore(start);
            return fits;
        }
        let snapshot = self.snapshot();
        let before = self.checks.len();
        let sig = self.instantiate(sig, line);
        let mut fits = wanted.iter().zip(&sig.params).all(|(a, b)| self.unify(*a, *b, line, "this argument").is_ok());
        self.settle_bounds();
        for check in self.checks[before..].to_vec() {
            if let Check::Bound { ty, param, line } = check {
                fits = fits && self.check_bound(ty, param, line).is_ok();
            }
        }
        self.restore(snapshot);
        fits
    }

    // -- struct (section 5) ----------------------------------------------------------------------

    /// Is this a type argument here? It is nearer than any type or `cat` with the same name.
    pub(super) fn param_named(&self, name: &str) -> bool {
        self.type_params.iter().any(|map| map.contains_key(name))
    }

    /// Is a trait the nearest thing with this name, and no type?
    fn means_a_trait(&self, name: &str) -> bool {
        let nearer = self.struct_named(name).map(|id| &self.types.structs[id].name).or_else(|| self.union_named(name).map(|id| &self.types.unions[id].name));
        let depth = |full: &str| full.split('.').count();
        self.trait_named(&self.scope, name).is_some_and(|full| nearer.is_none_or(|other| depth(other) <= depth(&full)))
    }

    fn struct_named(&self, name: &str) -> Option<usize> {
        if self.param_named(name) {
            return None;
        }
        // `glob.` and the whole path, as the compiler writes it.
        if let Some(found) = name.strip_prefix("glob.").and_then(|full| self.struct_ids.get(full)) {
            return Some(*found);
        }
        let name = name.strip_prefix("glob.").unwrap_or(name);
        self.nearest_type(name).and_then(|full| self.struct_ids.get(&full).copied())
    }

    /// The class or union that this name means here. The nearest thing with the name counts, so an alias of another type hides it.
    pub(super) fn nearest_type(&self, name: &str) -> Option<String> {
        self.type_from(&self.scope, name)
    }

    /// The same for a line of some file, with the imports of that file. The header of a block is read this way.
    pub(super) fn type_at(&self, scope: &[String], name: &str, line: usize) -> Option<String> {
        let _file = crate::files::at(line);
        self.type_from(scope, name)
    }

    /// The same, seen from another place.
    pub(super) fn type_from(&self, scope: &[String], name: &str) -> Option<String> {
        let named = |full: &String| self.declared_type(full) || self.type_imports.contains_key(full) || self.type_aliases.contains_key(full);
        let full = crate::files::places(scope, name).find(named)?;
        if self.declared_type(&full) { Some(full) } else { self.type_imports.get(&full).cloned() }
    }

    /// Takes in the name of every `struct`, so types and other `struct`s can use it.
    fn struct_names(&mut self) {
        // The place of a class in `struct_decls` is its place in `types.structs`, so a second one with the same name is taken out.
        let mut refused = Vec::new();
        for (at, decl) in self.struct_decls.clone().into_iter().enumerate() {
            if self.struct_ids.contains_key(&decl.name) || self.const_index.contains_key(&decl.name) {
                let message = format!("there is already something called `{}`", decl.name);
                self.errors.push(Error::new(decl.line, "name-taken", message));
                refused.push(at);
                continue;
            }
            let id = self.types.structs.len();
            let rust = crate::names::struct_name(&decl.name);
            let params = self.type_params_of(&decl.generics);
            if decl.native && !crate::native::has_class(&decl.name) {
                let message = format!("no Rust type is written for the native class `{}`", decl.name);
                self.errors.push(Error::new(decl.line, "native-unknown", message));
            }
            if decl.native && crate::native::pointer(&decl.name).is_some() {
                for param in &params {
                    self.types.params[*param].unsized_ok = true;
                }
            }
            self.types.structs.push(StructInfo { name: decl.name.clone(), rust, fields: Vec::new(), class: decl.class, data: decl.data, params, native: decl.native });
            self.struct_ids.insert(decl.name.clone(), id);
            self.item_pub.insert(decl.name.clone(), decl.public);
        }
        for at in refused.into_iter().rev() {
            self.struct_decls.remove(at);
        }
        self.struct_defaults = vec![Vec::new(); self.types.structs.len()];
    }

    /// The types of the fields, then their values. An error is noted, and the field gets a type that is not
    /// known, so its uses make no new errors (step 3b).
    fn struct_fields(&mut self) {
        for decl in self.struct_decls.clone() {
            let Some(&id) = self.struct_ids.get(&decl.name) else { continue };
            if !self.types.structs[id].fields.is_empty() {
                continue;
            }
            self.plan.by = crate::helper::By::Type(decl.name.clone());
            // A field sees the constants of its own class: `xs: [i32; SIZE]`.
            self.scope = decl.name.split('.').map(str::to_string).collect();
            let map = self.params_map(&self.types.structs[id].params.clone());
            self.type_params.push(map);
            let mut fields = Vec::new();
            // A child holds its parent first (step I).
            if let Some(parent) = self.parent_of(id) {
                let parent_ty = self.parent_tys.get(id).copied().flatten().unwrap_or_else(|| self.types.con(Head::Struct(parent), Vec::new()));
                fields.push((classes::BASE.to_string(), parent_ty));
            }
            for field in &decl.fields {
                if fields.iter().any(|(name, _)| *name == field.name) {
                    let message = format!("`{}` has two fields called `{}`", decl.name, field.name);
                    self.errors.push(Error::new(field.line, "name-taken", message));
                    continue;
                }
                // A field keeps its function (B1).
                let own = format!("{}.", decl.name);
                let lent = self.lent_fields.iter().any(|(function, name)| name == &field.name && function.strip_prefix(&own).is_some_and(|rest| !rest.contains('.')));
                let ty = match self.resolve_type(&field.ty).map(|ty| self.owned_fn(ty, true)).map(|ty| if lent { self.lent_fn(ty) } else { ty }) {
                    Ok(ty) if field.name.ends_with('?') && self.kind(ty) != K::Bool => {
                        let message = format!("`{}` has a `?`, so it must be a `bool`", field.name.trim_start_matches('#'));
                        self.errors.push(Error::new(field.line, "question-needs-bool", message));
                        self.types.con(Head::Broken, Vec::new())
                    }
                    Ok(ty) => ty,
                    Err(error) => {
                        self.errors.push(error);
                        self.poisoned_items.insert(decl.name.clone());
                        self.types.con(Head::Broken, Vec::new())
                    }
                };
                fields.push((field.name.clone(), ty));
            }
            self.type_params.pop();
            self.types.structs[id].fields = fields;
        }
        self.endless_sizes();
    }

    fn endless_sizes(&mut self) {
        for decl in self.union_decls.clone() {
            let Some(&id) = self.union_ids.get(&decl.name) else { continue };
            let args: Vec<Ty> = self.types.unions[id].params.clone().into_iter().map(|param| self.types.con(Head::Param(param), Vec::new())).collect();
            if self.types.union_fields_ro(id, &args).iter().any(|field| self.types.contains_by_value(*field, usize::MAX - id, &mut Vec::new())) {
                let message = endless_message(&decl.name);
                self.errors.push(Error::new(decl.line, "recursive-type", message));
                self.poisoned_items.insert(decl.name.clone());
                for case in &mut self.types.unions[id].cases {
                    case.fields.iter_mut().for_each(|(_, ty)| *ty = VOID);
                }
            }
        }
        // A type that holds its own kind by value has no end in size: `class Node { next: Option<Node>; }`. Rust says the same
        // (E0072); `Vec<Node>` and `Option<Box<Node>>` are fine. The types of the fields are dropped so that nothing
        // later goes round the cycle.
        for decl in self.struct_decls.clone() {
            let Some(&id) = self.struct_ids.get(&decl.name) else { continue };
            let fields: Vec<Ty> = self.types.structs[id].fields.iter().map(|(_, ty)| *ty).collect();
            if fields.iter().any(|field| self.types.contains_by_value(*field, id, &mut Vec::new())) {
                let message = endless_message(&decl.name);
                self.errors.push(Error::new(decl.line, "recursive-type", message));
                self.poisoned_items.insert(decl.name.clone());
                // The names stay, so that nobody hears that the class has no such field.
                let broken = self.types.con(Head::Broken, Vec::new());
                self.types.structs[id].fields.iter_mut().for_each(|(_, ty)| *ty = broken);
            }
        }
    }

    /// The values of the fields of a class are checked like a small function without arguments.
    fn struct_values(&mut self, at: usize) {
        let decl = self.struct_decls[at].clone();
        let Some(&id) = self.struct_ids.get(&decl.name) else { return };
        let mut values = Vec::new();
        if self.parent_of(id).is_some() {
            values.push(None);
        }
        for field in &decl.fields {
            let Some(mut value) = field.default.clone() else {
                values.push(None);
                continue;
            };
            let Some(&(_, ty)) = self.types.structs[id].fields.iter().find(|(name, _)| *name == field.name) else {
                values.push(None);
                continue;
            };
            // The class is a scope too, so its constants and functions are seen by their short names.
            self.scope = decl.name.split('.').map(str::to_string).collect();
            self.scope.extend(field.name.trim_start_matches('#').rsplit_once(crate::own::GROUP).into_iter().flat_map(|(group, _)| group.split(crate::own::GROUP)).map(str::to_string));
            values.push(match self.field_value(&mut value, ty) {
                Ok(()) => Some(value),
                Err(error) => {
                    self.errors.push(error);
                    None
                }
            });
        }
        self.struct_defaults[id] = values;
        self.starts_known.insert(id);
        self.scope.clear();
    }

    /// The value written on a field: checked once, and written again at each place that leaves the field out.
    fn field_value(&mut self, value: &mut Expr, ty: Ty) -> Result<()> {
        self.scopes = vec![HashMap::new()];
        self.param_ids.clear();
        self.lambdas.clear();
        self.checks.clear();
        self.unknowns.clear();
        self.never_back.clear();
        self.trusting = 0;
        self.first_panic = None;
        self.ret = VOID;
        let mut found = self.expr(value, Some(ty))?;
        if self.copy_borrow(value, ty) {
            found = value.ty;
        }
        self.unify(ty, found, value.line, "the value of this field")?;
        self.finish_checks()?;
        if let Some((line, why)) = self.first_panic.take() {
            let message = format!("the value of a field may not panic ({why})");
            return Err(Error::new(line, "can-panic", message));
        }
        Ok(())
    }

    /// Does the type hold a borrow, a slice or a function? A `struct` cannot hold one yet (step D).
    fn holds_borrow(&self, ty: Ty) -> bool {
        if matches!(self.kind(ty), K::RefStr | K::RefAscii) {
            return true;
        }
        match self.types.parts(ty) {
            Some((Head::Ref | Head::RefMut | Head::Slice | Head::Fn { owned: false, .. } | Head::Iter | Head::FixedMap(None), _)) => true,
            // A class or a union that holds a borrow counts as a borrow itself (step Db).
            Some((head, _)) if self.types.hidden_lifetimes(&head) > 0 => true,
            // An owned function is not a borrow (B1).
            Some((Head::Fn { owned: true, .. }, _)) => false,
            // `any Eats<&str>` takes a text; it holds none (Plan D9).
            Some((Head::AnyTrait(..), _)) => false,
            Some((Head::FixedMap(Some(_)), parts)) => self.holds_borrow(parts[1]),
            Some((_, parts)) => parts.iter().any(|part| self.holds_borrow(*part)),
            None => false,
        }
    }

    /// `Point(1, 2)` and `Point(y: 5, x: 0)`: the fields in order, with the names of slice 3. Becomes a
    /// `StructLit`. And `m.name.len()`: the field before the method becomes a part of the receiver.
    fn struct_rewrite(&mut self, expr: &mut Expr) -> Result<()> {
        let line = expr.line;
        match &mut expr.kind {
            ExprKind::Call { name, marked, args, .. } => {
                let Some(Meaning::Struct(id)) = self.called(name) else { return Ok(()) };
                // A class with a constructor of its own is built by it (section 5).
                let short = self.types.structs[id].name.rsplit('.').next().unwrap_or_default().to_string();
                if self.versions.contains_key(&format!("{}.{short}", self.types.structs[id].name)) {
                    return Ok(());
                }
                // A child's free constructor takes its parents' fields first (step I).
                let flat = self.flat_fields(id);
                if let Some(field) = flat.iter().find(|field| !self.fill_visible(field.owner, field.index)) {
                    let message = format!(
                        "`{}(...)` fills every field, but `{}` cannot be seen here; the class needs a `pub` constructor",
                        self.types.structs[id].name, field.name.trim_start_matches('#')
                    );
                    return Err(Error::new(line, "not-visible", message));
                }
                if *marked {
                    let message = format!("building a `{}` cannot panic, so write `{}(...)`", self.types.structs[id].name, name);
                    return Err(Error::new(line, "wrong-mark", message));
                }
                let sig = Sig {
                    key: String::new(),
                    line,
                    id: DeclId::default(),
                    params: flat.iter().map(|field| field.ty).collect(),
                    names: flat.iter().map(|field| field.name.clone()).collect(),
                    defaults: flat.iter().map(|field| self.has_start(field)).collect(),
                    dots: vec![false; flat.len()],
                    many: None,
                    threads: Vec::new(),
                    asks: Vec::new(),
                    ret: VOID,
                    panics: false,
                    generics: Vec::new(),
                };
                let slots = Self::fill_arguments(name, &sig, args, line)?;
                let fields = std::mem::take(args)
                    .into_iter()
                    .zip(slots)
                    .map(|(arg, at)| FieldInit { name: flat[at].name.clone(), line: arg.value.line, value: arg.value })
                    .collect();
                // `shapes(2)` for `cat shapes { class shapes { .. } }`.
                let name = if self.struct_named(name).is_some() { name.clone() } else { format!("glob.{}", self.types.structs[id].name) };
                expr.kind = ExprKind::StructLit { name, fields, id, spread: None, own: Ty::Never };
            }
            ExprKind::Method { target, path, .. } => {
                while path.len() >= 2 {
                    self.unbox_target(target);
                    self.open_cases(target, &path[0], false);
                    if self.group_names.contains(&path[0]) {
                        if let Some(id) = self.class_id(target) {
                            crate::parser::join_path(path, |front| self.has_group(id, front));
                        }
                    }
                    if path.len() < 2 {
                        break;
                    }
                    // `make().text.len()`, `(&a).text.len()`: what is not a name is looked at on a copy, only when some type has such a field.
                    // The name of a constant (`HOME.name.len()`) is such a value too.
                    let looked = match &target.kind {
                        ExprKind::Name(name) => self.lookup(name).is_none() && self.const_at(name).is_some(),
                        _ => true,
                    };
                    let called = looked && self.types.structs.iter().any(|class| class.fields.iter().any(|(name, _)| *name == path[0]));
                    let class_of = |this: &Self, ty: Ty| match this.types.parts(this.peel(ty).0) {
                        Some((Head::Struct(id) | Head::AnyClass(id), _)) => Some(id),
                        _ => None,
                    };
                    let own_id = match self.peek_type(target) {
                        None if called => {
                            let snapshot = self.snapshot();
                            let mut probe = (**target).clone();
                            self.place_ok = true;
                            // Only the number of the class is kept, because the types made while checking the copy go away.
                            let found = self.expr(&mut probe, None).ok().and_then(|ty| class_of(self, ty));
                            self.restore(snapshot);
                            found
                        }
                        found => found.and_then(|ty| class_of(self, ty)),
                    };
                    let Some(own_id) = own_id else { break };
                    let Some((id, levels, index)) = self.find_field(own_id, &path[0]) else { break };
                    if !self.field_visible(id, index) {
                        let message = format!("the field `{}` of `{}` is private", path[0], self.types.structs[id].name);
                        return Err(Error::new(line, "not-visible", message));
                    }
                    let inner = std::mem::replace(target, Box::new(Expr::new(ExprKind::Unit, line)));
                    let inner = self.base_part(inner, own_id, levels);
                    **target = Expr::new(ExprKind::Field(inner, STRUCT_FIELD + index), line);
                    path.remove(0);
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// Is this a class of std with a `$view` (a list of borrows of its items)? Only std text can write one.
    fn view_class(&self, class: &str) -> bool {
        let full = format!("{class}.$view");
        self.versions.contains_key(&full) && self.fns.get(&full).is_some_and(|sig| crate::mode::std_line(sig.line))
    }

    /// The class of the object before the dot, if it is one. The type of a place, and of a value that was checked for good, is known
    /// (`peek_type`). What is left is checked on a copy that is thrown away.
    fn method_class(&mut self, target: &Expr) -> Option<String> {
        // `5.draw()`: a number written out.
        if matches!(target.kind, ExprKind::Int(_)) && self.impl_types.contains("i32") {
            return Some("i32".to_string());
        }
        if matches!(target.kind, ExprKind::Float(_)) && self.impl_types.contains("f64") {
            return Some("f64".to_string());
        }
        let ty = match self.peek_type(target) {
            Some(ty) => Some(ty),
            // Any value that is not a name is looked at on a copy: a call, a literal, an operator. So is a constant (`HOME.sum()`).
            None if !matches!(&target.kind, ExprKind::Lambda { .. }) && !matches!(&target.kind, ExprKind::Name(name) if self.lookup(name).is_some() || self.const_at(name).is_none() && !matches!(Prim::from_name(name), Some(Prim::OutOfRange | Prim::NotANumber))) =>
            {
                let snapshot = self.snapshot();
                let mut probe = target.clone();
                self.place_ok = true;
                let found = self.expr(&mut probe, None).ok().map(|ty| self.types.resolved(ty));
                let class = found.and_then(|ty| match self.types.parts(self.peel(ty).0) {
                    Some((Head::Struct(id), _)) if self.types.structs[id].class => Some(self.types.structs[id].name.clone()),
                    // `shared.look!().kind()` where that gives an `&any Entity`.
                    Some((Head::AnyClass(id), _)) => Some(self.types.structs[id].name.clone()),
                    // `Dir.Up.name()`: a type that took the trait in a block.
                    _ => self.impl_owner(ty),
                });
                self.restore(snapshot);
                return class;
            }
            None => None,
        }?;
        match self.types.parts(self.peel(ty).0) {
            Some((Head::Struct(id), _)) if self.types.structs[id].class => Some(self.types.structs[id].name.clone()),
            Some((Head::AnyClass(id), _)) => Some(self.types.structs[id].name.clone()),
            _ => self.impl_owner(ty),
        }
    }

    /// `5.draw()` where `i32 impl Drawable` (section 6): the type whose methods these are. A number whose type
    /// is not decided yet is an `i32` or an `f64`, the defaults.
    /// A borrowed text is a borrow of an owned one: the kind and the type of that owned text, `str` or `ascii`.
    /// `&T` whose `T` is known to be a `str` or an `ascii`: the plain `&str` or `&ascii`.
    pub(super) fn lent_text(&self, ty: Ty) -> Option<Ty> {
        match self.types.parts(ty) {
            Some((Head::Ref, parts)) => match self.types.resolved(parts[0]) {
                Ty::Prim(Prim::Str) => Some(REF_STR),
                Ty::Prim(Prim::Ascii) => Some(REF_ASCII),
                _ => None,
            },
            _ => None,
        }
    }

    /// An argument for a method of a trait. Where the trait lends a `T` that is a `str` here, the Rust side takes a `&String`, so a
    /// borrowed text is copied for the call. `&text` of an owned text goes as it is.
    pub(super) fn trait_argument(&mut self, value: &mut Expr, wanted: Ty) -> Result<()> {
        let line = value.line;
        let written = value.clone();
        let text = self.lent_text(wanted);
        let expected = text.unwrap_or(wanted);
        let found = self.expr(value, Some(expected))?;
        self.unify(expected, found, line, "this argument")?;
        if let Some((owned, _)) = text.and_then(|text| self.owned_text(text)) {
            let lent = matches!(&value.kind, ExprKind::Unary(UnOp::Borrow, inside) if self.kind(inside.ty) == owned);
            if !lent {
                let copy = match written.kind {
                    ExprKind::Str(_) | ExprKind::AsciiStr(_) => written,
                    _ => Expr::new(ExprKind::Method { target: Box::new(written), path: vec!["clone".to_string()], marked: false, args: Vec::new(), opens: false }, line),
                };
                *value = Expr::new(ExprKind::Unary(UnOp::Borrow, Box::new(copy)), line);
                self.expr(value, Some(expected))?;
            }
            // The writer gives the `&String` for this type.
            value.ty = wanted;
        }
        self.passed_on(value);
        Ok(())
    }

    pub(super) fn owned_text(&self, borrowed: Ty) -> Option<(K, Ty)> {
        match self.kind(borrowed) {
            K::RefStr => Some((K::Str, STR)),
            K::RefAscii => Some((K::Ascii, ASCII)),
            _ => None,
        }
    }

    fn impl_owner(&self, ty: Ty) -> Option<String> {
        self.trait_owner(ty).map(|(name, _, _)| name).filter(|name| self.impl_types.contains(name))
    }

    /// `fn Boss(name: str) => default;` (section 5): each field from the argument with its name, else its own
    /// value, else the `default()` of its type, else `missing-field`. An argument that fits no field is `no-field`.
    fn default_constructor(&mut self, function: &mut Function) -> Result<()> {
        let class = function.scope.join(".");
        let Some(&id) = self.struct_ids.get(&class) else {
            return Err(Error::new(function.line, "wrong-place", "`=> default` fills in what a class gets from its fields, so it stands only in a class"));
        };
        // `fn default => default;` is the function that `Default` asks for: it takes nothing.
        if function.name.rsplit('.').next() == Some("default") && !function.params.is_empty() {
            return Err(Error::new(function.line, "wrong-argument-count", "`fn default => default;` takes no arguments"));
        }
        let flat = self.flat_fields(id);
        for param in &function.params {
            if !param.name.starts_with("__given_") && !flat.iter().any(|field| field.name.trim_start_matches('#') == param.name) {
                let message = format!("the argument `{}` fills no field of `{class}`", param.name);
                return Err(Error::new(function.line, "no-field", message));
            }
        }
        let (mut fields, mut sets) = (Vec::new(), Vec::new());
        for flat_field in &flat {
            // A property is a field with a hidden name (`#age`), and the literal takes it by its own name.
            let (field, ty) = (&flat_field.name.trim_start_matches('#').to_string(), &flat_field.ty);
            let line = function.line;
            let given = function.params.iter().any(|param| param.name == *field);
            // The argument of a property goes through its `set`, as `.age = value` does. Until then the stored value is what a
            // property that is left out has.
            let through_set = given && flat_field.name.starts_with('#') && self.working_sets.contains(&format!("{}.$set${field}", self.types.structs[flat_field.owner].name));
            if through_set {
                sets.push(field.clone());
            }
            if given && !through_set {
                fields.push(FieldInit { name: field.clone(), value: Expr::new(ExprKind::Name(field.clone()), line), line });
            } else if self.flat_default(flat_field).is_some() {
                // The literal adds the field's own value.
            } else if self.default_failed(flat_field) {
                return Err(self.no_start(flat_field, line));
            } else if self.type_default(*ty) {
                fields.push(FieldInit { name: field.clone(), value: Expr::new(ExprKind::DefaultOf, line), line });
            } else if through_set {
                let message = format!(
                    "the `set` of `{field}` runs on a finished object, so `{field}` needs a value to begin with: write `cat {field}: ... = ...`, because {} has no `default()`",
                    self.types.describe(*ty)
                );
                return Err(Error::new(function.line, "missing-field", message));
            } else {
                let message = format!(
                    "`=> default` cannot fill `{field}`: it is no argument, has no value of its own, and {} has no `default()`",
                    self.types.describe(*ty)
                );
                return Err(Error::new(function.line, "missing-field", message));
            }
        }
        let literal = ExprKind::StructLit { name: format!("glob.{class}"), fields, id, spread: None, own: Ty::Never };
        let (line, literal) = (function.line, Expr::new(literal, function.line));
        if sets.is_empty() {
            function.body.tail = Some(Box::new(literal));
            return Ok(());
        }
        // The plain fields are filled first, so a `set` can read them; then each `set` runs, in the order of the fields.
        let made = || Expr::new(ExprKind::Name("__made".to_string()), line);
        function.body.stmts = vec![Stmt::Let { mutable: true, constant: false, name: "__made".to_string(), ty: None, init: literal, line, var_ty: Ty::Prim(Prim::Void) }];
        for field in sets {
            let target = Expr::new(ExprKind::Dot(Box::new(made()), field.clone()), line);
            let given = classes::given_name(&field);
            let mut expr = Expr::new(ExprKind::Assign { op: None, target: Box::new(target), value: Box::new(Expr::new(ExprKind::Name(field), line)) }, line);
            if function.params.iter().any(|param| param.name == given) {
                let then = Block { stmts: vec![Stmt::Expr { expr, must_be_void: false }], tail: None, line, level: None };
                expr = Expr::new(ExprKind::If { cond: Box::new(Expr::new(ExprKind::Name(given), line)), then, otherwise: None }, line);
            }
            function.body.stmts.push(Stmt::Expr { expr, must_be_void: false });
        }
        function.body.tail = Some(Box::new(made()));
        Ok(())
    }

    /// Does the type have a `default()` (section 5)? A class has the one that it wrote, and std text gives it to numbers, texts,
    /// `Vec` and `Option` (`std/traits.cst`). `bool`, `struct`s and borrows have none, because any choice would be a guess.
    pub(super) fn type_default(&self, ty: Ty) -> bool {
        self.default_function(ty).is_some() || self.param_default(ty).is_some()
    }

    /// The function `default()` of a type: `i32.default`, `Vec.default`, `Counter.default`.
    fn default_function(&self, ty: Ty) -> Option<String> {
        if matches!(self.types.parts(ty), Some((Head::Ref | Head::RefMut, _))) || matches!(self.types.resolved(ty), Ty::Prim(Prim::RefStr | Prim::RefAscii)) {
            return None;
        }
        let key = format!("{}.default", self.trait_owner(ty)?.0);
        self.fns.get(&key).is_some_and(|sig| sig.params.is_empty()).then_some(key)
    }

    /// A type argument has a `default()` when one of its bounds gives that function: `T impl Default`. Gives the name
    /// of the type argument, so the value is the call `T.default()`.
    fn param_default(&self, ty: Ty) -> Option<String> {
        let Some((Head::Param(id), _)) = self.types.parts(ty) else { return None };
        let info = &self.types.params[id];
        let gives = |bound: &String| self.trait_sigs.get(bound).is_some_and(|sig| sig.methods.iter().any(|method| method.name == "default" && method.self_kind.is_none() && method.params.is_empty()));
        info.bounds.iter().any(|(bound, _)| gives(bound)).then(|| info.name.clone())
    }

    /// `p.x` on a `struct`: a part of it, as `.0` is of a tuple. Nothing for `i32.MAX` and the other limits.
    fn struct_dot(&mut self, expr: &mut Expr, place_ok: bool) -> Result<Option<Ty>> {
        let line = expr.line;
        // `g[i].x` on a class with `fn []`: the item is reached through the borrow the operator gives (before `g[i]` is checked alone).
        if matches!(&expr.kind, ExprKind::Dot(inner, _) if matches!(inner.kind, ExprKind::Index(..) | ExprKind::IndexMany(..))) {
            self.index_calls(expr)?;
        }
        let ExprKind::Dot(inner, name) = &mut expr.kind else { return Ok(None) };
        if let ExprKind::Name(word) = &inner.kind {
            if self.lookup(word).is_none() && Prim::from_name(word) == Some(Prim::Ordering) && matches!(name.as_str(), "Less" | "Equal" | "Greater") {
                expr.kind = ExprKind::Order(name.clone());
                return Ok(Some(Ty::Prim(Prim::Ordering)));
            }
            if self.lookup(word).is_none() && Prim::from_name(word).is_some() {
                return Ok(None);
            }
        }
        let name = name.clone();
        let mut inner = std::mem::replace(inner, Box::new(Expr::new(ExprKind::Unit, line)));
        self.place_ok = true;
        let ty = match self.expr(&mut inner, None) {
            Ok(ty) => ty,
            Err(error) => {
                expr.kind = ExprKind::Dot(inner, name);
                return Err(error);
            }
        };
        let (mut peeled, _) = self.peel(ty);
        // `r.start` and `r.end` of a kept `Range<T>`.
        if let Some(end) = self.range_end(peeled, &name) {
            expr.kind = ExprKind::RangeField(inner, name);
            return Ok(Some(end));
        }
        // `b.x` where `b` is a `Box`: the field of what it holds (step A).
        if let Some((Head::Box, parts)) = self.types.parts(peeled) {
            let line = inner.line;
            inner = Box::new(Expr::typed(ExprKind::Unbox(inner), line, parts[0]));
            peeled = self.peel(parts[0]).0;
        }
        // `farm.food` on a union that counts as a child of a class (section 7).
        if let Some(any) = self.parent_of_cases(peeled) {
            let line = inner.line;
            inner = Box::new(Expr::typed(ExprKind::Unbox(inner), line, any));
            peeled = any;
        }
        let mut levels = 0;
        let mut own_id = 0;
        let index = match self.types.parts(peeled) {
            // A field of a parent is found too (step I), and the fields of the named class through `any` (step A).
            Some((Head::Struct(id) | Head::AnyClass(id), _)) => match self.find_field(id, &name) {
                Some((owner, up, index)) => {
                    (levels, own_id) = (up, id);
                    Some((owner, index))
                }
                None => {
                    let error = self.no_field(id, &name, line);
                    expr.kind = ExprKind::Dot(inner, name);
                    return Err(error);
                }
            },
            _ => None,
        };
        let Some((id, index)) = index else {
            let message = format!("{} has no field `{name}`", self.types.describe(peeled));
            expr.kind = ExprKind::Dot(inner, name);
            return Err(Error::new(line, "no-field", message));
        };
        if !self.field_visible(id, index) {
            let message = format!("the field `{name}` of `{}` is private", self.types.structs[id].name);
            expr.kind = ExprKind::Dot(inner, name);
            return Err(Error::new(line, "not-visible", message));
        }
        // A field of a parent: the type arguments of the parents on the way are put in (step C6).
        let own = self.class_part(peeled).expect("only a class has a field");
        let up = self.up_ty(own, levels);
        let field = self.types.struct_fields(up)[index].1;
        let other = self.inside_other(&inner);
        let inner = self.base_part(inner, own_id, levels);
        expr.kind = ExprKind::Field(inner, STRUCT_FIELD + index);
        if !place_ok && self.has_drop(own_id) && !self.types.copyable(field) && !self.shares(field) {
            let message = format!("`{}` has a `drop`, which needs the whole object, so `{name}` cannot be taken out of it; borrow it with `&`, or write `.clone()`", self.types.structs[own_id].name);
            return Err(Error::new(line, "needs-borrow", message));
        }
        if other {
            self.moved_out(field, place_ok, line)?;
        }
        Ok(Some(field))
    }

    // -- Going on after an error (step 3b) --------------------------------------------------------

    /// Is `name` a function whose declaration or text had an error, looked for from the inside out?
    fn poisoned_fn(&self, name: &str) -> bool {
        let name = name.strip_prefix("glob.").unwrap_or(name);
        crate::files::levels(&self.scope, name).any(|full| self.poisoned_items.contains(&full))
    }

    /// Does the statement use a variable, function or constant that is poisoned?
    fn has_poison(&self, expr: &Expr) -> bool {
        self.uses_poison(&Stmt::Expr { expr: expr.clone(), must_be_void: false })
    }

    fn uses_poison(&self, stmt: &Stmt) -> bool {
        let mut found = false;
        let mut look = |expr: &Expr| {
            match &expr.kind {
                ExprKind::Broken => found = true,
                ExprKind::Name(name) | ExprKind::CallValue { name, .. } => {
                    found |= self.lookup(name).is_some_and(|local| self.poisoned_ids.contains(&local.id))
                        || self.poisoned_items.contains(&self.full_of(name));
                }
                ExprKind::Call { name, .. } | ExprKind::StructLit { name, .. } => {
                    // `f(2)` where `f` is a variable whose line has an error.
                    found |= self.lookup(name).is_some_and(|local| self.poisoned_ids.contains(&local.id)) || self.poisoned_fn(name) || self.poisoned_items.contains(&self.full_of(name));
                }
                _ => {}
            }
            !found
        };
        match stmt {
            Stmt::Let { init, .. } => init.walk(&mut look),
            Stmt::LetPat { init, otherwise, .. } => {
                init.walk(&mut look);
                if let Some(otherwise) = otherwise {
                    otherwise.walk(&mut look);
                }
            }
            Stmt::Expr { expr, .. } => expr.walk(&mut look),
        }
        found
    }

    /// The names a statement makes become poisoned. A name it failed to make is made now, with a type that is
    /// not known yet, so its uses give no `unknown-name`.
    fn poison_made(&mut self, stmt: &Stmt) {
        let mut names = Vec::new();
        match stmt {
            Stmt::Let { name, .. } => names.push(name.clone()),
            Stmt::LetPat { pat, .. } => pat.names(&mut names),
            Stmt::Expr { .. } => {}
        }
        for name in names {
            let local = match self.scopes.last().and_then(|scope| scope.get(&name)) {
                Some(local) => local.clone(),
                None => {
                    let ty = self.types.new_var(Kind::Any);
                    let local = self.local(ty, true);
                    self.scopes.last_mut().expect("a scope").insert(name, local.clone());
                    local
                }
            };
            self.poisoned_ids.insert(local.id);
        }
    }

    // -- Aliases ---------------------------------------------------------------------------------

    /// Is this the full name of a type that the program or std declares?
    pub(super) fn declared_type(&self, full: &str) -> bool {
        self.struct_ids.contains_key(full) || self.union_ids.contains_key(full)
    }

    /// `import set.WIDE;` makes `WIDE` a constant here, before the signatures are read: a size or a type argument in them may use
    /// it. Only a name that is free is taken; `path_aliases` checks the whole line later.
    fn const_import_names(&mut self, aliases: &[Alias]) {
        for alias in aliases {
            let AliasTarget::Path(path) = &alias.target else { continue };
            let written = path.join(".");
            let mut found = None;
            let _file = crate::files::at(alias.line);
            for full in crate::files::levels(&alias.scope, &written) {
                if self.const_index.contains_key(&full) || self.cats.contains_key(&full) || self.const_defs.has(&full) {
                    found = Some(full);
                    break;
                }
            }
            let Some(target) = found else { continue };
            self.const_defs.import(&Self::alias_full(&alias.scope, ""), alias.name.as_deref(), &target);
            let pairs: Vec<(String, String)> = match &alias.name {
                Some(name) => vec![(name.clone(), target)],
                None => {
                    let prefix = format!("{target}.");
                    self.const_index.keys().filter_map(|full| full.strip_prefix(&prefix).filter(|rest| !rest.contains('.')).map(|short| (short.to_string(), full.clone()))).collect()
                }
            };
            for (name, target) in pairs {
                let full = Self::alias_full(&alias.scope, &crate::own::key(&name));
                let Some(index) = self.const_index.get(&target).copied() else { continue };
                let own = crate::files::around(&alias.scope).is_some_and(|around| self.found_at(&Self::alias_full(around, &crate::own::key(&name))).is_some());
                if !own && self.item_pub.get(&target).copied().unwrap_or(true) && !self.const_index.contains_key(&full) && !self.cats.contains_key(&full) && !self.declared_type(&full) {
                    self.const_index.insert(full.clone(), index);
                    self.const_imports.insert(full);
                }
            }
        }
    }

    /// `import zoo.Lion;` and `import zoo.*;` also name the types: `struct`, `class`, `union` and `enum`, with their type
    /// arguments. This is done before the types of fields and signatures are read; the functions of the import are
    /// taken in later.
    fn type_import_names(&mut self, aliases: &[Alias]) {
        // An alias may name one that is written below it.
        let mut known = usize::MAX;
        while known != self.type_imports.len() {
            known = self.type_imports.len();
            self.type_imports_once(aliases);
        }
    }

    fn type_imports_once(&mut self, aliases: &[Alias]) {
        for alias in aliases {
            let AliasTarget::Path(path) = &alias.target else { continue };
            let written = path.join(".");
            let _file = crate::files::at(alias.line);
            let target = crate::files::levels(&alias.scope, &written).find(|full| self.declared_type(full) || self.type_imports.contains_key(full) || self.cats.contains_key(full) || self.cat_prefix(full));
            let Some(target) = target else { continue };
            let target = self.type_imports.get(&target).filter(|_| !self.declared_type(&target)).cloned().unwrap_or(target);
            let pairs: Vec<(String, String)> = match &alias.name {
                Some(name) if self.declared_type(&target) => vec![(Self::alias_full(&alias.scope, &crate::own::key(name)), target.clone())],
                Some(_) => Vec::new(),
                None => {
                    let prefix = format!("{target}.");
                    self.struct_ids
                        .keys()
                        .chain(self.union_ids.keys())
                        .filter(|full| full.strip_prefix(&prefix).is_some_and(|rest| !rest.contains('.')))
                        .map(|full| (Self::alias_full(&alias.scope, &crate::own::key(full.rsplit('.').next().expect("a name"))), full.clone()))
                        .collect()
                }
            };
            for (full, target) in pairs {
                // In a project the name of an import is one level deeper than what the `cat` itself has.
                let own = crate::files::around(&alias.scope).map_or_else(|| full.clone(), |around| Self::alias_full(around, &crate::own::key(full.rsplit('.').next().expect("a name"))));
                if !self.declared_type(&own) {
                    self.type_imports.entry(full).or_insert(target);
                } else if own != target && self.item_pub.get(&target).copied().unwrap_or(true) {
                    let message = format!("there is already something called `{own}`, so the import cannot take the name");
                    if self.errors.iter().all(|error| error.line != alias.line || error.message != message) {
                        self.errors.push(Error::new(alias.line, "name-taken", message));
                    }
                }
            }
        }
    }

    /// Is there any item inside this path (so it is a `cat`, even if it holds only classes)?
    fn cat_prefix(&self, path: &str) -> bool {
        let prefix = format!("{path}.");
        self.struct_ids.keys().chain(self.union_ids.keys()).any(|full| full.starts_with(&prefix))
    }

    /// The type argument names of the nearest alias with this name, when it has some.
    fn type_alias_params(&self, name: &str) -> Option<Vec<String>> {
        crate::files::levels(&self.scope, name).find_map(|full| self.alias_params.get(&full).cloned())
    }

    /// The target of an alias with the type arguments written by the caller put in place of its names.
    fn put_in_arguments(target: &TypeName, params: &[String], args: &[TypeName]) -> TypeName {
        if target.args.is_empty() {
            if let Some(at) = params.iter().position(|param| *param == target.name) {
                let mut found = args[at].clone();
                if target.borrowed {
                    found.borrowed = true;
                    found.mutable = target.mutable;
                }
                return found;
            }
        }
        let mut copy = target.clone();
        copy.args = target.args.iter().map(|arg| Self::put_in_arguments(arg, params, args)).collect();
        copy
    }

    /// The nearest type alias with this name, from the inside out.
    fn type_alias(&self, name: &str) -> Option<(TypeName, Vec<String>)> {
        crate::files::levels(&self.scope, name).find_map(|full| self.type_aliases.get(&full).cloned())
    }

    /// The full path where an alias puts its name.
    fn alias_full(scope: &[String], name: &str) -> String {
        crate::own::join(scope, name)
    }

    /// Takes in the type aliases, and checks that none of them leads back to itself. A single word is a type
    /// when it names one (`syn Score = i32`). Gives the aliases that are left: paths, found after the functions.
    fn type_aliases(&mut self, aliases: &[Alias]) -> Result<Vec<usize>> {
        // `syn A = B; syn B = i32;`: `A` is found to be a type after `B`, so the ones that are left are looked at again.
        let mut paths: Vec<usize> = (0..aliases.len()).collect();
        loop {
            let before = paths.len();
            paths = self.type_aliases_once(aliases, paths)?;
            if paths.len() == before {
                break;
            }
        }
        // `syn A = Vec<B>; syn B = Vec<A>;` never ends.
        for alias in aliases {
            let (Some(name), AliasTarget::Type(_) | AliasTarget::Path(_)) = (&alias.name, &alias.target) else { continue };
            let full = Self::alias_full(&alias.scope, name);
            if self.type_aliases.contains_key(&full) {
                let mut seen = vec![full.clone()];
                if let Err(error) = self.type_alias_loop(&full, &mut seen, alias.line) {
                    self.errors.push(error);
                    // Nothing may follow the circle again, and a use of these names makes no new error.
                    for name in seen {
                        self.type_aliases.remove(&name);
                        self.poisoned_items.insert(name);
                    }
                }
            }
        }
        self.scope.clear();
        Ok(paths)
    }

    /// Takes in those of `todo` that are known to be types by now, and gives the others.
    fn type_aliases_once(&mut self, aliases: &[Alias], todo: Vec<usize>) -> Result<Vec<usize>> {
        let mut paths = Vec::new();
        for index in todo {
            let alias = &aliases[index];
            let target = match &alias.target {
                AliasTarget::Type(target) => target.clone(),
                AliasTarget::Path(path) if path.len() == 1 && alias.name.is_some() => {
                    let word = TypeName { name: path[0].clone(), borrowed: false, mutable: false, args: Vec::new(), size: None, line: alias.line };
                    self.scope = alias.scope.clone();
                    // A class has functions and constructors too, so its second name is a path, as `syn P = geo.Point;` is.
                    if alias.params.is_empty() && self.nearest_type(&path[0]).is_some() {
                        paths.push(index);
                        continue;
                    }
                    // An alias is not resolved here: it may lead back to itself.
                    let is_type = self.type_alias(&path[0]).is_some()
                        || aliases.iter().any(|other| other.name.as_deref() == Some(path[0].as_str()) && matches!(other.target, AliasTarget::Type(_)))
                        || self.resolve_type(&word).is_ok();
                    if !is_type {
                        paths.push(index);
                        continue;
                    }
                    word
                }
                AliasTarget::Path(_) => {
                    paths.push(index);
                    continue;
                }
            };
            let name = alias.name.clone().expect("a type alias has a name");
            let full = Self::alias_full(&alias.scope, &name);
            if self.type_aliases.insert(full.clone(), (target, alias.scope.clone())).is_some() || self.found_at(&full).is_some() {
                let message = format!("there is already something called `{full}`");
                return Err(Error::new(alias.line, "name-taken", message));
            }
            if !alias.params.is_empty() {
                self.alias_params.insert(full.clone(), alias.params.clone());
            }
            if alias.prot {
                self.prot_items.insert(full.clone());
            }
            self.item_pub.insert(full, alias.public);
        }
        Ok(paths)
    }

    fn type_alias_loop(&mut self, full: &str, seen: &mut Vec<String>, line: usize) -> Result<()> {
        let (target, scope) = self.type_aliases[full].clone();
        let mut names = Vec::new();
        fn walk(name: &TypeName, names: &mut Vec<String>) {
            names.push(name.name.clone());
            for arg in &name.args {
                walk(arg, names);
            }
        }
        walk(&target, &mut names);
        let outer = std::mem::replace(&mut self.scope, scope);
        let mut next = Vec::new();
        for name in names {
            let found = crate::files::levels(&self.scope, &name).find(|other| self.type_aliases.contains_key(other));
            next.extend(found);
        }
        self.scope = outer;
        for other in next {
            if seen.contains(&other) {
                let message = format!("the alias `{other}` leads back to itself through `{}`", seen[seen.len() - 1]);
                return Err(Error::new(line, "cycle", message));
            }
            seen.push(other.clone());
            self.type_alias_loop(&other, seen, line)?;
            seen.pop();
        }
        Ok(())
    }

    /// Takes in the aliases of functions, constants and `cat`s, and the imports, in the order they are written.
    /// One that names an alias not taken in yet waits for it; the ones that never can are a `cycle`.
    fn path_aliases(&mut self, aliases: &[Alias], todo: &[usize]) -> Result<()> {
        let mut todo = todo.to_vec();
        while !todo.is_empty() {
            let mut left = Vec::new();
            for &index in &todo {
                match self.path_alias(&aliases[index], aliases, &todo) {
                    Ok(true) => {
                        let alias = &aliases[index];
                        if let (true, Some(name)) = (alias.prot, &alias.name) {
                            self.prot_items.insert(crate::own::join(&alias.scope, name));
                        }
                    }
                    Ok(false) => left.push(index),
                    // One that is wrong does not stop the others, and its name makes no new errors.
                    Err(error) => {
                        self.errors.push(error);
                        if let Some(name) = &aliases[index].name {
                            self.poisoned_items.insert(crate::own::join(&aliases[index].scope, name));
                        }
                    }
                }
            }
            if left.len() == todo.len() {
                let alias = &aliases[left[0]];
                let message = "these aliases name each other in a loop, so none of them names anything".to_string();
                return Err(Error::new(alias.line, "cycle", message));
            }
            todo = left;
        }
        self.scope.clear();
        Ok(())
    }

    /// `import zoo.Named;` for a trait. The parser puts the real name in wherever the name is written (`TraitNames`); here only the line
    /// itself is checked. `None` when the path is no trait.
    fn trait_import(&mut self, path: &[String], alias: &Alias) -> Option<Result<()>> {
        let name = alias.name.as_ref()?;
        let full = crate::files::places(&alias.scope, &path.join(".")).find(|full| self.trait_decls.contains_key(full) || self.found_at(full).is_some())?;
        let decl = self.trait_decls.get(&full).filter(|_| self.found_at(&full).is_none())?;
        if self.trait_named(&alias.scope, &full).is_none() {
            let message = format!("`{full}` is not `pub`, so only the code inside `{}` can use it", decl.scope.join("."));
            return Some(Err(Error::new(alias.line, "not-visible", message)));
        }
        Some(self.trait_import_name(name, full, alias))
    }

    /// Takes the name for the trait, when nothing has it yet.
    fn trait_import_name(&mut self, name: &str, full: String, alias: &Alias) -> Result<()> {
        let at = Self::alias_full(&alias.scope, &crate::own::key(name));
        // In a project the name of an import is one level deeper than what the `cat` itself has.
        let own = crate::files::around(&alias.scope).map_or_else(|| at.clone(), |around| Self::alias_full(around, &crate::own::key(name)));
        let other = self.trait_decls.contains_key(&own) || self.declared_type(&own) || self.type_imports.contains_key(&at) || self.trait_imports.get(&at).is_some_and(|target| *target != full);
        if own != full && other {
            return Err(Error::new(alias.line, "name-taken", format!("there is already something called `{name}`, so the import cannot take the name")));
        }
        self.trait_imports.insert(at, full);
        Ok(())
    }

    /// One alias or import. False when its target is an alias that is not taken in yet.
    fn path_alias(&mut self, alias: &Alias, aliases: &[Alias], todo: &[usize]) -> Result<bool> {
        let AliasTarget::Path(path) = &alias.target else { unreachable!("type aliases are taken in first") };
        let _file = crate::files::at(alias.line);
        self.scope = alias.scope.clone();
        if path[0] == "std" && !path.get(1).is_some_and(|part| crate::stdc::is_text(part)) {
            return Err(stdlib::no_part(path, alias.line));
        }
        if let Some(done) = self.trait_import(path, alias) {
            return done.map(|_| true);
        }
        // A target that starts with an alias still to come waits for it.
        let waits = todo.iter().any(|&other| {
            let other = &aliases[other];
            !std::ptr::eq(other, alias)
                && other.name.as_deref() == Some(path[0].as_str())
                && match crate::files::around(&other.scope) {
                    // An `import` counts in its own file.
                    Some(around) => self.scope.starts_with(around) && crate::files::of(other.line) == crate::files::of(alias.line),
                    None => self.scope.starts_with(&other.scope),
                }
                && self.nearest(&path[0]).is_none()
        });
        if waits {
            return Ok(false);
        }
        let (target, found) = if path.len() == 1 {
            match self.nearest(&path[0]) {
                Some(found) => found,
                None => {
                    let message = format!("there is nothing called `{}`", path[0]);
                    return Err(Error::new(alias.line, "unknown-name", message));
                }
            }
        } else {
            match self.cat_path(&path[0], &path[1..], alias.line)? {
                Some((full, found, at)) if at + 1 == path.len() - 1 || found == Found::Cat => (full, found),
                Some((full, _, _)) => {
                    let message = format!("`{full}` is a constant, so the path cannot go on after it");
                    return Err(Error::new(alias.line, "unknown-name", message));
                }
                None => {
                    let message = format!("there is no `cat` called `{}`", path[0]);
                    return Err(Error::new(alias.line, "unknown-name", message));
                }
            }
        };
        let Some(name) = &alias.name else {
            // `import a.b.*;`: every member of the `cat` that can be seen from here.
            if found != Found::Cat {
                let message = format!("`import {target}.*` needs a `cat`, but `{target}` is not one");
                return Err(Error::new(alias.line, "unknown-name", message));
            }
            let target = self.canon(&target);
            let prefix = format!("{target}.");
            let mut members: Vec<String> = self
                .cats
                .keys()
                .chain(self.versions.keys())
                .chain(self.const_index.keys())
                .chain(self.globals.keys())
                .filter(|full| full.strip_prefix(&prefix).is_some_and(|rest| !rest.contains('.')))
                .cloned()
                .collect();
            members.sort();
            members.dedup();
            for member in members {
                let public = if self.cats.contains_key(&member) { self.cats[&member] } else { self.item_pub.get(&member).copied().unwrap_or(true) };
                if !self.visible(&member, public) {
                    continue;
                }
                let short = member.rsplit('.').next().expect("a name").to_string();
                let found = self.found_at(&member).expect("a member");
                self.add_alias(&short, &member, found, alias)?;
            }
            let mut traits: Vec<String> = self.trait_decls.values().filter(|decl| decl.public && decl.name.strip_prefix(&prefix).is_some_and(|rest| !rest.contains('.'))).map(|decl| decl.name.clone()).collect();
            traits.sort();
            for full in traits {
                let short = full[prefix.len()..].to_string();
                self.trait_import_name(&short, full, alias)?;
            }
            return Ok(true);
        };
        self.add_alias(name, &target, found, alias)?;
        Ok(true)
    }

    /// Puts the name of an alias where it is written. A function meets the functions of that name as versions,
    /// and a clash is found here, on the line of the alias (section 3, rules 3 and 7).
    fn add_alias(&mut self, name: &str, target: &str, found: Found, alias: &Alias) -> Result<()> {
        let full = Self::alias_full(&alias.scope, &crate::own::key(name));
        let taken = || {
            let shown = full.split('.').filter(|part| !part.starts_with('$')).collect::<Vec<_>>().join(".");
            let message = format!("there is already something called `{shown}`, so the alias cannot take the name");
            Err(Error::new(alias.line, "name-taken", message))
        };
        // An `import` in a project stands one level deeper than the `cat` that it is written in. Functions, and catalogs of them, meet
        // the ones of the `cat`. Anything else there has the name already.
        if let Some(around) = crate::files::around(&alias.scope).filter(|_| self.found_at(&full).is_none()) {
            let own = Self::alias_full(around, &crate::own::key(name));
            let same = own == target || self.cats.contains_key(&own) && self.canon(&own) == self.canon(target);
            // A name of std gives way, as it does for a program of one file.
            let of_std = self.versions.get(&own).is_some_and(|keys| keys.iter().all(|key| self.fns.get(key).is_some_and(|sig| crate::mode::std_line(sig.line))));
            match self.found_at(&own).filter(|_| !of_std) {
                _ if same || self.declared_type(&own) && self.declared_type(target) => {}
                Some(Found::Fn) if found == Found::Fn && self.versions.contains_key(&own) => {
                    let versions = self.versions[&own].clone();
                    self.versions.insert(full.clone(), versions);
                }
                Some(Found::Cat) if found == Found::Cat && self.only_functions(&self.canon(&own)) && self.only_functions(&self.canon(target)) => {
                    let real = self.canon(&own);
                    self.cats.insert(full.clone(), alias.public);
                    self.cat_canon.insert(full.clone(), real);
                }
                Some(_) => return taken(),
                None if self.type_aliases.contains_key(&own) => return taken(),
                None => {}
            }
        }
        match found {
            // The type itself was taken in by `type_import_names`.
            Found::Fn if self.declared_type(target) && !self.versions.contains_key(target) => return Ok(()),
            Found::Fn if !self.versions.contains_key(target) => {
                return Err(Error::bug(alias.line, "a second name for a function that has no version"));
            }
            Found::Fn => {
                if self.cats.contains_key(&full) || self.const_index.contains_key(&full) || self.type_aliases.contains_key(&full) {
                    return taken();
                }
                let new = self.versions[target].clone();
                let mut keys = self.versions.get(&full).cloned().unwrap_or_default();
                for key in new {
                    if keys.contains(&key) {
                        continue;
                    }
                    for other in &keys {
                        let (a, b) = (self.fns[other].clone(), self.fns[&key].clone());
                        // Two generic versions are the same when each one takes all that the other takes.
                        let generic = !a.generics.is_empty() && !b.generics.is_empty();
                        if a.panics == b.panics && (self.overlaps(&a, &b) || generic && self.takes(&a, &b, true) && self.takes(&b, &a, true)) {
                            let message = format!(
                                "`{full}` already has a version with the same arguments, on line {}; give one another name, as in `import {target} as other_name;`",
                                crate::files::line(a.line)
                            );
                            return Err(Error::new(alias.line, "overlap", message));
                        }
                    }
                    keys.push(key);
                }
                self.versions.insert(full.clone(), keys);
                *self.item_pub.entry(full).or_insert(false) |= alias.public;
            }
            Found::Const if self.globals.contains_key(target) => {
                if self.found_at(&full).is_some() || self.type_aliases.contains_key(&full) {
                    return taken();
                }
                self.globals.insert(full.clone(), self.globals[target].clone());
                self.item_pub.insert(full, alias.public);
            }
            Found::Const => {
                let index = self.const_index[target];
                // `const_import_names` was here before.
                let early = self.const_imports.remove(&full) && self.const_index.get(&full) == Some(&index) && self.found_at(&full) == Some(Found::Const);
                if !early && self.found_at(&full).is_some() || self.type_aliases.contains_key(&full) {
                    return taken();
                }
                self.const_index.insert(full.clone(), index);
                self.item_pub.insert(full, alias.public);
            }
            Found::Cat => {
                let real = self.canon(target);
                // The same catalog imported again adds nothing new.
                if self.cats.contains_key(&full) && self.canon(&full) == real {
                    return Ok(());
                }
                // Two catalogs of functions under one name: the variants of both count, and a variant that is
                // there already is an `overlap` on this line (section 4, rules 4 and 7).
                if self.found_at(&full) == Some(Found::Cat) && self.only_functions(&self.canon(&full)) && self.only_functions(&real) {
                    if let Some(old) = self.cat_canon.remove(&full) {
                        for (member, found) in self.members(&old) {
                            let short = member.rsplit('.').next().expect("a name").to_string();
                            let public = self.member_pub(&member);
                            self.add_alias(&short, &member, found, &Alias { scope: full.split('.').map(str::to_string).collect(), public, ..alias.clone() })?;
                        }
                    }
                    for (member, found) in self.members(&real) {
                        let short = member.rsplit('.').next().expect("a name").to_string();
                        // A member stays as visible as it is where it comes from.
                        let public = self.member_pub(&member);
                        self.add_alias(&short, &member, found, &Alias { scope: full.split('.').map(str::to_string).collect(), public, ..alias.clone() })?;
                    }
                    return Ok(());
                }
                if self.found_at(&full).is_some() || self.type_aliases.contains_key(&full) {
                    return taken();
                }
                self.cats.insert(full.clone(), alias.public);
                self.cat_canon.insert(full, real);
            }
        }
        Ok(())
    }

    /// The members of a `cat` one level down, with what each one is.
    fn members(&self, cat: &str) -> Vec<(String, Found)> {
        let prefix = format!("{cat}.");
        let mut names: Vec<String> = self
            .cats
            .keys()
            .chain(self.versions.keys())
            .chain(self.const_index.keys())
            .chain(self.globals.keys())
            .filter(|full| full.strip_prefix(&prefix).is_some_and(|rest| !rest.contains('.')))
            .cloned()
            .collect();
        names.sort();
        names.dedup();
        names.into_iter().filter_map(|name| self.found_at(&name).map(|found| (name, found))).collect()
    }

    /// Is a member of a `cat` marked `pub`?
    fn member_pub(&self, member: &str) -> bool {
        if self.cats.contains_key(member) { self.cats[member] } else { self.item_pub.get(member).copied().unwrap_or(true) }
    }

    /// A catalog: a `cat` that holds only functions and catalogs. Only these merge when imported twice.
    fn only_functions(&self, cat: &str) -> bool {
        !self.struct_ids.contains_key(cat)
            && self.members(cat).iter().all(|(member, found)| match found {
                Found::Fn => !self.struct_ids.contains_key(member),
                Found::Cat => self.only_functions(&self.canon(member)),
                Found::Const => false,
            })
    }

    /// The real `cat` behind an alias of one.
    fn canon(&self, full: &str) -> String {
        self.cat_canon.get(full).cloned().unwrap_or_else(|| full.to_string())
    }

    // -- Scopes ----------------------------------------------------------------------------------

    /// What a full path names: a `cat`, a function or a constant.
    fn found_at(&self, full: &str) -> Option<Found> {
        if self.cats.contains_key(full) {
            Some(Found::Cat)
        } else if self.versions.contains_key(full) || self.fns.contains_key(full) || self.declared_type(full) {
            // A type is found like a function: the name of a `struct` builds one.
            Some(Found::Fn)
        } else if self.const_index.contains_key(full) || self.globals.contains_key(full) {
            Some(Found::Const)
        } else {
            None
        }
    }

    /// `name` looked for from the inside out: this `cat`, the `cat` around it, then global (section 4).
    fn nearest(&self, name: &str) -> Option<(String, Found)> {
        if self.param_named(name) {
            return None;
        }
        crate::files::places(&self.scope, name).find_map(|full| {
            self.found_at(&full).map(|found| (if found == Found::Cat { self.canon(&full) } else { full }, found))
        })
    }

    /// The nearest function of this name, when the `cat` that is nearer has no default member to call.
    fn function_past(&self, name: &str, cat: &str) -> Option<String> {
        let callable = |full: &str| self.found_at(full) == Some(Found::Fn);
        let short = cat.rsplit('.').next().unwrap_or(cat);
        if callable(&format!("{cat}.{short}")) || self.struct_ids.contains_key(cat) {
            return None;
        }
        crate::files::places(&self.scope, name).find(|full| callable(full))
    }

    /// The full path of a plain name: `glob.` and a path is already one; otherwise the nearest match.
    fn full_of(&self, name: &str) -> String {
        if let Some(absolute) = name.strip_prefix("glob.") {
            return absolute.to_string();
        }
        self.nearest(name).map(|(full, _)| full).unwrap_or_else(|| crate::files::nothing(&self.scope, name))
    }

    /// The place that something is written in: `game` for `fn spawn.boss` in `cat game`, else the `cat` that holds it.
    fn place_of(&self, full: &str) -> Vec<String> {
        self.written_in.get(full).cloned().unwrap_or_else(|| {
            let parts: Vec<String> = full.split('.').map(str::to_string).collect();
            parts[..parts.len() - 1].to_vec()
        })
    }

    /// Something without `pub` can be used only inside the place where it is written (section 5, "Privacy").
    fn visible(&self, full: &str, public: bool) -> bool {
        let mut parent = self.place_of(full);
        if let Some(around) = crate::files::around(&parent) {
            parent = around.to_vec();
        }
        // A private member of a class is seen in the class's `cat`, not only inside the class (section 5).
        // The same for a function that a block gave to a `struct` or a union.
        if let Some(&id) = self.struct_ids.get(&parent.join(".")) {
            parent = self.struct_decls[id].scope.clone();
        } else if let Some(&id) = self.union_ids.get(&parent.join(".")) {
            parent = self.union_decls[id].scope.clone();
        }
        let near = self.scope.len() >= parent.len() && self.scope.iter().zip(&parent).all(|(a, b)| a == b);
        public || near && (crate::files::in_std() || !self.std_member(full)) || self.prot_visible(full)
    }

    /// Is this a member that std wrote in a class of std? Such a class stands at the top, as the classes of a program do, but the program
    /// is not the same place. What a block of the program gives to the class is the program's own. A test of std itself sees it all.
    fn std_member(&self, full: &str) -> bool {
        let place = self.place_of(full).join(".");
        !crate::mode::dev_native() && self.struct_ids.get(&place).is_some_and(|&id| crate::mode::std_line(self.struct_decls[id].line))
            && self.versions.get(full).is_none_or(|keys| keys.iter().all(|key| self.fns.get(key).is_none_or(|sig| crate::mode::std_line(sig.line))))
    }

    /// Can this field of a `struct` or class be used here? Fields of a `struct` always can.
    fn field_visible(&self, id: usize, index: usize) -> bool {
        let decl = &self.struct_decls[id];
        let public = decl.fields.iter().find(|field| field.name == self.types.structs[id].fields[index].0).is_none_or(|field| field.public);
        self.visible(&format!("{}.{}", decl.name, self.types.structs[id].fields[index].0), public)
    }

    /// Can `{ }` or a free constructor fill this field here? A child also fills an inherited property whose `set` is `prot` or wider and
    /// is plain `=> default`, as there is no check to skip (section 5, "Constructors").
    fn fill_visible(&self, id: usize, index: usize) -> bool {
        if self.field_visible(id, index) {
            return true;
        }
        let class = &self.struct_decls[id].name;
        let Some(name) = self.types.structs[id].fields[index].0.strip_prefix('#') else { return false };
        let set = format!("{class}.$set${name}");
        let below = (1..=self.scope.len()).any(|depth| self.struct_ids.get(&self.scope[..depth].join(".")).is_some_and(|here| self.is_ancestor(id, *here)));
        below && self.versions.contains_key(&set) && !self.working_sets.contains(&set) && self.visible(&set, self.item_pub.get(&set).copied().unwrap_or(false))
    }

    /// Follows `root.rest...` through `cat`s. Gives the full path of the function or constant that it reaches,
    /// and where in `rest` that was. Nothing when `root` is not a `cat` (and not `glob`): then it is a value.
    fn cat_path(&self, root: &str, rest: &[String], line: usize) -> Result<Option<(String, Found, usize)>> {
        // A variable or a `const` of the function around is nearer than every `cat`.
        if self.nearest_local(root).is_some() {
            return Ok(None);
        }
        let (mut current, mut at) = if root == "glob" {
            let Some(first) = rest.first() else { return Ok(None) };
            let top = crate::files::levels(&self.scope[..0], first).find_map(|full| self.found_at(&full).map(|found| (full, found)));
            match top {
                Some((full, Found::Cat)) => (self.canon(&full), 1),
                Some((full, found)) => return Ok(Some((full, found, 0))),
                None => {
                    let message = format!("there is nothing called `{first}` at the top");
                    return Err(Error::new(line, "unknown-name", message));
                }
            }
        } else {
            match self.nearest(root) {
                Some((full, Found::Cat)) => (full, 0),
                // Inside `W` the name `W` is its constructor `W.W`; before a dot it is the class, or the `cat` with that default member.
                Some((full, Found::Fn)) if full.rsplit_once('.').is_some_and(|(front, last)| front.rsplit('.').next() == Some(last) && self.cats.contains_key(front)) => (full.rsplit_once('.').expect("just asked").0.to_string(), 0),
                _ => return Ok(None),
            }
        };
        while at < rest.len() {
            let mut next = format!("{current}.{}", rest[at]);
            if self.found_at(&next).is_none() {
                next = self.static_of_parent(&current, &rest[at]).unwrap_or(next);
            }
            let Some(found) = self.found_at(&next) else {
                let message = format!("the `cat` `{current}` has no `{}`", rest[at]);
                return Err(Error::new(line, "unknown-name", message));
            };
            // A type is visible everywhere; what it lets you do is private or `pub` (spec section 5, "Privacy").
            let is_type = self.struct_ids.contains_key(&next) || self.union_ids.contains_key(&next);
            let public = if found == Found::Cat { self.cats[&next] } else { is_type || self.item_pub.get(&next).copied().unwrap_or(true) };
            if !self.visible(&next, public) {
                let message = format!("`{next}` is not `pub`, so only the code inside `{}` can use it", self.place_of(&next).join("."));
                return Err(Error::new(line, "not-visible", message));
            }
            if found != Found::Cat {
                return Ok(Some((next, found, at)));
            }
            current = self.canon(&next);
            at += 1;
        }
        // The path ends at a `cat`: a call means its default member (section 4, rule 1).
        Ok(Some((current, Found::Cat, rest.len().saturating_sub(1))))
    }

    /// `Dog.count()` with `fn count()` in the parent: a child has the functions without `self` and the constants of its parents too
    /// (section 5, "Inheriting"). A constructor is not inherited, and neither is a function that mentions `Self`.
    fn static_of_parent(&self, class: &str, name: &str) -> Option<String> {
        let mut at = self.parent_of(*self.struct_ids.get(class)?);
        while let Some(id) = at {
            let parent = &self.types.structs[id].name;
            let full = format!("{parent}.{name}");
            match self.found_at(&full) {
                Some(Found::Const) => return Some(full),
                Some(Found::Fn) if !self.declared_type(&full) && name != parent.rsplit('.').next().unwrap_or(parent) => {
                    let keys = self.versions.get(&full).cloned().unwrap_or_else(|| vec![full.clone()]);
                    let own = |sig: &Sig| sig.names.first().is_none_or(|name| name != "self") && !sig.params.iter().chain([&sig.ret]).any(|ty| self.holds_class(*ty, id));
                    return keys.iter().all(|key| self.fns.get(key).is_none_or(own)).then_some(full);
                }
                Some(_) => return None,
                None => at = self.parent_of(id),
            }
        }
        None
    }

    fn holds_class(&self, ty: Ty, class: usize) -> bool {
        self.types.parts(ty).is_some_and(|(head, parts)| matches!(head, Head::Struct(id) if id == class) || parts.iter().any(|part| self.holds_class(*part, class)))
    }

    /// A text where `&T` is asked for, of a function or of a field: `T` is the owned text. Gives the type that the value has then.
    fn text_for_borrow(&mut self, value: &mut Expr, param: Ty, mut found: Ty) -> Result<Ty> {
        // `len("abc")` for a `&T`: the literal is a `&str` already, so `T` is a `str` and nothing is written in front.
        if let (Some((Head::Ref, inner)), ExprKind::Str(_) | ExprKind::AsciiStr(_)) = (self.types.parts(param), &value.kind) {
            if self.types.is_unbound_any(inner[0]) && matches!(self.kind(found), K::Str | K::Ascii) {
                self.unify(inner[0], found, value.line, "this argument")?;
                let line = value.line;
                let owned = std::mem::replace(value, Expr::new(ExprKind::None, line));
                *value = Expr::typed(ExprKind::Unary(UnOp::Borrow, Box::new(owned)), line, param);
                found = param;
            }
        }
        // `&T` of a generic function filled with text: `T` is a `str` (or an `ascii`), and the argument is a borrow of one.
        if let (Some((Head::Ref, inner)), Some((owned_kind, owned_ty))) = (self.types.parts(param), self.owned_text(found)) {
            if self.types.is_unbound_any(inner[0]) {
                // Only `&text` of an owned text gives the Rust `&String` that `&T` needs.
                // `*x` of a `x: &str` is no owned text.
                let owned = matches!(&value.kind, ExprKind::Unary(UnOp::Borrow, inside) if self.kind(inside.ty) == owned_kind && !matches!(&inside.kind, ExprKind::Unary(UnOp::Deref, from) if self.types.lent_kind(from.ty).is_some() && !matches!(from.kind, ExprKind::Call { .. })));
                if !owned {
                    let message = "a borrowed text for a generic `&T`; write `&` and a `str` variable or `f\"...\"`";
                    return Err(Error::not_supported(value.line, &format!("{message}, as this")));
                }
                self.unify(inner[0], owned_ty, value.line, "this argument")?;
                value.ty = param;
                return Ok(param);
            }
        }
        Ok(found)
    }

    /// The default member of a `cat`: the member with the same name, `grow.grow` (section 4, rule 1).
    fn default_member(&self, cat: &str, line: usize) -> Result<String> {
        let short = cat.rsplit('.').next().expect("a name");
        let member = format!("{cat}.{short}");
        // A class without a constructor of its own is built by the one that takes every field (section 5).
        if self.found_at(&member) != Some(Found::Fn) && self.struct_ids.contains_key(cat) {
            return Ok(cat.to_string());
        }
        // `cat shapes { class shapes { .. } }`: the default member is a class, so its constructor is called.
        if self.struct_ids.contains_key(&member) {
            return self.default_member(&member, line);
        }
        if self.found_at(&member) != Some(Found::Fn) {
            let message = format!("the `cat` `{cat}` has no default member `{short}`, so it cannot be called; name one of its members");
            return Err(Error::new(line, "unknown-name", message));
        }
        if !self.visible(&member, self.item_pub.get(&member).copied().unwrap_or(true)) {
            let message = format!("`{member}` is not `pub`, so only the code inside `{}` can use it", self.place_of(&member).join("."));
            return Err(Error::new(line, "not-visible", message));
        }
        Ok(member)
    }

    /// `x.grow.by(1)`: the function that a method path names, when its first part is a `cat` (or the nearest
    /// function). Nothing when the path does not lead to a function: then it is a method of the library.
    fn dot_target(&self, path: &[String], line: usize) -> Result<Option<String>> {
        let Some((mut current, found)) = self.nearest(&path[0]) else { return Ok(None) };
        match found {
            Found::Fn if path.len() == 1 => return Ok(Some(current)),
            Found::Cat => {}
            _ => return Ok(None),
        }
        for part in &path[1..] {
            let next = format!("{current}.{part}");
            let Some(found) = self.found_at(&next) else { return Ok(None) };
            // A type is visible everywhere; what it lets you do is private or `pub` (spec section 5, "Privacy").
            let is_type = self.struct_ids.contains_key(&next) || self.union_ids.contains_key(&next);
            let public = if found == Found::Cat { self.cats[&next] } else { is_type || self.item_pub.get(&next).copied().unwrap_or(true) };
            if !self.visible(&next, public) {
                let message = format!("`{next}` is not `pub`, so only the code inside `{}` can use it", self.place_of(&next).join("."));
                return Err(Error::new(line, "not-visible", message));
            }
            match found {
                Found::Cat => current = self.canon(&next),
                Found::Fn if part == path.last().expect("a name") => return Ok(Some(next)),
                _ => return Ok(None),
            }
        }
        // `x.grow()`: the default member, if the `cat` has one.
        let short = current.rsplit('.').next().expect("a name").to_string();
        let member = format!("{current}.{short}");
        Ok((self.found_at(&member) == Some(Found::Fn)).then_some(member))
    }

    /// Does the type have a borrow of this kind, directly or inside another type?
    fn hands_out(&self, ty: Ty, head: Head) -> bool {
        // `&str` and `&ascii` are borrows too, kept as their own kinds.
        if head == Head::Ref && matches!(self.kind(ty), K::RefStr | K::RefAscii) {
            return true;
        }
        match self.types.parts(ty) {
            Some((found, _)) if found == head => true,
            // A class or a union that holds a borrow counts as a borrow itself (step Db): `iter.&` may give one.
            Some((found, _)) if self.types.hidden_lifetimes(&found) > 0 => true,
            // `-> impl Iterator<i32>`: the lazy list of `iter.&` gives copies of items that can be copied.
            Some((Head::Iter, _)) if head == Head::Ref => true,
            Some((_, parts)) => parts.iter().any(|part| self.hands_out(*part, head.clone())),
            None => false,
        }
    }

    /// The names a call with a dot can write for a function: every end of its path that starts at a `cat`
    /// (`sort.radix`, `game.sort.radix`), and for a default member also the `cat` alone (`sort`).
    fn call_names(full: &str) -> Vec<String> {
        let parts: Vec<&str> = full.split('.').collect();
        if parts.len() == 1 {
            return vec![full.to_string()];
        }
        let mut names = Vec::new();
        for start in 0..parts.len() - 1 {
            names.push(parts[start..].join("."));
            if parts[parts.len() - 1] == parts[parts.len() - 2] {
                names.push(parts[start..parts.len() - 1].join("."));
            }
        }
        names
    }

    /// The constant that `a.b.C` names, if `a` is a `cat`.
    fn dotted_const(&self, expr: &Expr, line: usize) -> Result<Option<usize>> {
        let mut parts = Vec::new();
        let mut root = expr;
        while let ExprKind::Dot(inner, name) = &root.kind {
            parts.insert(0, name.clone());
            root = inner;
        }
        let ExprKind::Name(root) = &root.kind else { return Ok(None) };
        match self.cat_path(root, &parts, line)? {
            Some((full, Found::Const, at)) if at + 1 == parts.len() => Ok(self.const_index.get(&full).copied()),
            _ => Ok(None),
        }
    }

    /// `i32.default()` and `Color.first()`: a function without `self` that a block or a header gave to the type is called through
    /// the name of the type, as it is through a `T` (section 6). A variable is the nearer name, and a case of a union too.
    fn type_call(&mut self, expr: &mut Expr) {
        let ExprKind::Method { target, path, marked, args, .. } = &mut expr.kind else { return };
        let Some(mut name) = Self::dotted(target) else { return };
        if self.front_is_value(&name) {
            return;
        }
        // `deep.Inner.default()`: the type may stand further on in the names.
        for at in 0..path.len() {
            let written = path[at..].join(".");
            let owner = match (self.struct_named(&name), self.union_named(&name)) {
                (Some(id), _) if self.types.structs[id].class => return,
                (Some(id), _) => Some(self.types.structs[id].name.clone()),
                (None, Some(id)) if self.case_index(id, &path[at]).is_some() => return,
                (None, Some(id)) => Some(self.types.unions[id].name.clone()),
                (None, None) => Prim::from_name(&name).map(|_| name.clone()),
            };
            let full = owner.map(|owner| format!("{owner}.{written}")).unwrap_or_default();
            if self.versions.get(&full).is_some_and(|keys| keys.iter().any(|key| self.fns[key].names.first().is_none_or(|first| first != "self"))) {
                expr.kind = ExprKind::Call { name: format!("glob.{full}"), marked: *marked, args: std::mem::take(args), opens: false, fills: Vec::new() };
                return;
            }
            name = format!("{name}.{}", path[at]);
        }
    }

    /// The names of `a.b.C`, when it is nothing but names.
    fn dotted(expr: &Expr) -> Option<String> {
        crate::named::dotted(expr)
    }

    /// `color.red.class_name()` and `f64.NAN.nan?()`: the case of a type, or the limit of a number type, is the value that the method
    /// is called on.
    fn value_before_call(&self, target: &mut Box<Expr>, path: &mut Vec<String>) {
        let Some(mut name) = Self::dotted(target) else { return };
        if self.front_is_value(&name) {
            return;
        }
        // All the names are read together, also those that the compiler put in front.
        while let ExprKind::Dot(inner, part) = &mut target.kind {
            path.insert(0, std::mem::take(part));
            let inner = std::mem::replace(&mut **inner, Expr::new(ExprKind::Unit, 0));
            **target = inner;
        }
        if let ExprKind::Name(root) = &target.kind {
            name.clone_from(root);
        }
        for at in 0..path.len().saturating_sub(1) {
            let value = match (self.union_named(&name), Prim::from_name(&name)) {
                (Some(id), _) => self.case_index(id, &path[at]).is_some(),
                (None, Some(prim)) => limit_name(prim, &path[at]).is_some(),
                _ => false,
            };
            if value {
                for part in path.drain(..=at) {
                    let line = target.line;
                    let inner = std::mem::replace(target, Box::new(Expr::new(ExprKind::Unit, line)));
                    target.kind = ExprKind::Dot(inner, part);
                }
                return;
            }
            name = format!("{name}.{}", path[at]);
        }
    }

    /// Turns a path through `cat`s into what it names: `game.spawn(1)` into a call of `game.spawn`, and
    /// `settings.WIDTH` into the constant. Leaves everything else alone. A variable is the nearest name.
    fn cat_rewrite(&mut self, expr: &mut Expr) -> Result<()> {
        let line = expr.line;
        match &mut expr.kind {
            ExprKind::Method { target, path, marked, args, .. } => {
                self.value_before_call(target, path);
                let ExprKind::Name(root) = &target.kind else { return Ok(()) };
                if root.starts_with("glob.") || self.lookup(root).is_some() {
                    return Ok(());
                }
                let root = root.clone();
                let Some((full, found, at)) = self.cat_path(&root, path, line)? else { return Ok(()) };
                let last = at + 1 == path.len();
                match found {
                    Found::Fn if last => {
                        let (marked, args) = (*marked, std::mem::take(args));
                        expr.kind = ExprKind::Call { name: format!("glob.{full}"), marked, args, opens: false, fills: Vec::new() };
                    }
                    Found::Fn => return Err(Error::not_supported(line, "a method on a function is")),
                    Found::Const if last => {
                        let message = format!("`{full}` is a constant, not a function");
                        return Err(Error::new(line, "unknown-name", message));
                    }
                    Found::Const => {
                        let target_line = target.line;
                        **target = Expr::new(ExprKind::Name(format!("glob.{full}")), target_line);
                        path.drain(..=at);
                    }
                    Found::Cat => {
                        let member = self.default_member(&full, line)?;
                        let (marked, args) = (*marked, std::mem::take(args));
                        expr.kind = ExprKind::Call { name: format!("glob.{member}"), marked, args, opens: false, fills: Vec::new() };
                    }
                }
            }
            ExprKind::Dot(..) => {
                let mut parts = Vec::new();
                let mut root = &*expr;
                while let ExprKind::Dot(inner, name) = &root.kind {
                    parts.insert(0, name.clone());
                    root = inner;
                }
                let ExprKind::Name(root) = &root.kind else { return Ok(()) };
                if root.starts_with("glob.") || self.lookup(root).is_some() {
                    return Ok(());
                }
                let root = root.clone();
                let Some((full, found, at)) = self.cat_path(&root, &parts, line)? else { return Ok(()) };
                if found == Found::Cat {
                    let message = format!("`{full}` is a `cat`, not a value; call it, or name one of its members");
                    return Err(Error::new(line, "not-a-value", message));
                }
                let mut kind = ExprKind::Name(format!("glob.{full}"));
                for name in &parts[at + 1..] {
                    kind = ExprKind::Dot(Box::new(Expr::new(kind, line)), name.clone());
                }
                expr.kind = kind;
            }
            _ => {}
        }
        Ok(())
    }

    /// A method only borrows a global: `NAMES.iter()` copies the items, as from every borrowed list.
    fn lend_global(&mut self, expr: &mut Expr) -> Result<()> {
        if self.globals.is_empty() {
            return Ok(());
        }
        let ExprKind::Method { target, path, .. } = &mut expr.kind else { return Ok(()) };
        self.cat_rewrite(target)?;
        // A method of a class says itself how it takes the object.
        let own = self.peek_type(target).is_some_and(|ty| matches!(self.types.parts(ty), Some((Head::Struct(id), _)) if self.versions.contains_key(&format!("{}.{}", self.types.structs[id].name, path.join(".")))));
        if self.in_global(target) && !own {
            let at = target.line;
            let place = std::mem::replace(&mut **target, Expr::new(ExprKind::Unit, at));
            **target = Expr::new(ExprKind::Unary(UnOp::Borrow, Box::new(place)), at);
        }
        Ok(())
    }

    /// A global, or a part of one: `NAMES`, `HOME.rooms`, `NAMES[0]`.
    fn in_global(&self, place: &Expr) -> bool {
        match &place.kind {
            ExprKind::Name(name) => self.global_at(name).is_some(),
            ExprKind::Dot(inner, _) | ExprKind::Field(inner, _) | ExprKind::Index(inner, _) | ExprKind::IndexMany(inner, _) => self.in_global(inner),
            _ => false,
        }
    }

    /// `x.f(a, b)` for a function `f` of the program (section 3, "Calling with a dot"). Each version with a marked
    /// argument, and each of its marks, is a way to read the call: `x` goes to the marked argument, the other
    /// arguments without a name fill the rest from left to right, and a borrow is added when the mark asks for one.
    /// The way that fits replaces the method call by a normal call. A library method of `x`'s type stays a method.
    /// `5.twice()` where the program has a `fn twice` that cannot take it, and no method has that name: the message speaks of the
    /// function.
    fn no_dot(&mut self, expr: &Expr, error: Error) -> Error {
        let ExprKind::Method { path, .. } = &expr.kind else { return error };
        if !matches!(error.code, "no-method" | "not-supported") || error.line != expr.line || crate::mode::std_line(expr.line) {
            return error;
        }
        let Ok(Some(name)) = self.dot_target(path, expr.line) else { return error };
        let mut dots = self.versions.get(&name).into_iter().flatten().map(|key| &self.fns[key]).filter(|sig| !crate::mode::std_line(sig.line)).map(|sig| sig.dots.contains(&true));
        match dots.next() {
            None => return error,
            Some(false) if !dots.any(|dot| dot) => {
                let message = format!("`{name}` has no `@` argument, so it cannot be called with a dot; write `{name}(x, ...)`");
                return Error::new(error.line, "no-method", message);
            }
            _ => {}
        }
        if self.may_stand_before(&name, &expr.kind) {
            return error;
        }
        let snapshot = self.snapshot();
        let mut call = expr.clone();
        let found = self.dot_call(&mut call, None, name, 0).and_then(|()| self.expr(&mut call, None));
        self.restore(snapshot);
        found.err().unwrap_or(error)
    }

    /// Can the value before this dot be of the kind that an `@` argument of the function takes? `[1].iter().sum()` is the method of
    /// std, also beside a `fn sum(@b: &Bag)`. False only when the two are surely different kinds of value.
    fn may_stand_before(&mut self, name: &str, call: &ExprKind) -> bool {
        let ExprKind::Method { target, .. } = call else { return true };
        let wanted: Vec<Ty> = self.versions[name].iter().map(|key| &self.fns[key]).flat_map(|sig| sig.params.iter().zip(&sig.dots).filter(|(_, dot)| **dot).map(|(ty, _)| *ty)).collect();
        let kinds: Option<Vec<u8>> = wanted.into_iter().map(|ty| self.value_kind(ty)).collect();
        let Some(kinds) = kinds else { return true };
        let snapshot = self.snapshot();
        let mut probe = (**target).clone();
        self.place_ok = true;
        self.iter_ok = true;
        let have = self.expr(&mut probe, None).ok().and_then(|ty| self.value_kind(ty));
        self.restore(snapshot);
        have.is_none_or(|have| kinds.contains(&have))
    }

    /// What kind of value a type is, behind its borrows. Nothing when it can be more than one, such as a type argument.
    fn value_kind(&self, ty: Ty) -> Option<u8> {
        let ty = self.peel(ty).0;
        match self.types.parts(ty) {
            Some((Head::Struct(_) | Head::Union(_) | Head::AnyClass(_), _)) => Some(0),
            Some((Head::Vec | Head::Array(_) | Head::Slice, _)) => Some(1),
            Some((Head::Iter, _)) => Some(2),
            Some((Head::Optional | Head::Result, _)) => Some(3),
            Some((Head::Tuple, _)) => Some(4),
            Some(_) => None,
            None => match self.kind(ty) {
                K::Str | K::RefStr | K::Ascii | K::RefAscii => Some(5),
                K::Int | K::Float => Some(6),
                K::Bool => Some(7),
                K::Char | K::Achar => Some(8),
                _ => None,
            },
        }
    }

    /// `screen.draw(&circle)`: the value in the `self` place may be of a class below, or behind `any`, as before a dot.
    fn as_caller(&mut self, value: Expr, wanted: Ty) -> Expr {
        let class = |this: &Self, ty: Ty| match this.types.parts(this.peel(ty).0) {
            Some((Head::Struct(id), _)) => Some((id, false)),
            Some((Head::AnyClass(id), _)) => Some((id, true)),
            _ => None,
        };
        let snapshot = self.snapshot();
        let ty = self.expr(&mut value.clone(), None);
        let have = ty.ok().and_then(|ty| class(self, self.types.resolved(ty)));
        self.restore(snapshot);
        match (have, class(self, wanted)) {
            (Some((id, any)), Some((parent, _))) if (any || id != parent) && self.is_ancestor(parent, id) => {
                let (levels, line) = (self.levels_between(id, parent), value.line);
                Expr::new(ExprKind::Upcast(Box::new(value), levels), line)
            }
            _ => value,
        }
    }

    /// A method of a native trait on a type that has the trait and wrote no such method: `x.hash(&mut h)` is `h.add(&x)`. `param`: only a
    /// type argument is meant now.
    fn free_trait_call(&mut self, expr: &mut Expr, param: bool) -> Result<bool> {
        let line = expr.line;
        let ExprKind::Method { target, path, marked, args, .. } = &expr.kind else { return Ok(false) };
        let Some((of, call)) = path.first().filter(|_| path.len() == 1 && !marked).and_then(|name| crate::native::free_call(name)) else { return Ok(false) };
        if args.len() != 1 || args[0].name.is_some() || !self.trait_decls.get(of).is_some_and(|decl| decl.native) {
            return Ok(false);
        }
        // `Point(1, 2).hash(&mut h)`, `"red".hash(&mut h)`: a value with no name is looked at on a copy.
        let found = match self.peek_type(target) {
            Some(ty) => ty,
            None if param => return Ok(false),
            None => {
                let snapshot = self.snapshot();
                self.place_ok = true;
                let found = self.expr(&mut target.clone(), None).map(|ty| self.types.resolved(ty));
                // `5.hash(&mut h)`: a number that nothing else decides is an `i32` or an `f64`.
                let plain = match found.as_ref().map(|ty| self.kind(*ty)) { Ok(K::Int) => Prim::I32, _ => Prim::F64 };
                self.restore(snapshot);
                match found {
                    Ok(Ty::Var(_)) => Ty::Prim(plain),
                    Ok(found) => found,
                    Err(_) => return Ok(false),
                }
            }
        };
        let ty = self.peel(found).0;
        let mut info = crate::types::ParamInfo::default();
        self.native_flags(&mut info, of);
        if let Some((Head::Param(id), _)) = self.types.parts(ty) {
            let own = self.types.params[id].clone();
            if self.bound_has(&own, &path[0], line)? {
                return Ok(false);
            }
        } else if param {
            return Ok(false);
        }
        if crate::asks::bound_asks(&info).any(|(ask, _)| !self.can(ty, ask)) {
            return Ok(false);
        }
        let ExprKind::Method { target, mut args, .. } = std::mem::replace(&mut expr.kind, ExprKind::Unit) else { unreachable!("matched above") };
        let borrowed = matches!(self.types.parts(found), Some((Head::Ref | Head::RefMut, _))) || matches!(self.kind(found), K::RefStr | K::RefAscii);
        let value = if borrowed { *target } else { Expr::new(ExprKind::Unary(UnOp::Borrow, target), line) };
        let into = args.remove(0).value;
        expr.kind = ExprKind::Method { target: Box::new(into), path: vec![call.to_string()], marked: false, args: vec![Arg { name: None, value }], opens: false };
        Ok(true)
    }

    fn dot_call(&mut self, expr: &mut Expr, expect: Option<Ty>, name: String, levels: usize) -> Result<()> {
        let ExprKind::Method { target, path, marked, args, .. } = &expr.kind else { return Ok(()) };
        let (method, marked, line) = (path.join("."), *marked, expr.line);
        let snapshot = self.snapshot();
        let mut probe = (**target).clone();
        // The value before the dot is only looked at, as a place, so a list item is not taken out.
        self.place_ok = true;
        let target_ty = self.expr(&mut probe, None);
        // What the caller is, found on a copy that is thrown away, so only plain facts are kept.
        let lent_text;
        // Through `any`, the method gets the class's part of the real object (step A).
        let any_target;
        let (borrowed, text) = match target_ty {
            Ok(ty) => {
                let ty = self.types.resolved(ty);
                any_target = matches!(self.types.parts(self.peel(ty).0), Some((Head::AnyClass(_) | Head::AnyTrait(..), _)));
                // A line in a block of std for a text type is the library method itself.
                let own_line = matches!(name.split_once('.'), Some((owner, _)) if crate::native::TEXT_TYPES.contains(&owner)) && self.versions[&name].iter().any(|key| crate::mode::std_line(self.fns[key].line));
                let library = !own_line && self.library_method(ty, &method);
                // `&&str` and `&mut str` before the dot, where the method only looks at the text.
                lent_text = self.peel(ty).1.is_some() && self.is_text(self.peel(ty).0);
                if own_line {
                    if let Err(error) = self.text_call_fits(ty, &name, args, line) {
                        self.restore(snapshot);
                        return Err(error);
                    }
                }
                let borrowed = matches!(self.types.parts(ty), Some((Head::Ref | Head::RefMut, _))) || matches!(self.kind(ty), K::RefStr | K::RefAscii);
                let text = matches!(self.kind(ty), K::Str | K::Ascii);
                self.restore(snapshot);
                if library {
                    return Ok(());
                }
                (borrowed, text)
            }
            Err(error) => {
                self.restore(snapshot);
                return Err(error);
            }
        };
        let keys = self.versions[&name].clone();
        if keys.iter().map(|key| self.fns[key].dots.iter().filter(|dot| **dot).count()).sum::<usize>() > 1 {
            if let ExprKind::Method { args, .. } = &mut expr.kind {
                self.settle_args(args)?;
            }
        }
        let ExprKind::Method { target, args, .. } = &expr.kind else { return Ok(()) };
        let mut ways: Vec<(String, Vec<Arg>)> = Vec::new();
        for key in &keys {
            let sig = self.fns[key].clone();
            for (at, dot) in sig.dots.iter().enumerate() {
                if !*dot {
                    continue;
                }
                // The caller comes first and the call names no argument: the same call for every version.
                let plain = at == 0 && args.iter().all(|arg| arg.name.is_none());
                // The others fill the places left to right, around the caller's place.
                let mut free = (0..sig.names.len()).filter(|other| *other != at);
                let mut filled = Vec::new();
                let mut fits = true;
                for arg in args {
                    if plain && (args.len() < sig.names.len() || sig.many.is_some()) {
                        filled.push(arg.clone());
                        continue;
                    }
                    let name = match &arg.name {
                        Some(name) => name.clone(),
                        None => match free.next() {
                            Some(other) => sig.names[other].clone(),
                            None if sig.many.is_some() => sig.names[sig.many.expect("just asked")].clone(),
                            None => {
                                fits = false;
                                break;
                            }
                        },
                    };
                    let value = if name == "self" { self.as_caller(arg.value.clone(), sig.params[0]) } else { arg.value.clone() };
                    filled.push(Arg { name: Some(name), value });
                }
                if !fits {
                    continue;
                }
                let wants_text = matches!(self.kind(sig.params[at]), K::RefStr | K::RefAscii);
                let caller = match self.types.parts(sig.params[at]) {
                    // `"a b".trim()`: the text that is written out is a borrow already.
                    _ if wants_text && matches!(target.kind, ExprKind::Str(_) | ExprKind::AsciiStr(_)) => (**target).clone(),
                    _ if wants_text && lent_text => Expr::new(ExprKind::Unary(UnOp::Borrow, target.clone()), target.line),
                    _ if wants_text && text => Expr::new(ExprKind::Unary(UnOp::Borrow, target.clone()), target.line),
                    Some((Head::Ref, _)) if !borrowed => Expr::new(ExprKind::Unary(UnOp::Borrow, target.clone()), target.line),
                    Some((Head::RefMut, _)) if !borrowed => Expr::new(ExprKind::Unary(UnOp::BorrowMut, target.clone()), target.line),
                    _ => (**target).clone(),
                };
                // `&x` and `&mut x` are two ways: one version may read the value, and another may change it.
                let lent = match caller.kind {
                    ExprKind::Unary(UnOp::BorrowMut, _) => "&mut",
                    ExprKind::Unary(..) => "&",
                    _ => "",
                };
                let caller = if levels > 0 || any_target { Expr::new(ExprKind::Upcast(Box::new(caller), levels), target.line) } else { caller };
                filled.insert(0, Arg { name: Some(sig.names[at].clone()), value: caller });
                let shape = filled.iter().map(|arg| arg.name.clone().unwrap_or_default()).collect::<Vec<_>>().join(",") + lent;
                if !ways.iter().any(|(other, _)| *other == shape) {
                    ways.push((shape, filled));
                }
            }
        }
        let call = |args: Vec<Arg>| Expr::new(ExprKind::Call { name: format!("glob.{name}"), marked, args, opens: false, fills: Vec::new() }, line);
        if ways.is_empty() {
            // It takes the value before the dot, but not so many others.
            if let Some(most) = keys.iter().map(|key| &self.fns[key]).filter(|sig| sig.dots.contains(&true)).map(|sig| sig.names.len() - 1).max() {
                let message = match method.as_str() {
                    "op_index" | "op_index_mut" => format!("`[ ]` takes {most} here, but got {}", args.len()),
                    _ => format!("`{method}` takes {most}, but got {}", args.len()),
                };
                return Err(Error::new(line, "wrong-argument-count", message));
            }
            let message = format!("`{name}` has no `@` argument, so it cannot be called with a dot; write `{name}(x, ...)`");
            return Err(Error::new(line, "no-method", message));
        }
        if ways.len() == 1 {
            expr.kind = call(ways.remove(0).1).kind;
            return Ok(());
        }
        let mut fit = Vec::new();
        let mut read: Vec<&str> = Vec::new();
        // A version that only reads takes a `&mut` too, so where `&x` fits, `&mut x` is not a second way.
        ways.sort_by_key(|(shape, _)| shape.ends_with("&mut"));
        for (shape, way) in &ways {
            if shape.strip_suffix("mut").is_some_and(|plain| read.contains(&plain)) {
                continue;
            }
            let snapshot = self.snapshot();
            let mut trial = call(way.clone());
            let ok = self.expr(&mut trial, expect).is_ok();
            self.restore(snapshot);
            if ok {
                fit.push(way.clone());
                read.push(shape);
            }
        }
        match fit.len() {
            1 => {
                expr.kind = call(fit.remove(0)).kind;
                Ok(())
            }
            0 => {
                let message = format!("no version of `{name}` takes this value before the dot together with these arguments");
                Err(Error::new(line, "no-match", message))
            }
            _ => {
                let message = format!("`{name}` can take the value before the dot in more than one place; call it as `{name}(...)` to say which");
                Err(Error::new(line, "ambiguous", message))
            }
        }
    }

    /// A call of a text method, before its versions are tried: the number of arguments, and a text that can change.
    fn text_call_fits(&self, target: Ty, name: &str, args: &[Arg], line: usize) -> Result<()> {
        let sigs: Vec<&Sig> = self.versions[name].iter().map(|key| &self.fns[key]).filter(|sig| sig.dots.first() == Some(&true)).collect();
        let short = name.split_once('.').map_or(name, |(_, short)| short);
        let changes = !sigs.is_empty() && sigs.iter().all(|sig| matches!(self.types.parts(sig.params[0]), Some((Head::RefMut, _))));
        let lent = matches!(self.kind(target), K::RefStr | K::RefAscii) || matches!(self.types.parts(target), Some((Head::Ref, _)));
        if changes && lent {
            let message = format!("{} borrows its text, so it cannot change; only an owned `str` or `ascii` can", self.types.describe(target));
            return Err(Error::new(line, "not-mutable", message));
        }
        if args.iter().any(|arg| arg.name.is_some()) {
            return Ok(());
        }
        let counts: Vec<(usize, usize)> = sigs.iter().map(|sig| (sig.defaults[1..].iter().filter(|default| !**default).count(), sig.params.len() - 1)).collect();
        if counts.is_empty() || counts.iter().any(|(low, high)| (*low..=*high).contains(&args.len())) {
            return Ok(());
        }
        let mut each: Vec<usize> = counts.iter().flat_map(|(low, high)| *low..=*high).collect();
        each.sort_unstable();
        each.dedup();
        let takes: Vec<String> = each.iter().map(usize::to_string).collect();
        let message = format!("`{short}` takes {} argument{}, but got {}", takes.join(" or "), if each == [1] { "" } else { "s" }, args.len());
        Err(Error::new(line, "wrong-argument-count", message))
    }

    fn is_text(&self, ty: Ty) -> bool {
        matches!(self.kind(ty), K::Str | K::Ascii | K::RefStr | K::RefAscii)
    }

    /// Does every number literal among the arguments go to a place of its default type, `i32` or `f64`?
    fn literals_default(&self, sig: &Sig, args: &[Arg], lent: bool) -> bool {
        let gathered = self.gather("", sig, args, &[], 0).ok().flatten().map(|(args, _)| args);
        let args = gathered.as_deref().unwrap_or(args);
        let Ok(slots) = Self::fill_arguments("", sig, args, 0) else { return false };
        args.iter().zip(slots).all(|(arg, at)| self.literal_default(&arg.value, sig.params[at], lent))
    }

    /// The same for one value and its place. A list, a tuple and a borrow of literals are asked part by part.
    fn literal_default(&self, value: &Expr, place: Ty, lent: bool) -> bool {
        let param = self.types.resolved(place);
        let parts = self.types.parts(param);
        match &value.kind {
            ExprKind::Unary(UnOp::Neg, inner) => self.literal_default(inner, place, lent),
            ExprKind::Binary(BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem, left, right) => self.literal_default(left, place, lent) && self.literal_default(right, place, lent),
            ExprKind::Unary(UnOp::Borrow, inner) => match parts {
                Some((Head::Ref, parts)) => self.literal_default(inner, parts[0], lent),
                _ => true,
            },
            ExprKind::ArrayLit(items) | ExprKind::VecLit(items) => match parts {
                Some((Head::Vec | Head::Slice | Head::Array(_) | Head::Iter, parts)) => items.iter().all(|item| self.literal_default(item, parts[0], lent)),
                _ => true,
            },
            ExprKind::ArrayFill { value, .. } | ExprKind::VecFill { value, .. } => match parts {
                Some((Head::Vec | Head::Slice | Head::Array(_) | Head::Iter, parts)) => self.literal_default(value, parts[0], lent),
                _ => true,
            },
            ExprKind::Tuple(items) => match parts {
                Some((Head::Tuple, parts)) if parts.len() == items.len() => items.iter().zip(parts).all(|(item, part)| self.literal_default(item, part, lent)),
                _ => true,
            },
            // What a block, an `if` or a `match` gives is what stands at the end of its ways.
            ExprKind::Block(_) | ExprKind::Trust(_) | ExprKind::If { .. } | ExprKind::IfVar { .. } | ExprKind::Match { .. } => value.kind.ends().into_iter().all(|end| self.literal_default(end, place, lent)),
            ExprKind::Int(_) => param == Ty::Prim(Prim::I32),
            ExprKind::Float(_) => param == Ty::Prim(Prim::F64),
            // `f("hi")` calls the `str` version (section 2), and with no such version the `&str` one before the `&ascii` one.
            ExprKind::Str(_) => param == STR || lent && param == REF_STR,
            ExprKind::Char(_) => param == CHAR,
            // `var n = 5` whose type is not decided yet: the call decides it, as for a literal (section 2).
            ExprKind::Name(name) => match self.lookup(name).map(|local| self.types.resolved(local.ty)) {
                Some(ty @ Ty::Var(_)) if self.kind(ty) == K::Int => param == Ty::Prim(Prim::I32),
                Some(ty @ Ty::Var(_)) if self.kind(ty) == K::Float => param == Ty::Prim(Prim::F64),
                _ => true,
            },
            _ => true,
        }
    }

    /// Checks the arguments against one version, and puts everything back afterwards.
    fn try_version(&mut self, name: &str, key: &str, args: &mut [Arg], line: usize, checked: &[bool]) -> Result<()> {
        let saved_args = args.to_vec();
        let snapshot = self.snapshot();
        let sig = self.fns[key].clone();
        // A generic version: its type arguments are fresh, and the bounds must hold for what the arguments gave.
        let before = self.checks.len();
        let sig = self.instantiate(sig, line);
        self.mark_fill(key, &sig);
        let mut whole;
        let (used, checked) = match self.gather(name, &sig, args, checked, line)? {
            Some((gathered, checked)) => {
                whole = gathered;
                (&mut whole[..], checked)
            }
            None => (&mut *args, checked.to_vec()),
        };
        let fits = Self::fill_arguments(name, &sig, used, line).and_then(|slots| self.check_arguments(&sig, &slots, used, &checked)).and_then(|()| {
            self.settle_bounds();
            let pending: Vec<Check> = self.checks[before..].to_vec();
            for check in pending {
                if let Check::Bound { ty, param, line } = check {
                    self.check_bound(ty, param, line)?;
                }
            }
            Ok(())
        });
        self.restore(snapshot);
        args.clone_from_slice(&saved_args);
        fits
    }

    /// `Row[x; n]` calls the `fn [;]` of the class. Its first argument is the repeated value.
    fn mark_fill(&mut self, key: &str, sig: &Sig) {
        if key.rsplit('.').next().is_some_and(|last| last.starts_with("op_fill")) {
            self.fill_values.extend(sig.params.first());
        }
    }

    fn snapshot(&self) -> Snapshot {
        Snapshot {
            fill_values: self.fill_values.clone(),
            types: self.types.snapshot(),
            scopes: self.scopes.clone(),
            unknowns: self.unknowns.clone(),
            never_back: self.never_back.len(),
            safe_loops: self.safe_loops.clone(),
            trusting: self.trusting,
            place_ok: self.place_ok,
            iter_ok: self.iter_ok,
            lazy_owned: self.lazy_owned,
            first_panic: self.first_panic.clone(),
            follows: self.follows,
            checks: self.checks.clone(),
            broken: self.broken.clone(),
            nonzero: self.nonzero.clone(),
            safe_grids: self.safe_grids.clone(),
            lambdas: self.lambdas.clone(),
            param_ids: self.param_ids.clone(),
            fixed_locals: self.fixed_locals.clone(),
            iter_vars: self.iter_vars.len(),
            bound_vars: self.bound_vars.len(),
        }
    }

    fn restore(&mut self, snapshot: Snapshot) {
        self.types.restore(snapshot.types);
        self.fill_values = snapshot.fill_values;
        self.scopes = snapshot.scopes;
        self.unknowns = snapshot.unknowns;
        self.never_back.truncate(snapshot.never_back);
        self.follows = snapshot.follows;
        self.safe_loops = snapshot.safe_loops;
        self.trusting = snapshot.trusting;
        self.place_ok = snapshot.place_ok;
        self.iter_ok = snapshot.iter_ok;
        self.lazy_owned = snapshot.lazy_owned;
        self.first_panic = snapshot.first_panic;
        self.checks = snapshot.checks;
        self.broken = snapshot.broken;
        self.nonzero = snapshot.nonzero;
        self.safe_grids = snapshot.safe_grids;
        self.lambdas = snapshot.lambdas;
        self.param_ids = snapshot.param_ids;
        self.fixed_locals = snapshot.fixed_locals;
        self.iter_vars.truncate(snapshot.iter_vars);
        self.bound_vars.truncate(snapshot.bound_vars);
    }

    /// An argument whose type comes only from itself: a call of one of the program's functions, or a variable.
    /// Its check does not need the type of the place it goes to.
    fn checked_once(&self, value: &Expr) -> bool {
        match &value.kind {
            ExprKind::Call { name, .. } => self.fns.contains_key(&self.full_of(name)) && self.lookup(name).is_none(),
            ExprKind::Name(name) => self.lookup(name).is_some(),
            // `1 + two(x)`: the call decides the type of both sides.
            ExprKind::Binary(BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem, left, right) => {
                [left, right].into_iter().any(|side| !matches!(side.kind, ExprKind::Name(_)) && self.checked_once(side))
            }
            _ => false,
        }
    }

    /// Checks each written argument against the argument of the function it fills. `checked` marks the
    /// arguments that `pick_version` has already checked.
    fn check_arguments(&mut self, sig: &Sig, slots: &[usize], args: &mut [Arg], checked: &[bool]) -> Result<()> {
        for (index, (arg, at)) in args.iter_mut().zip(slots).enumerate() {
            let param = sig.params[*at];
            // `total(&nums)` for `impl Iterator<i32>`: the argument is taken as a `for` takes it (step Gc).
            if let Some((Head::Iter, items)) = self.types.parts(param) {
                let line = arg.value.line;
                let mut value = std::mem::replace(&mut arg.value, Expr::new(ExprKind::Unit, line));
                let how = self.class_spread(&mut value);
                arg.value = Expr::new(ExprKind::Spread { value: Box::new(value), how }, line);
                let (mut item, _) = self.spread_item(&mut arg.value, false, Some(items[0]))?;
                let wanted = self.types.resolved(items[0]);
                // std that keeps the items (`deque.push.all(&names)`) gets clones of borrowed ones, as `push.all` of a `Vec` does.
                let lent = |this: &Self, ty: Ty| matches!(this.kind(ty), K::RefStr | K::RefAscii) || matches!(this.types.parts(ty), Some((Head::Ref, _)));
                if crate::mode::std_line(sig.line) && !crate::mode::std_line(line) && lent(self, item) && !lent(self, wanted) && self.kind(wanted) != K::Any {
                    let ExprKind::Spread { value, .. } = std::mem::replace(&mut arg.value.kind, ExprKind::Unit) else { unreachable!("made above") };
                    let target = Box::new(Expr { kept: value.ty != VOID, ..*value });
                    let cloned = Expr::new(ExprKind::Method { target, path: vec!["cloned".to_string()], marked: false, args: Vec::new(), opens: false }, line);
                    arg.value.kind = ExprKind::Spread { value: Box::new(cloned), how: SpreadHow::Unknown };
                    (item, _) = self.spread_item(&mut arg.value, false, Some(items[0]))?;
                }
                // A copy and its borrow stand in for each other (section 3, rule 6): `&points` gives `&Point`.
                if let (Some((Head::Ref, inner)), true) = (self.types.parts(wanted), self.types.copyable(item)) {
                    if let ExprKind::Spread { how: how @ (SpreadHow::Borrowed { copy: true, .. } | SpreadHow::Copied), .. } = &mut arg.value.kind {
                        *how = if matches!(how, SpreadHow::Copied) { SpreadHow::Lazy } else { SpreadHow::Borrowed { copy: false, text: false } };
                        self.unify(inner[0], item, line, "the items of this argument")?;
                        arg.value.ty = param;
                        continue;
                    }
                }
                let item = self.lent_item(&mut arg.value, item, wanted);
                self.unify(wanted, item, line, "the items of this argument")?;
                arg.value.ty = param;
                if let ExprKind::Spread { value, how: SpreadHow::Owned | SpreadHow::Lazy } = &arg.value.kind {
                    self.passed_on(value);
                }
                continue;
            }
            if arg.gathered() {
                self.right_count(&sig.names[*at], &arg.value, param)?;
            }
            let thread = sig.threads.get(*at).copied().flatten();
            let known = checked.get(index).copied().unwrap_or(false);
            // A thread runs its lambda once, so the lambda may give away what its list took (LB14c).
            self.next_lambda_once = thread.is_some() && crate::mode::std_line(sig.line) && !known && matches!(arg.value.kind, ExprKind::Lambda { .. });
            let found = if known { Ok(arg.value.ty) } else { self.expr(&mut arg.value, Some(param)) };
            self.next_lambda_once = false;
            let mut found = found?;
            if let Some(sent) = thread {
                self.crosses(&arg.value, sent)?;
            }
            if self.copy_borrow(&mut arg.value, param) {
                found = arg.value.ty;
            }
            // A name in a pattern on `&x`, or `&x` in the list of a lambda, stands for a borrow (section 7), also when the part was copied.
            if let (Some((Head::Ref, _)), ExprKind::Name(name)) = (self.types.parts(param), &arg.value.kind) {
                if self.lookup(name).is_some_and(|local| self.copied_names.contains(&local.id)) {
                    let line = arg.value.line;
                    found = self.types.con(Head::Ref, vec![found]);
                    let value = std::mem::replace(&mut arg.value, Expr::new(ExprKind::None, line));
                    arg.value = Expr::typed(ExprKind::Unary(UnOp::Borrow, Box::new(value)), line, found);
                }
            }
            // In std text, a value where a borrow of its type is asked for, as in `bag.count(3)` or `bag.has?("a")` for
            // `fn count(&self, x: &T)`: the borrow is added. (User code writes the `&`, as Rust does.)
            if crate::mode::native_allowed(arg.value.line) {
                if let Some((Head::Ref, inner)) = self.types.parts(param) {
                    if self.types.parts(found).is_none_or(|(head, _)| !matches!(head, Head::Ref | Head::RefMut)) && self.types.unify(inner[0], found, arg.value.line).is_ok() {
                        let line = arg.value.line;
                        let value = std::mem::replace(&mut arg.value, Expr::new(ExprKind::None, line));
                        arg.value = Expr::typed(ExprKind::Unary(UnOp::Borrow, Box::new(value)), line, param);
                        found = param;
                    }
                }
            }
            // In std text, an owned text where `&str` is asked for (`folder.create(path.join(a, b))`): the borrow is added.
            if crate::mode::native_allowed(sig.line) && self.kind(param) == K::RefStr && self.kind(found) == K::Str {
                let line = arg.value.line;
                let value = std::mem::replace(&mut arg.value, Expr::new(ExprKind::None, line));
                arg.value = Expr::typed(ExprKind::Unary(UnOp::Borrow, Box::new(value)), line, param);
                found = param;
            }
            found = self.text_for_borrow(&mut arg.value, param, found)?;
            // The same for `&any Trait` that text has: only `&text` of an owned text went up (`any_up`).
            if let (Some((Head::Ref, inner)), Some((_, owned_ty))) = (self.types.parts(param), self.owned_text(found)) {
                if self.has_for_any(owned_ty, inner[0], arg.value.line) {
                    let message = format!("a borrowed text for {}; write `&` and a `str` variable or `f\"...\"`", self.types.describe(param));
                    return Err(Error::not_supported(arg.value.line, &format!("{message}, as this")));
                }
            }
            // `power(self, 3)` where `self` is `&Self`: a bound like `MulMonoid` asks for the value, so a borrowed Copy
            // class is copied out (the G1 gap of step N6).
            if self.types.is_unbound_any(param) {
                if let Some((Head::Ref, parts)) = self.types.parts(found) {
                    if matches!(self.types.parts(parts[0]), Some((Head::Struct(_), _))) && self.types.copyable(parts[0]) {
                        let line = arg.value.line;
                        let inner = std::mem::replace(&mut arg.value, Expr::new(ExprKind::None, line));
                        arg.value = Expr::typed(ExprKind::Unary(UnOp::Deref, Box::new(inner)), line, parts[0]);
                        found = parts[0];
                    }
                }
            }
            self.unify(param, found, arg.value.line, "this argument")?;
            self.passed_on(&arg.value);
        }
        Ok(())
    }

    /// Can `arbitrary<T>()` make up values of this type (spec issue 99)?
    fn can_make(&self, ty: Ty) -> bool {
        match self.types.resolved(ty) {
            Ty::Prim(prim) => matches!(
                prim,
                Prim::I8 | Prim::I16 | Prim::I32 | Prim::I64 | Prim::Isize | Prim::U8 | Prim::U16 | Prim::U32 | Prim::U64 | Prim::Usize | Prim::F32 | Prim::F64 | Prim::Bool | Prim::Char | Prim::Str
            ),
            _ => match self.types.parts(ty) {
                Some((Head::Vec | Head::Optional | Head::Tuple, parts)) => !parts.is_empty() && parts.iter().all(|part| self.can_make(*part)),
                _ => false,
            },
        }
    }

    /// A `test fn` gives nothing or a `Result<void, E>`. It is kept under a name that no call can reach.
    fn declare_test(&mut self, function: &Function) -> Result<()> {
        let key = test_key(&function.name);
        if self.fns.contains_key(&key) {
            let message = format!("there is already a test called `{}`", function.name);
            return Err(Error::new(function.line, "name-taken", message));
        }
        let ret = match &function.ret {
            Some(name) => self.resolve_type(name)?,
            None => VOID,
        };
        let fits = ret == VOID || matches!(self.types.parts(ret), Some((Head::Result, parts)) if parts[0] == VOID);
        if !fits {
            let message = format!("a test gives nothing or a `Result<void, E>`, but this gives {}", self.types.describe(ret));
            return Err(Error::new(function.line, "type-mismatch", message));
        }
        let params: Vec<Ty> = Vec::new();
        let names: Vec<String> = function.params.iter().map(|param| param.name.clone()).collect();
        let count = params.len();
        self.fns.insert(key.clone(), Sig { key, line: function.line, id: function.id, params, names, defaults: vec![false; count], dots: vec![false; count], many: None, threads: Vec::new(), ret, panics: true, generics: Vec::new(), asks: Vec::new() });
        Ok(())
    }

    /// Checks a function's body. Its type arguments can be used inside, as `T` (section 6).
    fn function(&mut self, function: &mut Function) -> Result<()> {
        // A method a trait asks for and an unfinished class leaves to its children has no body (step Ib).
        // A `native fn` has none either: Rust supplies it, and the table must have it (P7).
        if function.native && !crate::native::has(&function.name) {
            let message = format!("no Rust body is written for the native fn `{}`", function.name);
            return Err(Error::new(function.line, "native-unknown", &message));
        }
        if function.no_body || function.native {
            if let Some(sig) = self.fns.get(&function.key).cloned() {
                for (at, ty) in sig.params.iter().enumerate() {
                    function.params[at].resolved = *ty;
                    // A call that leaves an argument out writes its default, so the default has its type also here.
                    let (before, rest) = function.params.split_at_mut(at);
                    if let Some(default) = rest[0].default.as_mut().filter(|_| function.native) {
                        let names: Vec<String> = before.iter().map(|param| param.name.clone()).collect();
                        self.default_value(default, *ty, &names, &sig.params[..at])?;
                    }
                }
                function.ret_ty = sig.ret;
            }
            return Ok(());
        }
        let map = self.params_map(&function.generic_ids);
        self.type_params.push(map);
        let result = self.function_body(function);
        self.type_params.pop();
        result
    }

    fn function_body(&mut self, function: &mut Function) -> Result<()> {
        let key = if function.test { test_key(&function.name) } else { function.key.clone() };
        let sig = self.fns[&key].clone();
        self.scopes = vec![HashMap::new()];
        self.param_ids.clear();
        self.lambdas.clear();
        self.checks.clear();
        self.unknowns.clear();
        self.never_back.clear();
        self.picked.clear();
        self.trusting = usize::from(function.trusted);
        self.memo = None;
        if let Some(look) = &function.memo {
            // The version that this work belongs to: a copy of it, so it is the same declaration.
            let of = self.versions.get(&crate::memo::written(&function.name)).and_then(|keys| keys.iter().find(|key| self.fns[*key].id == function.id).cloned());
            self.memo = of.map(|of| (of, look.clone()));
        }
        self.copy_version = function.name.rsplit('.').next().is_some_and(|name| name.starts_with('$') && name.ends_with("_copy"));
        // A default sees only the arguments before it (section 3), so each argument is added after its default.
        for (index, ty) in sig.params.iter().enumerate() {
            let (before, rest) = function.params.split_at_mut(index);
            if let Some(default) = rest[0].default.as_mut() {
                let names: Vec<String> = before.iter().map(|param| param.name.clone()).collect();
                // A default that comes from a trait or a parent is read where that one stands.
                let there = self.default_scopes.get(&(function.id, index)).cloned().unwrap_or_else(|| self.scope.clone());
                let here = std::mem::replace(&mut self.scope, there);
                let checked = self.default_value(default, *ty, &names, &sig.params[..index]);
                self.scope = here;
                checked?;
            }
            // A `const` argument is a number of the function, not a variable (`ConstParam`).
            let name = &function.params[index].name;
            if function.generics.iter().any(|generic| generic.const_ty.is_some() && generic.name == *name) {
                continue;
            }
            // In a method of an `open class` the real object may be a child, so `self` is an `&any` (section 5).
            let ty = if index == 0 && function.params[0].name == "self" { self.any_self(*ty) } else { *ty };
            let local = Local { argument: true, ..self.local(ty, false) };
            self.param_ids.insert(local.id);
            self.scopes[0].insert(function.params[index].name.clone(), local);
        }
        self.ret = sig.ret;
        self.first_panic = None;
        self.follows = false;
        for (param, ty) in function.params.iter_mut().zip(&sig.params) {
            param.resolved = *ty;
        }
        function.ret_ty = sig.ret;
        self.safe_loops.clear();
        self.broken.clear();
        self.nonzero.clear();
        self.safe_grids.clear();
        if function.default_body {
            self.default_constructor(function)?;
        }
        let errors_before = self.errors.len();
        let mut body = self.block(&mut function.body, Some(sig.ret))?;
        // With an error in the body, or a part the parser had to skip, the rules for the whole function would
        // only add errors that follow from it.
        let mut holes = false;
        function.body.walk(&mut |expr| {
            holes |= matches!(expr.kind, ExprKind::Broken);
            !holes
        });
        if self.errors.len() == errors_before && !holes {
            self.unfinished_calls(&function.body, &sig)?;
        }
        if self.errors.len() > errors_before || holes || self.follows {
            self.unknowns.clear();
        self.never_back.clear();
            self.checks.clear();
            self.first_panic = None;
            return Ok(());
        }
        if let Some(tail) = function.body.tail.as_mut() {
            if self.copy_borrow(tail, sig.ret) {
                body = tail.ty;
            }
        }
        if self.kind(body) != K::Never {
            let line = function.body.tail.as_ref().map_or(function.line, |tail| tail.line);
            // `{ x + 1; }`: the value is there, and the `;` throws it away.
            if let (true, false, None, Some(Stmt::Expr { expr, must_be_void: false })) = (self.kind(body) == K::Void, self.kind(sig.ret) == K::Void || self.types.is_unbound_any(sig.ret), &function.body.tail, function.body.stmts.last()) {
                if self.types.unify(sig.ret, expr.ty, line).is_ok() {
                    return Err(Error::new(expr.line, "type-mismatch", format!("the last line of `{}` gives its value away: remove the `;` after it, and it is the result", function.name)));
                }
            }
            let what = format!("the {} of `{}`", if function.global { "value" } else { "result" }, function.name);
            self.unify(sig.ret, body, line, &what)?;
        }
        self.finish_checks()?;
        self.note_put_away(function);
        self.panic_kept_in_list(function)?;
        if let Some((line, why)) = self.first_panic.take() {
            // Panicking is how a test says no, so it needs no mark (section 8, "Tests").
            // A constant that panics is an error while compiling, so it needs none either.
            if function.global {
                let message = format!("the value of the global `{}` can panic ({why}), and the panic would come where it is used first; handle the problem, or write `trust {{ }}` around it", function.name);
                return Err(Error::new(line, "can-panic", message));
            }
            if !function.panics && !function.test && !crate::helper::is_constant(&function.name) {
                // A constructor is written with the name of its class once: `fn A!`.
                let written = match function.name.rsplit_once('.') {
                    Some((front, last)) if front.rsplit('.').next() == Some(last) => last,
                    _ => &function.name,
                };
                let message = if written.ends_with(".drop") {
                    format!("`{written}` can panic ({why}), and a `drop` must never panic; handle the problem, or write `trust {{ }}` around it")
                } else {
                    format!("`{written}` can panic ({why}), so it needs the mark: write `fn {written}!(...)`, or handle the problem")
                };
                return Err(Error::new(line, "can-panic", message));
            }
        }
        Ok(())
    }

    /// Remembers where a function uses its variables without `clone`, and which of them go into another object: a field, an argument of a constructor, or what a method puts
    /// into its object, as `push` does. When such a variable is used again, the message about the moved value says how several places
    /// can know one object.
    fn note_put_away(&mut self, function: &Function) {
        if self.types.no_clone.is_empty() || crate::mode::std_line(function.line) {
            return;
        }
        fn names(value: &Expr, found: &mut HashSet<String>) {
            match &value.kind {
                ExprKind::Name(name) => drop(found.insert(name.clone())),
                ExprKind::Some(inner) | ExprKind::Ok(inner) | ExprKind::AnyUp(inner) | ExprKind::Upcast(inner, _) => names(inner, found),
                ExprKind::Tuple(items) | ExprKind::ArrayLit(items) | ExprKind::VecLit(items) | ExprKind::CaseLit { args: items, .. } => items.iter().for_each(|item| names(item, found)),
                _ => {}
            }
        }
        let mut found = HashSet::new();
        function.body.walk(&mut |expr| {
            match &expr.kind {
                ExprKind::Assign { op: None, target, value } if !matches!(target.kind, ExprKind::Name(_)) => names(value, &mut found),
                ExprKind::StructLit { fields, .. } => fields.iter().for_each(|field| names(&field.value, &mut found)),
                // A method of a list or a text: what it takes by its value stays in there.
                ExprKind::Method { args, .. } => args.iter().for_each(|arg| names(&arg.value, &mut found)),
                ExprKind::Call { name, args, .. } => {
                    let name = name.strip_prefix("glob.").unwrap_or(name);
                    let changes = self.fns.get(name).and_then(|sig| sig.params.first()).is_some_and(|first| matches!(self.types.parts(*first), Some((Head::RefMut, _))));
                    let mut words = name.split('#').next().unwrap_or(name).rsplit('.');
                    let constructs = matches!((words.next(), words.next()), (Some(last), Some(class)) if last == class);
                    if changes || constructs {
                        args.iter().skip(usize::from(changes)).for_each(|arg| names(&arg.value, &mut found));
                    }
                }
                _ => {}
            }
            true
        });
        // `root.kids.push(kid)` uses `root` too, so every line with such a name counts, and not only where it is given away.
        let mut places: Vec<(usize, String)> = Vec::new();
        function.body.walk(&mut |expr| {
            if let ExprKind::Name(name) = &expr.kind {
                places.push((expr.line, name.clone()));
            }
            true
        });
        let without: HashSet<String> = places.iter().filter(|place| self.types.no_clone.contains(place)).map(|(_, name)| name.clone()).collect();
        for place in places.into_iter().filter(|(_, name)| without.contains(name)) {
            if found.contains(&place.1) {
                self.types.put_away.insert(place.clone());
            }
            self.types.no_clone.insert(place);
        }
    }

    /// A lazy list that runs a `fn!` of this function cannot be given back: the panic would come out in a function without a mark
    /// (section 3). A `fn!` that came in as an argument is fine, because the caller is marked.
    fn panic_kept_in_list(&self, function: &Function) -> Result<()> {
        if !function.panics || crate::mode::std_line(function.line) || !matches!(self.types.parts(function.ret_ty), Some((Head::Iter, _))) {
            return Ok(());
        }
        let mut inits: HashMap<&str, &Expr> = HashMap::new();
        for stmt in &function.body.stmts {
            if let Stmt::Let { name, init, .. } = stmt {
                inits.insert(name, init);
            }
        }
        let mut found = None;
        let mut names: Vec<String> = Vec::new();
        function.body.walk(&mut |expr| {
            if let ExprKind::Return(Some(value)) = &expr.kind {
                found = found.or_else(|| self.panic_in_list(value, function, &mut names));
            }
            !matches!(expr.kind, ExprKind::Lambda { .. })
        });
        let mut given: Vec<&Expr> = function.body.tail.as_deref().into_iter().collect();
        loop {
            // Each name is followed once.
            given.extend(std::mem::take(&mut names).iter().filter_map(|name| inits.remove(name.as_str())));
            let (None, Some(value)) = (found, given.pop()) else { break };
            found = self.panic_in_list(value, function, &mut names);
        }
        match found {
            Some(line) => Err(Error::new(line, "panic-kept", "this lazy list runs a `fn!`, so it cannot be given back: the panic would come out in a function without a mark; collect it first")),
            None => Ok(()),
        }
    }

    /// The line of a `fn!` that this lazy list keeps. `names` gets the variables that it is made from.
    fn panic_in_list(&self, value: &Expr, function: &Function, names: &mut Vec<String>) -> Option<usize> {
        let argument = |name: &str| function.params.iter().any(|param| param.name == name);
        let mut found = None;
        value.walk(&mut |expr| {
            if found.is_some() || matches!(expr.kind, ExprKind::Trust(_)) {
                return false;
            }
            if let Some((Head::Fn { panics: true, .. }, _)) = self.types.parts(expr.ty) {
                let mut passed = matches!(&expr.kind, ExprKind::Name(name) if argument(name));
                if let ExprKind::Lambda { body, .. } = &expr.kind {
                    body.walk(&mut |inner| {
                        passed |= matches!(&inner.kind, ExprKind::Name(name) | ExprKind::Call { name, .. } if argument(name));
                        true
                    });
                }
                if !passed {
                    found = Some(expr.line);
                }
                return false;
            }
            let lazy = matches!(self.types.parts(self.peel(expr.ty).0), Some((Head::Iter, _)));
            if let (true, ExprKind::Name(name)) = (lazy, &expr.kind) {
                names.push(name.clone());
            }
            lazy
        });
        found
    }

    /// Takes what a call must give into what its line says it gives. Only when both are the same kind of type.
    fn known_result(&mut self, ret: Ty, wanted: Option<Ty>, line: usize) {
        let Some(wanted) = wanted else { return };
        let same = matches!((self.types.parts(ret), self.types.parts(wanted)), (Some((a, _)), Some((b, _))) if a.like(b));
        // `same(&v)` where a `&[i32]` is wanted: `T` is the list, and its borrow is lent as a part of it after the call.
        let part = |ty: Ty| self.types.parts(ty).filter(|(head, _)| matches!(head, Head::Ref | Head::RefMut)).map(|(_, parts)| parts[0]);
        let slice = part(wanted).is_some_and(|ty| matches!(self.types.parts(ty), Some((Head::Slice, _))));
        if same && !(slice && part(ret).is_some_and(|ty| self.types.is_unbound_any(ty))) {
            let _ = self.types.unify(wanted, ret, line);
        }
    }

    /// The rules that need the final types.
    fn finish_checks(&mut self) -> Result<()> {
        // `thread.spawn(fn!() => panic!("no"))`: the lambda never gives a value, and nothing else says what its type is.
        for (ty, line) in std::mem::take(&mut self.never_back) {
            if self.types.is_unbound_any(ty) {
                self.unify(ty, VOID, line, "the result of this lambda")?;
            }
        }
        for (ty, line) in std::mem::take(&mut self.unknowns) {
            if self.types.is_unbound_any(ty) {
                let message = "the type of this is not known; say it with a type, such as `var x: Option<i32> = None;`";
                return Err(Error::new(line, "type-unknown", message));
            }
        }
        let mut checks = std::mem::take(&mut self.checks);
        // A type that misses a bound is reported where it came in last: `k.add(5)`, not `Kennel()` (step Gb).
        let bounds: Vec<Check> = checks.iter().filter(|check| matches!(check, Check::Bound { .. })).cloned().rev().collect();
        checks.retain(|check| !matches!(check, Check::Bound { .. }));
        checks.extend(bounds);
        for check in checks {
            match check {
                Check::Bound { ty, param, line } => self.check_bound(ty, param, line)?,
                Check::Numbers { params, fills, line } => self.numbers_given(&params, &fills, line, false),
                Check::Fits { value, ty, line } => {
                    let prim = self.types.prim(ty);
                    if prim.is_int() {
                        let (low, high) = prim.range();
                        if value < low || value > high {
                            let message = format!(
                                "`{value}` does not fit in `{}`; use a type that is big enough, such as `var x: i64 = ...`",
                                prim.name()
                            );
                            return Err(Error::new(line, "literal-too-big", message));
                        }
                    }
                }
                Check::Cast { from, to, line } => {
                    let from = self.types.prim(from);
                    if lossless(from, to) {
                        let message = format!(
                            "`cast` from `{}` to `{}` can never fail; write `as {1}`",
                            from.name(),
                            to.name()
                        );
                        return Err(Error::new(line, "use-as", message));
                    }
                }
                Check::FloatFits { text, ty, line } => {
                    if self.types.prim(ty) == Prim::F32 && text.parse::<f32>().is_ok_and(f32::is_infinite) {
                        return Err(Error::new(line, "literal-too-big", format!("`{text}` is too big for `f32`")));
                    }
                }
                Check::Neg { ty, line } => {
                    let prim = self.types.prim(ty);
                    if prim.is_unsigned() {
                        let message = format!("`-` does not work on `{}`, it has no negative numbers", prim.name());
                        return Err(Error::new(line, "negate-unsigned", message));
                    }
                }
            }
        }
        Ok(())
    }

    fn note_panic(&mut self, line: usize, why: &str) {
        if self.trusting > 0 {
            return;
        }
        if let Some(lambda) = self.lambdas.last_mut() {
            lambda.other_panic.get_or_insert((line, why.to_string()));
            return;
        }
        if self.first_panic.is_none() {
            self.first_panic = Some((line, why.to_string()));
        }
    }

    // -- Blocks and statements -------------------------------------------------------------------

    fn lookup(&self, name: &str) -> Option<Local> {
        self.nearest_local(name).filter(|local| local.constant.is_none()).or_else(|| self.global_local(name))
    }

    /// The nearest variable or `const` of the function around.
    fn nearest_local(&self, name: &str) -> Option<Local> {
        self.scopes.iter().rev().find_map(|scope| scope.get(name).copied())
    }

    /// The constant that a name means here: one of the function around, else one of the program. A variable hides both.
    fn const_at(&self, name: &str) -> Option<usize> {
        match self.nearest_local(name) {
            Some(local) => local.constant,
            None => self.const_index.get(&self.full_of(name)).copied(),
        }
    }

    fn block(&mut self, block: &mut Block, expect: Option<Ty>) -> Result<Ty> {
        self.scopes.push(HashMap::new());
        let result = self.block_inside(block, expect);
        self.scopes.pop();
        result
    }

    fn block_inside(&mut self, block: &mut Block, expect: Option<Ty>) -> Result<Ty> {
        // The names of an `import` in this block.
        let Some(level) = block.level.clone() else { return self.block_lines(block, expect) };
        self.scope.push(level);
        let result = self.block_lines(block, expect);
        self.scope.pop();
        result
    }

    fn block_lines(&mut self, block: &mut Block, expect: Option<Ty>) -> Result<Ty> {
        let lists = std::mem::take(&mut self.lists_tail);
        let mut diverges = false;
        let mut pushed = Vec::new();
        let count = block.stmts.len();
        for (at, stmt) in block.stmts.iter_mut().enumerate() {
            // A change to a checked variable ends its check. `b = x % b` still divides by the checked `b`.
            let mut after = Vec::new();
            for (id, name) in self.nonzero.clone() {
                if Self::stmt_changes(stmt, &name) {
                    if Self::only_assigns(stmt, &name) { after.push(id) } else { self.nonzero.retain(|(other, _)| *other != id) }
                }
            }
            let early = Self::early_zero_return(stmt);
            let result = self.stmt(stmt, &mut diverges);
            for id in after {
                self.nonzero.retain(|(other, _)| *other != id);
            }
            match result {
                // A statement that uses something poisoned poisons what it makes, too.
                Ok(()) if self.uses_poison(stmt) => {
                    self.follows = true;
                    self.poison_made(stmt);
                }
                Ok(()) => {}
                Err(error) => {
                    // A last line with a mistake may be the one that leaves (`return bad();`), so nothing is said about that.
                    // The body of a lambda says what it gives too (`tests/fail/types_4.cst`).
                    let of_lambda = self.lambdas.last().is_some_and(|lambda| self.scopes.len() == lambda.scope_base + 2);
                    if at + 1 == count && matches!(stmt, Stmt::Expr { .. }) && !of_lambda {
                        diverges = true;
                    }
                    // Step 3b: note the error, unless it may only follow from an earlier one, and go on.
                    if error.code != "poisoned" && !self.uses_poison(stmt) {
                        self.errors.push(error);
                    } else {
                        self.follows = true;
                    }
                    self.poison_made(stmt);
                    continue;
                }
            }
            // `if b == 0 { return ...; }`: below it, `b` is not 0 (section 8).
            for name in early {
                if let Some(id) = self.checked_id(&name) {
                    self.nonzero.push((id, name));
                    pushed.push(id);
                }
            }
        }
        if let Some(tail) = &block.tail {
            for (id, name) in self.nonzero.clone() {
                let mut changed = false;
                tail.walk(&mut |expr| { changed |= Self::changes_here(expr, &name); true });
                if changed {
                    self.nonzero.retain(|(other, _)| *other != id);
                }
            }
        }
        let result = match &mut block.tail {
            Some(tail) if lists => self.as_list(tail, None, false),
            Some(tail) => self.ending(tail, expect).map_err(|error| {
                // An `if` or a loop at the end is like a statement: an error on something that is wrong already says nothing new.
                let statement = matches!(tail.kind, ExprKind::If { .. } | ExprKind::IfVar { .. } | ExprKind::WhileVar { .. } | ExprKind::While { .. } | ExprKind::For { .. } | ExprKind::ForEach { .. } | ExprKind::Loop { .. } | ExprKind::Match { .. });
                let (line, follows) = (error.line, statement && self.has_poison(tail));
                if follows { Error::poisoned(line) } else { error }
            }),
            None if diverges => Ok(Ty::Never),
            None => Ok(VOID),
        };
        for id in pushed {
            self.end_check(id);
        }
        result
    }

    /// An expression that may give nothing: a statement, the last thing of a block, or the body of a `match` line.
    fn ending(&mut self, expr: &mut Expr, expect: Option<Ty>) -> Result<Ty> {
        self.discard_ok = matches!(expr.kind, ExprKind::Discard(_));
        self.expr(expr, expect)
    }

    /// One statement of a block.
    fn stmt(&mut self, stmt: &mut Stmt, diverges: &mut bool) -> Result<()> {
        {
            match stmt {
                // Its value is read here, once, and no variable is made.
                Stmt::Let { constant: true, name, ty, init, line, .. } => {
                    // What stops it can stand in a function of std that it calls; the mistake is here.
                    let (value, prim) = self.const_value(ty.as_ref(), init, *line).map_err(|error| if crate::mode::std_line(error.line) && !crate::mode::std_line(*line) { Error { line: *line, ..error } } else { error })?;
                    let item = Const { name: name.clone(), ty: ty.clone(), value: init.clone(), line: *line, scope: self.scope.clone(), public: false, prot: false };
                    self.const_decls.push(item);
                    self.const_state.push(ConstState::Done(value, prim));
                    let constant = Some(self.const_decls.len() - 1);
                    let local = Local { constant, ..self.local(VOID, false) };
                    self.scopes.last_mut().expect("a scope").insert(name.clone(), local);
                }
                Stmt::Let { mutable, name, ty, init, line, var_ty, .. } => {
                    // A function inside a declared type is kept, but the variable itself borrows (B1).
                    let declared = match ty {
                        Some(name) => {
                            let ty = self.resolve_type(name)?;
                            Some(self.owned_fn(ty, false))
                        }
                        None => None,
                    };
                    // A lazy list can be kept in a variable (LB4a, library.md section 1). A range cannot yet:
                    // the spec does not say what a kept `0..3` is.
                    self.iter_ok = !matches!(init.kind, ExprKind::Range { .. } | ExprKind::OpenRange { .. });
                    // `Map["b": twice]` without a type: what holds functions owns them, as with the type written.
                    let mut keeps_fn = false;
                    if declared.is_none() && !matches!(init.kind, ExprKind::Lambda { .. } | ExprKind::Name(_)) {
                        init.walk(&mut |expr| {
                            keeps_fn |= match &expr.kind {
                                ExprKind::Lambda { .. } => true,
                                ExprKind::Name(name) => self.lookup(name).is_none() && self.versions.contains_key(&self.full_of(name)),
                                _ => false,
                            };
                            !keeps_fn
                        });
                    }
                    let before = keeps_fn.then(|| (self.snapshot(), init.clone(), self.errors.len(), self.iter_ok));
                    let changes = matches!(&init.kind, ExprKind::Lambda { mutable: true, .. });
                    let written = declared.and_then(|ty| self.types.parts(ty)).and_then(|(head, _)| if let Head::Fn { mutable, .. } = head { Some(mutable) } else { None });
                    if matches!(init.kind, ExprKind::Lambda { .. } | ExprKind::Name(_)) && written.is_none_or(|mutable| mutable == changes) {
                        self.next_fn_kept = self.kept_locals.get(&(name.clone(), *line)).copied();
                    }
                    let mut found = self.expr(init, declared)?;
                    self.next_fn_kept = None;
                    let declared = match (declared.and_then(|ty| self.types.parts(ty)), self.types.parts(found)) {
                        (Some((Head::Fn { panics, mutable, .. }, parts)), Some((Head::Fn { owned: true, sent, .. }, _))) => Some(self.types.con(Head::Fn { panics, mutable, owned: true, lent: false, sent }, parts)),
                        _ => declared,
                    };
                    if let Some((mut before, again, errors, iter_ok)) = before.filter(|_| !self.is_fn(found) && self.has_borrowed_fn(found)) {
                        let shape = self.types.resolved(found);
                        let owned = self.owned_fn(shape, false);
                        // What was found out about the types stays; the rest of the first check goes.
                        before.types = self.types.snapshot();
                        self.restore(before);
                        self.errors.truncate(errors);
                        *init = again;
                        self.iter_ok = iter_ok;
                        found = self.expr(init, Some(owned))?;
                    }
                    if let Some(declared) = declared {
                        if self.copy_borrow(init, declared) {
                            found = init.ty;
                        }
                    }
                    // `var x: i32 = todo!()`: what never gives a value fits every type that is written.
                    if self.kind(found) == K::Void || self.kind(found) == K::Never && declared.is_none() {
                        // In a pair, the plain verb changes the thing itself and gives nothing (section 9).
                        let other = match &init.kind {
                            ExprKind::Method { path, .. } if path.join(".") == "reverse" => Some("`rev()`".to_string()),
                            // The twin with the mark `~` is the one that gives a new value (section 5).
                            ExprKind::Method { target, path, .. } => {
                                let twin = format!("{}~", path.join("."));
                                let own = self.method_class(target).filter(|class| self.struct_ids.contains_key(class) || self.union_ids.contains_key(class));
                                let has = match own {
                                    Some(class) => self.versions.contains_key(&format!("{class}.{twin}")),
                                    // A method of a block for a built-in type.
                                    None => self.versions.keys().any(|key| key.split_once('.').is_some_and(|(_, name)| name == twin)),
                                };
                                has.then(|| format!("`{twin}(..)`"))
                            }
                            _ => None,
                        };
                        if let Some(other) = other {
                            let message = format!("this changes the value itself and gives nothing; for a new value use {other}");
                            return Err(Error::new(init.line, "gives-nothing", message));
                        }
                        return Err(Error::new(init.line, "type-mismatch", "this has no value to keep in a variable"));
                    }
                    let var = match declared {
                        Some(declared) => self.unify(declared, found, init.line, if name.starts_with("__size") { "a size in brackets, which is a `usize`" } else { "the type of this variable" })?,
                        None => self.types.resolved(found),
                    };
                    if !self.is_fn(var) && self.has_borrowed_fn(var) {
                        return Err(Error::bug(init.line, "a borrowed function inside a value"));
                    }
                    if name.ends_with('?') && self.kind(var) != K::Bool {
                        let message = format!("`{name}` has a `?`, so it must be a `bool`");
                        return Err(Error::new(*line, "question-needs-bool", message));
                    }
                    *var_ty = var;
                    let local = self.local(var, *mutable);
                    if matches!(&init.kind, ExprKind::Method { path, .. } if crate::native::needs(&format!("$Iter.{}", path.join(".")), "v_it.peekable()")) {
                        self.peekable_locals.insert(local.id);
                    }
                    if matches!(self.types.parts(var), Some((Head::Iter, _))) {
                        let kept = init.kept_loop.clone().unwrap_or_else(|| {
                            std::rc::Rc::new(crate::ast::KeptLoop {
                                back: self.types.walks_back(init),
                                places: self.types.by_position(init),
                                walked: Default::default(),
                                shape: self.types.loop_shape(init),
                                from: std::cell::RefCell::new(Types::loops_in(init).cloned().into_iter().collect()),
                            })
                        });
                        init.kept_loop = Some(kept.clone());
                        self.lazy_locals.insert(local.id, kept);
                    }
                    if !*mutable {
                        if let Some(keys) = self.fixed_keys(init) {
                            self.fixed_locals.insert(local.id, keys);
                        }
                    }
                    // `_` ignores the value, so there is nothing to use later.
                    if name != "_" {
                        let scope = self.scopes.last_mut().expect("a scope");
                        scope.insert(name.clone(), local);
                    }
                }
                Stmt::LetPat { pat, init, otherwise, line } => {
                    let found = self.scrutinee(init, vec![pat])?;
                    if matches!(self.kind(found), K::Void | K::Never) {
                        return Err(Error::new(init.line, "type-mismatch", "this has no value to take apart"));
                    }
                    let mut binds = Vec::new();
                    self.pattern(pat, found, &mut binds)?;
                    let can_fail = !matching::irrefutable(pat, &self.types);
                    match otherwise {
                        None if can_fail && matches!(&init.kind, ExprKind::Name(name) if name.starts_with(PATTERN_ARG)) => {
                            let message = "this pattern can fail to match, and an argument has no `else`; give the argument a name, and open it in the body with `var ... else { ... }`";
                            return Err(Error::new(*line, "needs-else", message));
                        }
                        None if can_fail => {
                            let message = "this pattern can fail to match; add `else { ... }` that leaves the block";
                            return Err(Error::new(*line, "needs-else", message));
                        }
                        None => {}
                        Some(otherwise) => {
                            let ty = self.block(otherwise, None)?;
                            if self.kind(ty) != K::Never {
                                let message = "the `else` of a `var` must leave: use `return`, `break` or `continue`";
                                return Err(Error::new(*line, "else-must-leave", message));
                            }
                        }
                    }
                    // `var (r, c) = p;` where `p` is a position inside a grid (`LambdaParam::inside`).
                    if let (ExprKind::Name(name), PatKind::Tuple(_), [(_, r), (_, c)]) = (&init.kind, &pat.kind, &binds[..]) {
                        let grid = self.lookup(name).and_then(|local| self.inside.get(&local.id)).copied();
                        if let Some(grid) = grid.filter(|_| !r.mutable && !c.mutable) {
                            self.safe_grids.push((grid, r.id, c.id));
                        }
                    }
                    let scope = self.scopes.last_mut().expect("a scope");
                    for (name, local) in binds {
                        scope.insert(name, local);
                    }
                }
                Stmt::Expr { expr, must_be_void } => {
                    let ty = self.ending(expr, None)?;
                    // Section 3: only an unused `Result` warns. The type table is put back after a trial, so the list is in it.
                    let lost = if crate::mode::std_line(expr.line) || matches!(self.kind(ty), K::Void | K::Never) { Vec::new() } else { self.must_use_lost(expr) };
                    if !lost.is_empty() {
                        for (line, reason, throw) in lost {
                            let message = format!("nobody looks at the result{reason}; use it, or write `{throw}` to throw it away");
                            self.types.warnings.push(Error::new(line, "unused-result", message));
                        }
                    } else if !*must_be_void && matches!(self.types.parts(ty), Some((Head::Result, _))) && !crate::mode::std_line(expr.line) {
                        let throw = labels::throw_away(expr);
                        let message = format!("this gives a `Result`, and nobody looks at it, so an error would be lost; use it, or write `{throw}` to throw it away");
                        self.types.warnings.push(Error::new(expr.line, "unused-result", message));
                    }
                    if self.kind(ty) == K::Never {
                        *diverges = true;
                    }
                    if *must_be_void && !matches!(self.kind(ty), K::Void | K::Never) {
                        let message = format!("this gives {}, so it needs a `;` and its value is lost", self.types.describe(ty));
                        return Err(Error::new(expr.line, "type-mismatch", message));
                    }
                }
            }
        }
        Ok(())
    }

    /// `for (r, c) in g.neighbors(...)` where `g` is a plain name that the body never gives a new value, and `r`
    /// and `c` are not `mut`: the ids of `g`, `r` and `c` ([P], section 8).
    fn neighbor_loop(&self, iter: &Expr, binds: &[(String, Local)], body: &Block) -> Option<(usize, usize, usize)> {
        let (grid, class) = self.neighbors_of(iter)?;
        let [(_, r), (_, c)] = binds else { return None };
        if r.mutable || c.mutable {
            return None;
        }
        if self.replaces_grid(&mut |visit| body.walk(visit), grid, class) {
            return None;
        }
        Some((self.lookup(grid)?.id, r.id, c.id))
    }

    /// The name of the grid and its class, when this is a call of its `neighbors`.
    fn neighbors_of<'e>(&self, iter: &'e Expr) -> Option<(&'e str, &'e str)> {
        // The `neighbors` of a class that wrote `$index_inside` (the `Grid` of std does), as a call with the grid as `self`:
        // the class says with it that every position its `neighbors` gives is inside.
        let ExprKind::Call { name, args, .. } = &iter.kind else { return None };
        let (class, _) = name.strip_prefix("glob.")?.split_once(".neighbors.")?;
        if !self.fns.contains_key(&format!("{class}.$index_inside")) {
            return None;
        }
        Some((Self::lent_name(&args.first()?.value)?, class))
    }

    /// The same behind methods that only choose or order the positions: `grid.neighbors(r, c).filter(..).rev()`.
    fn positions_of<'e>(&mut self, items: &'e Expr) -> Option<(&'e str, &'e str)> {
        if let ExprKind::Method { target, path, args, .. } = &items.kind {
            let found = self.positions_of(target)?;
            let same = self.item_lines(target.ty, &path.join("."), args.len())?.iter().all(|(sig, item)| match self.types.parts(sig.ret) {
                Some((Head::Iter | Head::Vec, parts)) => self.types.resolved(parts[0]) == self.types.resolved(*item),
                _ => false,
            });
            return same.then_some(found);
        }
        self.neighbors_of(items)
    }

    /// The lines of std that a method with this name can mean on a list or a loop, each with the type of its items. `None` when
    /// one of them gives its functions a value of that type that may be no item (`passes_items`).
    fn item_lines(&mut self, ty: Ty, full: &str, args: usize) -> Option<Vec<(Sig, Ty)>> {
        let mut lines: Vec<Sig> = self.built_in_line(ty, full, args).map(|(_, sig)| sig).into_iter().collect();
        lines.extend(self.list_lines(full).into_iter().map(|(sig, _)| sig));
        lines.extend(self.loop_lines(full));
        // A line for items of another shape, such as `$Iter<&T>`, is not for positions.
        lines.retain(|sig| {
            let item = sig.params.first().and_then(|own| self.types.parts(self.peel(*own).0)).and_then(|(_, parts)| parts.first().copied());
            sig.params.len() == args + 1 && item.is_some_and(|item| matches!(self.types.parts(item), Some((Head::Param(_), _))))
        });
        let found: Vec<(Sig, Ty)> = lines.into_iter().map(|sig| self.passes_items(&sig).map(|item| (sig, item))).collect::<Option<_>>()?;
        (!found.is_empty()).then_some(found)
    }

    /// The type of the items of a std method that works on a list or a loop, when every value of that type that its functions
    /// get is an item: the type is in no other argument, and in no result of a function.
    fn passes_items(&self, sig: &Sig) -> Option<Ty> {
        let (head, parts) = self.types.parts(self.peel(*sig.params.first()?).0)?;
        let item = *parts.first()?;
        let Some((Head::Param(id), _)) = self.types.parts(item) else { return None };
        if !matches!(head, Head::Iter | Head::Vec | Head::Array(_) | Head::Slice) || !crate::mode::std_line(sig.line) {
            return None;
        }
        let fits = sig.params[1..].iter().all(|param| match self.types.parts(*param) {
            Some((Head::Fn { .. }, takes)) => {
                let (gives, takes) = takes.split_last().expect("a function type has a result");
                !self.mentions(*gives, id) && takes.iter().all(|take| self.gets_item(*take, item) || !self.mentions(*take, id))
            }
            _ => !self.mentions(*param, id),
        });
        fits.then_some(item)
    }

    /// `T` or `&T`, where `T` is the type of the items.
    fn gets_item(&self, take: Ty, item: Ty) -> bool {
        let (inner, how) = self.peel(take);
        how != Some(true) && self.types.resolved(inner) == self.types.resolved(item)
    }

    /// Is this type argument anywhere in the type?
    fn mentions(&self, ty: Ty, id: usize) -> bool {
        self.types.parts(ty).is_some_and(|(head, parts)| head == Head::Param(id) || parts.iter().any(|part| self.mentions(*part, id)))
    }

    /// `grid.neighbors(r, c).map(fn((r, c)) => grid[r, c])`: marks the arguments of lambdas that get a position inside the grid
    /// ([P], section 8: the same as in a loop over them).
    fn mark_positions(&mut self, items: &Expr, ty: Ty, full: &str, args: &mut [Arg]) {
        if !args.iter().any(|arg| matches!(arg.value.kind, ExprKind::Lambda { .. })) {
            return;
        }
        let Some((grid, class)) = self.positions_of(items) else { return };
        let Some(lines) = self.item_lines(ty, full, args.len()) else { return };
        // Nothing in the whole row of calls may put another grid there.
        let replaced = self.replaces_grid(&mut |visit| {
            let mut link = items;
            while let ExprKind::Method { target, args, .. } = &link.kind {
                args.iter().for_each(|arg| arg.value.walk(visit));
                link = target;
            }
            args.iter().for_each(|arg| arg.value.walk(visit));
        }, grid, class);
        let Some(local) = self.lookup(grid).filter(|_| !replaced) else { return };
        for (at, arg) in args.iter_mut().enumerate() {
            let ExprKind::Lambda { params, .. } = &mut arg.value.kind else { continue };
            for (place, param) in params.iter_mut().enumerate() {
                let gets = lines.iter().all(|(sig, item)| match self.types.parts(sig.params[at + 1]) {
                    Some((Head::Fn { .. }, takes)) => takes.len() > place + 1 && self.gets_item(takes[place], *item),
                    _ => false,
                });
                param.inside = gets.then_some(local.id);
            }
        }
    }

    /// The variable before the dot of a method that reads it: `g`, or `&g` where the function owns it.
    fn lent_name(target: &Expr) -> Option<&str> {
        match &target.kind {
            ExprKind::Name(name) => Some(name),
            ExprKind::Unary(UnOp::Borrow, inner) => Self::lent_name(inner),
            _ => None,
        }
    }

    /// Can anything that `walk` goes through put another grid, of another size, where the one called `name` is? A grid never changes its size
    /// itself. Any use of the bare name that is not a plain read counts, as in `changes_length`: `*g = other`, `cut(g)` with a
    /// `&mut Grid`, or a method of the program with `&mut self`.
    fn replaces_grid(&self, walk: &mut dyn FnMut(&mut dyn FnMut(&Expr) -> bool), name: &str, class: &str) -> bool {
        let is_name = |expr: &Expr| matches!(&expr.kind, ExprKind::Name(other) if other == name);
        let Some(local) = self.lookup(name) else { return true };
        let (_, how) = self.peel(local.ty);
        if !local.mutable && how != Some(true) {
            return false;
        }
        let method_replaces = |path: &[String]| {
            self.versions.get(&format!("{class}.{}", path.join("."))).is_none_or(|keys| keys.iter().any(|key| {
                let sig = &self.fns[key];
                let changes = sig.params.first().is_some_and(|first| matches!(self.types.parts(*first), Some((Head::RefMut, _))));
                changes && !crate::mode::std_line(sig.line)
            }))
        };
        let (mut uses, mut reads, mut found) = (0, 0, false);
        walk(&mut |expr| {
            match &expr.kind {
                ExprKind::Name(other) if other == name => uses += 1,
                ExprKind::Method { target, path, .. } if is_name(target) => {
                    found |= method_replaces(path);
                    reads += 1;
                }
                ExprKind::IndexMany(base, _) | ExprKind::Field(base, _) | ExprKind::Unary(UnOp::Borrow, base) if is_name(base) => reads += 1,
                // `&*g`: how the checker writes a read through an `&mut`.
                ExprKind::Unary(UnOp::Borrow, base) if matches!(&base.kind, ExprKind::Unary(UnOp::Deref, name) if is_name(name)) => reads += 1,
                ExprKind::Binary(_, left, right) => reads += is_name(left) as usize + is_name(right) as usize,
                _ => {}
            }
            true
        });
        found || uses > reads
    }

    /// `g[r, c]` inside a `for (r, c) in g.neighbors(...)` loop, or in loops over `0..g.rows()` and `0..g.cols()`.
    fn grid_safe(&self, grid: &Expr, row: &Expr, col: &Expr) -> bool {
        let id = |expr: &Expr| match &expr.kind {
            ExprKind::Name(name) => self.lookup(name).map(|local| local.id),
            _ => None,
        };
        let (Some(g), Some(r), Some(c)) = (id(grid), id(row), id(col)) else { return false };
        let in_loop = |var: usize, kind: SafeKind| self.safe_loops.iter().any(|safe| safe.var_id == var && safe.kind == kind);
        self.safe_grids.contains(&(g, r, c)) || in_loop(r, SafeKind::Rows(g)) && in_loop(c, SafeKind::Cols(g))
    }

    // -- Checked divisions (section 8) -------------------------------------------------------------

    /// The names that are not 0 where `cond` came out as `holds` (spec section 8). `b` compared with a written number is a check
    /// when 0 would have come out the other way. `&&`, `||` and `!` put checks together.
    fn nonzero_facts(cond: &Expr, holds: bool) -> Vec<&str> {
        match &cond.kind {
            ExprKind::Unary(UnOp::Not, inner) => Self::nonzero_facts(inner, !holds),
            ExprKind::Binary(op @ (BinOp::And | BinOp::Or), left, right) => {
                let (mut a, b) = (Self::nonzero_facts(left, holds), Self::nonzero_facts(right, holds));
                // Both sides are known where `&&` holds and where `||` does not. Else only one of them is, so it must say it twice.
                if (*op == BinOp::And) == holds { a.extend(b) } else { a.retain(|name| b.contains(name)) }
                a
            }
            ExprKind::Binary(op, left, right) => {
                let number = |side: &Expr| Self::known_int(side);
                let (name, zero) = match (Self::plain_name(left), number(right), number(left), Self::plain_name(right)) {
                    (Some(name), Some(0), ..) => (name, Self::zero_fits(*op)),
                    (_, _, Some(0), Some(name)) => (name, Self::zero_fits(*op)),
                    _ => return Vec::new(),
                };
                if zero == Some(!holds) { vec![name] } else { Vec::new() }
            }
            _ if holds => Self::nonzero_check(cond).into_iter().collect(),
            _ => Vec::new(),
        }
    }

    /// Does the comparison with 0 hold for a 0? The list of spec section 8 has no other numbers.
    fn zero_fits(op: BinOp) -> Option<bool> {
        match op {
            BinOp::Eq | BinOp::Le | BinOp::Ge => Some(true),
            BinOp::Ne | BinOp::Lt | BinOp::Gt => Some(false),
            _ => None,
        }
    }

    /// `b`, or `*b`: the name of the variable.
    fn plain_name(expr: &Expr) -> Option<&str> {
        match &expr.kind {
            ExprKind::Name(name) | ExprKind::ConstParam { name, .. } => Some(name),
            ExprKind::Unary(UnOp::Deref, inner) => match &inner.kind {
                ExprKind::Name(name) => Some(name),
                _ => None,
            },
            _ => None,
        }
    }

    /// `b.invertible?()`: the name of `b`.
    fn nonzero_check(cond: &Expr) -> Option<&str> {
        match &cond.kind {
            // `b.invertible?()` that was made into `invertible_nonzero?(&b)`.
            ExprKind::Call { name, args, .. } if name.trim_start_matches("glob.").split('#').next() == Some("invertible_nonzero?") && args.len() == 1 => match &args[0].value.kind {
                ExprKind::Name(name) => Some(name),
                ExprKind::Unary(UnOp::Borrow, inner) => match &inner.kind {
                    ExprKind::Name(name) => Some(name),
                    _ => None,
                },
                _ => None,
            },
            // `b.invertible?()`, also after it was made into `b.inverse().some?()`.
            ExprKind::Method { target, path, args, .. } if path.as_slice() == ["invertible?"] && args.is_empty() => match &target.kind {
                ExprKind::Name(name) => Some(name),
                _ => None,
            },
            ExprKind::Method { target, path, args, .. } if path.as_slice() == ["some?"] && args.is_empty() => match &target.kind {
                ExprKind::Method { target: inner, path, .. } if path.as_slice() == ["inverse"] => match &inner.kind {
                    ExprKind::Name(name) => Some(name),
                    _ => None,
                },
                ExprKind::BoundCall { target: inner, method, .. } if method == "inverse" => match &inner.kind {
                    ExprKind::Name(name) => Some(name),
                    _ => None,
                },
                // The call that the checker made of it: `Mod6.inverse(&b)`.
                ExprKind::Call { name, args, .. } if name.ends_with(".inverse") && args.len() == 1 => match &args[0].value.kind {
                    ExprKind::Name(name) => Some(name),
                    ExprKind::Unary(UnOp::Borrow, inner) => match &inner.kind {
                        ExprKind::Name(name) => Some(name),
                        _ => None,
                    },
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        }
    }

    /// `if b == 0 { return ...; }` (or `break`, `continue`), with no `else`: what is known below it.
    fn early_zero_return(stmt: &Stmt) -> Vec<String> {
        let Stmt::Expr { expr, .. } = stmt else { return Vec::new() };
        let ExprKind::If { cond, then, otherwise: None } = &expr.kind else { return Vec::new() };
        let leaves = |expr: &Expr| matches!(expr.kind, ExprKind::Return(_) | ExprKind::Break { .. } | ExprKind::Continue { .. });
        let last = then.tail.as_deref().or(match then.stmts.last() {
            Some(Stmt::Expr { expr, .. }) => Some(expr),
            _ => None,
        });
        if last.is_some_and(leaves) { Self::nonzero_facts(cond, false).into_iter().map(str::to_string).collect() } else { Vec::new() }
    }

    /// The id of a whole number variable that a check can be about.
    fn checked_id(&self, name: &str) -> Option<usize> {
        if self.lookup(name).is_none() {
            // The `n` of `const n: i64`: its id counts down from the top, so it is no variable's id.
            let ty = self.type_params.iter().rev().find_map(|map| map.get(name).copied())?;
            let Some((Head::Param(id), _)) = self.types.parts(ty) else { return None };
            return self.types.params[id].const_ty.map(|_| usize::MAX - id);
        }
        let algebra = |ty: Ty| matches!(self.types.parts(self.peel(ty).0), Some((Head::Struct(_) | Head::Param(_), _)));
        // What a `&i32` points to cannot change while it is borrowed.
        let lent = |ty: Ty| matches!(self.types.parts(ty), Some((Head::Ref, parts)) if self.kind(parts[0]) == K::Int);
        self.lookup(name).filter(|local| self.kind(local.ty) == K::Int || lent(local.ty) || algebra(local.ty)).map(|local| local.id)
    }

    /// Does this expression change the variable `name` right here?
    fn changes_here(expr: &Expr, name: &str) -> bool {
        let is_name = |expr: &Expr| matches!(&expr.kind, ExprKind::Name(other) if other == name);
        match &expr.kind {
            ExprKind::Assign { target, .. } => is_name(target),
            ExprKind::Unary(UnOp::BorrowMut, inner) => is_name(inner),
            _ => false,
        }
    }

    fn stmt_changes(stmt: &Stmt, name: &str) -> bool {
        let mut changed = false;
        let block = Block { stmts: vec![stmt.clone()], tail: None, line: 0, level: None };
        block.walk(&mut |expr| {
            changed |= Self::changes_here(expr, name);
            true
        });
        changed
    }

    /// `b = value` or `b op= value`, where only the assignment itself changes `b`.
    fn only_assigns(stmt: &Stmt, name: &str) -> bool {
        let Stmt::Expr { expr, .. } = stmt else { return false };
        let ExprKind::Assign { target, value, .. } = &expr.kind else { return false };
        if !matches!(&target.kind, ExprKind::Name(other) if other == name) {
            return false;
        }
        let mut changed = false;
        value.walk(&mut |expr| {
            changed |= Self::changes_here(expr, name);
            true
        });
        !changed
    }

    /// Checks `body` with the names known not to be 0 that `cond` says, where it came out as `holds`.
    fn with_nonzero<T>(&mut self, cond: &Expr, holds: bool, body: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        let mut ids = Vec::new();
        for name in Self::nonzero_facts(cond, holds) {
            let mut changed = false;
            cond.walk(&mut |expr| { changed |= Self::changes_here(expr, name); true });
            if let Some(id) = self.checked_id(name).filter(|_| !changed) {
                self.nonzero.push((id, name.to_string()));
                ids.push(id);
            }
        }
        let result = body(self);
        for id in ids {
            self.end_check(id);
        }
        result
    }

    /// Ends the check this code added for `id`. An outer check of the same variable still holds.
    fn end_check(&mut self, id: usize) {
        if let Some(at) = self.nonzero.iter().rposition(|(other, _)| *other == id) {
            self.nonzero.remove(at);
        }
    }

    // -- Expressions -----------------------------------------------------------------------------

    fn expr(&mut self, expr: &mut Expr, expect: Option<Ty>) -> Result<Ty> {
        let _file = crate::files::at(expr.line);
        // A lazy list where an `Iterator<T>` is asked for becomes the kept one (spec issue 114): its lambdas must own
        // what they use, and everything it starts from must be owned.
        self.open_spreads(expr)?;
        let kept_want = expect.and_then(|ty| match self.types.parts(ty) {
            Some((Head::DynIter, parts)) => Some((ty, parts[0])),
            _ => None,
        });
        let wanted = expect;
        // `Shared(boss)` where a `Shared<any Entity>` is expected: a `Shared<Boss>` is made, which then goes up.
        let expect = expect.filter(|ty| !(matches!(expr.kind, ExprKind::Call { .. } | ExprKind::Method { .. }) && (self.points_at_any(*ty) || self.may_be_any(*ty))));
        let outer_owned = self.lazy_owned;
        if kept_want.is_some() {
            self.lazy_owned = true;
        }
        // A function that is only lent (`v.map(f)`) stays where it is.
        let lent = self.place_ok || expect.is_some_and(|want| matches!(self.types.parts(want), Some((Head::Fn { owned: false, .. }, _))));
        let found = self.expr_kind(expr, expect);
        self.lazy_owned = outer_owned;
        let mut ty = found.map_err(|error| self.no_dot(expr, error))?;
        // What is made of a value whose type has an error only follows from that error.
        if self.types.broken(ty) {
            return Err(Error::poisoned(expr.line));
        }
        // `T` of `H impl Holder<T>` is known as soon as `H` is (step GB1).
        if !self.bound_vars.is_empty() {
            self.settle_bounds();
        }
        // The value of a `P impl Iterator<T>`: its items are `T`, known at once, so a lambda later in the call can use `T`.
        if let Some(item) = expect.and_then(|want| self.iter_vars.iter().find(|(var, _)| *var == want).map(|(_, item)| *item)) {
            if let Some(found) = self.lazy_items(ty) {
                self.unify(item, found, expr.line, "the items of the lazy list")?;
            }
        }
        if let Some((want, item)) = kept_want {
            if let Some((Head::Iter, parts)) = self.types.parts(ty) {
                if self.unify(item, parts[0], expr.line, "the items of this `Iterator`").is_err() {
                    let message = format!("this `Iterator` has items of {}, but the lazy list gives {}", self.types.describe(item), self.types.describe(parts[0]));
                    return Err(Error::new(expr.line, "type-mismatch", message));
                }
                self.lazy_owned_check(expr)?;
                let line = expr.line;
                expr.ty = ty;
                let inner = std::mem::replace(expr, Expr::new(ExprKind::Unit, line));
                *expr = Expr::typed(ExprKind::KeepIter(Box::new(inner)), line, want);
                ty = want;
            }
        }
        if !lent && matches!(expr.kind, ExprKind::Name(_) | ExprKind::Field(..) | ExprKind::Dot(..) | ExprKind::Index(..)) && self.shares(ty) {
            let line = expr.line;
            expr.ty = ty;
            let target = Box::new(std::mem::replace(expr, Expr::new(ExprKind::Unit, line)));
            expr.kind = ExprKind::Method { target, path: vec!["clone".to_string()], marked: false, args: Vec::new(), opens: false };
        }
        if let (ExprKind::Name(name), Some(_)) = (&expr.kind, self.types.parts(ty)) {
            // For a `T`, the next message says that it needs the bound `impl Clone`.
            let own = !matches!(self.types.parts(ty), Some((Head::Param(_), _)));
            if own && !crate::mode::std_line(expr.line) && !self.can(ty, Ask::CloneCall) && !self.is_fn(ty) {
                self.types.no_clone.insert((expr.line, name.clone()));
            }
        }
        expr.ty = ty;
        // Going up wherever the type is known (section 5): also inside `Some`, `Ok`, a tuple, a list or a branch.
        if let Some(wanted) = wanted {
            if self.raise(expr, wanted) {
                ty = expr.ty;
            }
        }
        Ok(ty)
    }

    /// Makes a value into the wanted type where a borrow or a `Box` goes up or is lent on: the value itself, or what is in an
    /// `Option`, a `Result` or a tuple. True when something was changed.
    fn raise(&mut self, expr: &mut Expr, wanted: Ty) -> bool {
        self.any_up(expr, wanted) || self.fit_inside(expr, wanted)
    }

    fn fit_inside(&mut self, expr: &mut Expr, wanted: Ty) -> bool {
        let (Some((head, want)), Some((have_head, have))) = (self.types.parts(wanted), self.types.parts(expr.ty)) else { return false };
        if head != have_head || want.len() != have.len() || !matches!(head, Head::Optional | Head::Result | Head::Tuple) || !want.iter().any(|part| self.points(*part)) {
            return false;
        }
        let line = expr.line;
        let snapshot = self.snapshot();
        let same = self.types.unify(wanted, expr.ty, line).is_ok();
        self.restore(snapshot);
        if same {
            return false;
        }
        let snapshot = self.snapshot();
        let mut parts = Vec::new();
        for (at, (want, have)) in want.iter().zip(&have).enumerate() {
            // The writer gives the part this name.
            let mut part = Expr::typed(ExprKind::Name(format!("\u{1}__p{at}")), line, *have);
            let changed = self.raise(&mut part, *want) || self.lend_slice(&mut part, *want);
            if !changed && self.types.unify(*want, *have, line).is_err() {
                self.restore(snapshot);
                return false;
            }
            parts.push(part);
        }
        let inner = std::mem::replace(expr, Expr::new(ExprKind::Unit, line));
        *expr = Expr::typed(ExprKind::Fit(Box::new(inner), parts), line, wanted);
        true
    }

    /// Is there a borrow or a `Box` here, or in an `Option`, `Result` or tuple of this type?
    fn points(&self, ty: Ty) -> bool {
        match self.types.parts(ty) {
            Some((Head::Ref | Head::RefMut | Head::Box, _)) => true,
            Some((Head::Optional | Head::Result | Head::Tuple, parts)) => parts.iter().any(|part| self.points(*part)),
            _ => matches!(self.kind(ty), K::RefStr | K::RefAscii) || self.points_at_any(ty),
        }
    }

    /// A `&Vec<T>` for a `&[T]`, where Rust does not do it by itself.
    fn lend_slice(&mut self, expr: &mut Expr, wanted: Ty) -> bool {
        if !matches!(self.types.parts(wanted), Some((Head::Ref, parts)) if matches!(self.types.parts(parts[0]), Some((Head::Slice, _)))) || !matches!(self.coerce_to_slice(wanted, expr.ty, expr.line), Ok(Some(_))) {
            return false;
        }
        let line = expr.line;
        let inner = std::mem::replace(expr, Expr::new(ExprKind::Unit, line));
        *expr = Expr::typed(ExprKind::AnyUp(Box::new(inner)), line, wanted);
        true
    }

    /// Does this lazy list own everything it starts from? A kept `Iterator<T>` must (spec issue 114).
    fn lazy_owned_check(&self, expr: &Expr) -> Result<()> {
        let not_owned = |what: &str| {
            let message = format!("this `Iterator` is kept, so it must own what it uses, but it starts from {what}; move the list in, or start from a range");
            Err(Error::new(expr.line, "not-owned", message))
        };
        match &expr.kind {
            ExprKind::Method { target, path, .. } => {
                if path.iter().any(|segment| segment == "&" || segment == "&mut") {
                    return not_owned("a borrow");
                }
                let lazy = matches!(self.types.parts(target.ty), Some((Head::Iter | Head::DynIter, _)));
                if lazy || matches!(target.kind, ExprKind::RangeIter(_)) {
                    return self.lazy_owned_check(target);
                }
                if matches!(target.kind, ExprKind::Unary(UnOp::Borrow | UnOp::BorrowMut, _)) || self.peel(target.ty).1.is_some() || self.has_borrow(target.ty) {
                    return not_owned("a borrowed list");
                }
                Ok(())
            }
            ExprKind::Name(_) if matches!(self.types.parts(expr.ty), Some((Head::Iter, _))) => not_owned("a lazy list in a variable; write the whole list here"),
            _ => Ok(()),
        }
    }

    /// The number a divisor stands for, if it is known while compiling.
    fn known_int(expr: &Expr) -> Option<i128> {
        match &expr.kind {
            ExprKind::Int(v) => Some(*v),
            ExprKind::Unary(UnOp::Neg, inner) => Self::known_int(inner).map(|v| -v),
            ExprKind::Binary(op, left, right) => {
                let (l, r) = (Self::known_int(left)?, Self::known_int(right)?);
                match op {
                    BinOp::Add => l.checked_add(r),
                    BinOp::Sub => l.checked_sub(r),
                    BinOp::Mul => l.checked_mul(r),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// `known_int`, when no step of it leaves its type. In a release build such a step wraps: `65536 * 65536` is 0 in an `i32`.
    fn known_fits(&self, expr: &Expr) -> Option<i128> {
        let value = Self::known_int(expr)?;
        let steps = match &expr.kind {
            ExprKind::Binary(_, left, right) => self.known_fits(left).is_some() && self.known_fits(right).is_some(),
            ExprKind::Unary(_, inner) => matches!(inner.kind, ExprKind::Int(_)) || self.known_fits(inner).is_some(),
            _ => return Some(value),
        };
        let prim = match self.types.resolved(expr.ty) { Ty::Prim(prim) if prim.is_int() => prim, _ => Prim::I32 };
        let (low, high) = prim.range();
        (steps && low <= value && value <= high).then_some(value)
    }

    /// `/` and `%` on whole numbers: zero is an error, and a divisor we cannot see can panic.
    fn divisor(&mut self, divisor: &Expr, line: usize, symbol: &str) -> Result<()> {
        // A `const` argument is never 0: each place that gives the number is checked (spec section 6).
        if let ExprKind::ConstParam { id, name } = &divisor.kind {
            if self.checked_id(name).is_none_or(|own| !self.nonzero.iter().any(|(id, _)| *id == own)) {
                self.number_need(*id, sizes::Need::NotZero, line);
            }
            return Ok(());
        }
        if let Some(name) = Self::plain_name(divisor) {
            if self.lookup(name).is_some_and(|local| self.nonzero.iter().any(|(id, _)| *id == local.id)) {
                return Ok(());
            }
        }
        match self.known_fits(divisor) {
            Some(0) => Err(Error::new(line, "divide-by-zero", "dividing by zero always panics")),
            Some(_) => Ok(()),
            None => {
                self.note_panic(line, &format!("`{symbol}` panics when the right side is 0"));
                Ok(())
            }
        }
    }

    fn expr_kind(&mut self, expr: &mut Expr, expect: Option<Ty>) -> Result<Ty> {
        let line = expr.line;
        // `make<i32>()`: the written types are for this call, not for a call inside it.
        let given_types = self.given_types.take();
        let given_owner = std::mem::take(&mut self.given_owner);
        let place_ok = std::mem::take(&mut self.place_ok);
        // A function that says `-> impl Iterator<T>` may hand out a lazy list (the `iter.&mut` of your own class).
        let iter_ok = std::mem::take(&mut self.iter_ok) || expect.is_some_and(|ty| match self.types.parts(ty) {
            Some((Head::Iter | Head::DynIter, _)) => true,
            Some((Head::Param(id), _)) => self.types.params[id].iter_item.is_some(),
            _ => self.iter_vars.iter().any(|(var, _)| *var == ty),
        });
        if expr.kept {
            return self.kept_type(expr, iter_ok);
        }
        // `unit.stats.hp` is one field of `unit`.
        self.join_groups(expr);
        self.library_cases(expr)?;
        // `i32.default()`: a function of the type itself.
        self.type_call(expr);
        // `Command.Hit(0, 25)`, `Command.Enrage`, and `Hit(0, 25)` where a union is expected (section 7).
        self.union_rewrite(expr, expect)?;
        // `Deck[a, b]` is a call of the `fn [,]` of the class, and `[k: v]` of the `fn [:]` of the class that is expected.
        self.desugar_literal(expr, expect)?;
        // `Tensor[0; sizes...]` is a call only now.
        self.open_spreads(expr)?;
        // `game.spawn(1)`, `settings.WIDTH` and `glob.LIMIT`: a path through `cat`s (section 4).
        self.cat_rewrite(expr)?;
        // `Point(1, 2)`, `p.x` and `m.name.len()` on a `struct` (section 5).
        self.alias_call(expr);
        // What is written as one call over two dots is rewritten before the value in front is checked.
        self.desugar_chain(expr)?;
        self.desugar_range(expr)?;
        self.place_once(expr);
        self.settle_front(expr)?;
        self.struct_rewrite(expr)?;
        // `p.age`, `p.age = 5` and `p.age += 1` on a property are calls (step Pa).
        self.property_calls(expr)?;
        self.lend_global(expr)?;
        if let Some(ty) = self.struct_dot(expr, place_ok)? {
            self.lent_on(expr, ty, place_ok, expect)?;
            return Ok(ty);
        }
        if let Some(ty) = self.const_param_expr(expr) {
            return Ok(ty);
        }
        if let ExprKind::Name(name) = &expr.kind {
            let name = name.clone();
            if let Some(ty) = self.global_use(expr, line)? {
                if !place_ok && !self.types.copyable(ty) {
                    return Err(Error::new(line, "not-owned", format!("this would move `{name}`, which is a global that everybody uses; borrow it with `&`, or write `.clone()`")));
                }
                return Ok(ty);
            }
            if let Some((local, depth)) = self.lookup_depth(&name) {
                self.listed(&name, depth, line)?;
                // A lambda that runs once may give away what its own list took (LB14a).
                let outside = self.lambdas.iter().any(|lambda| depth < lambda.scope_base && !(lambda.once && lambda.list_base == Some(depth)));
                let plain_borrow = matches!(self.types.parts(local.ty), Some((Head::Ref | Head::RefMut, parts)) if self.types.copyable(parts[0]) && self.types.parts(parts[0]).is_none());
                if outside && !place_ok && !self.types.copyable(local.ty) && !self.is_fn(local.ty) && !plain_borrow {
                    let message = format!("a lambda cannot give away `{name}`, which is outside it; borrow it with `&`");
                    return Err(Error::new(line, "needs-borrow", message));
                }
                expr.kept_loop = self.lazy_locals.get(&local.id).cloned();
                return Ok(local.ty);
            }
            if let Some((kind, ty)) = self.const_use(&name, line, expect)? {
                expr.kind = kind;
                return Ok(ty);
            }
            if name == "OutOfRange" {
                expr.kind = ExprKind::OutOfRange;
                return Ok(Ty::Prim(Prim::OutOfRange));
            }
            if name == "NotANumber" {
                expr.kind = ExprKind::NotANumber;
                return Ok(Ty::Prim(Prim::NotANumber));
            }
            if matches!(name.as_str(), "Less" | "Equal" | "Greater") {
                expr.kind = ExprKind::Order(name);
                return Ok(Ty::Prim(Prim::Ordering));
            }
            let full = self.full_of(&name);
            if self.cats.contains_key(&full) {
                let message = format!("`{name}` is a `cat`, not a value; call it, or name one of its members");
                return Err(Error::new(line, "not-a-value", message));
            }
            if self.fns.contains_key(&full) || self.versions.contains_key(&full) {
                let key = self.version_as_value(&full, expect, line)?;
                // A generic function takes the types that the place asks for.
                let sig = self.instantiate(self.fns[&key].clone(), line);
                let mut parts = sig.params.clone();
                parts.push(sig.ret);
                expr.kind = ExprKind::FnName(key);
                // A named function fits a kept place too (B1).
                let asked = expect.and_then(|ty| self.types.parts(ty));
                let starts = self.next_fn_kept.take();
                let owned = starts.is_some() || matches!(asked, Some((Head::Fn { owned: true, .. }, _)));
                let lent = matches!(asked, Some((Head::Fn { lent: true, .. }, _)));
                let sent = starts == Some(true) || matches!(asked, Some((Head::Fn { sent: true, .. }, _)));
                // `fn(fn(i32) -> i32)` hands over a function that is kept. One that only calls it takes that too: it gets it lent.
                if let Some((Head::Fn { .. }, asked)) = asked.filter(|(_, asked)| asked.len() == parts.len()) {
                    for at in 0..parts.len() - 1 {
                        if self.is_kept_fn(asked[at]) && self.is_fn(parts[at]) && !self.is_kept_fn(parts[at]) {
                            parts[at] = self.owned_fn(parts[at], true);
                        }
                    }
                }
                return Ok(self.types.con(Head::Fn { panics: sig.panics, mutable: false, owned, lent, sent }, parts));
            }
            if name == "self" {
                let message = "`self`, `.x` and `.f()` work only in a function of a class that takes `self`";
                return Err(Error::new(line, "no-self", message));
            }
            return Err(self.no_value(&name, false, line));
        }
        // `action(x)` where `action` is a variable: a call of the function it holds.
        if let ExprKind::Call { name, .. } = &expr.kind {
            if let Some(local) = self.lookup(name).filter(|_| given_types.is_none()) {
                if !self.is_fn(local.ty) {
                    let message = format!("`{name}` is {}, not a function", self.types.describe(local.ty));
                    return Err(Error::new(line, "type-mismatch", message));
                }
                let ExprKind::Call { name, marked, args, .. } = std::mem::replace(&mut expr.kind, ExprKind::None) else {
                    unreachable!("checked above")
                };
                expr.kind = ExprKind::CallValue { name, marked, args, opens: false };
            } else if self.called(name) == Some(Meaning::Const) && given_types.is_none() {
                let name = name.clone();
                if let Some((_, ty)) = self.const_use(&name, line, None)? {
                    return Err(Error::new(line, "type-mismatch", format!("`{name}` is {}, not a function", self.types.describe(ty))));
                }
            }
        }
        // `a + b` on a class with `fn +`: a call of it (step Oa).
        self.operator_call(expr)?;
        // `b.f()` where `b` is a `Box`: the method of what it holds (step A).
        if let ExprKind::Method { target, path, args, .. } = &mut expr.kind {
            // `m["a"].f()` was made into a call just now, so its type is not known yet.
            if matches!(target.kind, ExprKind::Method { .. } | ExprKind::ClassLit { .. }) {
                self.settle_value(target, true)?;
            }
            self.unbox_target(target);
            self.open_cases(target, &path.join("."), true);
            if path.len() == 1 && path[0] == "clone" && args.is_empty() && self.any_target(target) {
                let message = "the real class behind `any` is not known, so it cannot be copied with `clone()` (section 5)";
                return Err(Error::new(line, "no-method", message));
            }
        }
        // `list.at(spot).insert_after(x)` is `list.at.insert_after(spot, x)`, a method of the `List` of std.
        self.desugar_chain(expr)?;
        self.desugar_copy(expr);
        self.desugar_range(expr)?;
        // `T.zero()` where `T` is a type argument: a function without `self` of one of its bounds (step N1).
        if let Some(ty) = self.static_bound_call(expr, given_types.clone())? {
            return Ok(ty);
        }
        // `x.hash(&mut h)` where `x` is a `T impl Key`.
        if self.free_trait_call(expr, true)? {
            return self.expr(expr, expect);
        }
        // `x.draw()` where `x` is a `T`: a method of one of its bounds (section 6).
        if let Some(ty) = self.bound_call(expr, given_types.clone())? {
            return Ok(ty);
        }
        // `super.attack()`: the parent's version, with the same object (step Ib).
        if let ExprKind::Method { target, path, .. } = &mut expr.kind {
            if matches!(&target.kind, ExprKind::Name(name) if name == "super") && !path.is_empty() && self.lookup("super").is_none() {
                let (full, levels) = self.super_method(&path.join("."), line)?;
                target.kind = ExprKind::Name("self".to_string());
                self.dot_call(expr, expect, full, levels)?;
                if let ExprKind::Call { args, .. } = &mut expr.kind {
                    if let Some(first) = args.first_mut() {
                        if let ExprKind::Upcast(inner, levels) = std::mem::replace(&mut first.value.kind, ExprKind::Unit) {
                            first.value.kind = ExprKind::Super(inner, levels);
                        }
                    }
                }
            }
        }
        // `screen.draw(&circle)`: a method of `Circle` with `@screen` (section 3).
        self.marked_method(expr, expect)?;
        // `b.hit(5)`: a function of the object's class that takes `self` (section 5).
        let mut found_class = None;
        if let ExprKind::Method { target, path, .. } = &mut expr.kind {
            if !path.is_empty() {
                found_class = self.method_class(target);
            }
        }
        if let ExprKind::Method { path, .. } = &expr.kind {
            // `h.iter.&()`: a method in a catalog of the class has a path of two parts (step Dc3).
            if !path.is_empty() {
                if let Some(class) = &found_class {
                    let name = path.join(".");
                    let mut full = format!("{class}.{name}");
                    let mut levels = 0;
                    // `c.total(3)` where `total` is a catalog of the class: its default member, `c.total.total(3)`.
                    if !self.versions.contains_key(&full) {
                        let default = format!("{full}.{}", path.last().expect("a name"));
                        if self.versions.contains_key(&default) {
                            full = default;
                        }
                    }
                    // A method of a parent, given the parent part of the object (step I).
                    if !self.versions.contains_key(&full) {
                        if let Some((found, up)) = self.inherited_method(class, &name) {
                            (full, levels) = (found, up);
                        }
                    }
                    if self.versions.contains_key(&full) {
                        // `for x in &coll` asks for `iter.&`, as a trait asks for its methods (step Dc3).
                        let asked_by_for = full.ends_with(".iter.&") || full.ends_with(".iter.&mut");
                        if !asked_by_for && !self.visible(&full, self.item_pub.get(&full).copied().unwrap_or(false)) {
                            let message = format!("`{full}` is private, so only the code in the class's `cat` can use it");
                            return Err(Error::new(line, "not-visible", message));
                        }
                        let ExprKind::Method { target, .. } = &expr.kind else { unreachable!("matched above") };
                        let by_value = |key: &String| self.fns[key].params.first().is_some_and(|ty| !matches!(self.types.parts(*ty), Some((Head::Ref | Head::RefMut, _))));
                        if self.versions[&full].iter().all(by_value) && self.any_target(target) {
                            let message = format!("`{name}` takes `self` itself, and the real class behind `any` is not known; go down to the class with `cast` first (section 5, \"`any`\")");
                            return Err(Error::new(line, "no-method", message));
                        }
                        self.dot_call(expr, expect, full, levels)?;
                    } else if name != "clone" && self.view_class(class) {
                        // What changes a list in place is not for a list of borrows.
                        if self.list_sig(&name).is_some_and(|(sig, _)| self.needs_place(&sig)) {
                            let message = format!("`{class}` has no `{name}`; it is for a list whose items stand in one row: a `Vec`, an array or a slice");
                            return Err(Error::new(line, "no-method", message));
                        }
                        // A std class with a `$view` (a list of borrows) has the list methods of a `Deque`: `d.map(f)` is
                        // `d.$view().map(f)` (Plan D, D2b). The class does not write them, so no user class gets new methods.
                        let ExprKind::Method { target, .. } = &mut expr.kind else { unreachable!("matched above") };
                        // Items that are copied (numbers, letters) are seen as values, the others as borrows.
                        let copies = self.peek_type(target).and_then(|ty| self.types.parts(self.peel(ty).0).map(|(_, parts)| parts)).and_then(|parts| parts.first().copied())
                            .is_some_and(|item| self.types.copyable(item) && self.versions.contains_key(&format!("{class}.$copies")));
                        let inner = std::mem::replace(target, Box::new(Expr::new(ExprKind::Unit, line)));
                        let view = Expr::new(ExprKind::Method { target: inner, path: vec![if copies { "$copies" } else { "$view" }.to_string()], marked: false, args: Vec::new(), opens: false }, line);
                        *target = Box::new(view);
                    }
                }
            }
        }
        // `timer.on_end(3)`: the function in a field, called (B1, spec issue 83).
        if let ExprKind::Method { target, path, .. } = &expr.kind {
            if path.len() == 1 && self.field_fn(target, &path[0].clone()) {
                let ExprKind::Method { target, path, marked, args, .. } = std::mem::replace(&mut expr.kind, ExprKind::None) else {
                    unreachable!("checked above")
                };
                let field = Expr::new(ExprKind::Dot(target, path[0].clone()), line);
                expr.kind = ExprKind::CallField { field: Box::new(field), marked, args };
            }
        }
        // `x.f(...)` where `f` is one of the program's functions with an `@` argument (section 3).
        if let ExprKind::Method { path, target, .. } = &expr.kind {
            let path = path.clone();
            // `.src.next()` or `.item.clone()` inside a class with its own `next` or `clone`: a method of the class is for objects
            // of the class (they are handled above), so on any other value the method of that value is meant.
            let other = self.peek_type(target).is_some();
            if let Some(full) = self.dot_target(&path, expr.line)?.filter(|full| !(other && self.method_with_self(full) && full.rsplit_once('.').is_some_and(|(owner, _)| self.struct_ids.contains_key(owner)))) {
                // `list.take(2)`: a function with no `@` (`take(&mut place)`) is never meant with a dot.
                // In std text a function of the program is never meant.
                let std = crate::mode::std_line(line);
                let never = self.versions.get(&full).is_some_and(|keys| {
                    keys.iter().map(|key| &self.fns[key]).all(|sig| !sig.dots.contains(&true) || std && !crate::mode::std_line(sig.line))
                });
                if self.versions.contains_key(&full) && !never && self.may_stand_before(&full, &expr.kind) {
                    self.dot_call(expr, expect, full, 0)?;
                }
            }
        }
        // `point.hash(&mut h)` on a type that wrote no `hash`.
        if self.free_trait_call(expr, false)? {
            return self.expr(expr, expect);
        }
        // A class with an `iter.&` can be looped over, so it has the lines of `$Iter`: `set.map(f)` is `set.iter.&().map(f)` (section 9).
        // What the class or the program wrote is a call by now, so it wins. The lines that use up a kept list are not for it.
        if let ExprKind::Method { target, path, .. } = &mut expr.kind {
            let full = path.join(".");
            // A class, or a type of std with a line `iter` that is no list by itself (a fixed map).
            let way = match (&found_class, self.peek_type(target)) {
                (Some(class), _) if self.versions.contains_key(&format!("{class}.iter.&")) => (!self.versions.contains_key(&format!("{class}.{full}"))).then_some(&["iter", "&"][..]),
                (_, Some(ty)) if self.has_built_in(ty, "iter") && self.receiver(ty, "iter", line).is_err() => (!self.has_built_in(ty, &full)).then_some(&["iter"][..]),
                _ => None,
            };
            if way.is_some() && self.loop_sig(&full).is_some() && !crate::native::needs(&format!("$Iter.{full}"), "v_kept") && !crate::native::needs(&format!("$Iter.{full}"), "v_peek") {
                let inner = std::mem::replace(&mut **target, Expr::new(ExprKind::Unit, line));
                **target = Expr::new(ExprKind::Method { target: Box::new(inner), path: way.into_iter().flatten().map(|part| part.to_string()).collect(), marked: false, args: Vec::new(), opens: false }, line);
            }
        }
        let is_array = matches!(expr.kind, ExprKind::ArrayLit(_));
        let is_ok = matches!(expr.kind, ExprKind::Ok(_));
        let kind_of_text = matches!(expr.kind, ExprKind::AFStr(_)).then_some(true);
        match &mut expr.kind {
            ExprKind::Name(_) => unreachable!("handled above"),
            ExprKind::Int(value) => {
                let ty = self.types.new_var(Kind::Int);
                self.checks.push(Check::Fits { value: *value, ty, line });
                Ok(ty)
            }
            // `1e9` is a whole number where one is expected (section 1).
            ExprKind::Float(text) if expect.is_some_and(|ty| self.kind(ty) == K::Int) && whole_short(text).is_some() => {
                let Some(Some(value)) = whole_short(text) else {
                    let message = format!("`{text}` is too big for any whole number type");
                    return Err(Error::new(line, "literal-too-big", message));
                };
                expr.kind = ExprKind::Int(value);
                let ty = self.types.new_var(Kind::Int);
                self.checks.push(Check::Fits { value, ty, line });
                Ok(ty)
            }
            ExprKind::Float(text) => {
                if text.parse::<f64>().is_ok_and(f64::is_infinite) {
                    return Err(Error::new(line, "literal-too-big", format!("`{text}` is too big for any decimal type")));
                }
                // `1e3` may still become a whole number from the other side of an operator.
                let ty = match whole_short(text) {
                    Some(Some(value)) => {
                        let ty = self.types.new_var(Kind::Whole);
                        self.checks.push(Check::Fits { value, ty, line });
                        ty
                    }
                    _ => self.types.new_var(Kind::Float),
                };
                self.checks.push(Check::FloatFits { text: text.clone(), ty, line });
                Ok(ty)
            }
            ExprKind::Limit { prim, .. } => Ok(Ty::Prim(*prim)),
            ExprKind::ConstAssert { .. } => {
                self.assert_in_function(expr);
                Ok(VOID)
            }
            ExprKind::ConstParam { id, .. } => Ok(Ty::Prim(self.types.params[*id].const_ty.unwrap_or(Prim::I64))),
            ExprKind::Bool(_) => Ok(BOOL),
            ExprKind::Char(letter) => {
                if expect.map(|ty| self.kind(ty)) == Some(K::Achar) {
                    Self::ascii_only(&letter.to_string(), line)?;
                    return Ok(ACHAR);
                }
                Ok(CHAR)
            }
            ExprKind::AsciiChar(letter) => {
                Self::ascii_only(&letter.to_string(), line)?;
                Ok(ACHAR)
            }
            ExprKind::Str(text) => {
                match expect.map(|ty| self.kind(ty)) {
                    Some(K::RefAscii) => {
                        Self::ascii_only(text, line)?;
                        Ok(REF_ASCII)
                    }
                    Some(K::Ascii) => {
                        Self::ascii_only(text, line)?;
                        Ok(ASCII)
                    }
                    Some(K::RefStr) => Ok(REF_STR),
                    // `&T` where `T` is a `str` already: a text is a borrowed text there (a class written for any `T`).
                    Some(K::Con(Head::Ref)) if expect.and_then(|ty| self.types.parts(ty)).is_some_and(|(_, parts)| self.kind(parts[0]) == K::Str) => Ok(REF_STR),
                    _ => Ok(STR),
                }
            }
            // Like `"..."` gives a `str`, `a"..."` gives an `ascii`, or an `&ascii` where one is expected.
            ExprKind::AsciiStr(text) => {
                Self::ascii_only(text, line)?;
                Ok(if expect.map(|ty| self.kind(ty)) == Some(K::RefAscii) { REF_ASCII } else { ASCII })
            }
            ExprKind::FStr(_) | ExprKind::AFStr(_) => self.f_str_expr(expr, kind_of_text),
            // `var n = *r` copies the value out of a borrow, `var n = *b` takes it out of a `Box` (issue 84).
            ExprKind::Unary(UnOp::Deref, _) => self.unary_deref_expr(expr, line, place_ok),
            // `fill(&mut Vec[])`: a new value has no name yet, and the borrow keeps it for the call, as in Rust.
            ExprKind::Unary(UnOp::BorrowMut, inner) if matches!(inner.kind, ExprKind::VecLit(_) | ExprKind::VecFill { .. } | ExprKind::ArrayLit(_) | ExprKind::ArrayFill { .. } | ExprKind::ClassLit { .. } | ExprKind::MapLit { .. } | ExprKind::StructLit { .. } | ExprKind::FStr(_)) => {
                let want = expect.and_then(|ty| match self.types.parts(ty) {
                    Some((Head::RefMut, parts)) => Some(parts[0]),
                    _ => None,
                });
                let ty = self.expr(inner, want)?;
                Ok(self.types.con(Head::RefMut, vec![ty]))
            }
            ExprKind::Unary(UnOp::BorrowMut, _) => self.unary_borrow_mut_expr(expr, line),
            // `&arr[1..4]` and `&arr[2..]`: a slice, which panics out of bounds (section 9).
            ExprKind::Unary(UnOp::Borrow, inner) if matches!(&inner.kind, ExprKind::Index(_, index) if matches!(index.kind, ExprKind::Range { .. } | ExprKind::OpenRange { .. }) || self.is_kept_range(index)) => {
                let ExprKind::Index(base, index) = &mut inner.kind else { unreachable!("checked above") };
                self.place_ok = true;
                let base_ty = self.expr(base, None)?;
                let part = self.part_of(base_ty, index, line)?;
                let result = if part == REF_ASCII || part == REF_STR { part } else { self.types.con(Head::Ref, vec![part]) };
                inner.ty = part;
                Ok(result)
            }
            ExprKind::Index(_, index) if matches!(index.kind, ExprKind::Range { .. } | ExprKind::OpenRange { .. }) => {
                Err(Self::part_not_borrowed(line))
            }
            // `(1..)` never ends: a lazy list of whole numbers (step D3). It is only for looping, so it cannot be kept.
            ExprKind::OpenRange { from: Some(from), to: None, .. } if iter_ok => {
                let ty = self.expr(from, None)?;
                if self.kind(ty) != K::Int {
                    let message = format!("a range is made of whole numbers, but this is {}", self.types.describe(ty));
                    return Err(Error::new(line, "type-mismatch", message));
                }
                Ok(self.types.con(Head::Iter, vec![ty]))
            }
            // `2..`, `..3`, `..=3` and `..` kept as values: `RangeFrom<T>`, `RangeTo<T>` and `RangeFull` (spec issue 95).
            ExprKind::OpenRange { .. } => self.open_range_expr(expr, line, expect),
            ExprKind::Unary(_, _) => self.unary_expr(expr, line, expect),
            ExprKind::Binary(_, _, _) => self.binary_expr(expr, line),
            // `(a, b) = (b, a)`: each place gets its value (library.md section 7).
            ExprKind::Assign { op: None, target, value } if matches!(target.kind, ExprKind::Tuple(_)) => self.assign_tuple_expr(expr, line),
            ExprKind::CallField { .. } => self.call_field_expr(expr, line),
            ExprKind::Assign { .. } => self.assign_expr(expr, line),
            // `5u8`: the number gets the written type at once, so it also picks the `u8` version of an overload.
            ExprKind::Suffixed(inner, name) => {
                let ty = self.resolve_type(name)?;
                let found = self.expr(inner, Some(ty))?;
                self.unify(ty, found, line, "a number with its type written at the end")?;
                Ok(ty)
            }
            ExprKind::Cast(_, _) => self.cast_expr(expr, line),
            ExprKind::RangeIter(inner) => {
                let ty = self.expr(inner, None)?;
                match self.types.parts(self.peel(ty).0) {
                    Some((Head::Range | Head::RangeFrom | Head::DynIter, parts)) => Ok(self.types.con(Head::Iter, vec![parts[0]])),
                    _ => Err(Error::new(line, "type-mismatch", "this is not a range")),
                }
            }
            ExprKind::KeepIter(inner) => {
                let ty = self.expr(inner, None)?;
                match self.types.parts(ty) {
                    Some((Head::Iter, parts)) => Ok(self.types.con(Head::DynIter, vec![parts[0]])),
                    _ => Err(Error::new(line, "type-mismatch", "this is not a lazy list")),
                }
            }
            ExprKind::RangeField(..) => Ok(expr.ty),
            ExprKind::OutOfRange => Ok(Ty::Prim(Prim::OutOfRange)),
            ExprKind::NotANumber => Ok(Ty::Prim(Prim::NotANumber)),
            ExprKind::Unit => Ok(VOID),
            ExprKind::Order(_) => Ok(Ty::Prim(Prim::Ordering)),
            ExprKind::Range { .. } => self.range_expr(expr, line, expect, iter_ok),
            ExprKind::CheckedCast { value, to, marked } if to.borrowed && to.name != "[" && Prim::from_name(&to.name).is_none() && !crate::native::TEXT_TYPES.contains(&to.name.as_str()) || to.name == "any" => {
                // `cast<&Boss>(enemy)`: going down, as `Option<&Boss>` (step Ab).
                if *marked {
                    self.open_cast(expr);
                    return self.expr(expr, expect);
                }
                let from = self.expr(value, None)?;
                let to = to.clone();
                let (class, root, how, bound) = self.down_type(&to, from, line)?;
                let value = std::mem::replace(value, Box::new(Expr::new(ExprKind::Unit, line)));
                expr.kind = ExprKind::DownCast { value, class, root, how };
                Ok(self.types.con(Head::Optional, vec![bound]))
            }
            ExprKind::DownCast { .. } => Ok(expr.ty),
            ExprKind::CheckedCast { .. } => self.checked_cast_expr(expr, line),
            ExprKind::Call { .. } => self.call_expr(expr, line, expect, given_types, given_owner),
            ExprKind::CallValue { .. } => self.call_value_expr(expr, line),
            ExprKind::FnName(_) => unreachable!("made from a `Name` above"),
            // The value of a `var` whose statement had a syntax error (step 3b).
            ExprKind::Broken => Ok(self.types.new_var(Kind::Any)),
            ExprKind::DefaultOf => {
                let ty = expect.expect("a default is made only where its type is known");
                // For a type argument it is the call `T.default()` of its bound.
                if let Some(name) = self.param_default(ty) {
                    let target = Box::new(Expr::new(ExprKind::Name(name), expr.line));
                    expr.kind = ExprKind::Method { target, path: vec!["default".to_string()], marked: false, args: Vec::new(), opens: false };
                    return self.expr(expr, expect);
                }
                let key = self.default_function(ty).expect("`type_default` was asked first");
                expr.kind = ExprKind::Call { name: format!("glob.{key}"), marked: false, args: Vec::new(), opens: false, fills: Vec::new() };
                let found = self.expr(expr, expect)?;
                self.unify(ty, found, line, "the empty value")
            }
            ExprKind::CaseLit { union, case, args } => {
                let (union, case) = (*union, *case);
                self.case_lit_type(union, case, args, line, expect)
            }
            ExprKind::BoundCall { .. } | ExprKind::BoundStatic { .. } => Ok(expr.ty),
            ExprKind::EnumAll(union) => {
                let ty = self.types.con(Head::Union(*union), Vec::new());
                let count = self.types.unions[*union].cases.len();
                Ok(self.types.con(Head::Array(count), vec![ty]))
            }
            ExprKind::StructLit { .. } => self.struct_lit_expr(expr, line, expect),
            ExprKind::Lambda { .. } => self.lambda_expr(expr, line, expect),
            ExprKind::Dot(_, _) => self.dot_expr(expr, line),
            ExprKind::Tuple(items) => {
                let parts = match expect.and_then(|ty| self.types.parts(ty)) {
                    Some((Head::Tuple, parts)) if parts.len() == items.len() => Some(parts),
                    _ => None,
                };
                let mut tys = Vec::new();
                for (index, item) in items.iter_mut().enumerate() {
                    let ty = self.expr(item, parts.as_ref().map(|parts| parts[index]))?;
                    if matches!(self.kind(ty), K::Void | K::Never) {
                        return Err(Error::new(item.line, "type-mismatch", "this has no value to put in a tuple"));
                    }
                    tys.push(ty);
                }
                self.tuple_of(tys, line)
            }
            ExprKind::Unbox(inner) => {
                // Opening a `Box` only borrows it.
                self.place_ok = true;
                let ty = self.expr(inner, None)?;
                match self.types.parts(self.peel(ty).0) {
                    Some((Head::Box, parts)) => Ok(parts[0]),
                    // A union that counts as a child of a class (`open_cases`).
                    _ => Ok(expr.ty),
                }
            }
            ExprKind::AnyUp(_) | ExprKind::Fit(..) => Ok(expr.ty),
            // `Stack<str>(3)`: the written type is the type the call must have (step Dc).
            ExprKind::Typed(_, _, _) => self.typed_expr(expr, line, expect),
            ExprKind::Upcast(inner, levels) | ExprKind::Super(inner, levels) => {
                let levels = *levels;
                self.upcast_type(inner, levels)
            }
            ExprKind::Field(inner, index) => {
                let index = *index;
                self.unbox_target(inner);
                self.place_ok = true;
                let ty = self.expr(inner, None)?;
                let (peeled, _) = self.peel(ty);
                let field = self.tuple_field(peeled, index, line)?;
                if self.inside_other(inner) {
                    self.moved_out(field, place_ok, line)?;
                }
                self.lent_on(expr, field, place_ok, expect)?;
                Ok(field)
            }
            ExprKind::Some(inner) => {
                let want = match expect.and_then(|ty| self.types.parts(ty)) {
                    Some((Head::Optional, parts)) => Some(parts[0]),
                    _ => None,
                };
                let mut ty = self.expr(inner, want)?;
                if want.is_some_and(|want| matches!(self.kind(want), K::Int | K::Float | K::Bool)) {
                    ty = self.open_number(inner, ty);
                }
                if matches!(self.kind(ty), K::Void | K::Never) && !matches!(inner.kind, ExprKind::Unit) {
                    return Err(Error::new(inner.line, "type-mismatch", "this has no value to put in `Some`"));
                }
                Ok(self.types.con(Head::Optional, vec![ty]))
            }
            ExprKind::None => {
                let inner = self.unknown(line);
                Ok(self.types.con(Head::Optional, vec![inner]))
            }
            ExprKind::Ok(_) | ExprKind::Err(_) => self.ok_expr(expr, line, expect, is_ok),
            ExprKind::HandUp(_) if !self.lambdas.is_empty() => Err(Error::not_supported(line, "`^` inside a lambda is")),
            ExprKind::HandUp(inner) => {
                self.place_ok = place_ok;
                // `x.to.result(Bad(1))^`: the function says which union its errors are, and `Bad` is one of them.
                let wanted = self.bare_case_in(inner).then(|| self.types.parts(self.ret)).flatten().filter(|(head, _)| *head == Head::Result);
                let wanted = wanted.map(|(_, parts)| {
                    let good = self.types.new_var(Kind::Any);
                    self.types.con(Head::Result, vec![good, parts[1]])
                });
                self.expr(inner, wanted)?;
                self.error_up(inner);
                self.hand_up(inner.ty, line)
            }
            ExprKind::Spread { .. } => Err(Error::syntax(line, "a list is spread only into a list, a map or the `T...` argument of a function")),
            ExprKind::Chain { .. } => self.chain_expr(expr, line),
            // `Deck[..]` is a call of the `fn [,]`, `fn [:]` or `fn [;]` of the class (`desugar_literal`).
            ExprKind::ClassLit { .. } => unreachable!("desugar_literal wrote it as a call"),
            ExprKind::MapLit { keys, values } => self.fixed_map(keys, values, expect, line),
            ExprKind::ArrayLit(_) | ExprKind::VecLit(_) => self.array_lit_expr(expr, line, expect, is_array),
            ExprKind::ArrayFill { .. } => self.array_fill_expr(expr),
            ExprKind::VecFill { .. } => self.vec_fill_expr(expr),
            ExprKind::Index(base, index) => {
                self.place_ok = true;
                let base_ty = self.expr(base, None)?;
                let index_ty = self.expr(index, None)?;
                let index_ty = self.open_number(index, index_ty);
                let elem = self.index_elem(base_ty, index_ty, line)?;
                self.fixed_key_there(base, index, line)?;
                if !self.index_safe(base, index) {
                    self.note_panic(line, "indexing panics when the position or key is not there");
                }
                self.moved_out(elem, place_ok, line)?;
                Ok(elem)
            }
            // `g[row, col]` is a call of the `[]` of the `Grid` class of std (`index_calls`); what is left is not a grid.
            ExprKind::IndexMany(base, _) => {
                self.place_ok = true;
                let base_ty = self.expr(base, None)?;
                Err(self.no_positions(base_ty, line))
            }
            ExprKind::Method { .. } => self.method_expr(expr, line, expect, given_types, iter_ok),
            // `f#(x)` is a statement, or the last thing of a block that gives nothing. Anywhere else a value is needed.
            ExprKind::Discard(inner) => {
                let given = expect.is_some_and(|ty| !matches!(self.kind(ty), K::Void | K::Never | K::Any));
                if !std::mem::take(&mut self.discard_ok) || given {
                    return Err(Error::new(line, "no-value", "`#` throws the result of the call away, so there is no value here; write the call without `#` to use it"));
                }
                self.expr(inner, None)?;
                Ok(VOID)
            }
            ExprKind::Trust(block) => {
                self.trusting += 1;
                let result = self.block(block, expect);
                self.trusting -= 1;
                result
            }
            ExprKind::Match { scrutinee, arms } => self.match_expr(scrutinee, arms, expect, line),
            ExprKind::IfVar { .. } => self.if_var_expr(expr, line, expect),
            ExprKind::WhileVar { .. } => self.while_var_expr(expr, line),
            ExprKind::If { cond, then, otherwise } if cond.has_pattern() => {
                let then_ty = self.in_row(cond, |this| this.block(then, expect))?;
                self.else_part(then_ty, otherwise, expect, line)
            }
            ExprKind::While { cond, body, .. } if cond.has_pattern() => {
                self.in_row(cond, |this| this.loop_body(body))?;
                Ok(VOID)
            }
            ExprKind::PatCond { .. } => Err(Error::new(line, "wrong-place", "a pattern is no value: it stands in the condition of an `if`, a `while` or a match line")),
            ExprKind::If { cond, then, otherwise } => {
                let cond_ty = self.expr(cond, None)?;
                self.unify(BOOL, cond_ty, cond.line, "the condition of `if`")?;
                let then_ty = self.with_nonzero(cond, true, |this| this.block(then, expect))?;
                self.with_nonzero(cond, false, |this| this.else_part(then_ty, otherwise, expect, line))
            }
            ExprKind::Block(block) => self.block(block, expect),
            ExprKind::While { cond, body, .. } => {
                let cond_ty = self.expr(cond, None)?;
                self.unify(BOOL, cond_ty, cond.line, "the condition of `while`")?;
                self.with_nonzero(cond, true, |this| this.loop_body(body))?;
                Ok(VOID)
            }
            ExprKind::Loop { id, body } => {
                let id = *id;
                self.loop_body(body)?;
                Ok(if self.broken.contains(&id) { VOID } else { Ty::Never })
            }
            ExprKind::For { .. } => self.for_expr(expr, line),
            ExprKind::ForEach { .. } => self.for_each_expr(expr, line),
            ExprKind::Break { target } => {
                self.broken.insert(*target);
                Ok(Ty::Never)
            }
            ExprKind::Continue { .. } => Ok(Ty::Never),
            ExprKind::Return(_) => self.return_expr(expr, line),
        }
    }

    fn f_str_expr(&mut self, expr: &mut Expr, kind_of_text: Option<bool>) -> Result<Ty> {
        let (ExprKind::FStr(parts) | ExprKind::AFStr(parts)) = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        let ascii = matches!(&kind_of_text, Some(true));
        for part in parts {
            if let FPart::Code(code) | FPart::Format(code, _) = part {
                self.place_ok = true;
                let mut ty = self.expr(code, None)?;
                // A class with its own `fn as<ascii>`, or a `T impl As<ascii>`.
                if ascii && matches!(self.types.parts(self.peel(ty).0), Some((Head::Struct(_) | Head::Union(_) | Head::Param(_), _))) && !self.ascii_showable(ty) && self.has_conversion(self.peel(ty).0, ASCII, false) {
                    let line = code.line;
                    let value = Expr { kept: true, ..std::mem::replace(&mut **code, Expr::new(ExprKind::Unit, line)) };
                    let to = TypeName { name: "ascii".to_string(), borrowed: false, mutable: false, args: Vec::new(), size: None, line };
                    **code = Expr::new(ExprKind::Cast(Box::new(value), to), line);
                    ty = self.expr(code, None)?;
                }
                // `af"..."` uses `as<ascii>`, which `str` and `char` do not have (section 10).
                if ascii && !self.ascii_showable(ty) {
                    if self.holds_ascii_class(ty) {
                        return Err(Error::not_supported(code.line, "a collection of a class with its own `as<ascii>` in `af\"...\"` is"));
                    }
                    let message = format!(
                        "a part of `af\"...\"` must be ascii, but this is {}; turn text into ascii first with `to.ascii()`",
                        self.types.describe(ty)
                    );
                    return Err(Error::new(code.line, "type-mismatch", message));
                }
                if matches!(self.kind(ty), K::Void | K::Never) {
                    return Err(Error::new(code.line, "type-mismatch", "this has no value to show"));
                }
                self.shown(ty, code.line)?;
            }
            if let FPart::Format(code, format) = part {
                // `{b:03}` for a `Box<i32>` shows what is in the box.
                if let Some((Head::Box, parts)) = self.types.parts(self.peel(code.ty).0) {
                    let line = code.line;
                    let inner = std::mem::replace(code, Box::new(Expr::new(ExprKind::Unit, line)));
                    **code = Expr::typed(ExprKind::Unbox(inner), line, parts[0]);
                }
                self.check_format(format, code.ty, code.line)?;
            }
        }
        Ok(if ascii { ASCII } else { STR })
    }

    /// `var n = *r` copies the value out of a borrow, `var n = *b` takes it out of a `Box` (issue 84).
    fn unary_deref_expr(&mut self, expr: &mut Expr, line: usize, place_ok: bool) -> Result<Ty> {
        let ExprKind::Unary(UnOp::Deref, inner) = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        let boxed = self.peek_type(inner).and_then(|ty| self.types.parts(ty)).is_some_and(|(head, parts)| head == Head::Box && !self.types.copyable(parts[0]));
        if !boxed || place_ok {
            self.place_ok = true;
        }
        // The `*` that `g[i]` on a class with `fn []` is written as may stand where a place is wanted (`print(g[i])`).
        let from_index = matches!(&inner.kind, ExprKind::Method { path, .. } if path.len() == 1 && (path[0] == "op_index" || path[0] == "op_index_mut"));
        let ty = self.expr(inner, None)?;
        let (peeled, how) = self.peel(ty);
        match (self.types.parts(peeled), how) {
            (Some((Head::Box, parts)), None) => Ok(parts[0]),
            (_, Some(_)) => {
                let value = if let Some((Head::Box, parts)) = self.types.parts(peeled) { parts[0] } else { peeled };
                if !self.types.copyable(value) && !place_ok {
                    // The program wrote `m["a"]` and no `*`.
                    if from_index {
                        return Err(self.hole(value, line));
                    }
                    let message = format!("`*` would move {} out of a borrow, which does not own it; borrow it, or write `.clone()`", self.types.describe(value));
                    return Err(Error::new(line, "not-owned", message));
                }
                Ok(value)
            }
            // `(*x).len()` for a `x: &str`: what `*x` is, is only looked at, so it is the borrow itself.
            _ if place_ok && matches!(self.kind(ty), K::RefStr | K::RefAscii) => {
                *expr = std::mem::replace(inner, Expr::new(ExprKind::None, line));
                Ok(ty)
            }
            // `&str` and `&ascii` are borrows of a text, which cannot be copied out.
            _ if matches!(self.kind(ty), K::RefStr | K::RefAscii) => {
                let message = format!("`*` would move the text out of {}, which does not own it; write `.clone()`", self.types.describe(ty));
                Err(Error::new(line, "not-owned", message))
            }
            // A name in a pattern on `&x` stands for a borrow of the part (section 7), also when the part was copied.
            _ if matches!(&inner.kind, ExprKind::Name(name) if self.lookup(name).is_some_and(|local| self.copied_names.contains(&local.id))) => {
                *expr = std::mem::replace(inner, Expr::new(ExprKind::None, line));
                Ok(ty)
            }
            _ => {
                let message = format!("`*` opens a borrow or a `Box`, but this is {}", self.types.describe(ty));
                Err(Error::new(line, "type-mismatch", message))
            }
        }
    }

    fn unary_borrow_mut_expr(&mut self, expr: &mut Expr, line: usize) -> Result<Ty> {
        let ExprKind::Unary(UnOp::BorrowMut, inner) = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        self.part_ok = true;
        let place = self.place(inner, line)?;
        let (peeled, how) = self.peel(place.ty);
        // `(&mut it).take(3)`: the same lazy list, and what is not taken stays in `it` (LB4c, Rust's `by_ref`).
        if let Some((Head::Iter | Head::DynIter, parts)) = self.types.parts(peeled) {
            if !place.data_mutable {
                return Err(place.not_mutable(line));
            }
            return Ok(self.types.con(Head::Iter, vec![parts[0]]));
        }
        let list = matches!(
            self.types.parts(peeled),
            Some((Head::Vec | Head::Array(_) | Head::Slice | Head::FixedMap(_) | Head::Optional | Head::Struct(_) | Head::Union(_) | Head::Param(_) | Head::Tuple | Head::Box | Head::AnyClass(_) | Head::AnyTrait(..) | Head::Range | Head::RangeFrom | Head::RangeTo | Head::RangeFull, _))
        );
        // An owned text too: `take(&mut name)` (library.md section 7), `fn shout(s: &mut str)`.
        let plain = matches!(self.kind(peeled), K::Int | K::Float | K::Bool | K::Char | K::Achar | K::Str | K::Ascii);
        if !list && !plain {
            return Err(Error::not_supported(line, "`&mut` on this is"));
        }
        if !place.data_mutable {
            return Err(place.not_mutable(line));
        }
        if how == Some(true) {
            return Ok(place.ty);
        }
        Ok(self.types.con(Head::RefMut, vec![place.ty]))
    }

    /// `2..`, `..3`, `..=3` and `..` kept as values: `RangeFrom<T>`, `RangeTo<T>` and `RangeFull` (spec issue 95).
    fn open_range_expr(&mut self, expr: &mut Expr, line: usize, expect: Option<Ty>) -> Result<Ty> {
        let ExprKind::OpenRange { from, to, .. } = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        let wanted = expect.and_then(|ty| match self.types.parts(ty) {
            Some((Head::RangeFrom | Head::RangeTo, parts)) => Some(parts[0]),
            _ => None,
        });
        let Some(end) = from.as_mut().or(to.as_mut()) else {
            return Ok(self.types.con(Head::RangeFull, vec![]));
        };
        let ty = self.expr(end, wanted)?;
        let ty = self.open_number(end, ty);
        if self.kind(ty) != K::Int && self.kind(ty) != K::StrPos {
            let message = format!("a range is made of whole numbers, but this is {}", self.types.describe(ty));
            return Err(Error::new(line, "type-mismatch", message));
        }
        let head = if from.is_some() { Head::RangeFrom } else { Head::RangeTo };
        Ok(self.types.con(head, vec![ty]))
    }

    fn unary_expr(&mut self, expr: &mut Expr, line: usize, expect: Option<Ty>) -> Result<Ty> {
        let ExprKind::Unary(op, inner) = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        self.place_ok = *op == UnOp::Borrow;
        // `&[...]` where `&[ascii]` is expected: the items must see that.
        let inner_expect = match (*op, expect.and_then(|ty| self.types.parts(ty))) {
            (UnOp::Borrow, Some((Head::Ref, parts))) => Some(parts[0]),
            _ => None,
        };
        let mut ty = self.expr(inner, inner_expect)?;
        if matches!(op, UnOp::Neg | UnOp::Not) {
            ty = self.open_number(inner, ty);
        }
        match op {
            UnOp::Neg => {
                if !self.is_number(ty) {
                    let message = format!("`-` is for numbers, but this is {}", self.types.describe(ty));
                    return Err(Error::new(line, "type-mismatch", message));
                }
                self.checks.push(Check::Neg { ty, line });
                Ok(ty)
            }
            UnOp::Not => self.unify(BOOL, ty, line, "`!` is for `bool`"),
            UnOp::Borrow => match self.kind(ty) {
                K::Str | K::RefStr => Ok(REF_STR),
                K::Ascii | K::RefAscii => Ok(REF_ASCII),
                // `&t` of a `t: &mut str` or a `t: &&str`, where a borrowed text goes.
                K::Con(Head::Ref | Head::RefMut) if expect.is_some_and(|want| matches!(self.kind(want), K::RefStr | K::RefAscii)) && self.is_text(self.peel(ty).0) => {
                    Ok(if matches!(self.kind(self.peel(ty).0), K::Ascii | K::RefAscii) { REF_ASCII } else { REF_STR })
                }
                K::Con(Head::Ref) => Ok(ty),
                K::Con(Head::RefMut) => {
                    let inner = self.types.parts(ty).map(|(_, parts)| parts[0]).expect("a borrow has a part");
                    Ok(self.types.con(Head::Ref, vec![inner]))
                }
                K::Con(Head::Range | Head::RangeFrom | Head::RangeTo | Head::RangeFull | Head::Tuple | Head::Optional | Head::Result | Head::Vec | Head::Array(_) | Head::Slice | Head::FixedMap(_) | Head::Struct(_) | Head::Union(_) | Head::Param(_) | Head::Box | Head::AnyClass(_) | Head::AnyTrait(..)) => {
                    Ok(self.types.con(Head::Ref, vec![ty]))
                }
                K::Int | K::Float | K::Bool | K::Char | K::Achar | K::Ordering | K::StrPos | K::OutOfRange | K::NotANumber | K::Utf8Error => Ok(self.types.con(Head::Ref, vec![ty])),
                _ => Err(Error::not_supported(line, "`&` on this is")),
            },
            UnOp::BorrowMut | UnOp::Deref => unreachable!("handled above"),
        }
    }

    fn binary_expr(&mut self, expr: &mut Expr, line: usize) -> Result<Ty> {
        let ExprKind::Binary(op, left, right) = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        let op = *op;
        // `letter == '#'` and `'#' == letter`: the `'#'` is an `achar` when `letter` is one.
        // `==` and `!=` only borrow both sides. Two lazy lists are compared item by item.
        // The orderings only borrow too.
        let borrows = matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge);
        if borrows && !matches!(left.kind, ExprKind::Char(_)) {
            self.place_ok = true;
            self.iter_ok = true;
            let left_ty = self.expr(left, None)?;
            self.place_ok = true;
            self.iter_ok = true;
            let right_ty = self.expr(right, Some(left_ty))?;
            let lazy = |this: &Self, ty: Ty| match this.types.parts(ty) {
                Some((Head::Iter, parts)) => Some(parts[0]),
                _ => None,
            };
            match (lazy(self, left_ty), lazy(self, right_ty)) {
                // `a < b` on two lazy lists: item by item, as in a dictionary (library.md section 1).
                (Some(a), Some(b)) if !matches!(op, BinOp::Eq | BinOp::Ne) => {
                    self.unify(a, b, line, "the items of both lazy lists")?;
                    if !self.can(a, Ask::Ord) {
                        return Err(Error::not_supported(line, &format!("ordering lazy lists of {} is", self.types.describe(a))));
                    }
                    return Ok(BOOL);
                }
                (Some(a), Some(b)) => {
                    self.unify(a, b, line, "the items of both lazy lists")?;
                    if !self.can(a, Ask::Eq) {
                        return Err(Error::not_supported(line, &format!("`==` on lazy lists of {} is", self.types.describe(a))));
                    }
                    return Ok(BOOL);
                }
                (None, None) => {}
                _ => {
                    let message = format!(
                        "both sides of `{}`: {} and {}; a lazy list compares only with a lazy list, as in `text.iter() == text.rev()`",
                        match op { BinOp::Eq => "==", BinOp::Ne => "!=", BinOp::Lt => "<", BinOp::Le => "<=", BinOp::Gt => ">", _ => ">=" },
                        self.types.describe(left_ty),
                        self.types.describe(right_ty)
                    );
                    return Err(Error::new(line, "type-mismatch", message));
                }
            }
            let (left_ty, right_ty) = (self.value_of(left_ty), self.value_of(right_ty));
            let (left_ty, right_ty) = self.compared_values(left, left_ty, right, right_ty);
            return self.binary(op, left_ty, right_ty, right, line);
        }
        let (left_ty, right_ty) = if matches!(left.kind, ExprKind::Char(_)) {
            self.place_ok = borrows;
            let right_ty = self.expr(right, None)?;
            self.place_ok = borrows;
            (self.expr(left, Some(right_ty))?, right_ty)
        } else {
            self.place_ok = borrows;
            let left_ty = self.expr(left, None)?;
            self.place_ok = borrows;
            // `b != 0 && a % b == 0` and `b == 0 || a % b == 0`: on the right, `b` is not 0 (section 8).
            let right_ty = if matches!(op, BinOp::And | BinOp::Or) {
                let cond: &Expr = left;
                self.with_nonzero(cond, op == BinOp::And, |this| this.expr(right, Some(left_ty)))?
            } else {
                self.expr(right, Some(left_ty))?
            };
            (left_ty, right_ty)
        };
        // On a borrow, `a + b` and `a == b` are always the values.
        let (left_ty, right_ty) = (self.value_of(left_ty), self.value_of(right_ty));
        self.binary(op, left_ty, right_ty, right, line)
    }

    /// `(a, b) = (b, a)`: each place gets its value (library.md section 7).
    fn assign_tuple_expr(&mut self, expr: &mut Expr, line: usize) -> Result<Ty> {
        let ExprKind::Assign { op: None, target, value } = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        let ExprKind::Tuple(items) = &target.kind else { unreachable!("a tuple") };
        let all_items = items.iter().all(|item| matches!(item.kind, ExprKind::Index(..)));
        let ty = self.places_of(target, line)?;
        // Two items of a list that cannot be copied: `swap!` does it (spec issue 63).
        let found = self.expr(value, Some(ty)).map_err(|mut error| {
            if error.code == "needs-borrow" && all_items {
                error.message.push_str("; to swap two items of a list, write `v.swap(i, j)`, or `v.swap!(i, j)` to panic on a bad position");
            }
            error
        })?;
        self.unify(ty, found, value.line, "the new values")?;
        Ok(VOID)
    }

    /// The type of the left side of `=`, where a tuple of places may stand in a tuple of places.
    fn places_of(&mut self, target: &mut Expr, line: usize) -> Result<Ty> {
        target.ty = if let ExprKind::Tuple(items) = &mut target.kind {
            let types = items.iter_mut().map(|item| self.places_of(item, line)).collect::<Result<Vec<Ty>>>()?;
            self.tuple_of(types, line)?
        } else {
            let var = self.place(target, line)?;
            let whole = matches!(target.kind, ExprKind::Name(_));
            if !(if whole { var.own_mutable } else { var.data_mutable }) {
                return Err(var.not_mutable(line));
            }
            var.ty
        };
        Ok(target.ty)
    }

    fn call_field_expr(&mut self, expr: &mut Expr, line: usize) -> Result<Ty> {
        let ExprKind::CallField { field, marked, args } = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        self.place_ok = true;
        let ty = self.expr(field, None)?;
        let what = if matches!(field.kind, ExprKind::Dot(..) | ExprKind::Field(..)) { "this field" } else { "this" };
        let Some((Head::Fn { panics, mutable, .. }, mut params)) = self.types.parts(self.peel(ty).0) else {
            return Err(Error::new(line, "type-mismatch", format!("{what} is {}, not a function", self.types.describe(ty))));
        };
        if mutable && what == "this" {
            return Err(Error::not_supported(line, "calling a `mut fn` that has no name; put it in a `mut` variable first; this is"));
        }
        if mutable {
            // Calling it changes what it holds, so the object around it must be one that can change.
            let place = self.place(&mut field.clone(), line)?;
            if !place.data_mutable {
                return Err(place.not_mutable(line));
            }
        }
        if args.iter().any(|arg| arg.name.is_some()) {
            return Err(Error::not_supported(line, "named arguments are"));
        }
        let ret = params.pop().expect("a function type has a result");
        if args.len() != params.len() {
            return Err(Error::new(line, "wrong-argument-count", format!("this function takes {}, but got {}", params.len(), args.len())));
        }
        for (arg, param) in args.iter_mut().zip(params) {
            self.argument(&mut arg.value, methods::Want::Exactly(param), "this call")?;
        }
        if panics && !*marked {
            let how = if what == "this" { "put it in a variable `f` and write `f!(..)`" } else { "call it with `!`" };
            return Err(Error::new(line, "missing-mark", format!("{what} holds a `fn!`, so it can panic: {how}")));
        }
        if panics {
            self.note_panic(line, "it calls a stored `fn!`");
        }
        Ok(ret)
    }

    fn assign_expr(&mut self, expr: &mut Expr, line: usize) -> Result<Ty> {
        let ExprKind::Assign { op, target, value } = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        self.letter_ok = op.is_none() && matches!(target.kind, ExprKind::Index(..));
        let var = self.place(target, line)?;
        // `a += 1` on an `&mut` changes what it points to; `a = b` points it somewhere else.
        let (peeled, how) = self.peel(var.ty);
        let through = op.is_some() && how == Some(true);
        let whole = matches!(target.kind, ExprKind::Name(_)) && !through;
        if !(if whole { var.own_mutable } else { var.data_mutable }) {
            return Err(var.not_mutable(line));
        }
        let ty = if through { peeled } else { var.ty };
        let mut found = self.expr(value, Some(ty))?;
        if op.is_none() && self.copy_borrow(value, ty) {
            found = value.ty;
        }
        let found = if op.is_some() { self.value_of(found) } else { found };
        match op {
            None => {
                self.unify(ty, found, value.line, "the new value")?;
                self.new_loop(target, value)?;
            }
            Some(op) => {
                let op = *op;
                self.binary(op, ty, found, value, line)?;
            }
        }
        Ok(VOID)
    }

    fn cast_expr(&mut self, expr: &mut Expr, line: usize) -> Result<Ty> {
        let ExprKind::Cast(inner, name) = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        // `&boss as &any Entity`: going up always works (section 5, "Going up and down").
        if name.borrowed || !name.args.is_empty() {
            let to = self.resolve_type(name)?;
            if self.any_behind(to) {
                let from = self.expr(inner, None)?;
                if self.types.describe(from) != self.types.describe(to) && !self.any_up(inner, to) {
                    let message = format!("{} does not go up to `{}`; `as` never fails, and it goes only to a parent or a trait (section 5, \"Going up and down\")", self.types.describe(from), self.types.type_text(to));
                    return Err(Error::new(line, "no-method", message));
                }
                let value = std::mem::replace(&mut **inner, Expr::new(ExprKind::Unit, line));
                expr.kind = value.kind;
                return Ok(to);
            }
        }
        // `x as str` is the text that `print` shows, for everything that can be shown (section 5). It only looks at `x`.
        self.place_ok = matches!(name.name.as_str(), "str" | "ascii") && !name.borrowed;
        let from = self.expr(inner, None)?;
        // `v as f64` on a type argument with `impl As<f64>` (step GB3).
        if let Some((owner, target)) = self.bound_target(from, name, false, line)? {
            let value = std::mem::replace(&mut **inner, Expr::new(ExprKind::Unit, line));
            let (kind, ty) = self.bound_conversion(value, from, owner, target, false, line);
            expr.kind = kind;
            return Ok(ty);
        }
        if name.name == "str" && !name.borrowed {
            let from = self.open_number(inner, from);
            self.shown(from, line)?;
            return Ok(STR);
        }
        // `x as ascii` is the text of `af"{x}"`.
        if name.name == "ascii" && !name.borrowed {
            let from = self.open_number(inner, from);
            if !self.ascii_showable(from) {
                let message = format!("{} has no `as<ascii>`, because it may hold other letters; turn text into ascii with `to.ascii()`", self.types.describe(from));
                return Err(Error::new(line, "type-mismatch", message));
            }
            self.shown(from, line)?;
            let value = std::mem::replace(&mut **inner, Expr::new(ExprKind::Unit, line));
            expr.kind = ExprKind::AFStr(vec![FPart::Code(Box::new(value))]);
            return Ok(ASCII);
        }
        // `fixed as Map<K, V>` always works (section 9).
        if let Some((Head::FixedMap(_), parts)) = self.types.parts(self.peel(from).0) {
            let to = self.resolve_type(name)?;
            // A class of keys and values that wrote `fn [:]` is built from the pairs (the writer calls it).
            let class_map = matches!(self.types.parts(to), Some((Head::Struct(id), p)) if p.len() == 2 && self.fns.contains_key(&format!("{}.op_pairs", self.types.structs[id].name)));
            let wanted = match self.types.parts(to) {
                Some((Head::Struct(_), wanted)) if class_map => wanted,
                _ => return Err(Error::not_supported(line, "`as` from a fixed map to a type that is not a class of keys and values with a `fn [:]` is")),
            };
            if !(self.kind(wanted[0]) == K::Str && self.kind(parts[0]) == K::RefStr) {
                self.unify(wanted[0], parts[0], line, "the keys")?;
            }
            self.unify(wanted[1], parts[1], line, "the values")?;
            return Ok(to);
        }
        // `array as Vec<T>` always works (section 9): the items move into a list.
        if let Some((Head::Array(_), parts)) = self.types.parts(from) {
            let to = self.resolve_type(name)?;
            let Some((Head::Vec, wanted)) = self.types.parts(to) else {
                return Err(Error::not_supported(line, "`as` from an array to anything but a `Vec` is"));
            };
            self.unify(wanted[0], parts[0], line, "the items")?;
            return Ok(to);
        }
        let from = self.open_number(inner, from);
        let Ty::Prim(to) = self.resolve_type(name)? else {
            return Err(Error::not_supported(line, "`as` to this type is"));
        };
        // `facing as i32`: the number of an `enum` case (section 7).
        if let Some(id) = self.union_of(from) {
            if !self.types.unions[id].is_enum || !to.is_int() {
                let message = format!("only an `enum` turns into a whole number with `as`, and `{}` is not one", self.types.unions[id].name);
                return Err(Error::new(line, "type-mismatch", message));
            }
            return Ok(Ty::Prim(to));
        }
        if !(to.is_int() || to.is_float()) && matches!(self.kind(from), K::Int | K::Float) {
            let message = format!("`as` gives no `{0}` from a number, because not every number is one; `cast<{0}>(x)` gives a `Result`", name.name);
            return Err(Error::new(line, "type-mismatch", message));
        }
        if !(to.is_int() || to.is_float()) {
            return Err(Error::not_supported(line, &format!("`as {}` on this is", name.name)));
        }
        // `as` works between all number types, as in Rust, and may wrap or cut off (section 2).
        // `true as i32` is 1, and `'a' as i32` is the number of the letter.
        match self.kind(from) {
            _ if self.number_of(from).is_some() => {}
            K::Bool | K::Char | K::Achar if to.is_int() => {}
            K::Void | K::Never => {
                return Err(Error::new(line, "type-mismatch", "this has no value to turn into a number"));
            }
            _ => return Err(Error::not_supported(line, "turning this into a number with `as` is")),
        }
        Ok(Ty::Prim(to))
    }

    fn range_expr(&mut self, expr: &mut Expr, line: usize, expect: Option<Ty>, iter_ok: bool) -> Result<Ty> {
        let ExprKind::Range { from, to, .. } = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        // A range that is kept (in a variable, a field, a parameter) is a `Range<T>` (spec issue 95).
        let kept = !iter_ok;
        let wanted = expect.and_then(|ty| match self.types.parts(ty) {
            Some((Head::Range, parts)) => Some(parts[0]),
            _ => None,
        });
        let from_ty = self.expr(from, wanted)?;
        let from_ty = self.open_number(from, from_ty);
        let to_ty = self.expr(to, Some(from_ty))?;
        let to_ty = self.open_number(to, to_ty);
        let ty = self.unify(from_ty, to_ty, to.line, "both ends of the range")?;
        // `t.remove.range(a..b)`: two positions of a text are a range too, but nothing loops over it.
        // A place may ask for a range of decimals: `rng.float(0.0..1.0)`.
        if self.kind(ty) != K::Int && !(kept && (self.kind(ty) == K::StrPos || self.kind(ty) == K::Float && wanted.is_some())) {
            let message = format!("a range is made of whole numbers, but this is {}", self.types.describe(ty));
            return Err(Error::new(line, "type-mismatch", message));
        }
        if kept {
            return Ok(self.types.con(Head::Range, vec![ty]));
        }
        Ok(self.types.con(Head::Iter, vec![ty]))
    }

    /// `cast!<T>(x)` is `cast<T>(x).unwrap!()`.
    fn open_cast(&mut self, expr: &mut Expr) {
        let ExprKind::CheckedCast { marked, .. } = &mut expr.kind else { unreachable!("the caller looked at it") };
        *marked = false;
        self.note_panic(expr.line, "`cast!` panics when `cast` gives no good value");
        let cast = Box::new(std::mem::replace(expr, Expr::new(ExprKind::Unit, expr.line)));
        expr.kind = ExprKind::Method { target: cast, path: vec!["unwrap".to_string()], marked: true, args: Vec::new(), opens: false };
    }

    fn checked_cast_expr(&mut self, expr: &mut Expr, line: usize) -> Result<Ty> {
        let ExprKind::CheckedCast { value, to, marked } = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        let marked = *marked;
        // On a type argument the bound says what a `cast` gives, so `cast!` opens that.
        if marked && self.peek_type(value).is_some_and(|ty| matches!(self.types.parts(self.peel(ty).0), Some((Head::Param(_), _)))) {
            self.open_cast(expr);
            return self.expr(expr, None);
        }
        // `cast` only looks at a text, a number is copied out of a borrow, and a list moves into an array.
        let text = |this: &Self, ty: Ty| matches!(this.kind(this.peel(ty).0), K::Str | K::RefStr | K::Ascii | K::RefAscii);
        let looks = match self.peek_type(value) {
            Some(ty) => text(self, ty),
            // `m["a"].cast<i32>()`: the type of anything but a name is found on a copy.
            None => {
                let snapshot = self.snapshot();
                self.place_ok = true;
                let found = self.expr(&mut value.clone(), None).is_ok_and(|ty| text(self, ty));
                self.restore(snapshot);
                found
            }
        };
        self.place_ok = looks;
        let from = self.expr(value, None)?;
        // `v.cast<Port>()` on a type argument with `impl Cast<Port>` (step GB3).
        if let Some((owner, target)) = self.bound_target(from, to, true, line)? {
            let value = std::mem::replace(&mut **value, Expr::new(ExprKind::Unit, line));
            let (kind, ty) = self.bound_conversion(value, from, owner, target, true, line);
            expr.kind = kind;
            return Ok(ty);
        }
        // `cast<&OutOfRange>(&e)` on an `any` of a trait goes down (step Ab).
        if to.borrowed && matches!(self.types.parts(self.peel(from).0), Some((Head::AnyTrait(..) | Head::Box, _))) {
            if marked {
                self.open_cast(expr);
                return self.expr(expr, None);
            }
            let to = to.clone();
            let (class, root, how, bound) = self.down_type(&to, from, line)?;
            let value = std::mem::replace(value, Box::new(Expr::new(ExprKind::Unit, line)));
            expr.kind = ExprKind::DownCast { value, class, root, how };
            return Ok(self.types.con(Head::Optional, vec![bound]));
        }
        let from = self.open_number(value, from);
        let target = self.resolve_type(to)?;
        // `1.cast<Direction>()`: the case with that number, or `None` (section 7).
        if let Some(id) = self.union_of(target) {
            if !self.types.unions[id].is_enum || self.kind(from) != K::Int {
                let message = format!("`cast<{}>` takes the whole number of an `enum` case", self.types.unions[id].name);
                return Err(Error::new(line, "type-mismatch", message));
            }
            if marked {
                self.note_panic(line, "`cast!` panics when no case has that number");
                return Ok(target);
            }
            return Ok(self.types.con(Head::Optional, vec![target]));
        }
        // `cast<str>(bytes)`: Rust's `from_utf8`. A `Result` with the position of the first bad byte (spec issue 112).
        if target == STR {
            let inner = self.peel(from).0;
            let bytes = matches!(self.types.parts(inner), Some((Head::Vec | Head::Slice | Head::Array(_), parts)) if parts[0] == Ty::Prim(Prim::U8));
            if bytes {
                if marked {
                    self.note_panic(line, "`cast!` panics when the bytes are not good UTF-8");
                    return Ok(STR);
                }
                return Ok(self.types.con(Head::Result, vec![STR, Ty::Prim(Prim::Utf8Error)]));
            }
        }
        // `cast<[i32; 3]>(scores)`: an array, when the list has exactly that many items (section 9).
        if let Some((Head::Array(_), wanted)) = self.types.parts(target) {
            let (list, borrow) = self.peel(from);
            let Some((Head::Vec | Head::Slice, parts)) = self.types.parts(list) else {
                let message = format!("`cast` to an array takes a list, whose size is known only when the program runs, and this is {}", self.types.describe(from));
                return Err(Error::new(line, "type-mismatch", message));
            };
            self.unify(wanted[0], parts[0], line, "the items")?;
            let lent = borrow.is_some() || matches!(self.types.parts(list), Some((Head::Slice, _)));
            if lent && !self.types.copyable(parts[0]) {
                let message = format!("the items move into the array, and {} cannot be copied out of a borrow; give the list away, or cast a `clone()` of it", self.types.describe(parts[0]));
                return Err(Error::new(line, "type-mismatch", message));
            }
            if marked {
                self.note_panic(line, "`cast!` panics when the list has another number of items");
                return Ok(target);
            }
            return Ok(self.types.con(Head::Optional, vec![target]));
        }
        let Ty::Prim(to) = target else {
            return Err(Error::not_supported(line, "`cast` to this type is"));
        };
        // Text to number is a cast too (section 5).
        // A borrow of a text from a generic `&V` with `V = str` counts too.
        if (to.is_int() || to.is_float()) && matches!(self.kind(self.peel(from).0), K::Str | K::RefStr | K::Ascii | K::RefAscii) {
            if marked {
                self.note_panic(line, "`cast!` panics when the text is not a number that fits");
                return Ok(Ty::Prim(to));
            }
            return Ok(self.types.con(Head::Result, vec![Ty::Prim(to), Ty::Prim(Prim::NotANumber)]));
        }
        // `cast<char>(97)`: a whole number to a letter (library.md section 5).
        if matches!(to, Prim::Char | Prim::Achar) && self.is_number(from) && !matches!(self.kind(from), K::Float) {
            if marked {
                self.note_panic(line, "`cast!` panics when the number is not a letter");
                return Ok(target);
            }
            return Ok(self.types.con(Head::Result, vec![target, Ty::Prim(Prim::OutOfRange)]));
        }
        // `cast<ascii>(text)` is `text.to.ascii()` (section 10).
        if to == Prim::Ascii && matches!(self.kind(self.peel(from).0), K::Str | K::RefStr) {
            if marked {
                self.note_panic(line, "`cast!` panics when the text is not ascii");
                return Ok(ASCII);
            }
            return Ok(self.types.con(Head::Optional, vec![ASCII]));
        }
        if !(to.is_int() || to.is_float()) || !self.is_number(from) {
            return Err(Error::not_supported(line, "`cast` between these types (it works between numbers, and from text to a number) is"));
        }
        // `cast` where nothing can go wrong is an error; it needs the final type of the value.
        self.checks.push(Check::Cast { from, to, line });
        if marked {
            self.note_panic(line, "`cast!` panics when the number does not fit");
            return Ok(Ty::Prim(to));
        }
        Ok(self.types.con(Head::Result, vec![Ty::Prim(to), Ty::Prim(Prim::OutOfRange)]))
    }

    fn call_expr(&mut self, expr: &mut Expr, line: usize, expect: Option<Ty>, given_types: Option<Vec<Ty>>, given_owner: Vec<(usize, Ty)>) -> Result<Ty> {
        let ExprKind::Call { name, marked, args, opens, fills } = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        if name == "print" || name == "print.error" {
            let error = name == "print.error";
            let ty = self.print(*marked, args, line, error)?;
            return if !error && args.iter().any(|arg| arg.name.as_deref() == Some("to")) { self.print_to(expr, line) } else { Ok(ty) };
        }
        // A function of the program with this name wins, also one in the `cat` around the call (section 4).
        let nearest = self.full_of(name);
        let own = self.fns.contains_key(&nearest) || self.versions.contains_key(&nearest);
        // `Box(x)` (step A).
        if name == "Box" && !own && self.struct_named("Box").is_none() {
            return self.box_call(*marked, args, expect, line);
        }
        if name == "assert" && !own {
            return self.assert(*marked, args, line);
        }
        // The nearest function with this name (section 4, "Finding a name"). Once found, the name is
        // kept as `glob.` and the full path, so that checking the call again finds the same one.
        let absolute = name.starts_with("glob.");
        let mut full = self.full_of(name);
        // `grow(1)` calls the default member `grow.grow` (section 4, rule 1).
        if self.cats.contains_key(&full) {
            // A `cat` with no such member cannot be called, so a function further out is meant: `replace(place, value)`
            // inside a class that has a `cat replace`.
            if let Some(outer) = (!absolute).then(|| self.function_past(name, &full)).flatten() {
                full = outer;
            }
        }
        if self.cats.contains_key(&full) {
            full = self.default_member(&full, line)?;
        }
        let user = self.versions.contains_key(&full) || self.fns.contains_key(&full);
        // `Regex("...")`: the pattern is known while compiling and it is a good one (section 10). The compiler checks
        // it here, because it cannot run the C* engine. The call itself is the call of the class of std.
        if self.pattern_fns.contains(&full) && !*marked {
            self.regex_pattern(args, line)?;
        }
        if !user {
            if self.poisoned_fn(name) {
                return Err(Error::poisoned(line));
            }
            return Err(self.no_value(name, true, line));
        }
        *name = format!("glob.{full}");
        let slot = name;
        let name = &full;
        // With several versions, the one that the arguments fit (section 3, "Overloading").
        let (key, checked) = self.pick_version(name, *marked, args, line)?;
        let sig = self.fns[&key].clone();
        // As in Rust: `drop` runs when the owner goes away, so a call would run it twice.
        if name.ends_with(".drop") && self.types.tree.ops.iter().any(|ops| ops.drop_key.as_ref() == Some(&key)) {
            return Err(Error::new(line, "drop-called", "`drop` runs by itself when the owner goes away, so calling it would run it twice; `drop(x)` ends `x` early"));
        }
        if let Some(twin) = self.leaves_out(&key, &sig, args, line)? {
            *slot = format!("glob.{twin}");
            return self.expr(expr, expect);
        }
        // The arguments that are `const`: their place and their type.
        let const_args = self.const_places(&sig.names, &sig.generics);
        // A generic function: its type arguments are filled at this call (section 6).
        let mut given_all = Vec::new();
        if let Some(types) = given_types {
            let wanted = sig.asks.len();
            let Some(found) = self.given_places(&sig, &types) else {
                let message = format!("`{name}` takes {wanted} type argument{}, but got {}", if wanted == 1 { "" } else { "s" }, types.len());
                return Err(Error::new(line, "wrong-argument-count", message));
            };
            self.given_kinds(&sig, &found, line)?;
            given_all = sig.generics.iter().map(|id| sig.asks.iter().position(|ask| ask == id).and_then(|at| found[at])).collect();
            self.given_types = Some(types);
        }
        if !given_owner.is_empty() {
            if given_all.is_empty() {
                given_all = vec![None; sig.generics.len()];
            }
            for (slot, id) in given_all.iter_mut().zip(&sig.generics) {
                *slot = slot.or_else(|| given_owner.iter().find(|(param, _)| param == id).map(|(_, ty)| *ty));
            }
            self.given_owner = given_owner;
        }
        let sig = self.instantiate(sig, line);
        *fills = std::mem::take(&mut self.last_fills);
        self.mark_fill(&key, &sig);
        // `Boss.hit(&mut b, 5)`: a function that takes `self` is called with a caller, `b.hit(5)`.
        if sig.names.first().is_some_and(|first| first == "self") && !key.rsplit('.').skip(1).any(|owner| self.native_types.contains_key(owner)) && !args.iter().any(|arg| arg.name.as_deref() == Some("self")) {
            let short = name.rsplit('.').next().unwrap_or(name);
            let message = format!("`{name}` takes `self`, so it needs a caller: write `x.{short}(...)`");
            return Err(Error::new(line, "needs-caller", message));
        }
        // `f!(x)` on a function without the mark that gives an `Option` or a `Result` opens it.
        let good = self.good_of(sig.ret);
        if *marked && !sig.panics && good.is_none() {
            let message = format!("`{name}` cannot panic, so call it as `{name}(...)`");
            return Err(Error::new(line, "wrong-mark", message));
        }
        *opens = *marked && !sig.panics;
        if *opens && !(crate::native::sure_range(sig_name(&key)) && args.iter().any(|arg| full_range(&arg.value))) {
            self.note_panic(line, &format!("`{name}!` panics when there is no good value"));
        }
        if !*marked && sig.panics {
            let message = format!("`{name}` can panic, write `{name}!(...)`");
            return Err(Error::new(line, "missing-mark", message));
        }
        if sig.panics {
            let why = match name.rsplit_once('.').map(|(class, last)| (class, ops::op_symbol(last))) {
                Some((class, symbol)) if symbol != "?" => format!("`{symbol}` of `{class}` can panic"),
                _ => format!("it calls `{name}!`"),
            };
            self.note_panic(line, &why);
        }
        // `var c: Cmp<i32> = Cmp.by(fn(a, b) => a < b)`: what the call must give is known before its arguments are
        // checked, so a lambda sees its argument types. Only when both are the same kind of type.
        self.known_result(sig.ret, expect, line);
        let mut checked = checked;
        if let Some((gathered, kept)) = self.gather(name, &sig, args, &checked, line)? {
            (*args, checked) = (gathered, kept);
        }
        let slots = Self::fill_arguments(name, &sig, args, line)?;
        // `roll(6)` for `fn roll(const sides: i32)`: those arguments must be known while compiling.
        let said: Vec<usize> = const_args.iter().map(|(_, _, place)| *place).collect();
        self.const_arguments(const_args, &sig.names, &slots, args, fills, line)?;
        self.same_argument_type(&sig, &slots, args);
        // `pick(&[1])` when only `pick!` takes a list: the other mark is a different function (issue 50).
        let both_marks = self.versions.get(name).is_some_and(|keys| keys.iter().any(|key| self.fns[key].panics != *marked));
        self.check_arguments(&sig, &slots, args, &checked).map_err(|error| {
            if both_marks && error.code == "type-mismatch" {
                let mark = if *marked { "!" } else { "" };
                let message = format!("no version of `{name}{mark}` takes these arguments ({}); the other mark is a different function", error.message);
                Error::new(error.line, "no-match", message)
            } else {
                error
            }
        })?;
        // A line that reads a file while compiling (`file!(v_p)` in its row).
        if let Some(at) = crate::native::reads_file(&key).filter(|_| crate::mode::std_line(sig.line)).and_then(|asked| sig.names.iter().position(|name| name == asked)) {
            if let Some(at) = slots.iter().position(|slot| *slot == at) {
                self.file_argument(name, &mut args[at].value)?;
            }
        }
        *slot = format!("glob.{key}");
        self.memo_call(slot, args, &slots, line)?;
        self.given_all = given_all;
        let ret = self.types.with_consts(if *opens { good.expect("checked above") } else { sig.ret });
        if let Some(open) = self.types.open_const(ret) {
            return Err(Error::new(line, "type-unknown", format!("nothing here says what the `const` argument `{open}` is; give the type of the value, as in `var x: {} = ..`", self.types.type_text(ret))));
        }
        // The result does not say it, but the function still needs its `n`.
        for (_, fill) in fills.clone().into_iter().enumerate().filter(|(place, _)| !said.contains(place)) {
            let fill = self.types.with_consts(fill);
            if let Some(open) = self.types.open_const(fill) {
                return Err(Error::new(line, "type-unknown", format!("nothing here says what the `const` argument `{open}` is; it takes its number from an array that is passed, or from the class, as in `Name<3>.make()`")));
            }
        }
        Ok(ret)
    }

    fn call_value_expr(&mut self, expr: &mut Expr, line: usize) -> Result<Ty> {
        let ExprKind::CallValue { name, marked, args, opens } = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        let (local, depth) = self.lookup_depth(name).expect("made only for variables");
        self.listed(name, depth, line)?;
        let Some((Head::Fn { panics, mutable, .. }, mut params)) = self.types.parts(self.peel(local.ty).0) else {
            unreachable!("made only for function values")
        };
        let ret = params.pop().expect("a function type has a result");
        let good = self.good_of(ret);
        if panics && !*marked {
            let message = format!("`{name}` is a `fn!`, so it can panic: write `{name}!(...)`");
            return Err(Error::new(line, "missing-mark", message));
        }
        if *marked && !panics && good.is_none() {
            let message = format!("`{name}` cannot panic, so call it as `{name}(...)`");
            return Err(Error::new(line, "wrong-mark", message));
        }
        *opens = *marked && !panics;
        if *opens {
            self.note_panic(line, &format!("`{name}!` panics when there is no good value"));
        }
        if panics {
            let why = format!("it calls the `fn!` value `{name}`");
            if self.param_ids.contains(&local.id) { self.note_arg_panic(line, &why) } else { self.note_panic(line, &why) }
        }
        if mutable {
            self.changes_outside(name, depth, true, line)?;
            // An argument is lent, as an `&mut` is. A variable has the function itself, and the call changes what it holds.
            match self.peel(local.ty).1 {
                None if !local.mutable && !local.argument => {
                    let message = format!("`{name}` holds a `mut fn`, and a call changes what that holds; write `mut {name}` where it is made");
                    return Err(Error::new(line, "not-mutable", message));
                }
                Some(false) => {
                    let message = format!("`{name}` is a shared borrow `&` of a `mut fn`, so it cannot be called; borrow with `&mut` instead");
                    return Err(Error::new(line, "not-mutable", message));
                }
                _ => {}
            }
        }
        if args.iter().any(|arg| arg.name.is_some()) {
            return Err(Error::not_supported(line, "named arguments are"));
        }
        if args.len() != params.len() {
            let message = format!("`{name}` takes {}, but got {}", params.len(), args.len());
            return Err(Error::new(line, "wrong-argument-count", message));
        }
        for (arg, param) in args.iter_mut().zip(&params) {
            let mut found = self.expr(&mut arg.value, Some(*param))?;
            if self.copy_borrow(&mut arg.value, *param) {
                found = arg.value.ty;
            }
            self.unify(*param, found, arg.value.line, "this argument")?;
        }
        Ok(if *opens { good.expect("checked above") } else { ret })
    }

    fn struct_lit_expr(&mut self, expr: &mut Expr, line: usize, expect: Option<Ty>) -> Result<Ty> {
        let ExprKind::StructLit { name, fields, id, spread, own: whole } = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        let in_spread = std::mem::take(&mut self.spread_base);
        // An object that a constant holds: the helper program made it by the rules (`helper::MADE`).
        let made = name.strip_prefix(crate::helper::MADE).map(|class| self.struct_ids.get(class).copied());
        let Some(found) = made.unwrap_or_else(|| self.struct_named(name)) else {
            let message = format!("there is no `struct` called `{name}`");
            return Err(Error::new(line, "unknown-name", message));
        };
        *id = found;
        // An unfinished class is built only to be spread into a child (section 5, "Unfinished classes").
        if !in_spread && made.is_none() {
            self.unfinished_check(found, line)?;
        }
        let mut info = self.types.structs[found].clone();
        // `Pair(1, f"x")`: each type argument is filled from the fields and the use (step Gb).
        let filled = self.fresh_args(&info.params, line);
        let own = self.types.con(Head::Struct(found), filled);
        *whole = own;
        if let Some(wanted) = expect.filter(|wanted| self.types.parts(*wanted).is_some_and(|(head, _)| head == Head::Struct(found))) {
            self.unify(wanted, own, line, "the value")?;
        }
        // `Matrix { cells: [[a, b], [c, d]] }`: a `const` argument of the class takes its number from the arrays
        // that fill the fields (step N6). Inside a generic body the arguments are names, so this stays out.
        let mut size_slots: Vec<(usize, usize)> = Vec::new();
        let mut for_fields = self.types.parts(own).map(|(_, parts)| parts).unwrap_or_default();
        if self.type_params.iter().all(|map| map.is_empty()) && expect.is_none_or(|wanted| !self.types.parts(wanted).is_some_and(|(head, _)| head == Head::Struct(found))) {
            for (slot, id) in info.params.iter().enumerate() {
                if self.types.params[*id].const_ty.is_some() {
                    let mut copy = self.types.params[*id].clone();
                    copy.call_copy = true;
                    self.types.params.push(copy);
                    let at = self.types.params.len() - 1;
                    for_fields[slot] = self.types.con(Head::Param(at), Vec::new());
                    size_slots.push((slot, at));
                }
            }
        }
        // A child is filled with its parents' fields too (step I).
        let mut flat: Vec<classes::FlatField> = if self.parent_of(found).is_some() {
            self.flat_fields(found)
        } else {
            info.fields.iter().enumerate().map(|(index, (name, ty))| classes::FlatField { name: name.clone(), ty: *ty, owner: found, index }).collect()
        };
        // The fields name the type arguments of the class: they are the ones of this object. They are filled in once, as
        // `Pair<B, A>` inside `Pair<A, B>` gives the same names another meaning.
        let given: HashMap<usize, Ty> = info.params.iter().copied().zip(for_fields.iter().copied()).collect();
        for field in flat.iter_mut() {
            field.ty = self.types.subst(field.ty, &given);
        }
        info.fields = flat.iter().map(|field| (field.name.clone(), field.ty)).collect();
        // `Boss { other..., hp: 30 }`: the fields that are not written come from `other`, which is moved.
        // The object that is spread may be of the class or of a parent (step I).
        let spread_class = match spread {
            Some(base) => {
                self.spread_base = true;
                let ty = self.expr(base, None);
                self.spread_base = false;
                let ty = ty?;
                // An object with a `drop` cannot be spread (section 5, "Cleaning up").
                if let Some((Head::Struct(source), _)) = self.types.parts(ty) {
                    if self.has_drop(source) {
                        let message = format!("`{}` has a `drop`, so an object of it cannot be spread (section 5, \"Cleaning up\")", self.types.structs[source].name);
                        return Err(Error::new(base.line, "has-drop", message));
                    }
                }
                let from = match self.types.parts(ty) {
                    Some((Head::Struct(from), _)) if from != found && self.is_ancestor(from, found) => {
                        // The parent that is spread must have the type arguments that the child gave it (step C6).
                        let levels = self.levels_between(found, from);
                        let expected = self.up_ty(own, levels);
                        self.unify(expected, ty, base.line, "what is spread")?;
                        from
                    }
                    _ => {
                        if self.parent_of(found).is_some() && !matches!(self.types.parts(ty), Some((Head::Struct(from), _)) if from == found) {
                            let message = format!("what is spread must be a `{}` or one of its parents, but this is {}", info.name, self.types.describe(ty));
                            return Err(Error::new(base.line, "type-mismatch", message));
                        }
                        self.unify(own, ty, base.line, "what is spread")?;
                        found
                    }
                };
                self.passed_on(base);
                Some(from)
            }
            None => None,
        };
        // `Boss { ... }` fills every field, so it works only where all of them can be seen (section 5). The
        // fields that come from a spread are handed over whole, so they need not be seen.
        let covered = |this: &Self, field: &classes::FlatField| spread_class.is_some_and(|from| this.is_ancestor(field.owner, from));
        if let Some(field) = flat.iter().find(|field| made.is_none() && !covered(self, field) && !self.fill_visible(field.owner, field.index)) {
            let message = format!("`{} {{ ... }}` fills every field, but `{}` cannot be seen here", info.name, field.name.trim_start_matches('#'));
            return Err(Error::new(line, "not-visible", message));
        }
        let mut seen = HashSet::new();
        for init in fields.iter_mut() {
            // `Wallet { cents: 9 }` fills the stored value of the property `cents` directly (step Pc).
            let hidden = format!("#{}", init.name);
            if !info.fields.iter().any(|(field, _)| *field == init.name) && info.fields.iter().any(|(field, _)| *field == hidden) {
                init.name = hidden;
            }
            let Some(at) = info.fields.iter().position(|(field, _)| *field == init.name) else {
                let message = format!("`{}` has no field `{}`", info.name, init.name);
                return Err(Error::new(init.line, "no-field", message));
            };
            if !seen.insert(at) {
                let message = format!("the field `{}` is given twice", init.name);
                return Err(Error::new(init.line, "name-taken", message));
            }
            let want = self.types.resolved(info.fields[at].1);
            let mut found_ty = self.expr(&mut init.value, Some(want))?;
            if self.copy_borrow(&mut init.value, want) {
                found_ty = init.value.ty;
            }
            found_ty = self.text_for_borrow(&mut init.value, want, found_ty)?;
            self.unify(want, found_ty, init.value.line, &format!("the field `{}`", init.name))?;
            self.passed_on(&init.value);
        }
        // The number that the arrays gave to a `const` argument.
        for (slot, at) in &size_slots {
            if let Some(&number) = self.types.size_binds.get(at) {
                let args = self.types.parts(own).map(|(_, parts)| parts).unwrap_or_default();
                self.unify(args[*slot], number, line, "the size of the arrays")?;
            }
        }
        // A field that is left out comes from the spread, or takes its own value.
        for (at, flat_field) in flat.iter().enumerate() {
            let field = &flat_field.name;
            if seen.contains(&at) || spread_class.is_some_and(|from| self.is_ancestor(flat_field.owner, from)) {
                continue;
            }
            match &self.flat_default(flat_field) {
                Some(value) => {
                    // It was checked inside the class, so it says `T`. Here that is a type.
                    let mut value = value.clone();
                    value.walk_mut(&mut |part| {
                        part.ty = self.types.subst(part.ty, &given);
                        true
                    });
                    fields.push(FieldInit { name: field.clone(), value, line })
                }
                // The stored value of a property left out takes `default()`, as `=> default` does (step Pc).
                None if field.starts_with('#') && self.type_default(flat_field.ty) => {
                    let mut value = Expr::new(ExprKind::DefaultOf, line);
                    self.expr(&mut value, Some(flat_field.ty))?;
                    fields.push(FieldInit { name: field.clone(), value, line });
                }
                None if self.default_failed(flat_field) => return Err(self.no_start(flat_field, line)),
                None => {
                    let message = format!("`{}` needs the field `{field}`, which has no value of its own", info.name);
                    return Err(Error::new(line, "missing-field", message));
                }
            }
        }
        Ok(own)
    }

    fn lambda_expr(&mut self, expr: &mut Expr, line: usize, expect: Option<Ty>) -> Result<Ty> {
        let ExprKind::Lambda { params, captures, panics, mutable, body } = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        let lists = std::mem::take(&mut self.next_lambda_lists);
        let (panics, mutable) = (*panics, *mutable);
        // The list is worked out here, where the lambda is written, and its names belong to the lambda.
        let mut list = HashMap::new();
        if let Some(captures) = captures.as_mut() {
            for capture in captures.iter_mut() {
                // Functions and constants are always there, so listing one is an error (section 3).
                if !capture.named && self.lookup(&capture.name).is_none() && (self.versions.contains_key(&self.full_of(&capture.name)) || self.const_at(&capture.name).is_some()) {
                    let message = format!("`{}` is a function or a constant, which a lambda always has; leave it out of the list", capture.name);
                    return Err(Error::new(capture.line, "bad-list-entry", message));
                }
                let mut copied = false;
                // `&limit` of a number reads the same as a copy, and a borrow and its copy stand in for each other.
                if let (false, ExprKind::Unary(UnOp::Borrow, inner)) = (capture.named, &capture.value.kind) {
                    let plain = self.lookup(&capture.name).is_some_and(|local| self.types.copyable(local.ty) && self.types.parts(local.ty).is_none());
                    if plain {
                        copied = true;
                        capture.value = (**inner).clone();
                    }
                }
                let ty = self.expr(&mut capture.value, None)?;
                if matches!(self.kind(ty), K::Void | K::Never) {
                    return Err(Error::new(capture.line, "type-mismatch", "this has no value to take"));
                }
                // A call keeps the name only when it gives the same type, or the owned version of a borrow.
                if let (false, ExprKind::Method { .. }) = (capture.named, &capture.value.kind) {
                    let root = self.lookup(&capture.name).map(|local| local.ty);
                    let same = root.is_some_and(|root| {
                        let owned = match self.kind(root) {
                            K::RefStr => STR,
                            K::RefAscii => ASCII,
                            _ => self.types.parts(root).filter(|(head, _)| matches!(head, Head::Ref | Head::RefMut)).map_or(root, |(_, parts)| parts[0]),
                        };
                        self.types.type_text(ty) == self.types.type_text(root) || self.types.type_text(ty) == self.types.type_text(owned)
                    });
                    if !same {
                        let message = format!(
                            "`{0}` would become {1} here; give it a new name, as in `var count = {0}...`",
                            capture.name,
                            self.types.describe(ty)
                        );
                        return Err(Error::new(capture.line, "bad-list-entry", message));
                    }
                }
                let local = self.local(ty, capture.mutable);
                if copied {
                    self.copied_names.insert(local.id);
                }
                if list.insert(capture.name.clone(), local).is_some() {
                    let message = format!("`{}` is in the list twice", capture.name);
                    return Err(Error::new(capture.line, "name-taken", message));
                }
                if let Some(param) = params.iter().find(|param| param.name == capture.name) {
                    let message = format!("`{}` is both an argument and in the list; rename one", param.name);
                    return Err(Error::new(param.line, "name-taken", message));
                }
            }
        }
        let starts = self.next_fn_kept.take();
        // A lambda in a kept place must own what it uses (B1), also one in a kept `Iterator<T>`.
        let owned = matches!(expect.and_then(|ty| self.types.parts(ty)), Some((Head::Fn { owned: true, .. }, _))) || self.lazy_owned;
        // With `from .field` it is kept too, and may borrow after all (section 13).
        let lent = matches!(expect.and_then(|ty| self.types.parts(ty)), Some((Head::Fn { lent: true, .. }, _)));
        let sent = matches!(expect.and_then(|ty| self.types.parts(ty)), Some((Head::Fn { sent: true, .. }, _)));
        // The body of a lambda is not part of the lazy list: its own lazy lists are free.
        let outer_lazy_owned = std::mem::replace(&mut self.lazy_owned, false);
        if owned && !lent {
            for capture in captures.iter().flatten() {
                let borrowed = !capture.named && matches!(capture.value.kind, ExprKind::Unary(UnOp::Borrow | UnOp::BorrowMut, _));
                if borrowed || self.has_borrow(capture.value.ty) {
                    let message = format!("this lambda is kept, so it cannot borrow `{}`; take it, as `{}` or `{}.clone()`", capture.name, capture.name, capture.name);
                    return Err(Error::new(capture.line, "not-owned", message));
                }
            }
        }
        let expected = match expect.and_then(|ty| self.types.parts(ty)) {
            Some((Head::Fn { .. }, parts)) if parts.len() == params.len() + 1 => Some(parts),
            Some((Head::Fn { .. }, _)) => {
                let message = format!(
                    "this lambda takes {}, but {} is expected here",
                    params.len(),
                    self.types.describe(expect.expect("there is an expected type"))
                );
                return Err(Error::new(line, "type-mismatch", message));
            }
            _ => None,
        };
        let mut scope = HashMap::new();
        let mut parts = Vec::new();
        for (index, param) in params.iter().enumerate() {
            let declared = match &param.ty {
                Some(name) => Some(self.resolve_type(name)?),
                None => None,
            };
            let ty = match (declared, expected.as_ref().map(|parts| parts[index])) {
                (Some(declared), Some(wanted)) => {
                    self.unify(wanted, declared, param.line, "the type of this argument")?;
                    declared
                }
                (Some(declared), None) => declared,
                (None, Some(wanted)) => wanted,
                (None, None) => {
                    let message = if param.name.starts_with(PATTERN_ARG) {
                        format!("the type of `{}` is not known here; write it, as in `fn((a, b): (i32, i32)) => ...`", param.name)
                    } else {
                        format!("the type of `{0}` is not known here; write it, as in `fn({0}: i32) => ...`", param.name)
                    };
                    return Err(Error::new(param.line, "type-unknown", message));
                }
            };
            let local = Local { argument: true, ..self.local(ty, false) };
            if let Some(grid) = param.inside {
                self.inside.insert(local.id, grid);
            }
            if scope.insert(param.name.clone(), local).is_some() {
                let message = format!("there is already an argument called `{}`", param.name);
                return Err(Error::new(param.line, "name-taken", message));
            }
            parts.push(ty);
        }
        // `fn(a) => fn(b; a) => a + b`: the function that comes back is kept.
        let mut ret_wanted = expected.as_ref().map(|parts| parts[parts.len() - 1]);
        if let (true, Some(ExprKind::Lambda { params, panics, mutable, .. })) = (ret_wanted.is_none_or(|ty| self.types.is_unbound_any(ty)), body.tail.as_deref().map(|tail| &tail.kind)) {
            let parts = (0..=params.len()).map(|_| self.types.new_var(Kind::Any)).collect();
            let made = self.types.con(Head::Fn { panics: *panics, mutable: *mutable, owned: true, lent: false, sent: false }, parts);
            if let Some(open) = ret_wanted {
                self.unify(open, made, line, "the result of this lambda")?;
            }
            ret_wanted = Some(made);
        }
        // `fn(up: bool) => next`: a function of the program with one version, given by its name.
        if let (true, Some(ExprKind::Name(name))) = (ret_wanted.is_none_or(|ty| self.types.is_unbound_any(ty)), body.tail.as_deref().map(|tail| &tail.kind)) {
            let full = self.full_of(name);
            let local = self.lookup(name).is_some() || params.iter().any(|param| param.name == *name) || list.contains_key(name);
            if let (false, Some([key])) = (local, self.versions.get(&full).map(Vec::as_slice)) {
                let sig = &self.fns[key];
                let (count, panics) = (sig.params.len() + 1, sig.panics);
                let parts = (0..count).map(|_| self.types.new_var(Kind::Any)).collect();
                let made = self.types.con(Head::Fn { panics, mutable: false, owned: true, lent: false, sent: false }, parts);
                if let Some(open) = ret_wanted {
                    self.unify(open, made, line, "the result of this lambda")?;
                }
                ret_wanted = Some(made);
            }
        }
        let list_owned = list.values().any(|local: &Local| {
            !self.has_borrow(local.ty) && (self.types.parts(local.ty).is_some() || matches!(self.kind(local.ty), K::Str | K::Ascii))
        });
        let list_base = captures.as_ref().map(|_| self.scopes.len());
        if list_base.is_some() {
            self.scopes.push(list);
        }
        self.scopes.push(scope);
        // The list counts as outside the lambda: changing an entry needs `mut fn`, giving one away needs `&`.
        self.lambdas.push(LambdaCtx { scope_base: self.scopes.len() - 1, mutable, other_panic: None, arg_panic: None, list_base, outside: None, once: std::mem::take(&mut self.next_lambda_once), used: Vec::new() });
        // `return` inside the lambda leaves the lambda: it has its own result type for the time of the body.
        let outer_ret = self.ret;
        let own_ret = ret_wanted.unwrap_or_else(|| self.types.new_var(Kind::Any));
        self.ret = own_ret;
        self.lists_tail = lists;
        let body_ty = self.block(body, ret_wanted);
        self.ret = outer_ret;
        let lambda = self.lambdas.pop().expect("pushed above");
        self.lazy_owned = outer_lazy_owned;
        self.last_lambda_used = lambda.used.clone();
        if let (true, Some((name, at))) = (owned && !lent, &lambda.outside) {
            let message = format!("this lambda is kept, so it must own what it uses, but it borrows `{name}`; list it after a `;`, as in `fn(x; {name}) => ...`");
            return Err(Error::new(*at, "not-owned", message));
        }
        self.scopes.pop();
        if list_base.is_some() {
            self.scopes.pop();
        }
        let mut body_ty = body_ty?;
        if let (Some(wanted), Some(tail)) = (ret_wanted, body.tail.as_mut()) {
            if self.copy_borrow(tail, wanted) {
                body_ty = tail.ty;
            }
        }
        let returned = ret_wanted.is_none() && !self.types.is_unbound_any(own_ret);
        let ret = match ret_wanted {
            Some(wanted) => {
                if self.kind(body_ty) != K::Never {
                    let at = body.tail.as_ref().map_or(line, |tail| tail.line);
                    self.unify(wanted, body_ty, at, "the result of this lambda")?;
                } else {
                    self.never_back.push((wanted, line));
                }
                wanted
            }
            // A `return` decided the type of the result: the last value of the body must agree.
            None if returned => {
                if self.kind(body_ty) != K::Never {
                    let at = body.tail.as_ref().map_or(line, |tail| tail.line);
                    self.unify(own_ret, body_ty, at, "the result of this lambda")?;
                }
                own_ret
            }
            None if self.kind(body_ty) == K::Never => VOID,
            None => body_ty,
        };
        if self.has_borrowed_fn(ret) {
            return Err(Error::not_supported(line, "giving a function out of a lambda whose type is not written is"));
        }
        // A borrow out of something the lambda owns would end with the call (Rust: "cannot escape").
        if self.has_borrow(ret) && list_owned {
            return Err(Error::not_supported(line, "a lambda that owns something from its list and gives a borrow is"));
        }
        if !panics {
            if let Some((at, why)) = lambda.other_panic.or(lambda.arg_panic) {
                let message = format!("this lambda can panic ({why}), so it needs the mark: write `fn!(...)`");
                return Err(Error::new(at, "can-panic", message));
            }
        } else if lambda.other_panic.is_some() || lambda.arg_panic.is_none() {
            self.note_panic(line, "it writes a `fn!` lambda");
        }
        parts.push(ret);
        // A variable that is kept somewhere: a lambda that owns all it uses can go there. Another one says so where it is kept.
        let borrows = |this: &Self, capture: &Capture| !capture.named && matches!(capture.value.kind, ExprKind::Unary(UnOp::Borrow | UnOp::BorrowMut, _)) || this.has_borrow(capture.value.ty) || this.has_borrowed_fn(capture.value.ty);
        if let (Some(thread), false, None, false) = (starts, owned, &lambda.outside, captures.iter().flatten().any(|capture| borrows(self, capture))) {
            let sent = thread && captures.iter().flatten().all(|capture| self.stays_here(capture.value.ty, true).is_none());
            return Ok(self.types.con(Head::Fn { panics, mutable, owned: true, lent: false, sent }, parts));
        }
        Ok(self.types.con(Head::Fn { panics, mutable, owned, lent, sent }, parts))
    }

    fn dot_expr(&mut self, expr: &mut Expr, line: usize) -> Result<Ty> {
        let ExprKind::Dot(inner, name) = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        // `i32.MAX`: a limit, unless a variable is called `i32`.
        if let ExprKind::Name(type_name) = &inner.kind {
            if let (None, Some(prim)) = (self.lookup(type_name), Prim::from_name(type_name)) {
                if let Some(name) = limit_name(prim, name) {
                    expr.kind = ExprKind::Limit { prim, name };
                    return Ok(Ty::Prim(prim));
                }
                if prim.is_int() || prim.is_float() {
                    let names = if prim.is_float() { "`MAX`, `MIN`, `INFINITY`, `NAN` and `PI`" } else { "`MAX` and `MIN`" };
                    let message = format!("`{type_name}` has no `{name}`; its limits are {names}");
                    return Err(Error::new(line, "unknown-name", message));
                }
            }
        }
        let name = name.clone();
        Err(Error::not_supported(line, &format!("`.{name}` is")))
    }

    /// `Stack<str>(3)`: the written type is the type the call must have (step Dc).
    fn typed_expr(&mut self, expr: &mut Expr, line: usize, expect: Option<Ty>) -> Result<Ty> {
        let ExprKind::Typed(inner, written, given) = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        // `make<i32>()`, `tools.make<i32>()` and `words.read<i32>()`: the type arguments of a function.
        let function = match &inner.kind {
            ExprKind::Call { name, .. } => {
                let full = self.full_of(name);
                let type_named = self.lookup(name).is_some() && self.struct_named(&written.name).is_some();
                (self.versions.contains_key(&full) || self.cats.contains_key(&full)) && self.class_built_by(&full).is_none() && !type_named
            }
            // `Queue<Step>.by(f)` has the name of its type there.
            ExprKind::Method { path, .. } => path.last() == written.name.rsplit('.').next().map(str::to_string).as_ref() && self.struct_named(&written.name).is_none(),
            _ => false,
        };
        // `Crate<i32>(4)` and `Crate<i32>.zero()` mean the type, also where a variable has the same name.
        if let (false, ExprKind::Call { name, .. }) = (function, &mut inner.kind) {
            if let Some(id) = self.lookup(name).and_then(|_| self.struct_named(name)) {
                *name = format!("glob.{}", self.types.structs[id].name);
            }
        }
        if let (false, ExprKind::Method { target, .. } | ExprKind::Dot(target, _)) = (function, &mut inner.kind) {
            let mut root = &mut **target;
            while matches!(root.kind, ExprKind::Dot(..)) {
                let ExprKind::Dot(before, _) = &mut root.kind else { unreachable!("checked above") };
                root = before;
            }
            if let ExprKind::Name(name) = &root.kind {
                if let Some(id) = self.lookup(name).and_then(|_| self.struct_named(name)) {
                    let full = self.types.structs[id].name.clone();
                    *root = full.split('.').fold(Expr::new(ExprKind::Name("glob".to_string()), root.line), |before, part| Expr::new(ExprKind::Dot(Box::new(before), part.to_string()), line));
                }
            }
        }
        if function {
            let mut types = Vec::new();
            for arg in &written.args {
                types.push(self.written_argument(arg)?);
            }
            let count = types.len();
            self.given_types = Some(types);
            let outer = std::mem::take(&mut self.given_all);
            let found = self.expr(inner, expect);
            self.given_types = None;
            *given = std::mem::replace(&mut self.given_all, outer);
            let found = found?;
            if given.iter().flatten().count() != count {
                let wanted = if given.is_empty() { "no types".to_string() } else { format!("{} type argument{}", given.len(), if given.len() == 1 { "" } else { "s" }) };
                let message = format!("`{}` takes {wanted} between `<` and `>` here, but got {count}", written.name);
                return Err(Error::new(line, "wrong-argument-count", message));
            }
            return Ok(found);
        }
        let ty = self.resolve_type(written)?;
        // `Tree<i32>.Leaf.size()`: the types are those of the case, which is then the value in front of the method.
        if let (Some((Head::Union(id), _)), ExprKind::Method { target, path, .. }) = (self.types.parts(ty), &mut inner.kind) {
            let at = written.name.split('.').count() - 1;
            if at + 1 < path.len() && matches!(target.kind, ExprKind::Name(_)) && self.case_index(id, &path[at]).is_some() {
                let front = std::mem::replace(&mut **target, Expr::new(ExprKind::Unit, line));
                let case = path.drain(..=at).fold(front, |before, part| Expr::new(ExprKind::Dot(Box::new(before), part), line));
                **target = Expr::new(ExprKind::Typed(Box::new(case), written.clone(), Vec::new()), line);
                let whole = std::mem::replace(&mut **inner, Expr::new(ExprKind::Unit, line));
                *expr = whole;
                return self.expr(expr, expect);
            }
        }
        // `Dice<6>.most()` and `Dice<6>.NAME`: the types are those of the class, and the result has a type of its own.
        let owner = match self.types.parts(ty) {
            Some((Head::Struct(id), args)) => Some((self.types.structs[id].name.clone(), self.types.structs[id].params.iter().copied().zip(args).collect::<Vec<_>>())),
            Some((Head::Union(id), args)) => Some((self.types.unions[id].name.clone(), self.types.unions[id].params.iter().copied().zip(args).collect::<Vec<_>>())),
            _ => None,
        };
        if let Some((owner, args)) = owner {
            let of_owner = match &inner.kind {
                ExprKind::Call { name, .. } | ExprKind::Name(name) => {
                    let short = owner.rsplit('.').next().unwrap_or(&owner);
                    name.strip_prefix("glob.").and_then(|name| name.strip_prefix(owner.as_str())).and_then(|rest| rest.strip_prefix('.')).is_some_and(|rest| rest != short)
                }
                // `D<i64>.Done(3)`: the type is that of the case itself.
                ExprKind::Method { path, .. } if self.is_case_of(ty, path.last()) => false,
                ExprKind::Dot(_, name) if self.is_case_of(ty, Some(name)) => false,
                ExprKind::Method { .. } | ExprKind::Dot(..) => true,
                _ => false,
            };
            if of_owner {
                self.given_owner = args;
                let outer = std::mem::take(&mut self.given_all);
                let found = self.expr(inner, expect);
                self.given_owner.clear();
                *given = std::mem::replace(&mut self.given_all, outer);
                return found;
            }
        }
        let found = self.expr(inner, Some(ty))?;
        self.unify(ty, found, line, "the call")?;
        Ok(ty)
    }

    fn ok_expr(&mut self, expr: &mut Expr, line: usize, expect: Option<Ty>, is_ok: bool) -> Result<Ty> {
        let (ExprKind::Ok(inner) | ExprKind::Err(inner)) = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        let side = if is_ok { 0 } else { 1 };
        let expected = match expect.and_then(|ty| self.types.parts(ty)) {
            Some((Head::Result, parts)) => Some(parts),
            _ => None,
        };
        let mut ty = self.expr(inner, expected.as_ref().map(|parts| parts[side]))?;
        // `Err(Missing(..))` where the error is a joined union: the value goes into its case (step Eb).
        if let (false, Some(parts)) = (is_ok, &expected) {
            if self.into_joined(inner, parts[1]) {
                ty = parts[1];
            }
        }
        if matches!(self.kind(ty), K::Void | K::Never) && !matches!(inner.kind, ExprKind::Unit) {
            let message = format!("this has no value to put in `{}`", if is_ok { "Ok" } else { "Err" });
            return Err(Error::new(inner.line, "type-mismatch", message));
        }
        let other = match &expected {
            Some(parts) => parts[1 - side],
            None => self.unknown(line),
        };
        let parts = if is_ok { vec![ty, other] } else { vec![other, ty] };
        Ok(self.types.con(Head::Result, parts))
    }

    fn chain_expr(&mut self, expr: &mut Expr, line: usize) -> Result<Ty> {
        let ExprKind::Chain { ops, items } = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        let up = ops.iter().all(|op| matches!(op, BinOp::Lt | BinOp::Le));
        let down = ops.iter().all(|op| matches!(op, BinOp::Gt | BinOp::Ge));
        if !up && !down {
            let message = "in a chain of comparisons all must point the same way: `<` with `<=`, or `>` with `>=`";
            return Err(Error::new(line, "type-mismatch", message));
        }
        let plain = |this: &Self, ty: Ty| matches!(this.kind(ty), K::Int | K::Float | K::Char | K::Achar | K::Any);
        // The type of a call is found by a check that is undone again.
        let seen: Vec<Option<Ty>> = items.iter().map(|item| self.peek_type(item)).collect();
        for (item, seen) in items.iter().zip(seen) {
            let ty = seen.or_else(|| {
                let (snapshot, errors) = (self.snapshot(), self.errors.len());
                let ty = self.expr(&mut item.clone(), None).ok().map(|ty| self.value_of(ty));
                let split = ty.is_some_and(|ty| !plain(self, ty));
                self.restore(snapshot);
                self.errors.truncate(errors);
                split.then_some(STR)
            });
            if ty.is_some_and(|ty| !plain(self, ty)) {
                self.chain_of_two(expr, line);
                return self.expr(expr, Some(BOOL));
            }
        }
        let mut tys = Vec::new();
        for item in items.iter_mut() {
            let ty = self.expr(item, None)?;
            tys.push(self.open_number(item, ty));
        }
        for index in 0..ops.len() {
            let ty = self.unify(tys[index], tys[index + 1], items[index + 1].line, "both sides of a comparison")?;
            // A type that is known only now, such as that of the argument of a lambda.
            if !plain(self, ty) {
                let message = format!("a chain of comparisons that starts before the type is known, on {}, is", self.types.describe(ty));
                return Err(Error::not_supported(line, &message));
            }
        }
        Ok(BOOL)
    }

    /// `a < b < c` on values that are not plain numbers or letters: `{ var x = a; var y = b; x < y && { var z = c; y < z } }`.
    /// So each comparison is the ordinary one, each value is worked out once, and one after a comparison that fails is not.
    fn chain_of_two(&mut self, expr: &mut Expr, line: usize) {
        let ExprKind::Chain { ops, items } = std::mem::replace(&mut expr.kind, ExprKind::Unit) else { unreachable!("the caller looked at it") };
        // A written value and a constant stand where they are, so a written one still takes the type of the other side.
        let written = |item: &Expr| {
            let mut root = item;
            while let ExprKind::Dot(inner, _) | ExprKind::Field(inner, _) = &root.kind {
                root = inner;
            }
            match &root.kind {
                ExprKind::Str(_) | ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Char(_) => true,
                // `LOW`, `limits.LOW`: no variable stands in front.
                ExprKind::Name(name) => self.lookup(name).is_none(),
                _ => false,
            }
        };
        let sides: Vec<Expr> = items.iter().enumerate().map(|(at, item)| if written(item) { item.clone() } else { Expr::new(ExprKind::Name(format!("__chain{at}")), line) }).collect();
        let mut named: Vec<Option<Stmt>> = Vec::new();
        for (at, item) in items.into_iter().enumerate() {
            if written(&item) {
                named.push(None);
                continue;
            }
            // What has a place stays there. The name owns every other value.
            let lent = matches!(item.kind, ExprKind::Name(_) | ExprKind::Dot(..) | ExprKind::Field(..) | ExprKind::Index(..)) && !self.is_borrow_value(&item);
            let init = if lent { Expr::new(ExprKind::Unary(UnOp::Borrow, Box::new(item)), line) } else { item };
            named.push(Some(Stmt::Let { mutable: false, constant: false, name: format!("__chain{at}"), ty: None, init, line, var_ty: VOID }));
        }
        let two = |at: usize| Expr::new(ExprKind::Binary(ops[at], Box::new(sides[at].clone()), Box::new(sides[at + 1].clone())), line);
        let block = |stmts: Vec<Stmt>, tail: Expr| Expr::new(ExprKind::Block(Block { stmts, tail: Some(Box::new(tail)), line, level: None }), line);
        let mut rest: Option<Expr> = None;
        for at in (0..ops.len()).rev() {
            let test = match rest.take() {
                Some(after) => Expr::new(ExprKind::Binary(BinOp::And, Box::new(two(at)), Box::new(after)), line),
                None => two(at),
            };
            let stmts = named.split_off(if at == 0 { 0 } else { at + 1 }).into_iter().flatten().collect();
            rest = Some(block(stmts, test));
        }
        *expr = rest.expect("a chain has two comparisons");
    }

    fn array_lit_expr(&mut self, expr: &mut Expr, line: usize, expect: Option<Ty>, is_array: bool) -> Result<Ty> {
        let (ExprKind::ArrayLit(items) | ExprKind::VecLit(items)) = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        let count = items.len();
        let expected = expect.and_then(|ty| self.types.parts(ty));
        // `[1, 2]` is an array, unless a `Vec` is asked for.
        let is_array = is_array && !matches!(expected, Some((Head::Vec, _)));
        let want = match expected {
            Some((Head::Vec | Head::Array(_) | Head::Slice, parts)) => Some(parts[0]),
            _ => None,
        };
        let elem = match want {
            Some(elem) => elem,
            None => self.unknown(line),
        };
        let mut count = count;
        // A text literal takes the type of the other items, so the others are looked at first.
        let mut order: Vec<&mut Expr> = items.iter_mut().collect();
        order.sort_by_key(|item| Self::text_literal(item));
        for item in order {
            if matches!(item.kind, ExprKind::Spread { .. }) {
                // `Vec<achar>` gets `ascii` letters from `"ab"...` (spec issue 48).
                if let ExprKind::Spread { value, .. } = &mut item.kind {
                    if let ExprKind::Str(text) = &value.kind {
                        if self.kind(elem) == K::Achar && text.is_ascii() {
                            value.kind = ExprKind::AsciiStr(text.clone());
                        }
                    }
                }
                let (ty, size) = self.spread_item(item, is_array, None)?;
                let ty = self.lent_item(item, ty, elem);
                count = count - 1 + size;
                self.unify(elem, ty, item.line, "the items of a list")?;
                continue;
            }
            let mut ty = self.expr(item, Some(elem))?;
            // `[Box(rex), Box(goo)]` for `Vec<Box<any Entity>>`: each item goes up (step A).
            if self.any_up(item, elem) {
                ty = item.ty;
            }
            // Where the items are plain numbers, a borrow of one stands for its value (section 3).
            if matches!(self.kind(elem), K::Int | K::Float | K::Bool) {
                ty = self.open_number(item, ty);
            }
            if matches!(self.kind(ty), K::Void | K::Never) {
                return Err(Error::new(item.line, "type-mismatch", "this has no value to put in a list"));
            }
            self.unify(elem, ty, item.line, "the items of a list")?;
        }
        Ok(self.types.con(if is_array { Head::Array(count) } else { Head::Vec }, vec![elem]))
    }

    fn array_fill_expr(&mut self, expr: &mut Expr) -> Result<Ty> {
        let ExprKind::ArrayFill { value, len } = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        // `[x; size]` where `size` is a `const` argument of the class.
        if let Some(Ty::Prim(_)) = self.const_param_expr(len) {
            let ExprKind::ConstParam { id, .. } = len.kind else { unreachable!("made by const_param_expr") };
            let ty = self.fill_value(value, "[x; n]")?;
            return Ok(self.types.con(Head::Array(crate::types::SIZE_PARAM + id), vec![ty]));
        }
        if let Some(error) = self.open_size(len) {
            return Err(error);
        }
        let size = match self.eval(len)? {
            Value::Int(size) if size > 1 << 32 => {
                return Err(Error::not_supported(len.line, "an array this big is"));
            }
            Value::Int(size) if size >= 0 => size as usize,
            _ => return Err(Error::new(len.line, "not-const", "the size of an array must be a whole number known while compiling")),
        };
        len.kind = ExprKind::Int(size as i128);
        let ty = self.fill_value(value, "[x; n]")?;
        Ok(self.types.con(Head::Array(size), vec![ty]))
    }

    /// The value of `[x; n]` and `Vec[x; n]`. Each place gets a clone of it. An empty `None` or `Vec[]` is made new for each
    /// place, so it needs no `Clone`.
    fn fill_value(&mut self, value: &mut Expr, form: &str) -> Result<Ty> {
        let ty = self.expr(value, None)?;
        if matches!(self.kind(ty), K::Void | K::Never) {
            return Err(Error::new(value.line, "type-mismatch", "this has no value to put in a list"));
        }
        if !value.kind.empty() {
            if let Some(lack) = self.lacks(ty, Ask::Clone) {
                let what = self.lack_name(&lack).unwrap_or_else(|| self.types.type_text(ty));
                let help = if matches!(lack, Lack::Param(_)) { format!("; write `{what} impl Clone`") } else { String::new() };
                let message = format!("`{what}` does not have `Clone`, which `{form}` needs for the repeated value{help}");
                return Err(Error::new(value.line, "missing-trait", message));
            }
        }
        Ok(ty)
    }

    fn vec_fill_expr(&mut self, expr: &mut Expr) -> Result<Ty> {
        let ExprKind::VecFill { value, count } = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        if matches!(count.kind, ExprKind::Spread { .. }) {
            return Err(Error::new(count.line, "bad-spread", "`Vec[x; n]` takes each size by itself, so nothing can be spread into it"));
        }
        let ty = self.fill_value(value, "Vec[x; n]")?;
        // The count is a `usize`, as in Rust, so it can never be negative.
        let usize_ty = Ty::Prim(Prim::Usize);
        let count_ty = self.expr(count, Some(usize_ty))?;
        self.unify(usize_ty, count_ty, count.line, "the count of `Vec[x; n]`, which is a `usize`")?;
        Ok(self.types.con(Head::Vec, vec![ty]))
    }

    fn method_expr(&mut self, expr: &mut Expr, line: usize, expect: Option<Ty>, given_types: Option<Vec<Ty>>, iter_ok: bool) -> Result<Ty> {
        let ExprKind::Method { target, path, marked, args, opens } = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        let (path, marked) = (path.clone(), *marked);
        self.given_types = given_types;
        self.method_depth += 1;
        self.call_gives = expect.filter(|_| !marked);
        let result = self.method(target, &path, marked, args, opens, line, iter_ok);
        self.call_gives = None;
        let depth = self.method_depth;
        self.method_depth -= 1;
        expr.line_key = self.line_chosen.take().filter(|(at, _)| *at == depth).map(|(_, key)| key.into());
        let result = result?;
        // A `P impl Iterator<T>` is a lazy list of `T`: the writer writes its methods as it writes those of a lazy list.
        if let Some((Head::Param(id), _)) = self.types.parts(self.peel(target.ty).0) {
            if let Some(item) = self.types.params[id].iter_item {
                if self.types.parts(target.ty).is_some_and(|(head, _)| matches!(head, Head::Param(_))) {
                    target.ty = self.types.con(Head::Iter, vec![item]);
                }
            }
        }
        Ok(result)
    }

    fn if_var_expr(&mut self, expr: &mut Expr, line: usize, expect: Option<Ty>) -> Result<Ty> {
        let ExprKind::IfVar { pat, value, then, otherwise } = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        let value_ty = self.scrutinee(value, vec![pat])?;
        if matches!(self.kind(value_ty), K::Void | K::Never) {
            return Err(Error::new(value.line, "type-mismatch", "this has no value to take apart"));
        }
        let mut binds = Vec::new();
        let sides = self.split_pattern(pat, value_ty, &mut binds)?;
        let of_loop = matches!(&value.kind, ExprKind::Name(name) if name == crate::parser::EACH_ITEM);
        if !of_loop && matching::irrefutable(pat, &self.types) {
            let message = "this pattern always matches, so use `var` and not `if var`";
            return Err(Error::new(line, "always-matches", message));
        }
        self.scopes.push(binds.into_iter().collect());
        let then_ty = self.block(then, expect);
        self.scopes.pop();
        let then_ty = then_ty?;
        let ty = self.else_part(then_ty, otherwise, expect, line)?;
        // A side with its own test needs a line of its own, so the `if` is a `match`.
        if sides.len() > 1 {
            let body = Expr::typed(ExprKind::Block(then.clone()), line, then_ty);
            let nothing = Block { stmts: Vec::new(), tail: None, line, level: None };
            let other = otherwise.take().map_or_else(|| Expr::typed(ExprKind::Block(nothing), line, VOID), |other| *other);
            let mut arms: Vec<Arm> = sides.into_iter().map(|pat| Arm { pat, guard: None, body: body.clone(), line }).collect();
            arms.push(Arm { pat: Pattern { kind: PatKind::Else, line, ty: value_ty }, guard: None, body: other, line });
            let scrutinee = std::mem::replace(value, Box::new(Expr::new(ExprKind::Unit, line)));
            expr.kind = ExprKind::Match { scrutinee, arms };
        }
        Ok(ty)
    }

    fn while_var_expr(&mut self, expr: &mut Expr, line: usize) -> Result<Ty> {
        let ExprKind::WhileVar { pat, value, body, .. } = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        let value_ty = self.scrutinee(value, vec![pat])?;
        if matches!(self.kind(value_ty), K::Void | K::Never) {
            return Err(Error::new(value.line, "type-mismatch", "this has no value to take apart"));
        }
        let mut binds = Vec::new();
        self.pattern(pat, value_ty, &mut binds)?;
        if matching::irrefutable(pat, &self.types) {
            let message = "this pattern always matches, so the loop never ends; use `loop`";
            return Err(Error::new(line, "always-matches", message));
        }
        self.scopes.push(binds.into_iter().collect());
        let result = self.loop_body(body);
        self.scopes.pop();
        result?;
        Ok(VOID)
    }

    fn for_expr(&mut self, expr: &mut Expr, line: usize) -> Result<Ty> {
        let ExprKind::For { name, mutable, from, to, body, var_ty, inclusive, .. } = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        let from_ty = self.expr(from, None)?;
        let from_ty = self.open_number(from, from_ty);
        let to_ty = self.expr(to, None)?;
        let to_ty = self.open_number(to, to_ty);
        let ty = self.unify(from_ty, to_ty, to.line, "both ends of the range")?;
        if self.kind(ty) != K::Int {
            let message = format!("a range is made of whole numbers, but this is {}", self.types.describe(ty));
            return Err(Error::new(line, "type-mismatch", message));
        }
        *var_ty = ty;
        let local = self.local(ty, *mutable);
        let safe = if *mutable { None } else { self.safe_kind(from, to, *inclusive, body) };
        if let Some(kind) = safe {
            self.safe_loops.push(SafeLoop { var_id: local.id, kind });
        }
        let mut scope = HashMap::new();
        scope.insert(name.clone(), local);
        self.scopes.push(scope);
        let result = self.loop_body(body);
        self.scopes.pop();
        if safe.is_some() {
            self.safe_loops.pop();
        }
        result?;
        Ok(VOID)
    }

    fn for_each_expr(&mut self, expr: &mut Expr, line: usize) -> Result<Ty> {
        let ExprKind::ForEach { pat, iter, body, .. } = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        // `for x in &coll` calls `coll.iter.&()` (step Dc3).
        self.for_class_iter(iter);
        self.iter_ok = true;
        let mut iter_ty = self.expr(iter, None)?;
        iter_ty = self.items_of_result(iter, iter_ty)?;
        // A kept `Range<T>` is looped over as a lazy list.
        if let Some((Head::RangeTo | Head::RangeFull, _)) = self.types.parts(iter_ty) {
            return Err(Error::new(line, "type-mismatch", "a range with no start cannot be looped over"));
        }
        if let Some(item) = self.kept_items(iter_ty) {
            let inner = std::mem::replace(iter, Box::new(Expr::new(ExprKind::Unit, line)));
            iter_ty = self.types.con(Head::Iter, vec![item]);
            **iter = Expr::typed(ExprKind::RangeIter(inner), line, iter_ty);
        }
        let letter = match self.kind(self.peel(iter_ty).0) {
            K::Str | K::RefStr => Some(CHAR),
            K::Ascii | K::RefAscii => Some(ACHAR),
            _ => None,
        };
        let step = match self.types.parts(iter_ty) {
            Some((Head::Iter, parts)) => Some(parts[0]),
            // A fixed map gives its pairs, in the order they are written.
            _ => match self.types.parts(self.peel(iter_ty).0) {
                Some((Head::FixedMap(_), parts)) => {
                    let value = self.item_type(parts[1]);
                    Some(self.types.con(Head::Tuple, vec![parts[0], value]))
                }
                // A sorted collection gives its items in key order, a `List` in list order, a `Pool` in
                // the order of its places: borrowed through `&`, else moved.
                // `P impl Iterator<T>`: its items.
                Some((Head::Param(id), _)) if self.types.params[id].iter_item.is_some() => self.types.params[id].iter_item,
                // Your own iterator: a class with `impl Iterator<T>` gives its `T` (step Dc2).
                Some((Head::Struct(_), _)) => self.class_items(iter_ty),
                _ => None,
            },
        };
        if let Some(item) = letter.or(step) {
            // A borrowed item, such as the `&(i32, str)` of `filter` or the item of `(i, item)`, cannot be taken apart.
            if step.is_some() && self.takes_apart_borrow(pat, item) {
                if !self.open_borrowed_tuple(pat, body, item, line) {
                    return Err(Error::bug(line, "a loop that takes apart borrowed items of this kind"));
                }
            }
            let mut binds = Vec::new();
            self.pattern(pat, item, &mut binds)?;
            if !matching::irrefutable(pat, &self.types) {
                return Err(Error::bug(line, "a pattern in a `for` that can fail, which the parser takes out"));
            }
            // `for (r, c) in g.neighbors(..)`: the positions are inside `g`.
            let safe = self.neighbor_loop(iter, &binds, body);
            self.safe_grids.extend(safe);
            self.scopes.push(binds.into_iter().collect());
            let result = self.loop_body(body);
            self.scopes.pop();
            if safe.is_some() {
                self.safe_grids.pop();
            }
            result?;
            return Ok(VOID);
        }
        let (inner, how) = self.peel(iter_ty);
        let (head, parts) = match self.types.parts(inner) {
            Some((head @ (Head::Vec | Head::Array(_) | Head::Slice), parts)) => (head, parts),
            _ => {
                if matches!(self.types.parts(inner), Some((Head::Struct(id), _)) if !self.types.tree.ops[id].iter_generics.is_empty()) {
                    let message = format!("{} is an `Iterator` only where its type arguments fit the bounds of the block that says so", self.types.describe(iter_ty));
                    return Err(Error::new(line, "missing-trait", message));
                }
                let message = format!("looping over {} is", self.types.describe(iter_ty));
                return Err(Error::not_supported(line, &message));
            }
        };
        if how.is_none() && head == Head::Slice {
            return Err(Error::bug(line, "a loop over a slice without a borrow"));
        }
        let elem = parts[0];
        if how.is_some() && self.types.is_unbound_any(elem) {
            let message = "the type of the items is not known yet here; say it with a type, such as `mut v: Vec<i32> = Vec[];`";
            return Err(Error::new(line, "type-unknown", message));
        }
        // `for x in &mut items`: borrows that can change the items (Rust: `iter_mut()`).
        let item = if how == Some(true) {
            self.types.con(Head::RefMut, vec![elem])
        } else if how.is_none() {
            elem
        } else {
            self.ref_to(elem)
        };
        if how == Some(false) && !self.types.copyable(elem) && !matches!(pat.kind, PatKind::Bind { .. } | PatKind::Down { .. }) && !self.open_borrowed_tuple(pat, body, elem, line) {
            return Err(Error::bug(line, "a loop that takes apart borrowed items of this kind"));
        }
        let mut binds = Vec::new();
        self.pattern(pat, item, &mut binds)?;
        if !matching::irrefutable(pat, &self.types) {
            return Err(Error::bug(line, "a pattern in a `for` that can fail, which the parser takes out"));
        }
        let safe = self.neighbor_loop(iter, &binds, body);
        if let Some(safe) = safe {
            self.safe_grids.push(safe);
        }
        self.scopes.push(binds.into_iter().collect());
        let result = self.loop_body(body);
        self.scopes.pop();
        if safe.is_some() {
            self.safe_grids.pop();
        }
        result?;
        Ok(VOID)
    }

    fn return_expr(&mut self, expr: &mut Expr, line: usize) -> Result<Ty> {
        let ExprKind::Return(value) = &mut expr.kind else { unreachable!("`expr_kind` looked at it") };
        let ret = self.ret;
        match value {
            Some(value) => {
                let mut found = self.ending(value, Some(ret))?;
                if self.copy_borrow(value, ret) {
                    found = value.ty;
                }
                self.unify(ret, found, value.line, "this `return`")?;
            }
            None if self.types.is_unbound_any(ret) => {
                self.unify(ret, VOID, line, "this `return`")?;
            }
            None if ret != VOID => {
                let message = format!("this function must return {}", self.types.describe(ret));
                return Err(Error::new(line, "type-mismatch", message));
            }
            None => {}
        }
        Ok(Ty::Never)
    }

    /// The `else` of an `if`: it gives the value of the whole `if`.
    fn else_part(
        &mut self,
        then_ty: Ty,
        otherwise: &mut Option<Box<Expr>>,
        expect: Option<Ty>,
        line: usize,
    ) -> Result<Ty> {
        match otherwise {
            None => {
                if !matches!(self.kind(then_ty), K::Void | K::Never) {
                    let message = format!(
                        "an `if` without `else` has no value, but its block gives {}",
                        self.types.describe(then_ty)
                    );
                    return Err(Error::new(line, "type-mismatch", message));
                }
                Ok(VOID)
            }
            Some(otherwise) => {
                // The other branch says what is wanted here when nothing else does.
                let expect = expect.or_else(|| (!matches!(self.kind(then_ty), K::Void | K::Never)).then_some(then_ty));
                let else_ty = self.expr(otherwise, expect)?;
                self.unify(then_ty, else_ty, otherwise.line, "the two branches of `if`")
            }
        }
    }

    /// The type of `.index` on a tuple.
    fn tuple_field(&mut self, ty: Ty, index: usize, line: usize) -> Result<Ty> {
        match self.types.parts(ty) {
            Some((Head::Struct(_), _)) if index >= STRUCT_FIELD => Ok(self.types.struct_fields(ty)[index - STRUCT_FIELD].1),
            // A field of the named class through `any` (step A).
            Some((Head::AnyClass(id), args)) if index >= STRUCT_FIELD => {
                let class = self.types.con(Head::Struct(id), args);
                Ok(self.types.struct_fields(class)[index - STRUCT_FIELD].1)
            }
            Some((Head::Struct(id), _)) => {
                let message = format!("the fields of `{}` have names, so write `.name` and not `.{index}`", self.types.structs[id].name);
                Err(Error::new(line, "no-field", message))
            }
            Some((Head::Tuple, parts)) => match parts.get(index) {
                Some(part) => Ok(*part),
                None => {
                    let message = format!("{} has {} parts, so there is no `.{index}`", self.types.describe(ty), parts.len());
                    Err(Error::new(line, "no-field", message))
                }
            },
            _ => {
                let message = format!("`.{index}` is for tuples, but this is {}", self.types.describe(ty));
                Err(Error::new(line, "no-field", message))
            }
        }
    }

    /// The type of `r.start` or `r.end`, when this is a kept range that has that end.
    fn range_end(&self, ty: Ty, name: &str) -> Option<Ty> {
        let (head, parts) = self.types.parts(self.peel(ty).0)?;
        let has = match name {
            "start" => matches!(head, Head::Range | Head::RangeFrom),
            "end" => matches!(head, Head::Range | Head::RangeTo),
            _ => false,
        };
        has.then(|| parts[0])
    }

    /// The thing on the left of `=`, or the receiver of `push`: a variable, a part of a tuple, or a list item.
    fn place(&mut self, target: &mut Expr, line: usize) -> Result<Place> {
        let letter = std::mem::take(&mut self.letter_ok);
        let part = std::mem::take(&mut self.part_ok);
        self.join_groups(target);
        // What a method borrowed (`lend_global`).
        if let ExprKind::Unary(UnOp::Borrow, inner) = &mut target.kind {
            if self.in_global(inner) {
                return self.place(inner, line);
            }
        }
        // `HOME.x = 5`: a part of a constant.
        let mut root = &*target;
        while let ExprKind::Dot(inner, _) | ExprKind::Field(inner, _) | ExprKind::Index(inner, _) | ExprKind::IndexMany(inner, _) = &root.kind {
            root = inner;
        }
        if let ExprKind::Name(name) = &root.kind {
            if self.lookup(name).is_none() && self.const_at(name).is_some() {
                return Err(Error::new(line, "not-mutable", format!("`{name}` is a `const`, it cannot change")));
            }
        }
        if let ExprKind::Dot(inner, _) | ExprKind::Field(inner, _) = &mut target.kind {
            self.item_place(inner)?;
        }
        // `p.x = 3`: a field of a `struct` is a part of it, as `.0` is of a tuple.
        if let ExprKind::Dot(inner, name) = &mut target.kind {
            self.unbox_target(inner);
            self.open_cases(inner, name, false);
            // `units.get.&mut(i)^.hp = 5`: the type under a `^` is found by checking a copy of it (program 11).
            let mut found = self.peek_type(inner).and_then(|ty| match self.types.parts(self.peel(ty).0) {
                Some((Head::Struct(id) | Head::AnyClass(id), _)) => Some(id),
                _ => None,
            });
            if found.is_none() && self.peek_type(inner).is_none() && matches!(inner.kind, ExprKind::HandUp(_) | ExprKind::Method { .. } | ExprKind::Dot(..) | ExprKind::Field(..) | ExprKind::Index(..)) {
                // Only the number of the class is kept, because the types made while checking the copy go away.
                let snapshot = self.snapshot();
                let mut probe = (**inner).clone();
                self.place_ok = true;
                found = self.expr(&mut probe, None).ok().and_then(|ty| match self.types.parts(self.peel(ty).0) {
                    Some((Head::Struct(id) | Head::AnyClass(id), _)) => Some(id),
                    _ => None,
                });
                self.restore(snapshot);
            }
            if let Some(own_id) = found {
                let Some((id, levels, index)) = self.find_field(own_id, name) else {
                    return Err(self.no_field(own_id, name, line));
                };
                if !self.field_visible(id, index) {
                    let message = format!("the field `{name}` of `{}` is private", self.types.structs[id].name);
                    return Err(Error::new(line, "not-visible", message));
                }
                let inner = std::mem::replace(inner, Box::new(Expr::new(ExprKind::Unit, line)));
                let inner = self.base_part(inner, own_id, levels);
                target.kind = ExprKind::Field(inner, STRUCT_FIELD + index);
            }
        }
        // `r.start = 3`: an end of a kept range is a part of it.
        if let ExprKind::Dot(inner, name) = &mut target.kind {
            if self.peek_type(inner).is_some_and(|ty| self.range_end(ty, name).is_some()) {
                let inner = std::mem::replace(inner, Box::new(Expr::new(ExprKind::Unit, line)));
                target.kind = ExprKind::RangeField(inner, std::mem::take(name));
            }
        }
        let given = target.kept || matches!(target.kind, ExprKind::Method { .. } | ExprKind::HandUp(_));
        if let ExprKind::Name(name) = &target.kind {
            let name = name.clone();
            if let Some(ty) = self.global_use(target, line)? {
                target.ty = ty;
                return Ok(Place { ty, data_mutable: false, own_mutable: false, name: format!("{GLOBAL_PLACE}{name}"), shared: false, pointer: false });
            }
        }
        match &mut target.kind {
            ExprKind::Name(name) => {
                let name = name.clone();
                let var = match self.lookup_depth(&name) {
                    Some((local, depth)) => {
                        self.listed(&name, depth, line)?;
                        self.changes_outside(&name, depth, false, line)?;
                        local
                    }
                    None if self.const_at(&name).is_some() || self.type_params.iter().any(|map| map.contains_key(&name)) => {
                        let message = format!("`{name}` is a `const`, it cannot change");
                        return Err(Error::new(line, "not-mutable", message));
                    }
                    None => {
                        let message = format!("there is no variable called `{name}`");
                        return Err(Error::new(line, "unknown-name", message));
                    }
                };
                target.ty = var.ty;
                let (_, how) = self.peel(var.ty);
                // `mut r = &v` can point somewhere else, but cannot change `v`.
                let data_mutable = match how {
                    Some(how) => how,
                    None => var.mutable,
                };
                Ok(Place { ty: var.ty, data_mutable, own_mutable: var.mutable, name, shared: how == Some(false), pointer: how.is_some() })
            }
            ExprKind::Field(inner, index) => {
                let index = *index;
                self.unbox_target(inner);
                let base = self.place(inner, line)?;
                let (peeled, how) = self.peel(base.ty);
                let ty = self.tuple_field(peeled, index, line)?;
                target.ty = ty;
                let data_mutable = match how {
                    Some(how) => how,
                    None => base.data_mutable,
                };
                Ok(Place { ty, data_mutable, own_mutable: data_mutable, name: base.name, shared: base.shared || how == Some(false), pointer: false })
            }
            ExprKind::RangeField(inner, name) => {
                let base = self.place(inner, line)?;
                let (_, how) = self.peel(base.ty);
                let ty = self.range_end(base.ty, name).expect("looked at above");
                target.ty = ty;
                let data_mutable = how.unwrap_or(base.data_mutable);
                Ok(Place { ty, data_mutable, own_mutable: data_mutable, name: base.name, shared: base.shared || how == Some(false), pointer: false })
            }
            // `(&mut v).sort()`, `(&mut v[1..4]).sort()`: a borrow that is written out may be changed through.
            ExprKind::Unary(UnOp::BorrowMut, _) => {
                let ty = self.expr(target, None)?;
                Ok(Place { ty, data_mutable: true, own_mutable: false, name: "this".to_string(), shared: false, pointer: false })
            }
            // `*v.first.&mut!() = 10`: what a method gives is no variable, but its `&mut` can still be changed through.
            ExprKind::Unary(UnOp::Deref, inner) if !matches!(inner.kind, ExprKind::Name(_) | ExprKind::Dot(..) | ExprKind::Field(..) | ExprKind::Index(..) | ExprKind::IndexMany(..)) => {
                let ty = self.expr(inner, None)?;
                let Some((Head::RefMut, parts)) = self.types.parts(ty) else {
                    let message = format!("`*` changes what an `&mut` points to, but this is {}", self.types.describe(ty));
                    return Err(Error::new(line, "not-mutable", message));
                };
                target.ty = parts[0];
                Ok(Place { ty: parts[0], data_mutable: true, own_mutable: true, name: "this".to_string(), shared: false, pointer: false })
            }
            ExprKind::Unbox(inner) => {
                let base = self.place(inner, line)?;
                let (peeled, how) = self.peel(base.ty);
                // A union that counts as a child of a class is opened too (`open_cases`).
                let held = match self.types.parts(peeled) { Some((Head::Box, parts)) => parts[0], _ => target.ty };
                target.ty = held;
                let data_mutable = how.unwrap_or(base.data_mutable);
                Ok(Place { ty: held, data_mutable, own_mutable: data_mutable, name: base.name, shared: base.shared || how == Some(false), pointer: false })
            }
            ExprKind::Unary(UnOp::Deref, inner) => {
                let base = self.place(inner, line)?;
                let (peeled, how) = self.peel(base.ty);
                // `*b += 2` where `b` is a `Box` (step A).
                if let Some((Head::Box, parts)) = self.types.parts(peeled) {
                    if how == Some(false) || (how.is_none() && !base.data_mutable) {
                        return Err(base.not_mutable(line));
                    }
                    target.ty = parts[0];
                    return Ok(Place { ty: parts[0], data_mutable: true, own_mutable: true, name: base.name, shared: false, pointer: false });
                }
                if how != Some(true) {
                    let message = format!("`*` changes what an `&mut` points to, but `{}` is {}", base.name, self.types.describe(base.ty));
                    return Err(Error::new(line, "not-mutable", message));
                }
                target.ty = peeled;
                Ok(Place { ty: peeled, data_mutable: true, own_mutable: true, name: base.name, shared: false, pointer: false })
            }
            ExprKind::Index(base, index) => {
                let base = self.place(base, line)?;
                if matches!(self.kind(self.peel(base.ty).0), K::Ascii | K::RefAscii) && !letter {
                    return Err(Error::not_supported(line, "a letter of an `ascii` text is changed with `text[i] = letter;`; anything else with its place, such as `&mut text[i]`, is"));
                }
                let (_, how) = self.peel(base.ty);
                let data_mutable = how.unwrap_or(base.data_mutable);
                // `&mut arr[1..4]`: a part of a list, to change its items.
                if matches!(index.kind, ExprKind::Range { .. } | ExprKind::OpenRange { .. }) || self.is_kept_range(index) {
                    if !part {
                        return Err(Self::part_not_borrowed(line));
                    }
                    if matches!(self.kind(self.peel(base.ty).0), K::Str | K::RefStr) {
                        return Err(Error::not_supported(line, "a part of a text that can change is; `text.replace.range(a..b, \"new\")` puts another text there, so this"));
                    }
                    let ty = self.part_of(base.ty, index, line)?;
                    target.ty = ty;
                    return Ok(Place { ty, data_mutable, own_mutable: data_mutable, name: base.name, shared: base.shared || how == Some(false), pointer: false });
                }
                let index_ty = self.expr(index, None)?;
                let index_ty = self.open_number(index, index_ty);
                let ty = self.index_elem(base.ty, index_ty, line)?;
                target.ty = ty;
                if let ExprKind::Index(inner, index) = &target.kind {
                    self.fixed_key_there(inner, index, line)?;
                    if !self.index_safe(inner, index) {
                        self.note_panic(line, "indexing panics when the position or key is not there");
                    }
                }
                Ok(Place { ty, data_mutable, own_mutable: data_mutable, name: base.name, shared: base.shared || how == Some(false), pointer: false })
            }
            ExprKind::IndexMany(base, _) => {
                let base = self.place(base, line)?;
                Err(self.no_positions(base.ty, line))
            }
            // `map.entry(k).or_insert(v) += 1`: what a method gives, when it is an `&mut`, can be changed through.
            // `units.get.&mut(i)^.hp += 5` (program 11): so can what `^` opens.
            _ if given => {
                let ty = self.expr(target, None)?;
                if !matches!(self.types.parts(ty), Some((Head::RefMut, _))) {
                    return Err(Error::not_supported(line, "assigning to this is"));
                }
                Ok(Place { ty, data_mutable: true, own_mutable: false, name: "this".to_string(), shared: false, pointer: false })
            }
            _ => Err(Error::not_supported(line, "assigning to this is")),
        }
    }

    /// `[row, col]` on something that is not a `Grid` (a `Grid` of std is a class, its `[]` is `index_calls`).
    fn no_positions(&self, base_ty: Ty, line: usize) -> Error {
        let message = format!("`[a, b]` with several positions is for a class whose `[]` takes them, such as `Grid`, but this is {}", self.types.describe(base_ty));
        Error::new(line, "type-mismatch", message)
    }

    /// What `f!()` gives for a function that returns this type: what the good case holds.
    pub(super) fn good_of(&mut self, ty: Ty) -> Option<Ty> {
        match self.types.parts(ty) {
            Some((Head::Optional | Head::Result, parts)) => Some(parts[0]),
            Some((Head::Union(id), _)) => {
                let good = self.types.unions[id].good?;
                self.types.case_fields(ty, good).first().map(|(_, held)| *held)
            }
            _ => None,
        }
    }

    /// `^` puts an error into the `Box<any Error>` that the function returns (section 5): a `Box` goes up, and another value gets one.
    fn error_up(&mut self, value: &mut Expr) {
        let (Some((Head::Result, have)), Some((Head::Result, want))) = (self.types.parts(value.ty), self.types.parts(self.ret)) else { return };
        let wanted = self.types.con(Head::Result, vec![have[0], want[1]]);
        let any = matches!(self.types.parts(want[1]), Some((Head::Box, parts)) if matches!(self.types.parts(parts[0]), Some((Head::AnyClass(_) | Head::AnyTrait(..), _))));
        if !any || matches!(self.types.parts(have[1]), Some((Head::Box, _))) {
            self.fit_inside(value, wanted);
            return;
        }
        let line = value.line;
        let good = Expr::typed(ExprKind::Name("\u{1}__p0".to_string()), line, have[0]);
        let bad = Expr::typed(ExprKind::Name("\u{1}__p1".to_string()), line, have[1]);
        let boxed = ExprKind::Call { name: "Box".to_string(), marked: false, args: vec![Arg { name: None, value: bad }], opens: false, fills: Vec::new() };
        let ty = self.types.con(Head::Box, vec![have[1]]);
        let mut bad = Expr::typed(boxed, line, ty);
        if self.any_up(&mut bad, want[1]) {
            let inner = std::mem::replace(value, Expr::new(ExprKind::Unit, line));
            *value = Expr::typed(ExprKind::Fit(Box::new(inner), vec![good, bad]), line, wanted);
        }
    }

    /// `value^`: the good value. The rest goes back to the caller, so the function must return the same kind of union.
    fn hand_up(&mut self, ty: Ty, line: usize) -> Result<Ty> {
        let ret = self.ret;
        let found = self.types.parts(ty);
        let wanted = self.types.parts(ret);
        let cannot = |message: String| Err(Error::new(line, "cannot-hand-up", message));
        match (found, wanted.clone()) {
            (Some((Head::Optional, parts)), Some((Head::Optional, _))) => Ok(parts[0]),
            (Some((Head::Result, parts)), Some((Head::Result, wanted))) => {
                // An error class is put in its case of a joined union by `From` in the Rust (step Eb).
                if self.joined_case(wanted[1], parts[1]).is_some() || self.joined_subset(parts[1], wanted[1]) || self.joined_boxed(parts[1], wanted[1], line) {
                    return Ok(parts[0]);
                }
                self.unify(wanted[1], parts[1], line, "the error that `^` hands up")?;
                Ok(parts[0])
            }
            (Some((Head::Optional, _)), Some((Head::Result, _))) => {
                cannot("`None` is not an error, so `^` cannot hand it up in a function that returns a `Result`; use `match`".to_string())
            }
            (Some((Head::Result, _)), Some((Head::Optional, _))) => {
                cannot("`^` would lose the error, because this function returns an `Option`; use `match`".to_string())
            }
            // A union of your own with `fn ^ => Done;` (step C18): the function must return the same union. The good
            // type may differ, the other cases must hold the same types.
            (Some((Head::Union(id), _)), _) if self.types.unions[id].good.is_some() => {
                let good = self.types.unions[id].good.expect("a good case");
                let Some((Head::Union(other), _)) = wanted else {
                    return cannot(format!(
                        "`^` hands the other cases up to the caller, but this function returns {}; use `match` or `!`",
                        self.types.describe(ret)
                    ));
                };
                if other != id {
                    let message = format!("`^` hands the other cases up, so this function must return {}, but it returns {}", self.types.describe(ty), self.types.describe(ret));
                    return cannot(message);
                }
                for case in 0..self.types.unions[id].cases.len() {
                    if case == good {
                        continue;
                    }
                    let here = self.types.case_fields(ty, case);
                    let there = self.types.case_fields(ret, case);
                    for ((_, a), (_, b)) in here.iter().zip(&there) {
                        self.unify(*b, *a, line, "what `^` hands up")?;
                    }
                }
                let fields = self.types.case_fields(ty, good);
                Ok(fields[0].1)
            }
            (Some((Head::Optional | Head::Result, _)), _) => cannot(format!(
                "`^` hands the problem up to the caller, but this function returns {}; use `match` or `!`",
                self.types.describe(ret)
            )),
            // `a ^ b` on a number reads as a bit operator, which C* does not have (spec issue 14).
            _ if self.is_number(ty) => {
                let message = "there are no bit operators, use the `bit` catalog, such as `a.bit.xor(b)`; `x^` opens an `Option` or a `Result`";
                Err(Error::new(line, "no-bit-operator", message))
            }
            _ => {
                let message = format!("`^` is for `Option` and `Result`, but this is {}", self.types.describe(ty));
                Err(Error::new(line, "type-mismatch", message))
            }
        }
    }

    /// How many borrows this type holds. Rust can only see where a returned borrow comes from when the
    /// arguments hold exactly one.
    fn borrow_count(&self, ty: Ty) -> usize {
        match self.types.parts(ty) {
            Some((head @ (Head::Struct(_) | Head::Union(_)), parts)) => {
                self.types.hidden_lifetimes(&head) + parts.iter().map(|part| self.borrow_count(*part)).sum::<usize>()
            }
            Some((Head::FixedMap(Some(_)), parts)) => self.borrow_count(parts[1]),
            Some((Head::Fn { lent, .. }, parts)) => self.types.fn_holds(lent, &parts),
            Some((head, parts)) => {
                let own = matches!(head, Head::Ref | Head::RefMut) as usize;
                own + parts.iter().map(|part| self.borrow_count(*part)).sum::<usize>()
            }
            None => matches!(self.kind(ty), K::RefStr | K::RefAscii) as usize,
        }
    }

    /// Does the pattern take apart a borrow inside `ty`? Only a plain name may stand for a borrow.
    /// `for (word, count) in &pairs` where the tuple cannot be copied (step C16): the loop gets one name for the
    /// borrowed tuple, and each name of the pattern is made from a part of it: a copy of a part that can be
    /// copied, else a borrow (`&str` for text). Only a flat tuple of names and `_`; `false` for anything else.
    fn open_borrowed_tuple(&mut self, pat: &mut Pattern, body: &mut Block, tuple: Ty, line: usize) -> bool {
        if !matches!(pat.kind, PatKind::Tuple(_)) {
            return false;
        }
        // No name of the program has a `$`.
        let whole = "$it".to_string();
        let mut lets = Vec::new();
        if !self.tuple_lets(pat, tuple, Expr::new(ExprKind::Name(whole.clone()), line), line, &mut lets) {
            return false;
        }
        body.stmts.splice(0..0, lets);
        *pat = Pattern { kind: PatKind::Bind { name: whole, mutable: false, ty: None }, line: pat.line, ty: pat.ty };
        true
    }

    /// The `var name = it.1.0;` lines for the names of a tuple pattern of any depth. A tuple inside is read
    /// through a borrow too. `false` for anything but names, `_` and tuples.
    fn tuple_lets(&self, pat: &Pattern, ty: Ty, access: Expr, line: usize, lets: &mut Vec<Stmt>) -> bool {
        match &pat.kind {
            PatKind::Else => true,
            PatKind::Bind { name, mutable, .. } | PatKind::Down { name, mutable, .. } => {
                let typed = if let PatKind::Down { ty, .. } = &pat.kind { Some(ty.clone()) } else { None };
                let init = if self.types.copyable(ty) { access } else { Expr::new(ExprKind::Unary(UnOp::Borrow, Box::new(access)), line) };
                lets.push(Stmt::Let { mutable: *mutable, constant: false, name: name.clone(), ty: typed, init, line, var_ty: VOID });
                true
            }
            PatKind::Tuple(items) => {
                let inner = match self.types.parts(ty) {
                    Some((Head::Ref, parts)) => parts[0],
                    _ => ty,
                };
                let Some((Head::Tuple, parts)) = self.types.parts(inner) else { return false };
                if items.len() != parts.len() {
                    return false;
                }
                items.iter().zip(parts).enumerate().all(|(index, (item, part))| {
                    let field = Expr::new(ExprKind::Field(Box::new(access.clone()), index), line);
                    self.tuple_lets(item, part, field, line, lets)
                })
            }
            _ => false,
        }
    }

    /// The type of a value taken out of a borrowed `Option`, `Result` or tuple: `&mut` on an `&mut`, a copy
    /// on an `&` when it can be copied, else a borrow (step C17).
    fn through_borrow(&mut self, how: Option<bool>, ty: Ty) -> Ty {
        match how {
            Some(true) => self.types.con(Head::RefMut, vec![ty]),
            Some(false) if self.types.copyable(ty) => {
                self.copied_part = true;
                ty
            }
            Some(false) => self.ref_to(ty),
            None => ty,
        }
    }

    /// What a number, a letter or a range in a pattern is compared with: the value behind the borrow, not the borrow.
    fn compared(&self, ty: Ty) -> Ty {
        let inner = self.peel(ty).0;
        if matches!(self.kind(inner), K::Int | K::Char | K::Achar | K::Bool | K::Ordering) { inner } else { ty }
    }

    fn takes_apart_borrow(&self, pat: &Pattern, ty: Ty) -> bool {
        match (&pat.kind, self.types.parts(ty)) {
            (PatKind::Bind { .. } | PatKind::Down { .. } | PatKind::Else, _) => false,
            (_, Some((Head::Ref, _))) => true,
            (PatKind::Tuple(items), Some((Head::Tuple, parts))) => {
                items.iter().zip(parts).any(|(item, part)| self.takes_apart_borrow(item, part))
            }
            _ => false,
        }
    }

    /// A function type whose result holds a borrow: Rust can only tell where it comes from when the arguments
    /// hold exactly one borrow, as for a function of the program.
    fn fn_borrow_ok(&self, ty: Ty) -> bool {
        let Some((Head::Fn { .. }, mut parts)) = self.types.parts(ty) else { return true };
        let ret = parts.pop().expect("a function type has a result");
        !self.has_borrow(ret) || parts.iter().map(|part| self.borrow_count(*part)).sum::<usize>() == 1
    }

    /// Does this type hold a borrow anywhere?
    fn has_borrow(&self, ty: Ty) -> bool {
        match self.types.parts(ty) {
            Some((Head::Ref | Head::RefMut, _)) => true,
            // A `fn(&T, &T) -> bool` holds no borrow: its arguments are borrowed only while it runs.
            Some((Head::Fn { lent, .. }, parts)) => self.types.fn_holds(lent, &parts) > 0,
            Some((head @ (Head::Struct(_) | Head::Union(_)), parts)) => self.types.hidden_lifetimes(&head) > 0 || parts.iter().any(|part| self.has_borrow(*part)),
            Some((Head::AnyTrait(..), _)) => false,
            // The text keys of a fixed map are literals, so they borrow from nothing.
            Some((Head::FixedMap(Some(_)), parts)) => self.has_borrow(parts[1]),
            Some((_, parts)) => parts.iter().any(|part| self.has_borrow(*part)),
            None => matches!(self.kind(ty), K::RefStr | K::RefAscii),
        }
    }

    /// A borrow of a number, letter or `bool` stands for its value where the value is expected (section 2):
    /// the expression is turned into `*expr`. True when that happened.
    fn copy_borrow(&mut self, expr: &mut Expr, expected: Ty) -> bool {
        if self.raise(expr, expected) {
            return true;
        }
        // Your own iterator is a lazy list of its items (section 9), also where one is given back.
        if let (Some((Head::Iter, _)), Some((Head::Struct(_), _))) = (self.types.parts(expected), self.types.parts(expr.ty)) {
            let Some(item) = self.class_items(expr.ty) else { return false };
            expr.ty = self.types.con(Head::Iter, vec![item]);
            return true;
        }
        let plain_kind = matches!(self.kind(expected), K::Int | K::Float | K::Char | K::Achar | K::Bool);
        let param = matches!(self.types.parts(expected), Some((Head::Param(_), _)));
        let wanted_plain = (matches!(self.types.resolved(expected), Ty::Prim(_)) || plain_kind || param) && self.types.copyable(expected);
        let Some((Head::Ref | Head::RefMut, parts)) = self.types.parts(expr.ty) else { return false };
        // A class that says `impl Copy` is copied like a number, so a borrowed one stands for it too (the `Spot` of std, spec
        // section 9).
        // So do an array, a tuple, an `Option` and a union of such values.
        let spot = matches!(self.types.parts(expected), Some((Head::Struct(_) | Head::Union(_) | Head::Result | Head::Array(_) | Head::Tuple | Head::Optional, _))) && self.types.copyable(expected);
        if !(wanted_plain || spot) || (!spot && !param && self.types.parts(parts[0]).is_some()) || self.types.unify(expected, parts[0], expr.line).is_err() {
            return false;
        }
        let line = expr.line;
        let inner = std::mem::replace(expr, Expr::new(ExprKind::None, line));
        *expr = Expr::typed(ExprKind::Unary(UnOp::Deref, Box::new(inner)), line, parts[0]);
        true
    }

    /// `max(x, 5)` for `fn max<T>(a: T, b: T)`, where `x` is a borrowed number: a borrow of a plain value stands for the value,
    /// so `T` is the number. The argument whose type is known says it. When all of them are borrows, `T` is the borrow.
    fn same_argument_type(&mut self, sig: &Sig, slots: &[usize], args: &[Arg]) {
        for (at, ty) in sig.params.iter().enumerate() {
            let open = matches!(self.types.resolved(*ty), Ty::Var(_));
            let same: Vec<usize> = (0..args.len()).filter(|index| sig.params[slots[*index]] == *ty).collect();
            if !open || same.len() < 2 || sig.params[..at].contains(ty) {
                continue;
            }
            let mut known: Vec<Option<Ty>> = same.iter().map(|index| self.peek_type(&args[*index].value)).collect();
            // `max('c', word[0])`: a letter that is written is a `char` or an `achar`, as the other argument says.
            let letter = |index: &usize| matches!(args[*index].value.kind, ExprKind::Char(_));
            if same.iter().any(letter) {
                for (at, index) in same.iter().enumerate().filter(|(_, index)| !letter(index)) {
                    let snapshot = self.snapshot();
                    let found = self.expr(&mut args[*index].value.clone(), None).ok().map(|ty| self.value_of(ty));
                    self.restore(snapshot);
                    known[at] = found.filter(|ty| matches!(self.kind(*ty), K::Char | K::Achar));
                }
            }
            let borrowed = |this: &Self, ty: &Option<Ty>| ty.is_some_and(|ty| matches!(this.types.parts(ty), Some((Head::Ref | Head::RefMut, _))));
            if known.iter().all(|ty| borrowed(self, ty)) {
                continue;
            }
            let plain = known.iter().flatten().map(|ty| self.value_of(*ty)).find(|ty| matches!(self.kind(*ty), K::Int | K::Float | K::Char | K::Achar | K::Bool));
            if let Some(plain) = plain {
                let _ = self.types.unify(*ty, plain, args[same[0]].value.line);
            }
        }
    }

    /// A borrow of a plain value stands for the value in `+`, `==` and the like.
    fn value_of(&self, ty: Ty) -> Ty {
        match self.types.parts(ty) {
            Some((Head::Ref | Head::RefMut, parts)) if self.types.parts(parts[0]).is_none() => parts[0],
            Some((Head::Ref | Head::RefMut, parts)) if matches!(self.types.parts(parts[0]), Some((Head::Param(_), _))) && self.types.copyable(parts[0]) => parts[0],
            _ => ty,
        }
    }

    /// `&P == P` compares the two values, on either side: a borrow is opened where the other side has fewer of them, and an `&mut`
    /// always. The types that are left are compared as before.
    fn compared_values(&mut self, left: &mut Expr, mut left_ty: Ty, right: &mut Expr, mut right_ty: Ty) -> (Ty, Ty) {
        // `boxed == Box(Point(1, 2))`: a `Box` that was open already on one side is opened on the other side too.
        let boxed = |this: &Self, ty: Ty| match this.types.parts(this.peel(ty).0) {
            Some((Head::Box, parts)) => Some(parts[0]),
            _ => None,
        };
        let (first, second) = (left_ty, right_ty);
        let sides = [(&mut *left, &mut left_ty, second), (&mut *right, &mut right_ty, first)];
        for (side, ty, other) in sides {
            if let (Some(inside), None) = (boxed(self, *ty), boxed(self, other)) {
                if !self.types.is_unbound_any(other) {
                    let line = side.line;
                    let inner = std::mem::replace(side, Expr::new(ExprKind::None, line));
                    *side = Expr::typed(ExprKind::Unbox(Box::new(inner)), line, inside);
                    *ty = inside;
                }
            }
        }
        let depth = |this: &Self, mut ty: Ty| {
            let (mut depth, mut changes) = (0, false);
            while let Some((head @ (Head::Ref | Head::RefMut), parts)) = this.types.parts(ty) {
                (depth, changes, ty) = (depth + 1, changes || head == Head::RefMut, parts[0]);
            }
            (depth, changes, this.types.is_unbound_any(ty))
        };
        let ((a, a_changes, a_open), (b, b_changes, b_open)) = (depth(self, left_ty), depth(self, right_ty));
        // A type that is not known yet takes the type of the other side.
        if a_open && a == 0 || b_open && b == 0 || a == b && !a_changes && !b_changes {
            return (left_ty, right_ty);
        }
        let opened = |this: &mut Self, side: &mut Expr, mut ty: Ty| {
            while let Some((Head::Ref | Head::RefMut, parts)) = this.types.parts(ty) {
                ty = parts[0];
                let line = side.line;
                let inner = std::mem::replace(side, Expr::new(ExprKind::None, line));
                *side = Expr::typed(ExprKind::Unary(UnOp::Deref, Box::new(inner)), line, ty);
            }
            ty
        };
        (opened(self, left, left_ty), opened(self, right, right_ty))
    }

    /// A key to look something up with. An `&str` works for a `str` key.
    pub(super) fn key(&mut self, key: Ty, found: Ty, line: usize) -> Result<()> {
        if self.kind(key) == K::Str && self.kind(found) == K::RefStr {
            return Ok(());
        }
        // The keys of a fixed map are `&str`, and a `str` can look one up.
        if self.kind(key) == K::RefStr && self.kind(found) == K::Str {
            return Ok(());
        }
        // `m.has?(&k)`: a borrow of the key type stands for a lookup key (the writer passes it on as it is).
        if let Some((Head::Ref, parts)) = self.types.parts(found) {
            if self.types.parts(parts[0]).is_some() && self.types.parts(key).is_some() {
                self.unify(key, parts[0], line, "the key")?;
                return Ok(());
            }
        }
        self.unify(key, found, line, "the key")?;
        Ok(())
    }

    /// A format in `f"..."` (section 10): `<` or `>`, then `0`, a width and `.` with a precision, each one
    /// optional. `0` is for numbers and the precision for decimals. `=name` shows the name first.
    fn check_format(&self, format: &str, ty: Ty, line: usize) -> Result<()> {
        if format.starts_with('=') {
            return Ok(());
        }
        let bad = |message: String| Err(Error::new(line, "bad-format", message));
        let rest = format.strip_prefix(['<', '>']).unwrap_or(format);
        let (zero, rest) = match rest.strip_prefix('0') {
            Some(rest) if !rest.is_empty() => (true, rest),
            _ => (false, rest),
        };
        let (width, precision) = match rest.split_once('.') {
            Some((width, precision)) => (width, Some(precision)),
            None => (rest, None),
        };
        // Rust takes a width or a precision of at most 65535.
        let digits = |text: &str| text.chars().all(|c| c.is_ascii_digit()) && text.parse::<u32>().map_or(text.is_empty(), |n| n <= 65535);
        if !digits(width) || precision.is_some_and(|p| p.is_empty() || !digits(p)) || format.is_empty() {
            return bad(format!("`{format}` is not a format; write things like `.2`, `<10`, `>5` or `05`"));
        }
        if zero && self.number_of(self.value_of(ty)).is_none() {
            return bad(format!("`0` fills numbers with zeros, but this is {}", self.types.describe(ty)));
        }
        if precision.is_some() && self.number_of(self.value_of(ty)) != Some(false) {
            return bad(format!("`.{}` is for decimals, but this is {}", precision.unwrap_or(""), self.types.describe(ty)));
        }
        Ok(())
    }

    /// `not-ascii` when a letter of the text is not ascii.
    fn ascii_only(text: &str, line: usize) -> Result<()> {
        match text.chars().find(|c| !c.is_ascii()) {
            None => Ok(()),
            Some(c) => {
                let message = format!("`{c}` is not an ascii letter, so this cannot be `ascii`; use `str`");
                Err(Error::new(line, "not-ascii", message))
            }
        }
    }

    /// `Map()`, `Set()`, `max(a, b)` and `min(a, b)`. None when the name is none of them.
    /// The pattern of `Regex(...)` is one text that is known while compiling, and it must be a good pattern.
    fn pattern_call(&self, name: &str) -> bool {
        let full = self.full_of(name);
        self.pattern_fns.contains(&full) || self.pattern_fns.contains(&format!("{full}.{full}"))
    }

    fn regex_pattern(&mut self, args: &[Arg], line: usize) -> Result<()> {
        if args.len() != 1 || args[0].name.is_some() {
            let message = format!("`Regex` takes 1 text, but got {}", args.len());
            return Err(Error::new(line, "wrong-argument-count", message));
        }
        let Value::Str(pattern) = self.eval(&args[0].value)? else {
            return Err(Error::new(args[0].value.line, "type-mismatch", "`Regex` takes a text"));
        };
        match crate::regex_engine::check(&pattern) {
            Ok(_) => Ok(()),
            Err(message) => Err(Error::new(args[0].value.line, "bad-pattern", format!("this is not a good pattern: {message}"))),
        }
    }

    /// A kept `fn` value is copied like a `&` borrow (section 2), also inside a tuple, an array or an `Option`. In Rust that is a `clone`.
    fn shares(&self, ty: Ty) -> bool {
        match self.types.parts(ty) {
            Some((Head::Fn { owned: true, mutable: false, .. }, _)) => true,
            Some((Head::Tuple | Head::Optional | Head::Array(_), parts)) => parts.iter().any(|part| self.shares(*part)) && parts.iter().all(|part| self.types.copyable(*part) || self.shares(*part)),
            _ => false,
        }
    }

    /// An item of a list, or a part of something borrowed, that cannot be copied may only be used in place.
    fn moved_out(&self, ty: Ty, place_ok: bool, line: usize) -> Result<()> {
        // An `&mut` in a field is lent on where a borrow is wanted, as in Rust. `rustc` finds the one that would leave its place.
        if place_ok || self.types.copyable(ty) || self.shares(ty) || matches!(self.kind(ty), K::Any) || matches!(self.types.parts(ty), Some((Head::RefMut, _))) {
            return Ok(());
        }
        Err(self.hole(ty, line))
    }

    /// Something that cannot be copied is taken out of what holds it.
    fn hole(&self, ty: Ty, line: usize) -> Error {
        let message = format!("this is {}, which cannot be copied, and taking it out would leave a hole; borrow it with `&`", self.types.describe(ty));
        Error::new(line, "needs-borrow", message)
    }

    /// An `&mut` in a field that is reached through a `&` can only be read, as in Rust: it is lent on as a `&`.
    fn lent_on(&self, part: &Expr, ty: Ty, place_ok: bool, expect: Option<Ty>) -> Result<()> {
        let reads = place_ok || expect.is_some_and(|want| matches!(self.types.parts(want), Some((Head::Ref, _))) || matches!(self.kind(want), K::RefStr | K::RefAscii));
        if reads || !matches!(self.types.parts(ty), Some((Head::RefMut, _))) {
            return Ok(());
        }
        let mut at = part;
        while let ExprKind::Field(inner, _) | ExprKind::Index(inner, _) = &at.kind {
            if matches!(self.types.parts(inner.ty), Some((Head::Ref, _))) {
                let message = format!("this is {}, but it is reached through a `&`, so it can only be read; write `&` in front, or take `&mut`", self.types.describe(ty));
                return Err(Error::new(part.line, "not-mutable", message));
            }
            at = inner;
        }
        Ok(())
    }

    /// Is this a list item, or a part of one, or reached through a borrow?
    fn inside_other(&self, expr: &Expr) -> bool {
        if matches!(self.types.parts(expr.ty), Some((Head::Ref | Head::RefMut, _))) {
            return true;
        }
        match &expr.kind {
            ExprKind::Index(..) => true,
            ExprKind::Field(inner, _) => self.inside_other(inner),
            _ => false,
        }
    }

    /// What `base[...]` gives. The base may be behind a borrow.
    fn index_elem(&mut self, base_ty: Ty, index_ty: Ty, line: usize) -> Result<Ty> {
        let (peeled, _) = self.peel(base_ty);
        match self.types.parts(peeled) {
            Some((Head::Vec | Head::Array(_) | Head::Slice, parts)) => {
                if self.types.is_unbound_any(index_ty) && !self.errors.is_empty() {
                    return Err(Error::poisoned(line));
                }
                if self.kind(index_ty) != K::Int {
                    let message = format!("a position is a whole number, but this is {}", self.types.describe(index_ty));
                    return Err(Error::new(line, "type-mismatch", message));
                }
                Ok(parts[0])
            }
            Some((Head::FixedMap(_), parts)) => {
                self.key(parts[0], index_ty, line)?;
                Ok(parts[1])
            }
            _ if matches!(self.kind(peeled), K::Ascii | K::RefAscii) => {
                if self.types.is_unbound_any(index_ty) && !self.errors.is_empty() {
                    return Err(Error::poisoned(line));
                }
                if self.kind(index_ty) != K::Int {
                    let message = format!("a position is a whole number, but this is {}", self.types.describe(index_ty));
                    return Err(Error::new(line, "type-mismatch", message));
                }
                Ok(ACHAR)
            }
            _ if matches!(self.kind(peeled), K::Str | K::RefStr) => {
                let message = "`str` cannot be indexed, because a letter can be more than one byte; loop with `for c in text`, or use `ascii`";
                Err(Error::new(line, "no-index", message))
            }
            _ => Err(Error::not_supported(line, &format!("indexing {} is", self.types.describe(base_ty)))),
        }
    }

    /// The arguments that a default only looks at: the ones that cannot be copied. A function is called as it is.
    fn names_to_lend(&self, names: &[String], types: &[Ty]) -> Vec<String> {
        names.iter().zip(types).filter(|(_, ty)| !self.types.copyable(**ty) && !self.is_fn(**ty)).map(|(name, _)| name.clone()).collect()
    }

    /// A default value of an argument (section 3). It sees the arguments before it, fits the type, and cannot panic.
    fn default_value(&mut self, default: &mut Expr, ty: Ty, names: &[String], before_types: &[Ty]) -> Result<()> {
        self.first_panic = None;
        let lent = self.names_to_lend(names, before_types);
        default.walk_mut(&mut |inner| lend_names(inner, &lent));
        let mut found = self.expr(default, Some(ty))?;
        if self.copy_borrow(default, ty) {
            found = default.ty;
        }
        self.unify(ty, found, default.line, "the default value")?;
        if let Some((line, why)) = self.first_panic.take() {
            let message = format!("a default value cannot panic ({why}); write it inside `trust {{ }}` if it never does");
            return Err(Error::new(line, "can-panic", message));
        }
        Ok(())
    }

    /// A default is written at every call that leaves it out, so a default that leads back to itself through
    /// the defaults of the calls inside it would never end (section 3): `cycle`.
    fn default_cycles(&self, program: &Program) -> Result<()> {
        // For each default: the defaults that writing it pulls in.
        let mut next: HashMap<(String, usize), Vec<(String, usize)>> = HashMap::new();
        let mut lines = HashMap::new();
        for function in &program.functions {
            for (at, param) in function.params.iter().enumerate() {
                let Some(default) = &param.default else { continue };
                lines.insert((function.key.clone(), at), default.line);
                let mut pulled = Vec::new();
                default.walk(&mut |inner| {
                    if let ExprKind::Call { name, args, .. } = &inner.kind {
                        let name = &name.strip_prefix("glob.").unwrap_or(name).to_string();
                        if let Some(sig) = self.fns.get(name) {
                            if let Ok(slots) = Self::fill_arguments(name, sig, args, 0) {
                                pulled.extend((0..sig.params.len()).filter(|other| !slots.contains(other) && sig.defaults[*other]).map(|other| (name.clone(), other)));
                            }
                        }
                    }
                    true
                });
                next.insert((function.key.clone(), at), pulled);
            }
        }
        // Follow every path; coming back to a default on the current path is a cycle.
        fn visit(at: &(String, usize), next: &HashMap<(String, usize), Vec<(String, usize)>>, path: &mut Vec<(String, usize)>, done: &mut HashSet<(String, usize)>) -> bool {
            if path.contains(at) {
                return true;
            }
            if !done.insert(at.clone()) {
                return false;
            }
            path.push(at.clone());
            let found = next.get(at).is_some_and(|list| list.iter().any(|other| visit(other, next, path, done)));
            path.pop();
            found
        }
        let mut done = HashSet::new();
        let mut starts: Vec<&(String, usize)> = next.keys().collect();
        starts.sort_by_key(|start| lines[*start]);
        for start in starts {
            if visit(start, &next, &mut Vec::new(), &mut done) {
                let message = "this default calls a function that leaves out a default which leads back here, so it would never end";
                return Err(Error::new(lines[start], "cycle", message));
            }
        }
        Ok(())
    }

    /// `A()` where a property of `A` has a start value: the twin of the free constructor, which stores that value and does not run
    /// `set` for it. The call gets a `true` for each such property that it gives a value.
    fn leaves_out(&self, key: &str, sig: &Sig, args: &mut Vec<Arg>, line: usize) -> Result<Option<String>> {
        let Some((class, last)) = key.rsplit_once('.') else { return Ok(None) };
        let twin = format!("{class}.{}", classes::LEFT_OUT);
        let Some(more) = self.fns.get(&twin).filter(|more| last.split('#').next() == class.rsplit('.').next() && more.names.starts_with(&sig.names) && more.id == sig.id) else { return Ok(None) };
        let slots = Self::fill_arguments(class, sig, args, line)?;
        let starts: Vec<(&String, bool)> = more.names[sig.names.len()..].iter().map(|name| {
            let at = sig.names.iter().position(|own| classes::given_name(own) == *name).expect("a property");
            (name, slots.contains(&at))
        }).collect();
        if starts.iter().all(|(_, given)| *given) {
            return Ok(None);
        }
        args.extend(starts.iter().filter(|(_, given)| *given).map(|(name, _)| Arg { name: Some(name.to_string()), value: Expr::new(ExprKind::Bool(true), line) }));
        Ok(Some(twin))
    }

    /// Which argument of the function each written argument fills (section 3): left to right, then by name.
    fn fill_arguments(name: &str, sig: &Sig, args: &[Arg], line: usize) -> Result<Vec<usize>> {
        Self::fill_places(name, &sig.names, &sig.defaults, sig.many, args, line)
    }

    /// `sum(1, 2, 3)` for `fn sum(numbers: i32...)`: the arguments that the `T...` takes, as one list, `&[1, 2, 3]`. With a spread
    /// it is a `&Vec[1, some..., 2]`, and `sum(&some...)` alone lends the list as it is. `checked` goes along. Nothing when there
    /// is no `T...`, or when it is done already.
    fn gather(&self, name: &str, sig: &Sig, args: &[Arg], checked: &[bool], line: usize) -> Result<Option<(Vec<Arg>, Vec<bool>)>> {
        let Some(many) = sig.many.filter(|_| !args.iter().any(Arg::gathered)) else { return Ok(None) };
        let slots = Self::fill_arguments(name, sig, args, line)?;
        let (mut whole, mut kept, mut items) = (Vec::new(), Vec::new(), Vec::new());
        for (index, (arg, at)) in args.iter().zip(slots).enumerate() {
            if at == many {
                items.push(arg.value.clone());
                continue;
            }
            whole.push(arg.clone());
            kept.push(checked.get(index).copied().unwrap_or(false));
        }
        let at = items[0].line;
        // `T...n`: the function gets an array of its own, so the count of what goes in must be known.
        if let Some((Head::Array(_), _)) = self.types.parts(sig.params[many]) {
            let spread = items.iter().position(|item| matches!(item.kind, ExprKind::Spread { .. }));
            let value = match spread {
                None => Expr::new(ExprKind::ArrayLit(items), at),
                // `[T; n]` with an open `n` goes in whole (`open_spreads`).
                Some(0) if items.len() == 1 && matches!(items[0].kind, ExprKind::Spread { how: SpreadHow::Whole, .. }) => match items.pop().map(|item| item.kind) {
                    Some(ExprKind::Spread { value, .. }) => match value.kind {
                        ExprKind::Unary(UnOp::Borrow, inner) => *inner,
                        _ => *value,
                    },
                    _ => unreachable!("just looked"),
                },
                Some(place) => {
                    let message = format!("the size of this list is not known while compiling, but `{}` takes a number of values that is known; spread an array, or write the values", sig.names[many]);
                    return Err(Error::new(items[place].line, "bad-spread", message));
                }
            };
            return Ok(Some(Self::put_gathered(whole, kept, &sig.names[many], many, value)));
        }
        // An array with an open `n` in a plain `T...` is lent, or its items go into the list with the others.
        let alone = items.len() == 1;
        for item in &mut items {
            if let ExprKind::Spread { value, how: how @ SpreadHow::Whole } = &mut item.kind {
                *how = SpreadHow::Unknown;
                if alone && !matches!(value.kind, ExprKind::Unary(UnOp::Borrow, _)) {
                    let inner = std::mem::replace(value, Box::new(Expr::new(ExprKind::Unit, at)));
                    **value = Expr::new(ExprKind::Unary(UnOp::Borrow, inner), at);
                }
            }
        }
        let lent = |value: ExprKind| Expr::new(ExprKind::Unary(UnOp::Borrow, Box::new(Expr::new(value, at))), at);
        let value = match &items[..] {
            [Expr { kind: ExprKind::Spread { value, .. }, .. }] if matches!(value.kind, ExprKind::Unary(UnOp::Borrow, _)) => (**value).clone(),
            _ if items.iter().any(|item| matches!(item.kind, ExprKind::Spread { .. })) => lent(ExprKind::VecLit(items)),
            _ => lent(ExprKind::ArrayLit(items)),
        };
        Ok(Some(Self::put_gathered(whole, kept, &sig.names[many], many, value)))
    }

    /// The ones before it go by position, and the ones after it have a name.
    fn put_gathered(mut whole: Vec<Arg>, mut kept: Vec<bool>, name: &str, many: usize, value: Expr) -> (Vec<Arg>, Vec<bool>) {
        let place = whole.iter().position(|arg| arg.name.is_some()).unwrap_or(whole.len()).max(many.min(whole.len()));
        whole.insert(place, Arg { name: Some(format!("{name}...")), value });
        kept.insert(place, false);
        (whole, kept)
    }

    /// `f(pair...)`: a value whose size is known fills the arguments one by one (section 3, "`...`: many things at once"). A tuple
    /// and an array go by position, and an object by the names of its fields. The parts get hidden names in a block around the
    /// call. A list of any size stays, for a `T...`. False when there was nothing to do.
    fn open_spreads(&mut self, expr: &mut Expr) -> Result<bool> {
        let line = expr.line;
        let args = match &mut expr.kind {
            ExprKind::Call { args, .. } | ExprKind::Method { args, .. } | ExprKind::CallField { args, .. } | ExprKind::CallValue { args, .. } => args,
            _ => return Ok(false),
        };
        // One whose kind is known was made by the checker: a list where a lazy list is asked for.
        let written = |value: &Expr| matches!(value.kind, ExprKind::Spread { how: SpreadHow::Unknown, .. });
        if !args.iter().any(|arg| written(&arg.value)) {
            return Ok(false);
        }
        enum Parts {
            /// `[T; n]` where `n` is a `const` argument: it goes into a `T...` whole.
            Whole,
            Tuple(usize),
            Array(usize),
            Class(Vec<(String, bool)>),
        }
        let mut stmts: Vec<Stmt> = Vec::new();
        let mut opened: Vec<Arg> = Vec::new();
        for arg in args.iter() {
            let ExprKind::Spread { value, how: SpreadHow::Unknown } = &arg.value.kind else {
                if arg.name.is_none() && opened.last().is_some_and(|last| last.name.is_some()) {
                    return Err(Error::syntax(arg.value.line, "after an object that is spread, which fills arguments by name, all the others need names"));
                }
                opened.push(arg.clone());
                continue;
            };
            let at = value.line;
            let snapshot = self.snapshot();
            let mut probe = (**value).clone();
            self.place_ok = true;
            self.iter_ok = true;
            let found = self.expr(&mut probe, None).and_then(|ty| {
                let inner = self.peel(ty).0;
                let wrong = |what: &str| Err(Error::new(at, "bad-spread", format!("{} {what}", self.types.describe(ty))));
                Ok(match self.types.parts(inner) {
                    Some((Head::Tuple, parts)) => Some(Parts::Tuple(parts.len())),
                    Some((Head::Array(size), _)) if size >= crate::types::SIZE_PARAM => Some(Parts::Whole),
                    Some((Head::Array(size), _)) => Some(Parts::Array(size)),
                    Some((Head::Vec | Head::Slice, _)) => None,
                    Some((Head::FixedMap(_), _)) => return wrong("has names that its type does not say, so it cannot fill arguments; use a class with default values"),
                    Some((Head::Struct(id), _)) if self.fns.contains_key(&format!("{}.to_spread", self.types.structs[id].name)) => {
                        let pairs = self.types.structs[id].params.len() > 1;
                        if pairs {
                            return wrong("has names that its type does not say, so it cannot fill arguments; use a class with default values");
                        }
                        None
                    }
                    Some((Head::Struct(id), _)) => {
                        if self.has_drop(id) {
                            return Err(Error::new(at, "has-drop", format!("`{}` has a `drop`, so an object of it cannot be spread (section 5, \"Cleaning up\")", self.types.structs[id].name)));
                        }
                        Some(Parts::Class(self.flat_fields(id).iter().map(|field| (field.name.clone(), self.types.copyable(field.ty))).collect()))
                    }
                    _ => return wrong("cannot be spread into a call; collect it into a `Vec` first"),
                })
            });
            self.restore(snapshot);
            let Some(parts) = found? else {
                opened.push(arg.clone());
                continue;
            };
            if matches!(parts, Parts::Whole) {
                opened.push(Arg { name: None, value: Expr::new(ExprKind::Spread { value: value.clone(), how: SpreadHow::Whole }, arg.value.line) });
                continue;
            }
            let lent = matches!(value.kind, ExprKind::Unary(UnOp::Borrow, _));
            let number = stmts.len();
            let part = |index: usize| format!("{SPREAD_PART}{number}_{index}");
            match parts {
                Parts::Whole => unreachable!("done above"),
                Parts::Tuple(size) | Parts::Array(size) => {
                    let make = |kind| Pattern { kind, line: at, ty: VOID };
                    let names: Vec<Pattern> = (0..size).map(|index| make(PatKind::Bind { name: part(index), mutable: false, ty: None })).collect();
                    let kind = if matches!(parts, Parts::Tuple(_)) { PatKind::Tuple(names) } else { PatKind::List { kind: ListPat::Array, items: names } };
                    stmts.push(Stmt::LetPat { pat: make(kind), init: (**value).clone(), otherwise: None, line: at });
                    opened.extend((0..size).map(|index| Arg { name: None, value: Expr::new(ExprKind::Name(part(index)), at) }));
                }
                Parts::Class(fields) => {
                    stmts.push(Stmt::Let { mutable: false, constant: false, name: part(0), ty: None, init: (**value).clone(), line: at, var_ty: VOID });
                    for (field, copied) in fields {
                        let whole = Box::new(Expr::new(ExprKind::Name(part(0)), at));
                        let mut value = Expr::new(ExprKind::Dot(whole, field.clone()), at);
                        if lent && !copied {
                            value = Expr::new(ExprKind::Unary(UnOp::Borrow, Box::new(value)), at);
                        }
                        opened.push(Arg { name: Some(field), value });
                    }
                }
            }
        }
        *args = opened;
        if stmts.is_empty() {
            return Ok(false);
        }
        let call = std::mem::replace(expr, Expr::new(ExprKind::Unit, line));
        expr.kind = ExprKind::Block(Block { stmts, tail: Some(Box::new(call)), line, level: None });
        Ok(true)
    }

    /// The same from the names of the arguments and which of them have a default.
    fn fill_places(name: &str, names: &[String], defaults: &[bool], many: Option<usize>, args: &[Arg], line: usize) -> Result<Vec<usize>> {
        let mut filled = vec![false; names.len()];
        let mut slots = Vec::new();
        for (index, arg) in args.iter().enumerate() {
            let at = match arg.place() {
                None if many.is_some_and(|many| index >= many) => many.expect("just asked"),
                None if index < names.len() => index,
                None => {
                    let message = format!("`{name}` takes {}, but got {}", names.len(), args.len());
                    return Err(Error::new(line, "wrong-argument-count", message));
                }
                Some(wanted) => match names.iter().position(|param| param == wanted) {
                    Some(at) => at,
                    None => {
                        let message = format!("`{name}` has no argument called `{wanted}`; it has {}", said_names(names));
                        return Err(Error::new(arg.value.line, "unknown-name", message));
                    }
                },
            };
            if matches!(arg.value.kind, ExprKind::Spread { .. }) && many != Some(at) {
                let message = format!("the size of this list is not known while compiling, so it cannot fill `{}`; a list is spread into a `T...` argument or into another list", names[at]);
                return Err(Error::new(arg.value.line, "bad-spread", message));
            }
            if filled[at] && many != Some(at) {
                let message = format!("the argument `{}` of `{name}` is given twice", names[at]);
                return Err(Error::new(arg.value.line, "name-taken", message));
            }
            filled[at] = true;
            slots.push(at);
        }
        if let Some(at) = (0..names.len()).find(|at| !filled[*at] && !defaults[*at]) {
            let message = if many == Some(at) { format!("`{name}` needs at least one argument for `{}`", names[at]) } else { format!("`{name}` needs the argument `{}`, which has no default", names[at]) };
            return Err(Error::new(line, "missing-argument", message));
        }
        Ok(slots)
    }

    /// `[k: v, ...]` where no `Map` is expected: a fixed map (section 9). The keys must be literals.
    fn fixed_map(&mut self, keys: &mut [Expr], values: &mut [Option<Expr>], expect: Option<Ty>, line: usize) -> Result<Ty> {
        // `FixedMap<str, Option<i32>, 1>`: the type of the line helps its keys and values.
        let wanted = expect.and_then(|ty| self.types.parts(ty)).filter(|(head, _)| matches!(head, Head::FixedMap(Some(_)))).map(|(_, parts)| parts);
        if keys.is_empty() && wanted.is_none() {
            let message = "`[:]` needs a type that says what it is, such as `mut seen: Map<str, i32> = [:];`";
            return Err(Error::new(line, "type-unknown", message));
        }
        let (key, value) = match wanted {
            Some(parts) => (parts[0], parts[1]),
            None => (self.unknown(line), self.unknown(line)),
        };
        let mut seen = HashSet::new();
        for (item, item_value) in keys.iter_mut().zip(values.iter_mut()) {
            let Some(item_value) = item_value else {
                return Err(Error::not_supported(item.line, "spreading into a fixed map is; write `Map[...]`, and that"));
            };
            self.const_key(item)?;
            let Some(text) = literal_key(item) else {
                let message = "a fixed map has fixed keys, written out as in `'a': 1` or `\"red\": 1`; for a key that is known only at run time, write `Map[name: 1]`";
                return Err(Error::new(item.line, "not-supported", message));
            };
            if !seen.insert(text.clone()) {
                let message = format!("the key {text} is written twice; a fixed map has each key once, and `Map[...]` keeps the last");
                return Err(Error::new(item.line, "bad-key", message));
            }
            let want = if matches!(item.kind, ExprKind::Str(_)) { REF_STR } else { key };
            let found = self.expr(item, Some(want))?;
            self.unify(key, found, item.line, "the keys of a fixed map")?;
            let found = self.expr(item_value, Some(value))?;
            self.unify(value, found, item_value.line, "the values of a fixed map")?;
        }
        if !self.can(key, Ask::Key) {
            let message = format!("a key cannot be {}", self.types.describe(key));
            return Err(Error::new(line, "bad-key", message));
        }
        let (key, value) = (self.types.resolved(key), self.types.resolved(value));
        Ok(self.types.con(Head::FixedMap(Some(keys.len())), vec![key, value]))
    }

    /// A key that is the name of a constant is written as its value.
    fn const_key(&mut self, key: &mut Expr) -> Result<()> {
        let named = match &key.kind {
            ExprKind::Name(name) => self.const_at(name).is_some(),
            ExprKind::Dot(..) => self.dotted_const(key, key.line)?.is_some(),
            _ => false,
        };
        if named {
            key.kind = match self.eval(key)? {
                Value::Int(v) => ExprKind::Int(v),
                Value::Bool(v) => ExprKind::Bool(v),
                Value::Char(v) => ExprKind::Char(v),
                Value::Str(v) => ExprKind::Str(v),
                _ => return Ok(()),
            };
        }
        Ok(())
    }

    /// The keys of a fixed map, when they are known here: a literal, a constant, or a `var` made from one.
    fn fixed_keys(&self, base: &Expr) -> Option<Vec<String>> {
        match &base.kind {
            ExprKind::MapLit { keys, .. } => keys.iter().map(literal_key).collect(),
            ExprKind::Name(name) => self.lookup(name).and_then(|local| self.fixed_locals.get(&local.id).cloned()),
            _ => None,
        }
    }

    /// `m['X']` with a key that is written out, but is not in the map, can never work.
    fn fixed_key_there(&self, base: &Expr, index: &Expr, line: usize) -> Result<()> {
        if let (Some(keys), Some(key)) = (self.fixed_keys(base), literal_key(index)) {
            if !keys.contains(&key) {
                let message = format!("the fixed map has no key {key}; it has {}", keys.join(", "));
                return Err(Error::new(line, "bad-key", message));
            }
        }
        Ok(())
    }

    /// What a loop or `get` gives for an item: a copy when it can be copied, `&str` for text, else a borrow.
    pub(super) fn item_type(&mut self, ty: Ty) -> Ty {
        if self.types.copyable(ty) {
            ty
        } else if self.kind(ty) == K::Str {
            REF_STR
        } else {
            self.ref_to(ty)
        }
    }

    /// `Vec<Tag>`, where `Tag` wrote `fn as<ascii>`.
    fn holds_ascii_class(&mut self, ty: Ty) -> bool {
        let parts = self.types.parts(ty).map(|(_, parts)| parts).unwrap_or_default();
        parts.into_iter().any(|part| matches!(self.types.parts(part), Some((Head::Struct(_) | Head::Union(_), _))) && self.has_conversion(part, ASCII, false) || self.holds_ascii_class(part))
    }

    /// Does this have the free `as<ascii>`? Numbers, `bool`, `ascii` and its letters, and what is made only of them (section 10).
    fn ascii_showable(&self, ty: Ty) -> bool {
        match self.kind(ty) {
            K::Int | K::Float | K::Bool | K::Ascii | K::RefAscii | K::Achar => true,
            K::Con(head) => {
                // A collection of std shows only its items. A class without type arguments, such as a path, may show any letter.
                let made_of = match head {
                    Head::Ref | Head::RefMut | Head::Tuple | Head::Optional | Head::Result | Head::Vec | Head::Array(_) | Head::Slice | Head::FixedMap(_) => true,
                    Head::Struct(id) => crate::mode::std_line(self.struct_decls[id].line),
                    _ => false,
                };
                let parts = self.types.parts(ty).map(|(_, parts)| parts).unwrap_or_default();
                made_of && (!parts.is_empty() || head == Head::Tuple) && parts.iter().all(|part| self.ascii_showable(*part))
            }
            _ => false,
        }
    }

    /// The three cases of the spec where indexing cannot panic, so it needs no `!`.
    fn index_safe(&mut self, base: &Expr, index: &Expr) -> bool {
        let (peeled, _) = self.peel(base.ty);
        // `twice([1, 2])[3]`: the call knows the size of what it gives.
        let peeled = self.types.with_consts(peeled);
        // A key of a fixed map that is written out and known to be there (section 9).
        if matches!(self.types.parts(peeled), Some((Head::FixedMap(_), _))) {
            return match (self.fixed_keys(base), literal_key(index)) {
                (Some(keys), Some(key)) => keys.contains(&key),
                _ => false,
            };
        }
        let array_size = match self.types.parts(peeled) {
            Some((Head::Array(size), _)) => Some(size),
            _ => None,
        };
        if let (Some(size), Some(position)) = (array_size, self.known_fits(index)) {
            return position >= 0 && self.size_reaches(size, position + 1, index.line);
        }
        let ExprKind::Name(var) = &index.kind else { return false };
        let Some(var) = self.lookup(var) else { return false };
        for safe in self.safe_loops.clone() {
            if safe.var_id != var.id {
                continue;
            }
            match safe.kind {
                SafeKind::Len(collection) => {
                    if let ExprKind::Name(name) = &base.kind {
                        if self.lookup(name).map(|local| local.id) == Some(collection) {
                            return true;
                        }
                    }
                }
                SafeKind::Size(id) => {
                    if array_size == Some(crate::types::SIZE_PARAM + id) {
                        return true;
                    }
                }
                SafeKind::Rows(_) | SafeKind::Cols(_) => {}
                SafeKind::Upto(end) => {
                    if let Some(size) = array_size {
                        if self.size_reaches(size, end, index.line) {
                            return true;
                        }
                    }
                }
            }
        }
        false
    }

    /// For `for i in 0..n`: when is every `i` a good position?
    fn safe_kind(&self, from: &Expr, to: &Expr, inclusive: bool, body: &Block) -> Option<SafeKind> {
        if self.known_fits(from) != Some(0) {
            return None;
        }
        if let Some(end) = self.known_fits(to) {
            return Some(SafeKind::Upto(if inclusive { end + 1 } else { end }));
        }
        if inclusive {
            return None;
        }
        if let ExprKind::ConstParam { id, .. } = &to.kind {
            return Some(SafeKind::Size(*id));
        }
        if let ExprKind::Name(word) = &to.kind {
            if self.lookup(word).is_none() {
                let ty = self.type_params.iter().rev().find_map(|map| map.get(word).copied())?;
                let Some((Head::Param(id), _)) = self.types.parts(ty) else { return None };
                self.types.params[id].const_ty?;
                return Some(SafeKind::Size(id));
            }
        }
        if let Some(kind) = self.grid_side(to, body) {
            return Some(kind);
        }
        let ExprKind::Method { target, path, args, .. } = &to.kind else { return None };
        if path.len() != 1 || path[0] != "len" || !args.is_empty() {
            return None;
        }
        let ExprKind::Name(name) = &target.kind else { return None };
        let local = self.lookup(name)?;
        let (peeled, _) = self.peel(local.ty);
        let is_list = matches!(self.types.parts(peeled), Some((Head::Vec | Head::Array(_) | Head::Slice, _)));
        if !is_list && !matches!(self.kind(peeled), K::Ascii | K::RefAscii) {
            return None;
        }
        if self.changes_length(body, name, if is_list { "Vec" } else { "ascii" }) {
            return None;
        }
        Some(SafeKind::Len(local.id))
    }

    /// `g.rows()` or `g.cols()` where `g` is a plain name, as a call with the grid as `self`, and `body` puts no other grid there.
    /// A class that wrote `$index_inside` (the `Grid` of std does) says with it what its `rows` and `cols` are.
    fn grid_side(&self, to: &Expr, body: &Block) -> Option<SafeKind> {
        let ExprKind::Call { name, args, .. } = &to.kind else { return None };
        let (class, side) = name.strip_prefix("glob.")?.rsplit_once('.')?;
        let [grid] = args.as_slice() else { return None };
        let grid = Self::lent_name(&grid.value)?;
        let id = self.lookup(grid)?.id;
        let kind = match side { "rows" => SafeKind::Rows(id), "cols" => SafeKind::Cols(id), _ => return None };
        let safe = self.fns.contains_key(&format!("{class}.$index_inside")) && !self.replaces_grid(&mut |visit| body.walk(visit), grid, class);
        safe.then_some(kind)
    }

    /// Can this method change the length of a list? Its signature says it: `&mut self` in a block for its type (`kind`: `Vec` or `ascii`). A line of
    /// the block `[T]` or of a lazy list cannot, and neither can a block of a program, whose `&mut self` is a `&mut [T]`. A name that no
    /// block has is a function of the program that is called with a dot: it may change everything.
    fn can_resize(&self, method: &str, kind: &str) -> bool {
        let mut known = method == "clone";
        for (key, sig) in &self.fns {
            let plain = key.split('#').next().unwrap_or(key);
            let Some(owner) = plain.strip_suffix(method).and_then(|rest| rest.strip_suffix('.')) else { continue };
            let owner = owner.rsplit('.').next().unwrap_or(owner);
            if owner != kind && !matches!(owner, "[" | "$Iter") {
                continue;
            }
            known = true;
            let changed = match sig.params.first().and_then(|first| self.types.parts(*first)) {
                Some((Head::RefMut, parts)) => parts[0],
                _ => continue,
            };
            if owner == "ascii" || owner == "Vec" && (crate::native::has(plain) || !matches!(self.types.parts(changed), Some((Head::Slice, _)))) {
                return true;
            }
        }
        !known
    }

    /// Can anything in this block change the length of the list called `name`? Any use of the bare name
    /// that is not a plain read counts, because it can hand the list on, for example as `var r: &mut Vec<i32> = items`.
    fn changes_length(&self, body: &Block, name: &str, kind: &str) -> bool {
        let is_name = |expr: &Expr| matches!(&expr.kind, ExprKind::Name(other) if other == name);
        let (mut uses, mut reads) = (0, 0);
        let mut found = false;
        body.walk(&mut |expr| {
            match &expr.kind {
                ExprKind::Name(other) if other == name => uses += 1,
                ExprKind::Method { target, path, .. } if is_name(target) => {
                    if self.can_resize(&path.join("."), kind) || path.iter().any(|part| part == "&mut") {
                        found = true;
                    } else {
                        reads += 1;
                    }
                }
                ExprKind::Index(base, _) | ExprKind::Field(base, _) | ExprKind::Unary(UnOp::Borrow, base)
                    if is_name(base) =>
                {
                    reads += 1
                }
                ExprKind::Binary(_, left, right) => reads += is_name(left) as usize + is_name(right) as usize,
                _ => {}
            }
            true
        });
        found || uses > reads
    }

    /// Is this a range, written there or kept as a value?
    pub(super) fn is_range(&mut self, expr: &Expr) -> bool {
        matches!(expr.kind, ExprKind::Range { .. } | ExprKind::OpenRange { .. }) || self.is_kept_range(expr)
    }

    /// Is this a range that is kept as a value (a variable, a field), of any of the four kinds?
    fn is_kept_range(&mut self, expr: &Expr) -> bool {
        if matches!(expr.kind, ExprKind::Range { .. } | ExprKind::OpenRange { .. }) {
            return false;
        }
        self.peek_type(expr).is_some_and(|ty| matches!(self.types.parts(self.peel(ty).0), Some((Head::Range | Head::RangeFrom | Head::RangeTo | Head::RangeFull, _))))
    }

    fn part_not_borrowed(line: usize) -> Error {
        Error::new(line, "slice-needs-borrow", "a part of a list is a slice, which is always borrowed: write `&list[...]`, or `&mut list[...]` to change it")
    }

    /// What `base[range]` is, which stands behind `&` or `&mut`: a slice, or an `&ascii`.
    fn part_of(&mut self, base_ty: Ty, index: &mut Expr, line: usize) -> Result<Ty> {
        // `&text[a..b]`: the ends are positions in the text (section 9).
        if matches!(self.kind(self.peel(base_ty).0), K::Str | K::RefStr) {
            let found = self.expr(index, None)?;
            if let Some(item) = self.types.parts(found).and_then(|(_, parts)| parts.first().copied()) {
                if self.kind(item) != K::StrPos {
                    let message = format!("the ends of a part of a `str` are positions (`StrPos`), such as `text.find(..)` gives, but this is {}", self.types.describe(item));
                    return Err(Error::new(line, "type-mismatch", message));
                }
            }
            if !matches!(index.kind, ExprKind::OpenRange { from: None, to: None, .. }) {
                self.note_panic(line, "a part of a text panics when a position is not in it");
            }
            return Ok(REF_STR);
        }
        if self.is_kept_range(index) {
            // A range kept in a variable, a field or a parameter (spec issue 95): its numbers are `usize`.
            let found = self.expr(index, None)?;
            let item = self.types.parts(found).and_then(|(_, parts)| parts.first().copied());
            if let Some(item) = item {
                self.unify(Ty::Prim(Prim::Usize), item, line, "the range of a part of a list")?;
            }
        } else {
            self.range_ends(index)?;
        }
        let (list, _) = self.peel(base_ty);
        let part = match self.types.parts(list) {
            Some((Head::Vec | Head::Array(_) | Head::Slice, parts)) => self.types.con(Head::Slice, vec![parts[0]]),
            _ if matches!(self.kind(list), K::Ascii | K::RefAscii) => REF_ASCII,
            _ => return Err(Error::not_supported(line, &format!("a part with a range on {} is", self.types.describe(base_ty)))),
        };
        // `&list[..]` is all of it, which is always there.
        if !matches!(index.kind, ExprKind::OpenRange { from: None, to: None, .. }) {
            self.note_panic(line, "a part of a list panics when the range is outside it");
        }
        Ok(part)
    }

    /// The ends of a range for a part of a list: whole numbers of the same type.
    pub(super) fn range_ends(&mut self, range: &mut Expr) -> Result<()> {
        let line = range.line;
        let (from, to) = match &mut range.kind {
            ExprKind::Range { from, to, .. } => (Some(from), Some(to)),
            ExprKind::OpenRange { from, to, .. } => (from.as_mut(), to.as_mut()),
            _ => unreachable!("a range"),
        };
        let mut ends = Vec::new();
        for end in [from, to].into_iter().flatten() {
            let ty = self.expr(end, None)?;
            let ty = self.open_number(end, ty);
            if self.kind(ty) != K::Int {
                let message = format!("the ends of a range are whole numbers, but this is {}", self.types.describe(ty));
                return Err(Error::new(line, "type-mismatch", message));
            }
            ends.push(ty);
        }
        if let [a, b] = ends[..] {
            self.unify(a, b, line, "both ends of the range")?;
        }
        Ok(())
    }

    /// `"..."` or `a"..."`, whose type follows the other items of a list.
    fn text_literal(expr: &Expr) -> bool {
        matches!(expr.kind, ExprKind::Str(_) | ExprKind::AsciiStr(_))
    }

    /// The number inside a borrowed number (`&i32` is `i32`), else the type itself.
    pub(super) fn plain_number(&self, ty: Ty) -> Ty {
        match self.types.parts(ty) {
            Some((Head::Ref | Head::RefMut, parts)) if matches!(self.kind(parts[0]), K::Int | K::Float | K::Bool) => parts[0],
            _ => ty,
        }
    }

    /// A borrowed number stands for its value (section 3): wraps the expression so that it is read.
    pub(super) fn open_number(&mut self, expr: &mut Expr, ty: Ty) -> Ty {
        if let Some((Head::Ref | Head::RefMut, parts)) = self.types.parts(ty) {
            let copy_param = matches!(self.types.parts(parts[0]), Some((Head::Param(_), _))) && self.types.copyable(parts[0]);
            if copy_param || matches!(self.kind(parts[0]), K::Int | K::Float | K::Bool) {
                let line = expr.line;
                let inner = std::mem::replace(expr, Expr::new(ExprKind::None, line));
                *expr = Expr::typed(ExprKind::Unary(UnOp::Deref, Box::new(inner)), line, parts[0]);
                return parts[0];
            }
        }
        ty
    }

    /// A checked number of a pattern as a plain number: a limit is written out (spec issue 48), and `5u8` has its type by now.
    fn plain_literal(value: &mut Expr) {
        match &value.kind {
            ExprKind::Limit { prim, name } => {
                if let Value::Int(number) = limit_value(*prim, name) {
                    value.kind = ExprKind::Int(number);
                }
            }
            ExprKind::Suffixed(inner, _) => {
                if let Some(number) = crate::matching::whole(inner) {
                    value.kind = ExprKind::Int(number);
                }
            }
            _ => {}
        }
    }

    /// Is there a pattern for a `Vec` or a class in this one? Rust cannot look into those in one step, so they are checked with a guard.
    /// The pattern itself does not count at the top of `a | b`.
    fn has_slot(&self, pat: &Pattern, top: bool) -> bool {
        match &pat.kind {
            PatKind::Some(inner) | PatKind::Ok(inner) | PatKind::Err(inner) => self.has_slot(inner, false),
            PatKind::Down { .. } => true,
            PatKind::List { items, .. } => !top && pat.needs_slot(&self.types) || items.iter().any(|item| self.has_slot(item, false)),
            PatKind::Tuple(items) | PatKind::Or(items) | PatKind::Case { items, .. } => items.iter().any(|item| self.has_slot(item, false)),
            _ => false,
        }
    }

    /// Does this pattern have a text pattern somewhere inside?
    fn has_text(pat: &Pattern) -> bool {
        match &pat.kind {
            PatKind::Lit(value) => matches!(value.kind, ExprKind::Str(_) | ExprKind::AsciiStr(_)),
            PatKind::FStr { .. } | PatKind::Same(_) | PatKind::Equal(..) => true,
            PatKind::Some(inner) | PatKind::Ok(inner) | PatKind::Err(inner) => Self::has_text(inner),
            PatKind::Tuple(items) | PatKind::Or(items) | PatKind::List { items, .. } | PatKind::Case { items, .. } => items.iter().any(Self::has_text),
            _ => false,
        }
    }

    /// `nums...` in a list or a map: the type of each item, and for a plain `[...]` how many there are.
    /// `&set` where a list is read: the items of its `cat fn iter` (section 9). `Copied` when they come from there.
    fn class_spread(&mut self, value: &mut Expr) -> SpreadHow {
        let before = matches!(value.kind, ExprKind::Method { .. });
        self.for_class_iter(value);
        if !before && matches!(value.kind, ExprKind::Method { .. }) { SpreadHow::Copied } else { SpreadHow::Unknown }
    }

    /// An item of `&set...` or `&map...`: what can be copied is copied, also in each part of a pair (section 3).
    fn copied_item(&mut self, item: Ty) -> Ty {
        match self.types.parts(item) {
            Some((Head::Ref, parts)) if self.types.copyable(parts[0]) => parts[0],
            Some((Head::Tuple, parts)) => {
                let parts = parts.into_iter().map(|part| self.copied_item(part)).collect();
                self.types.con(Head::Tuple, parts)
            }
            _ => item,
        }
    }

    /// `Vec<(&i32, &i32)>` from `&map...`: borrows are asked for, so nothing is copied.
    /// And the other way: `total(nums.iter.&())` for `impl Iterator<i32>` copies what can be copied, as `total(&nums)` does.
    fn lent_item(&mut self, item: &mut Expr, given: Ty, wanted: Ty) -> Ty {
        if let ExprKind::Spread { how: how @ SpreadHow::Lazy, .. } = &mut item.kind {
            let copied = self.copied_item(given);
            let asks = match self.types.parts(copied) {
                Some((Head::Tuple, _)) => self.same_type(copied, wanted),
                _ => self.kind(wanted) != K::Any && !matches!(self.types.parts(wanted), Some((Head::Ref, _))),
            };
            if asks && !self.same_type(copied, given) {
                *how = SpreadHow::Copied;
                item.ty = self.types.con(Head::Iter, vec![copied]);
                return copied;
            }
            return given;
        }
        let ExprKind::Spread { value, how: how @ SpreadHow::Copied } = &mut item.kind else { return given };
        let source = match &value.kind { ExprKind::Unary(UnOp::Borrow, inner) => inner.ty, _ => value.ty };
        let lent = |this: &Self, ty: Ty| matches!(this.types.parts(ty), Some((Head::Ref, _)));
        let asks = match (self.types.parts(self.types.resolved(wanted)), self.types.parts(given)) {
            (Some((Head::Tuple, wanted)), Some((Head::Tuple, given))) => wanted.len() == given.len() && wanted.iter().zip(&given).any(|(wanted, given)| lent(self, *wanted) && !lent(self, *given)),
            _ => lent(self, wanted) && !lent(self, given),
        };
        match self.types.parts(source) {
            Some((Head::Iter, parts)) if asks => {
                *how = SpreadHow::Lazy;
                parts[0]
            }
            _ => given,
        }
    }

    fn spread_item(&mut self, item: &mut Expr, into_array: bool, wanted: Option<Ty>) -> Result<(Ty, usize)> {
        let line = item.line;
        let ExprKind::Spread { value, how } = &mut item.kind else { unreachable!("a spread") };
        let mut borrowed = matches!(value.kind, ExprKind::Unary(UnOp::Borrow, _));
        let source = match &mut value.kind {
            ExprKind::Unary(UnOp::Borrow, inner) => inner,
            _ => value,
        };
        // A class that wrote `to_spread()` spreads as the list that it gives (`Map`, `Set` and `Deque` of std do), and so does a fixed map.
        let known = if matches!(&source.kind, ExprKind::Name(name) if self.lookup(name).is_none()) { self.place_ok = true; Some(self.expr(source, None)?) } else { self.peek_type(source) };
        let listed = matches!(source.kind, ExprKind::MapLit { .. }) || known.is_some_and(|ty| match self.types.parts(self.peel(ty).0) {
            Some((Head::Struct(id), _)) => self.fns.contains_key(&format!("{}.to_spread", self.types.structs[id].name)),
            Some((Head::FixedMap(_), _)) => self.has_built_in(ty, "to_spread"),
            _ => false,
        });
        if listed {
            let taken = std::mem::replace(&mut **source, Expr::new(ExprKind::Unit, line));
            **source = Expr::new(ExprKind::Method { target: Box::new(taken), path: vec!["to_spread".to_string()], marked: false, args: Vec::new(), opens: false }, line);
            borrowed = false;
        } else if !into_array && matches!(how, SpreadHow::Unknown) {
            *how = self.class_spread(value);
            borrowed &= matches!(how, SpreadHow::Unknown);
        }
        let copies = matches!(how, SpreadHow::Copied);
        let source = match &mut value.kind {
            ExprKind::Unary(UnOp::Borrow, inner) => inner,
            _ => value,
        };
        self.iter_ok = true;
        self.place_ok = true;
        // `["x": [1]]` for a `Map<str, Vec<i32>>`: a list that is written here sees the type that its items must have.
        let list = matches!(source.kind, ExprKind::VecLit(_) | ExprKind::ArrayLit(_));
        let wanted = wanted.filter(|item| list && !borrowed && !self.types.is_open(*item)).map(|item| self.types.con(Head::Vec, vec![item]));
        let mut ty = self.expr(source, wanted)?;
        ty = self.items_of_result(source, ty)?;
        // A kept `Range<T>` or `RangeFrom<T>` is a lazy list of its numbers (spec issue 95).
        if let Some(item_ty) = self.kept_items(ty) {
            let taken = std::mem::replace(&mut **source, Expr::new(ExprKind::Unit, line));
            ty = self.types.con(Head::Iter, vec![item_ty]);
            **source = Expr::typed(ExprKind::RangeIter(Box::new(taken)), line, ty);
        }
        // Your own iterator is a lazy list of its items (section 9).
        if matches!(self.types.parts(ty), Some((Head::Struct(_), _))) {
            if let Some(item_ty) = self.class_items(ty) {
                ty = self.types.con(Head::Iter, vec![item_ty]);
                source.ty = ty;
            }
        }
        let (inner, how_borrowed) = self.peel(ty);
        // `Vec[pair...]`: a tuple spreads as the array `[pair...]`.
        if !into_array && matches!(self.types.parts(inner), Some((Head::Tuple, parts)) if !parts.is_empty()) {
            let tuple = std::mem::replace(&mut **value, Expr::new(ExprKind::Unit, line));
            **value = Expr::new(ExprKind::ArrayLit(vec![Expr::new(ExprKind::Spread { value: Box::new(tuple), how: SpreadHow::Unknown }, line)]), line);
            return self.spread_item(item, false, None);
        }
        let borrowed = borrowed || how_borrowed.is_some();
        let item_of = |this: &mut Self, elem: Ty| if this.types.copyable(elem) { elem } else { this.ref_to(elem) };
        let text = |this: &Self, elem: Ty| this.kind(elem) == K::Str;
        if into_array {
            let (size, tuple, elem) = match self.types.parts(inner) {
                Some((Head::Array(size), parts)) => (size, false, parts[0]),
                Some((Head::Tuple, parts)) if !parts.is_empty() => {
                    for part in &parts[1..] {
                        self.unify(parts[0], *part, line, "the items of a tuple that is spread")?;
                    }
                    (parts.len(), true, parts[0])
                }
                _ => {
                    let message = format!(
                        "a plain `[...]` is an array, so its size must be known; {} has no known size, write `Vec[...]`",
                        self.types.describe(ty)
                    );
                    return Err(Error::new(line, "type-mismatch", message));
                }
            };
            *how = SpreadHow::Fixed { size, tuple, borrowed };
            item.ty = if borrowed { item_of(self, elem) } else { elem };
            return Ok((item.ty, size));
        }
        // A text spreads as its letters (spec issue 39).
        match self.kind(inner) {
            K::Str | K::RefStr => {
                *how = SpreadHow::Letters { ascii: false };
                return Ok((CHAR, 0));
            }
            K::Ascii | K::RefAscii => {
                *how = SpreadHow::Letters { ascii: true };
                return Ok((ACHAR, 0));
            }
            _ => {}
        }
        match self.types.parts(inner) {
            Some((Head::Iter, parts)) => {
                // `&set...`: what can be copied is copied, as from a list.
                if copies {
                    *how = SpreadHow::Copied;
                    let given = self.copied_item(parts[0]);
                    item.ty = self.types.con(Head::Iter, vec![given]);
                    return Ok((given, 0));
                }
                *how = SpreadHow::Lazy;
                Ok((parts[0], 0))
            }
            Some((Head::Vec | Head::Array(_) | Head::Slice, parts)) => {
                let elem = parts[0];
                if borrowed || matches!(self.types.parts(inner), Some((Head::Slice, _))) {
                    *how = SpreadHow::Borrowed { copy: self.types.copyable(elem), text: text(self, elem) };
                    Ok((item_of(self, elem), 0))
                } else {
                    *how = SpreadHow::Owned;
                    Ok((elem, 0))
                }
            }
            _ => {
                let message = format!("{} cannot be spread; spread a list, a text, a range, a lazy list or a map", self.types.describe(ty));
                Err(Error::new(line, "type-mismatch", message))
            }
        }
    }

    /// What `read<T>()` can read: numbers, `str`, `char`, `bool`, and tuples of those.
    fn readable(&self, ty: Ty) -> bool {
        match self.kind(ty) {
            K::Int | K::Float | K::Str | K::Ascii | K::Char | K::Bool => true,
            K::Con(Head::Tuple) => {
                let parts = self.types.parts(ty).map(|(_, parts)| parts).unwrap_or_default();
                (1..=4).contains(&parts.len()) && parts.iter().all(|part| matches!(self.kind(*part), K::Int | K::Float | K::Str | K::Char | K::Bool))
            }
            _ => false,
        }
    }

    /// The value that a pattern takes apart. A text literal is only read, so it is an `&str`.
    fn scrutinee(&mut self, value: &mut Expr, pats: Vec<&mut Pattern>) -> Result<Ty> {
        let ty = self.matched_value(value)?;
        self.class_as_list(value, ty, pats)
    }

    /// `match deck { var Deck[first, rest...] => .. }`: the class is seen as a slice by its `fn as<&[T]>` (section 7).
    fn class_as_list(&mut self, value: &mut Expr, ty: Ty, mut pats: Vec<&mut Pattern>) -> Result<Ty> {
        let kinds = |pat: &mut Pattern| matches!(&pat.kind, PatKind::List { kind: ListPat::Class(_), .. } | PatKind::Repeat { kind: ListPat::Class(_), .. });
        if !pats.iter_mut().any(|pat| kinds(pat)) {
            return Ok(ty);
        }
        let held = match self.types.parts(self.peel(ty).0) {
            Some((Head::Struct(id), _)) => Some(id),
            _ => None,
        };
        for pat in pats {
            let line = pat.line;
            let (PatKind::List { kind, .. } | PatKind::Repeat { kind, .. }) = &mut pat.kind else { continue };
            let fits = match &*kind {
                ListPat::Class(name) => {
                    let Some(id) = self.struct_named(name) else {
                        return Err(Error::new(line, "unknown-name", format!("there is no class called `{name}`")));
                    };
                    Some(id) == held
                }
                _ => false,
            };
            if !fits {
                return Err(Error::new(line, "type-mismatch", format!("this list pattern does not fit {}", self.types.describe(ty))));
            }
            *kind = ListPat::Slice;
        }
        let class = self.types.structs[held.expect("a pattern fits it")].name.clone();
        let Some(view) = self.conversions_of(&class, "op_as_").into_iter().find(|(_, ret)| {
            matches!(self.types.parts(*ret), Some((Head::Ref, inner)) if matches!(self.types.parts(inner[0]), Some((Head::Slice, _))))
        }) else {
            let short = class.rsplit('.').next().unwrap_or(&class);
            let message = format!("`{short}` cannot be matched like a list; that needs a `fn as<&[T]>(&self) -> &[T]` in it (section 7)");
            return Err(Error::new(value.line, "no-method", message));
        };
        let line = value.line;
        let target = std::mem::replace(value, Expr::new(ExprKind::Unit, line));
        *value = Expr::new(ExprKind::Method { target: Box::new(Expr { kept: true, ..target }), path: vec![view.0], marked: false, args: Vec::new(), opens: false }, line);
        self.expr(value, None)
    }

    /// `Some(Deck[first, rest...])`: the part of the value gets a name, and the class is seen as a slice through it.
    fn class_part_as_list(&mut self, name: &str, ty: Ty, line: usize) -> Result<(ListPat, Ty)> {
        let class = self.peel(ty).0;
        self.list_parts += 1;
        let part = format!("__list{}", self.list_parts);
        let mut value = Expr::new(ExprKind::Name(part.clone()), line);
        value.ty = self.ref_to(class);
        let local = self.local(value.ty, false);
        self.scopes.push(std::iter::once((part.clone(), local)).collect());
        let mut pat = Pattern { kind: PatKind::List { kind: ListPat::Class(name.to_string()), items: Vec::new() }, line, ty };
        let seen = self.class_as_list(&mut value, class, vec![&mut pat]);
        self.scopes.pop();
        Ok((ListPat::Seen(part, class, Box::new(value)), seen?))
    }

    fn matched_value(&mut self, value: &mut Expr) -> Result<Ty> {
        match value.kind {
            ExprKind::Str(_) => self.expr(value, Some(REF_STR)),
            ExprKind::AsciiStr(_) => self.expr(value, Some(REF_ASCII)),
            _ => self.expr(value, None),
        }
    }

    /// The pattern of a place where the sides of `a | b` can become lines of their own.
    fn split_pattern(&mut self, pat: &mut Pattern, expected: Ty, binds: &mut Vec<(String, Local)>) -> Result<Vec<Pattern>> {
        let before = std::mem::replace(&mut self.may_split, true);
        let done = self.pattern(pat, expected, binds);
        self.may_split = before;
        done?;
        let sides = self.sides(pat);
        if sides.len() > 256 {
            return Err(Error::not_supported(pat.line, "a pattern with more than 256 ways through its `|` is"));
        }
        Ok(sides)
    }

    /// `(1, "a") | (1, "b")`: Rust tests a text, a variable, the items of a `Vec` and a class with a condition of the line, and one
    /// condition cannot know which side fits. So `A | B => body` is written as `A => body, B => body`. One pattern when no side needs it.
    fn sides(&self, pat: &Pattern) -> Vec<Pattern> {
        let with = |kind: PatKind| Pattern { kind, line: pat.line, ty: pat.ty };
        let each = |inner: &Pattern, make: fn(Box<Pattern>) -> PatKind| self.sides(inner).into_iter().map(|side| with(make(Box::new(side)))).collect();
        let row = |items: &[Pattern], make: &dyn Fn(Vec<Pattern>) -> PatKind| {
            let mut ways: Vec<Vec<Pattern>> = vec![Vec::new()];
            for item in items {
                let sides = self.sides(item);
                ways = ways.into_iter().take(257).flat_map(|way| sides.iter().map(move |side| way.iter().cloned().chain([side.clone()]).collect()).collect::<Vec<_>>()).collect();
            }
            ways.into_iter().map(|way| with(make(way))).collect()
        };
        match &pat.kind {
            PatKind::Some(inner) => each(inner, PatKind::Some),
            PatKind::Ok(inner) => each(inner, PatKind::Ok),
            PatKind::Err(inner) => each(inner, PatKind::Err),
            PatKind::Tuple(items) => row(items, &PatKind::Tuple),
            PatKind::List { kind, items } => row(items, &|items| PatKind::List { kind: kind.clone(), items }),
            PatKind::Case { path, items, union, case } => row(items, &|items| PatKind::Case { path: path.clone(), items, union: *union, case: *case }),
            PatKind::Or(alts) => {
                let sides: Vec<Pattern> = alts.iter().flat_map(|alt| self.sides(alt)).collect();
                if sides.len() > alts.len() || self.own_tests(alts) { sides } else { vec![pat.clone()] }
            }
            _ => vec![pat.clone()],
        }
    }

    /// Does a side of `a | b` need a test of its own?
    fn own_tests(&self, alts: &[Pattern]) -> bool {
        // Texts share one name and one test (`text_slot`).
        let text = |alt: &Pattern| matches!(&alt.kind, PatKind::FStr { .. }) || matches!(&alt.kind, PatKind::Lit(value) if matches!(value.kind, ExprKind::Str(_) | ExprKind::AsciiStr(_)));
        let seen = |alt: &Pattern| matches!(&alt.kind, PatKind::List { kind: ListPat::Seen(..), .. });
        if alts.iter().all(text) {
            return false;
        }
        alts.iter().any(|alt| Self::has_text(alt) || self.has_slot(alt, true) || seen(alt) || alt.is_list() != alts[0].is_list())
    }

    fn match_expr(&mut self, scrutinee: &mut Expr, arms: &mut Vec<Arm>, expect: Option<Ty>, line: usize) -> Result<Ty> {
        let scrut_ty = if Pattern::all_lists(&arms.iter().map(|arm| &arm.pat).collect::<Vec<_>>()) {
            self.scrutinee(scrutinee, arms.iter_mut().map(|arm| &mut arm.pat).collect())?
        } else {
            self.matched_value(scrutinee)?
        };
        // `match n { 1 => ... }` on an `&i32` looks at the number.
        let scrut_ty = self.open_number(scrutinee, scrut_ty);
        if matches!(self.kind(scrut_ty), K::Void | K::Never) {
            return Err(Error::new(scrutinee.line, "type-mismatch", "this has no value to match on"));
        }
        let mut result = Ty::Never;
        let mut rows = matching::Rows::default();
        // The classes that an arm went down to, and whether it takes their children too.
        let mut downs: Vec<(usize, bool)> = Vec::new();
        let mut written = Vec::new();
        for arm in arms.iter_mut() {
            let mut binds = Vec::new();
            let sides = self.split_pattern(&mut arm.pat, scrut_ty, &mut binds)?;
            for side in &sides {
                let PatKind::Down { how, class, root, .. } = side.kind else { continue };
                if how == DownHow::Joined { continue; }
                let class = self.down_place(root, class);
                // An arm for a class above, with its children, takes the objects of this one too.
                let too = matches!(how, DownHow::RefAny | DownHow::RefMutAny | DownHow::BoxAny);
                if downs.iter().any(|(known, children)| *known == class && (*children || !too) || *children && class < self.types.structs.len() && self.is_ancestor(*known, class)) {
                    return Err(Error::new(arm.line, "unreachable-arm", "an earlier arm already takes everything this one could"));
                }
                if arm.guard.is_none() {
                    downs.push((class, too));
                }
            }
            self.scopes.push(binds.into_iter().collect());
            let body = self.arm_body(arm, expect.or_else(|| (!matches!(self.kind(result), K::Void | K::Never)).then_some(result)));
            self.scopes.pop();
            let body = body?;
            result = self.unify(result, body, arm.body.line, "the arms of `match`")?;
            let covers = arm.guard.is_none();
            let reached: Vec<bool> = sides.iter().map(|side| rows.add(side, covers, &self.types)).collect();
            if !reached.contains(&true) {
                return Err(Error::new(arm.line, "unreachable-arm", "an earlier arm already takes everything this one could"));
            }
            written.push(sides);
        }
        // The body was checked once, with the names that every side gives.
        if written.iter().any(|sides| sides.len() > 1) {
            let lines = std::mem::take(arms);
            *arms = lines.into_iter().zip(written).flat_map(|(arm, sides)| sides.into_iter().map(move |pat| Arm { pat, ..arm.clone() })).collect();
        }
        if let Some(missing) = rows.missing(&self.types) {
            let shown: Vec<String> = missing.iter().take(3).map(|gap| format!("`{gap}`")).collect();
            let message = match &shown[..] {
                _ if missing.is_empty() || missing.iter().any(|gap| gap == "_") => "this `match` does not cover every value; add an `else`".to_string(),
                _ => format!("this `match` does not cover every case; {}{} {} missing: add {} or `else`", shown.join(", "), if missing.len() > 3 { " and others" } else { "" }, if missing.len() == 1 { "is" } else { "are" }, if missing.len() == 1 { "it" } else { "them" }),
            };
            return Err(Error::new(line, "not-covered", message));
        }
        Ok(result)
    }

    /// A row of `&&` with patterns in it, and the code that sees the names of the patterns (section 7).
    fn in_row<T>(&mut self, cond: &mut Expr, body: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        let depth = self.scopes.len();
        let mut changed = HashSet::new();
        let facts: Vec<String> = Self::nonzero_facts(cond, true).into_iter().map(str::to_string).collect();
        cond.walk(&mut |expr| {
            changed.extend(facts.iter().filter(|name| Self::changes_here(expr, name)).cloned());
            true
        });
        let mut checked = Vec::new();
        let result = self.row_part(cond, &changed, &mut checked).and_then(|()| body(self));
        self.scopes.truncate(depth);
        for id in checked {
            self.end_check(id);
        }
        result
    }

    /// One part after the other: what a pattern finds, and what a comparison with 0 says, holds for everything to the right.
    fn row_part(&mut self, cond: &mut Expr, changed: &HashSet<String>, checked: &mut Vec<usize>) -> Result<()> {
        let line = cond.line;
        match &mut cond.kind {
            ExprKind::Binary(BinOp::And, left, right) => {
                self.row_part(left, changed, checked)?;
                self.row_part(right, changed, checked)?;
            }
            ExprKind::PatCond { pat, value } => {
                let value_ty = self.scrutinee(value, vec![pat])?;
                if matches!(self.kind(value_ty), K::Void | K::Never) {
                    return Err(Error::new(value.line, "type-mismatch", "this has no value to take apart"));
                }
                let mut binds = Vec::new();
                let sides = self.split_pattern(pat, value_ty, &mut binds)?;
                if sides.len() > 1 && !binds.is_empty() {
                    return Err(Error::not_supported(line, "write a `match`; a new name in both sides of this `a | b`, in a row of `&&`, is"));
                }
                if matching::irrefutable(pat, &self.types) {
                    let message = "this pattern always matches, so it is no condition; use `var` before the `if`, or inside of it";
                    return Err(Error::new(line, "always-matches", message));
                }
                self.scopes.push(binds.into_iter().collect());
                if sides.len() > 1 {
                    let says = |yes: bool| Expr::typed(ExprKind::Bool(yes), line, BOOL);
                    let mut arms: Vec<Arm> = sides.into_iter().map(|pat| Arm { pat, guard: None, body: says(true), line }).collect();
                    arms.push(Arm { pat: Pattern { kind: PatKind::Else, line, ty: value_ty }, guard: None, body: says(false), line });
                    let scrutinee = std::mem::replace(value, Box::new(Expr::new(ExprKind::Unit, line)));
                    cond.kind = ExprKind::Match { scrutinee, arms };
                }
            }
            _ => {
                let ty = self.expr(cond, None)?;
                self.unify(BOOL, ty, line, "a part of the condition")?;
                for name in Self::nonzero_facts(cond, true).into_iter().filter(|name| !changed.contains(*name)) {
                    if let Some(id) = self.checked_id(name) {
                        self.nonzero.push((id, name.to_string()));
                        checked.push(id);
                    }
                }
            }
        }
        cond.ty = BOOL;
        Ok(())
    }

    fn arm_body(&mut self, arm: &mut Arm, expect: Option<Ty>) -> Result<Ty> {
        if let Some(guard) = arm.guard.as_mut().filter(|guard| guard.has_pattern()) {
            let body = &mut arm.body;
            let found = self.in_row(guard, |this| this.ending(body, expect))?;
            self.lent_box_in_guard(arm)?;
            return Ok(found);
        }
        if let Some(guard) = &mut arm.guard {
            let ty = self.expr(guard, None)?;
            self.unify(BOOL, ty, guard.line, "the condition of a match arm")?;
        }
        self.lent_box_in_guard(arm)?;
        self.ending(&mut arm.body, expect)
    }

    /// `var b: Box<Boss> if lent(&b)`: the condition only looks at the object, and the `Box<Boss>` is made after it. So there is no
    /// `&Box<Boss>` to give away yet, only the `Boss` itself.
    fn lent_box_in_guard(&self, arm: &Arm) -> Result<()> {
        fn boxes(pat: &Pattern, found: &mut Vec<String>) {
            match &pat.kind {
                PatKind::Down { name, how: DownHow::Box | DownHow::BoxAny, .. } => found.push(name.clone()),
                PatKind::Some(inner) | PatKind::Ok(inner) | PatKind::Err(inner) => boxes(inner, found),
                PatKind::Tuple(items) | PatKind::Or(items) | PatKind::List { items, .. } | PatKind::Case { items, .. } => items.iter().for_each(|item| boxes(item, found)),
                _ => {}
            }
        }
        if arm.guard.is_some() && arm.pat.joins() {
            return Err(Error::not_supported(arm.line, "a condition after a name for some of the joined errors, as in `var Err(e: A | B) if ..`, is"));
        }
        let mut names = Vec::new();
        boxes(&arm.pat, &mut names);
        let (Some(guard), false) = (&arm.guard, names.is_empty()) else { return Ok(()) };
        let given = |value: &Expr| match &value.kind {
            ExprKind::Unary(UnOp::Borrow, inner) => match &inner.kind {
                ExprKind::Name(name) if names.contains(name) && matches!(self.types.parts(self.types.resolved(value.ty)), Some((Head::Ref, parts)) if matches!(self.types.parts(parts[0]), Some((Head::Box, _)))) => Some((value.line, name.clone())),
                _ => None,
            },
            _ => None,
        };
        let mut found = None;
        guard.walk(&mut |part| {
            match &part.kind {
                ExprKind::Call { args, .. } | ExprKind::Method { args, .. } | ExprKind::CallField { args, .. } | ExprKind::CallValue { args, .. } => found = found.take().or_else(|| args.iter().find_map(|arg| given(&arg.value))),
                ExprKind::BoundCall { args, .. } | ExprKind::BoundStatic { args, .. } => found = found.take().or_else(|| args.iter().find_map(given)),
                _ => {}
            }
            true
        });
        match found {
            Some((line, name)) => Err(Error::not_supported(line, &format!("giving `&{name}` as a borrow of the `Box` in the condition of a match line is"))),
            None => Ok(()),
        }
    }

    /// Checks a pattern against the type it must match, and collects the names it makes.
    fn pattern(&mut self, pat: &mut Pattern, expected: Ty, binds: &mut Vec<(String, Local)>) -> Result<()> {
        let line = pat.line;
        let _file = crate::files::at(line);
        pat.ty = expected;
        let copied = std::mem::take(&mut self.copied_part);
        // `Err(e: Missing)` on a joined error is the case `Missing(var e)` (step Eb).
        self.library_case_pattern(pat)?;
        self.joined_pattern(pat, expected)?;
        self.typed_name(pat, expected);
        let side = if matches!(pat.kind, PatKind::Err(_)) { 1 } else { 0 };
        match &mut pat.kind {
            PatKind::Else => {}
            // `Ok()`: the nothing inside must be a `void` (step C7).
            PatKind::Nothing => {
                self.unify(Ty::Prim(Prim::Void), expected, line, "this pattern")?;
            }
            // `e: Missing | BadNumber`, inside one case of a bigger joined error.
            PatKind::Down { name, mutable, class, how: DownHow::Joined, .. } => {
                let bound = self.types.con(Head::Union(*class), Vec::new());
                let local = self.local(bound, *mutable);
                binds.push((name.clone(), local));
            }
            // `var boss: &Boss` goes down from `any` (step Ab).
            PatKind::Down { name, mutable, ty, class, root, how } => {
                if binds.iter().any(|(other, _)| other == name) {
                    let message = format!("`{name}` is already used in this pattern");
                    return Err(Error::new(line, "name-taken", message));
                }
                let (found, from, way, bound) = self.down_type(ty, expected, line)?;
                (*class, *root, *how) = (found, from, way);
                let local = self.local(bound, *mutable);
                binds.push((name.clone(), local));
            }
            PatKind::Bind { name, mutable, ty } => {
                if let Some(ty) = ty {
                    let written = self.resolve_type(ty)?;
                    self.unify(written, expected, line, "the type on this name")?;
                }
                if binds.iter().any(|(other, _)| other == name) {
                    let message = format!("`{name}` is already used in this pattern");
                    return Err(Error::new(line, "name-taken", message));
                }
                let local = self.local(expected, *mutable);
                if copied {
                    self.copied_names.insert(local.id);
                }
                binds.push((name.clone(), local));
            }
            // A fixed text matches `str`, `&str` and `ascii`, also behind a borrow (section 7).
            PatKind::Lit(value) if matches!(value.kind, ExprKind::Str(_) | ExprKind::AsciiStr(_)) => {
                let text = self.peel(expected).0;
                let ascii = matches!(self.kind(text), K::Ascii | K::RefAscii);
                if !matches!(self.kind(text), K::Str | K::RefStr) && !ascii {
                    let message = format!("this pattern is a text, but the value is {}", self.types.describe(expected));
                    return Err(Error::new(line, "type-mismatch", message));
                }
                if let (true, ExprKind::Str(text)) = (ascii, &value.kind) {
                    if !text.is_ascii() {
                        return Err(Error::new(line, "not-ascii", "this text is not ascii, so it never matches an `ascii`"));
                    }
                }
                value.ty = REF_STR;
            }
            PatKind::FStr { parts, texts, ascii: ascii_pattern } => {
                let text = self.peel(expected).0;
                let ascii = matches!(self.kind(text), K::Ascii | K::RefAscii);
                if !matches!(self.kind(text), K::Str | K::RefStr) && !ascii {
                    let message = format!("an f-string pattern takes apart a text, not {}", self.types.describe(expected));
                    return Err(Error::new(line, "type-mismatch", message));
                }
                if *ascii_pattern && !ascii {
                    let message = format!("an `af\"...\"` pattern takes apart an `ascii`, but this is {}", self.types.describe(expected));
                    return Err(Error::new(line, "type-mismatch", message));
                }
                // On `ascii` the fixed text must be ascii, or it could never match (section 7).
                if ascii && texts.iter().any(|text| !text.is_ascii()) {
                    return Err(Error::new(line, "not-ascii", "this text is not ascii, so it never matches an `ascii`"));
                }
                let (part_ty, part_kinds) = if ascii { (REF_ASCII, [K::Ascii, K::RefAscii]) } else { (REF_STR, [K::Str, K::RefStr]) };
                for part in parts.iter() {
                    if part.compare {
                        let Some(local) = self.lookup(&part.name) else {
                            let message = format!("there is no variable called `{}`; to name a new one, write `{{var {}}}`", part.name, part.name);
                            return Err(Error::new(line, "unknown-name", message));
                        };
                        if !part_kinds.contains(&self.kind(self.peel(local.ty).0)) {
                            let message = format!("`{}` is compared with a part of the text, but it is {}", part.name, self.types.describe(local.ty));
                            return Err(Error::new(line, "type-mismatch", message));
                        }
                        continue;
                    }
                    let ty = match &part.ty {
                        None => part_ty,
                        Some(name) => match Prim::from_name(name) {
                            Some(prim) if prim.is_int() || prim.is_float() => Ty::Prim(prim),
                            _ => {
                                let message = format!("`{{var {}: {name}}}`: a part can only be read as a number", part.name);
                                return Err(Error::new(line, "bad-pattern", message));
                            }
                        },
                    };
                    if binds.iter().any(|(other, _)| *other == part.name) {
                        let message = format!("`{}` is already used in this pattern", part.name);
                        return Err(Error::new(line, "name-taken", message));
                    }
                    let local = self.local(ty, false);
                    binds.push((part.name.clone(), local));
                }
            }
            PatKind::Repeat { kind, item, count } => {
                let known = self.eval_known(count)?;
                let Value::Int(count) = self.known_as(count, known, Prim::Usize)?.value else {
                    return Err(Error::new(line, "type-mismatch", "how many items there are is a `usize`"));
                };
                if count > 1000 {
                    return Err(Error::not_supported(line, "a pattern of more than 1000 items is"));
                }
                pat.kind = PatKind::List { kind: kind.clone(), items: vec![(**item).clone(); count as usize] };
                return self.pattern(pat, expected, binds);
            }
            PatKind::List { kind, items } => {
                let mut expected = expected;
                if let ListPat::Class(name) = kind {
                    let name = name.clone();
                    (*kind, expected) = self.class_part_as_list(&name, expected, line)?;
                    pat.ty = expected;
                }
                let (list, _) = self.peel(expected);
                let elem = match (self.types.parts(list), &*kind) {
                    (Some((Head::Vec, parts)), ListPat::Vec | ListPat::Slice)
                    | (Some((Head::Array(_), parts)), ListPat::Array | ListPat::Slice)
                    | (Some((Head::Slice, parts)), ListPat::Slice | ListPat::Seen(..)) => parts[0],
                    _ => {
                        let message = format!("this list pattern does not fit {}", self.types.describe(expected));
                        return Err(Error::new(line, "type-mismatch", message));
                    }
                };
                if items.iter().filter(|item| matches!(item.kind, PatKind::Rest(_))).count() > 1 {
                    return Err(Error::new(line, "bad-pattern", "a list pattern has at most one rest, `name...`"));
                }
                if let Some((Head::Array(size), _)) = self.types.parts(list).filter(|(head, _)| matches!(head, Head::Array(size) if *size < crate::types::SIZE_PARAM)) {
                    let rest = items.iter().any(|item| matches!(item.kind, PatKind::Rest(_)));
                    let named = items.len() - rest as usize;
                    if named > size || !rest && named < size {
                        let message = format!("this pattern takes {}{named} item{}, but {} has {size}, so it can never match", if rest { "at least " } else { "" }, if named == 1 { "" } else { "s" }, self.types.describe(list));
                        return Err(Error::new(line, "bad-pattern", message));
                    }
                }
                // What a name gets goes by how the list is held, as in every other pattern: `&mut` items on an `&mut`.
                let mutable = self.types.through_mut(expected);
                let item_ty = if mutable {
                    self.types.con(Head::RefMut, vec![elem])
                } else if self.types.copyable(elem) {
                    elem
                } else {
                    self.ref_to(elem)
                };
                let copies = !mutable && self.types.copyable(elem);
                for item in items.iter_mut() {
                    self.copied_part = copies;
                    match &item.kind {
                        PatKind::Rest(name) => {
                            self.copied_part = false;
                            let slice = self.types.con(Head::Slice, vec![elem]);
                            let slice = self.types.con(if mutable { Head::RefMut } else { Head::Ref }, vec![slice]);
                            item.ty = slice;
                            if let Some(name) = name {
                                if binds.iter().any(|(other, _)| other == name) {
                                    return Err(Error::new(item.line, "name-taken", format!("`{name}` is already used in this pattern")));
                                }
                                let local = self.local(slice, false);
                                binds.push((name.clone(), local));
                            }
                        }
                        PatKind::Bind { .. } | PatKind::Down { .. } | PatKind::Else | PatKind::Lit(_) | PatKind::Range { .. } | PatKind::Same(_) | PatKind::Equal(..) | PatKind::FStr { .. } => {
                            self.pattern(item, item_ty, binds)?;
                        }
                        // The list is behind a borrow, so what stands in an item is copied or borrowed, as in a match on `&x`.
                        PatKind::Some(_) | PatKind::None | PatKind::Ok(_) | PatKind::Err(_) | PatKind::Nothing | PatKind::Tuple(_) | PatKind::Case { .. } | PatKind::Or(_)
                        | PatKind::List { .. } | PatKind::Repeat { .. } => {
                            self.pattern(item, item_ty, binds)?;
                        }
                    }
                }
            }
            // Checked again in a later round: the right side is what the name was.
            PatKind::Equal(_, _, test) => {
                if let ExprKind::Binary(BinOp::Eq, _, wanted) = &test.kind {
                    let wanted = (**wanted).clone();
                    return self.equal_pattern(pat, wanted, expected);
                }
            }
            PatKind::Rest(_) => {
                return Err(Error::new(line, "bad-pattern", "`name...` only goes inside a list pattern"));
            }
            PatKind::Lit(value) => {
                let expected = self.compared(expected);
                let ty = self.expr(value, Some(expected))?;
                Self::plain_literal(value);
                if !matches!(self.kind(ty), K::Int | K::Char | K::Achar | K::Bool | K::Ordering) {
                    let wanted = (**value).clone();
                    return self.equal_pattern(pat, wanted, expected);
                }
                self.unify(expected, ty, line, "this pattern")?;
            }
            PatKind::Range { from, to, inclusive, after } => {
                let low = self.expr(from, None)?;
                let high = self.expr(to, None)?;
                Self::plain_literal(from);
                Self::plain_literal(to);
                if !matches!(self.kind(low), K::Int | K::Char) {
                    return Err(Error::new(line, "type-mismatch", "a range pattern is made of whole numbers or letters"));
                }
                self.unify(low, high, line, "both ends of the range")?;
                let empty = || Error::new(line, "bad-pattern", "this range holds nothing, so the pattern can never match");
                let expected = self.compared(expected);
                self.unify(expected, low, line, "this pattern")?;
                // `0<..10` is `1..10`: both ends are written out, so everything after this knows only ranges that have their start.
                if *after {
                    *after = false;
                    let first = crate::matching::whole(from);
                    match (&mut from.kind, first) {
                        (ExprKind::Char(c), _) => match (*c..=char::MAX).nth(1) {
                            Some(next) => *c = next,
                            None => return Err(empty()),
                        },
                        (kind, Some(first)) => *kind = ExprKind::Int(first + 1),
                        _ => return Err(Error::not_supported(line, "this start of a range pattern is")),
                    }
                }
                if let (Some(first), Some(last)) = (crate::matching::whole(from), crate::matching::whole(to)) {
                    if first > last || first == last && !*inclusive {
                        return Err(empty());
                    }
                }
            }
            // `Less` and `Ordering.Less`: the three values of an `Ordering`.
            PatKind::Same(name) | PatKind::Case { path: name, .. } if self.kind(expected) == K::Ordering && self.lookup(name).is_none() && matches!(name.strip_prefix("Ordering.").unwrap_or(name), "Less" | "Equal" | "Greater") => {
                pat.kind = PatKind::Lit(Box::new(Expr::new(ExprKind::Order(name.strip_prefix("Ordering.").unwrap_or(name).to_string()), line)));
                return self.pattern(pat, expected, binds);
            }
            PatKind::Case { path, items, .. } => {
                // `Boss.MAX_HP`: a constant of a class or a `cat` is compared with, like a plain constant.
                let is_case = |this: &Self, name: &str| this.union_of(expected).is_some_and(|id| this.case_index(id, name).is_some());
                if items.is_empty() && path.contains('.') && !is_case(self, path.rsplit('.').next().unwrap_or(path)) {
                    let mut names = path.split('.');
                    let first = Expr::new(ExprKind::Name(names.next().unwrap_or_default().to_string()), line);
                    let value = names.fold(first, |inner, name| Expr::new(ExprKind::Dot(Box::new(inner), name.to_string()), line));
                    if let Some(index) = self.dotted_const(&value, line)? {
                        pat.kind = PatKind::Same(format!("glob.{}", self.const_decls[index].name));
                        return self.pattern(pat, expected, binds);
                    }
                    // `a.LIMIT`: a variable of a `cat`, outside of functions.
                    let names: Vec<String> = path.split('.').map(str::to_string).collect();
                    if let Some((full, Found::Const, at)) = self.cat_path(&names[0], &names[1..], line)? {
                        if at + 2 == names.len() && self.globals.contains_key(&full) {
                            pat.kind = PatKind::Same(format!("glob.{full}"));
                            return self.pattern(pat, expected, binds);
                        }
                    }
                }
                self.case_pattern(pat, expected, binds)?
            }
            // `Enrage`: a case of the union being matched (section 7).
            PatKind::Same(name) if self.same_as_case(name, expected).is_some() => {
                pat.kind = self.same_as_case(name, expected).expect("checked above");
                if let PatKind::Case { path, union, case, .. } = &pat.kind {
                    let held = self.types.unions[*union].cases[*case].fields.len();
                    if held > 0 {
                        let any = vec!["_"; held].join(", ");
                        let message = format!("the case `{path}` holds {held} value{}, so write `{path}({any})`, or `{path}(var x{})` to name {}", if held == 1 { "" } else { "s" }, if held == 1 { "" } else { ", ..." }, if held == 1 { "it" } else { "them" });
                        return Err(Error::new(line, "bad-pattern", message));
                    }
                }
            }
            // A type argument is nearer than a constant outside of the function. A `const N` argument is a value.
            PatKind::Same(name) if self.value_named(name) == Some(Meaning::Param) => {
                let name = name.clone();
                let wanted = Expr::new(ExprKind::Name(name.clone()), line);
                if self.const_param_expr(&mut wanted.clone()).is_none() {
                    return Err(self.no_value(&name, false, line));
                }
                return self.equal_pattern(pat, wanted, expected);
            }
            PatKind::Same(name) if self.union_of(expected).is_some() && self.lookup(name).is_none() && self.const_at(name).is_none() => {
                let id = self.union_of(expected).expect("checked above");
                let message = format!("`{}` has no case called `{name}`", self.types.unions[id].name);
                return Err(Error::new(line, "unknown-name", message));
            }
            PatKind::Same(name) => {
                let name = name.clone();
                if self.lookup(&name).is_some() {
                    return self.equal_pattern(pat, Expr::new(ExprKind::Name(name), line), expected);
                }
                if let Some((kind, ty)) = self.const_use(&name, line, None)? {
                    if !Self::is_fixed(&kind) {
                        return self.equal_pattern(pat, Expr::new(ExprKind::Name(name), line), expected);
                    }
                    let mut value = Expr::new(kind, line);
                    value.ty = ty;
                    let text = matches!(value.kind, ExprKind::Str(_) | ExprKind::AsciiStr(_));
                    pat.kind = PatKind::Lit(Box::new(value));
                    if text {
                        return self.pattern(pat, expected, binds);
                    }
                    let expected = self.compared(expected);
                    self.unify(expected, ty, line, "this pattern")?;
                } else {
                    let message = format!("there is no variable called `{name}`; to name a new one, write `var {name}`");
                    return Err(Error::new(line, "unknown-name", message));
                }
            }
            // Behind a borrow (`&Tree`, `&mut Tree`) the values that cannot be copied are borrows, and `&mut`
            // ones on an `&mut`, as for the cases of a union (step C17).
            PatKind::Some(inner) => {
                let (base, how) = self.peel(expected);
                let parts = self.shape(base, Head::Optional, 1, line, "this pattern")?;
                let part = self.through_borrow(how, parts[0]);
                self.pattern(inner, part, binds)?;
            }
            PatKind::None => {
                let base = self.peel(expected).0;
                self.shape(base, Head::Optional, 1, line, "this pattern")?;
            }
            PatKind::Ok(inner) | PatKind::Err(inner) => {
                let (base, how) = self.peel(expected);
                let parts = self.shape(base, Head::Result, 2, line, "this pattern")?;
                let part = self.through_borrow(how, parts[side]);
                self.pattern(inner, part, binds)?;
            }
            PatKind::Tuple(items) => {
                let (base, how) = self.peel(expected);
                let parts = self.shape(base, Head::Tuple, items.len(), line, "this pattern")?;
                for (item, part) in items.iter_mut().zip(parts) {
                    let part = self.through_borrow(how, part);
                    self.pattern(item, part, binds)?;
                }
            }
            // Every side of `a | b` binds the same names, with the same types.
            PatKind::Or(alts) => {
                let mut first: Option<Vec<(String, Local)>> = None;
                for alt in alts.iter_mut() {
                    let mut inner = Vec::new();
                    self.pattern(alt, expected, &mut inner)?;
                    match &first {
                        None => first = Some(inner),
                        Some(names) => {
                            let same = names.len() == inner.len()
                                && names.iter().all(|(name, _)| inner.iter().any(|(other, _)| other == name));
                            if !same {
                                let mut message = "every side of `a | b` must give the same names".to_string();
                                // `if var Red | Green = color`: after `var` a plain name is a new one.
                                let case = names.iter().chain(&inner).find_map(|(name, _)| self.union_of(expected).filter(|id| self.case_index(*id, name).is_some()).map(|id| (id, name.clone())));
                                if let Some((id, name)) = case {
                                    let union = self.types.unions[id].name.rsplit('.').next().unwrap_or_default().to_string();
                                    message.push_str(&format!("; after `var`, `{name}` is a new name, so write `{union}.{name}` for the case"));
                                }
                                return Err(Error::new(alt.line, "name-taken", message));
                            }
                            for (name, local) in &inner {
                                let mine = names.iter().find(|(other, _)| other == name).map(|(_, local)| local.ty).expect("the same names");
                                self.unify(mine, local.ty, alt.line, &format!("`{name}` on both sides of `|`"))?;
                            }
                        }
                    }
                }
                // Values that are compared share one test.
                if let Some(joined) = Self::joined_tests(alts) {
                    pat.kind = joined;
                    return Ok(());
                }
                if !self.may_split && self.own_tests(alts) {
                    return Err(Error::not_supported(line, "write a `match` here; a side of `a | b` with a text, a variable, a `Vec` or a class in it is"));
                }
                for (name, local) in first.unwrap_or_default() {
                    if binds.iter().any(|(other, _)| *other == name) {
                        return Err(Error::new(line, "name-taken", format!("`{name}` is already used in this pattern")));
                    }
                    binds.push((name, local));
                }
            }
        }
        Ok(())
    }

    fn loop_body(&mut self, body: &mut Block) -> Result<()> {
        let ty = self.block(body, None)?;
        if !matches!(self.kind(ty), K::Void | K::Never) {
            let message = format!("the body of a loop has no value, but this gives {}", self.types.describe(ty));
            return Err(Error::new(body.line, "type-mismatch", message));
        }
        Ok(())
    }

    /// The rules of `+ - * / % == != < <= > >= && ||`. `right` is the right side, for the divisor.
    fn binary(&mut self, op: BinOp, left: Ty, right: Ty, right_expr: &Expr, line: usize) -> Result<Ty> {
        let symbol = match op {
            BinOp::Add => "+", BinOp::Sub => "-", BinOp::Mul => "*", BinOp::Div => "/", BinOp::Rem => "%",
            BinOp::Eq => "==", BinOp::Ne => "!=", BinOp::Lt => "<", BinOp::Le => "<=", BinOp::Gt => ">",
            BinOp::Ge => ">=", BinOp::And => "&&", BinOp::Or => "||",
        };
        let what = format!("both sides of `{symbol}`");
        match op {
            BinOp::And | BinOp::Or => {
                self.unify(BOOL, left, line, &format!("`{symbol}` is for `bool`"))?;
                self.unify(BOOL, right, right_expr.line, &format!("`{symbol}` is for `bool`"))?;
                Ok(BOOL)
            }
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                // `letter - 'a'` gives an `i32` (section 10). There is no other arithmetic on letters.
                if matches!(self.kind(left), K::Char | K::Achar) {
                    if op == BinOp::Sub && self.kind(right) == self.kind(left) {
                        return Ok(Ty::Prim(Prim::I32));
                    }
                    let message = format!("a letter has no `{symbol}` that gives a letter, because not every number is one; write `cast<{}>(letter as i32 + 2)` (section 10)", if self.kind(left) == K::Char { "char" } else { "achar" });
                    return Err(Error::new(line, "type-mismatch", message));
                }
                if !self.is_number(left) {
                    let open = if matches!(self.types.parts(left), Some((Head::Box, _))) { "; `*` opens a `Box`, as in `*b`" } else { "" };
                    let message = format!("`{symbol}` is for numbers, but this is {}{open}", self.types.describe(left));
                    return Err(Error::new(line, "type-mismatch", message));
                }
                let ty = self.unify(left, right, line, &what)?;
                if matches!(op, BinOp::Div | BinOp::Rem) && self.kind(ty) == K::Int {
                    self.divisor(right_expr, line, symbol)?;
                }
                Ok(ty)
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let ordered = !matches!(op, BinOp::Eq | BinOp::Ne);
                // Texts compare letter by letter, also a `str` with an `&str`.
                let text = |this: &Self, ty: Ty| matches!(this.kind(ty), K::Str | K::RefStr);
                // An `ascii` with an `&ascii` in the same way.
                let ascii = |this: &Self, ty: Ty| matches!(this.kind(ty), K::Ascii | K::RefAscii);
                if ascii(self, left) && ascii(self, right) {
                    return Ok(BOOL);
                }
                if text(self, left) {
                    if !text(self, right) {
                        let message = format!("{what}: expected a text, found {}", self.types.describe(right));
                        return Err(Error::new(line, "type-mismatch", message));
                    }
                    return Ok(BOOL);
                }
                match self.lacks(left, if ordered { Ask::Ord } else { Ask::Eq }) {
                    None => {}
                    // On a `T`, only what its bounds give (section 6).
                    Some(Lack::Param(id)) => {
                        let (what, bound) = if ordered { ("`<` and the other orderings", "Comparable") } else { ("`==`", "Equatable") };
                        let message = format!("`{}` has no {what}; it needs the bound `impl {bound}`", self.types.params[id].name);
                        return Err(Error::new(line, "no-method", message));
                    }
                    Some(lack) => {
                        return Err(match self.lack_name(&lack) {
                            Some(class) => Error::new(line, "no-method", format!("`{class}` has no `{symbol}`; a class has only what is written (section 5)")),
                            None => Error::not_supported(line, &format!("`{symbol}` on {} is", self.types.describe(left))),
                        });
                    }
                }
                self.unify(left, right, line, &what)?;
                Ok(BOOL)
            }
        }
    }

    /// `print(a, b, separator: ", ", end: "")`
    /// `assert!(check)` and `assert!(check, message)` (section 8, "Tests"). It panics when the check is false.
    fn assert(&mut self, marked: bool, args: &mut [Arg], line: usize) -> Result<Ty> {
        if !marked {
            return Err(Error::new(line, "missing-mark", "`assert` can panic, write `assert!(...)`"));
        }
        if args.iter().any(|arg| arg.name.is_some()) {
            return Err(Error::not_supported(line, "named arguments are"));
        }
        if args.is_empty() || args.len() > 2 {
            let message = format!("`assert!` takes a check and maybe a message, but got {}", args.len());
            return Err(Error::new(line, "wrong-argument-count", message));
        }
        let found = self.expr(&mut args[0].value, Some(BOOL))?;
        self.unify(BOOL, found, args[0].value.line, "the check of `assert!`")?;
        if let Some(message) = args.get_mut(1) {
            let found = self.expr(&mut message.value, Some(REF_STR))?;
            if !matches!(self.kind(found), K::Str | K::RefStr) {
                let text = format!("the message of `assert!` is text, but this is {}", self.types.describe(found));
                return Err(Error::new(message.value.line, "type-mismatch", text));
            }
        }
        // A check that is known while compiling is decided now: true cannot panic, false is an error (section 8 [P]).
        match self.eval(&args[0].value) {
            Ok(Value::Bool(true)) => return Ok(VOID),
            Ok(Value::Bool(false)) => {
                return Err(Error::new(line, "assert-false", "this `assert!` is always false, so it always panics"));
            }
            _ => {}
        }
        self.note_panic(line, "`assert!` panics when the check is false");
        Ok(VOID)
    }

    /// `can_show`, and a type that may not be there at all is said first: a `Map<f64, i32>` cannot be shown, because `f64` is no key.
    fn shown(&mut self, ty: Ty, line: usize) -> Result<()> {
        let Err(error) = self.can_show(ty, line) else { return Ok(()) };
        for check in self.checks.clone() {
            if let Check::Bound { ty, param, line } = check {
                if !self.types.is_open(ty) {
                    self.check_bound(ty, param, line)?;
                }
            }
        }
        Err(error)
    }

    /// `print(x)`, `f"{x}"` and `x as str`: what cannot be shown, and why.
    fn can_show(&self, ty: Ty, line: usize) -> Result<()> {
        let message = match self.lacks(ty, Ask::Show) {
            None => return Ok(()),
            Some(Lack::Fn) => return Err(Error::not_supported(line, "showing a function is")),
            Some(lack) if matches!(lack, Lack::Lazy(_)) || self.types.keeps_lazy(ty) => return Err(Error::not_supported(line, "showing a kept `Iterator` is")),
            Some(lack @ Lack::Param(_)) => format!("`{}` has no `as<str>`, so it cannot be shown; only its bounds give methods (section 6)", self.lack_name(&lack).unwrap_or_default()),
            Some(lack) => {
                let name = self.lack_name(&lack).unwrap_or_else(|| self.types.type_text(ty));
                format!("`{name}` has no `as<str>`, so it cannot be shown; a class has only what is written (section 5)")
            }
        };
        Err(Error::new(line, "no-method", message))
    }

    /// The type of a tuple. A longer one than Rust can compare is told at once.
    fn tuple_of(&mut self, parts: Vec<Ty>, line: usize) -> Result<Ty> {
        let most = crate::types::TUPLE_MAX;
        if parts.len() > most {
            return Err(Error::new(line, "tuple-size", format!("a tuple has at most {most} values, and this one has {}; a `struct` can hold them", parts.len())));
        }
        Ok(self.types.con(Head::Tuple, parts))
    }

    fn print(&mut self, marked: bool, args: &mut [Arg], line: usize, error: bool) -> Result<Ty> {
        if marked {
            return Err(Error::new(line, "wrong-mark", "`print` cannot panic, so call it as `print(...)`"));
        }
        let mut shown = 0;
        for arg in args.iter_mut() {
            // `to: &mut out` (LB13b). `print.error` always goes to stderr.
            if arg.name.as_deref() == Some("to") && !error {
                continue;
            }
            self.place_ok = true;
            let found = self.expr(&mut arg.value, Some(REF_STR))?;
            let found = self.open_number(&mut arg.value, found);
            self.shown(found, arg.value.line)?;
            let kind = self.kind(found);
            match &arg.name {
                None => {
                    shown += 1;
                    if matches!(kind, K::Void | K::Never) {
                        return Err(Error::new(arg.value.line, "type-mismatch", "this has no value to show"));
                    }
                }
                Some(name) if name == "separator" || name == "end" => {
                    if !matches!(kind, K::Str | K::RefStr) {
                        let message = format!("`{name}` is text, but this is {}", self.types.describe(found));
                        return Err(Error::new(arg.value.line, "type-mismatch", message));
                    }
                }
                Some(name) => {
                    let message = format!("`print` has no argument called `{name}`");
                    return Err(Error::new(arg.value.line, "unknown-name", message));
                }
            }
            // `print` only borrows, so a `str` variable needs `&`. A new value has nothing to move out of.
            // A `Box` stands for its value, like a borrow (issue 84).
            let boxed = matches!(self.types.parts(found), Some((Head::Box, _)));
            if !boxed && !self.types.copyable(found) && matches!(arg.value.kind, ExprKind::Name(_)) {
                let ExprKind::Name(name) = &arg.value.kind else { unreachable!() };
                let message = format!("`print` only borrows, write `&{name}`");
                return Err(Error::new(arg.value.line, "needs-borrow", message));
            }
        }
        if shown == 0 {
            return Err(Error::new(line, "wrong-argument-count", "`print` needs at least one thing to show"));
        }
        Ok(VOID)
    }
}

/// `1e9`: an exponent, no point and no `-`. `Some(None)` when it is too big for any whole number type.
fn whole_short(text: &str) -> Option<Option<i128>> {
    let (mantissa, exponent) = text.split_once(['e', 'E'])?;
    if mantissa.contains('.') || exponent.starts_with('-') {
        return None;
    }
    let negative = mantissa.starts_with('-');
    let mut value: i128 = mantissa.trim_start_matches('-').parse().ok()?;
    let exponent: u32 = exponent.trim_start_matches('+').parse().ok()?;
    for _ in 0..exponent {
        match value.checked_mul(10) {
            Some(next) => value = next,
            None => return Some(None),
        }
    }
    Some(Some(if negative { -value } else { value }))
}

/// The limits a number type has (section 1, "The limits of a number type").
fn limit_name(prim: Prim, name: &str) -> Option<String> {
    let known = match name {
        "MAX" | "MIN" => prim.is_int() || prim.is_float(),
        "INFINITY" | "NAN" | "PI" => prim.is_float(),
        _ => false,
    };
    known.then(|| name.to_string())
}

/// `i64.MAX` as it is written, before the checker has looked at it.
fn limit_of(inner: &Expr, name: &str) -> Option<(Prim, String)> {
    let ExprKind::Name(type_name) = &inner.kind else { return None };
    let prim = Prim::from_name(type_name)?;
    Some((prim, limit_name(prim, name)?))
}

/// The value of a limit, for a `const`.
fn limit_value(prim: Prim, name: &str) -> Value {
    let float = |value: f64| Value::Float(if prim == Prim::F32 { value as f32 as f64 } else { value });
    match (name, prim.is_int()) {
        ("MAX", true) => Value::Int(prim.range().1),
        ("MIN", true) => Value::Int(prim.range().0),
        ("MAX", false) => float(if prim == Prim::F32 { f32::MAX as f64 } else { f64::MAX }),
        ("MIN", false) => float(if prim == Prim::F32 { f32::MIN as f64 } else { f64::MIN }),
        ("INFINITY", _) => Value::Float(f64::INFINITY),
        ("NAN", _) => Value::Float(f64::NAN),
        _ => float(std::f64::consts::PI),
    }
}

/// Two letters or two texts in a constant expression.
fn compared(op: BinOp, order: std::cmp::Ordering) -> Option<Value> {
    Some(Value::Bool(match op {
        BinOp::Eq => order.is_eq(),
        BinOp::Ne => order.is_ne(),
        BinOp::Lt => order.is_lt(),
        BinOp::Le => order.is_le(),
        BinOp::Gt => order.is_gt(),
        BinOp::Ge => order.is_ge(),
        _ => return None,
    }))
}

/// The name of a function without the mark of its version.
fn sig_name(key: &str) -> &str {
    key.split('#').next().unwrap_or(key)
}

/// `1..=6`: a range with both ends written out as whole numbers, and not empty.
fn full_range(value: &Expr) -> bool {
    fn written(expr: &Expr) -> Option<i128> {
        match &expr.kind {
            ExprKind::Int(value) => Some(*value),
            ExprKind::Unary(UnOp::Neg, inner) => written(inner).map(|value| -value),
            _ => None,
        }
    }
    let ExprKind::Range { from, to, inclusive, after } = &value.kind else { return false };
    matches!((written(from), written(to)), (Some(low), Some(high)) if low + i128::from(*after) <= high - i128::from(!*inclusive))
}

/// How the type of this literal is said, for a call that fits more than one version.
fn type_hint(value: &Expr) -> Option<&'static str> {
    match &value.kind {
        ExprKind::Int(_) | ExprKind::Float(_) => Some("say the types, such as `5 as i64`"),
        ExprKind::Str(_) => Some("say the types, such as `a\"text\"` for an `ascii`"),
        ExprKind::Char(_) => Some("say the types, such as `a'x'` for an `achar`"),
        ExprKind::Unary(_, inner) => type_hint(inner),
        ExprKind::ArrayLit(items) | ExprKind::VecLit(items) | ExprKind::Tuple(items) => items.iter().find_map(type_hint),
        kind => kind.ends().into_iter().find_map(type_hint),
    }
}
