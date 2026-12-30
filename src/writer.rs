//! Step 4 of compiling: the checked tree to safe Rust.
//!
//! Every type is written out, so `rustc` never has to guess one. Text is built with line markers
//! (`\u{1}LINE\u{2}`). At the end they are cut out, and each Rust line is paired with a C* line.

use crate::ast::*;
use crate::names::{case_name, fn_name, method_name, test_name, trait_name, var_name};
use crate::asks::Ask;
use crate::types::{ANY_LIFE, Head, Types, K};
use std::cell::Cell;

pub struct RustCode {
    pub text: String,
    /// The C* line behind each Rust line. 0 means the compiler added it.
    pub lines: Vec<usize>,
    /// What is shown before the program runs.
    pub warnings: Vec<crate::error::Error>,
    /// `Types::no_clone`.
    pub no_clone: std::collections::HashSet<(usize, String)>,
    /// `Types::put_away`.
    pub put_away: std::collections::HashSet<(usize, String)>,
    /// The generic functions, by name and line, that this text calls although only copies of them are written.
    pub lost: Vec<(String, usize)>,
}

/// The start of every program. The fixed helpers are in the crate (`rt/src/helpers.rs`), compiled once. What stands here cannot be there:
/// `main` calls the program, and the program writes `CAs` and `CCast` for types that are not its own.
const START: &str = r#"#![forbid(unsafe_code)]
#![allow(warnings)]
#![allow(arithmetic_overflow, unconditional_panic)]
use cstar_rt::helpers::*;
/// `As<T>` and `Cast<T>` as bounds. The `impl`s are written for the types the bounds of the program name.
trait CAs<T> {
    fn c_as(&self) -> T;
}
trait CCast<T> {
    fn c_cast(&self) -> Option<T>;
}
/// The program runs in a thread with a stack of 1 GB, so that deep recursion works (spec section 14). Only what is used takes memory.
fn main() {
    match std::thread::Builder::new().stack_size(1 << 30).spawn(cmain) {
        Ok(thread) => if thread.join().is_err() { std::process::exit(101) },
        // A computer that gives no such stack runs it in the small one.
        Err(_) => cmain(),
    }
}
"#;

/// The Rust of a program. With `tests`, its `main` runs every `test fn` instead (`cstar test`).
pub fn write(program: &Program, types: &Types, tests: bool) -> RustCode {
    write_with(program, types, tests, std::collections::HashSet::new())
}

/// The Rust of the helper that computes constants (`helper.rs`). It runs while compiling, so it may only compute: every function that
/// is no `const fn` stops as soon as it starts. So it does not matter how a function is reached, by a call or by a `==` of a list.
pub fn write_constants(program: &Program, types: &Types) -> RustCode {
    let may_run = |function: &Function| function.constant || function.default_body || crate::helper::is_constant(&function.name);
    write_with(program, types, false, program.functions.iter().filter(|function| !may_run(function)).map(|function| function.key.clone()).collect())
}

/// A type argument with its bounds, as Rust writes it: `P_T: Tr_Drawable + Copy`, `const P_n: usize`.
pub fn param_decl(types: &Types, id: usize) -> String {
    let info = &types.params[id];
    if let Some(prim) = info.const_ty {
        return format!("const {}: {}", info.rust, prim.name());
    }
    // `Tr_Holder<Vec<P_T>>`: a bound with type arguments has them here too.
    let mut bounds: Vec<String> = info
        .bounds
        .iter()
        .flat_map(|(name, _)| {
            let mut all: Vec<String> = info.bound_args.iter().filter(|(have, _)| have == name).map(|(_, args)| format!("<{}>", args.iter().map(|arg| types.rust_type(*arg)).collect::<Vec<_>>().join(", "))).collect();
            if all.is_empty() {
                all.push(String::new());
            }
            all.into_iter().map(move |args| crate::types::for_each_life(&format!("{}{args}", trait_name(name))))
        })
        .collect();
    if info.copy {
        bounds.push("Copy".to_string());
    }
    if info.clone {
        bounds.push("Clone".to_string());
    }
    if info.ord {
        bounds.push("COrd".to_string());
    }
    if info.eq {
        bounds.push("PartialEq".to_string());
    }
    if info.key {
        bounds.push("Eq".to_string());
        bounds.push("std::hash::Hash".to_string());
    }
    // `Integer` and `Float`: the number traits of the output. Only the number types have them.
    if info.int {
        bounds.push("CWhole".to_string());
    }
    if info.atom {
        bounds.push("CAtom".to_string());
    }
    for kind in &info.built_in {
        bounds.push(match *kind { "read" => "CRead", "made" => "CGen", _ => "CNumber" }.to_string());
    }
    // What can go to another thread can always be used by two: every type of the output that only one may use stands in a lock.
    if info.send || info.sync {
        bounds.push("Send + Sync".to_string());
    }
    if info.send {
        bounds.push("'static".to_string());
    }
    if info.float {
        bounds.push("CDecimal".to_string());
    }
    if info.show {
        bounds.push("CShow".to_string());
    }
    // `Unwrap<T>`, `As<T>` and `Cast<T>` (step GB3). What has `As<T>` has `Cast<T>` too.
    for (name, args) in &info.bound_args {
        let Some(arg) = args.first().filter(|_| name.starts_with('#')) else { continue };
        let arg = types.rust_type(*arg);
        let rust: &[&str] = match name.as_str() {
            "#Unwrap" => &["CUnwrap"],
            "#As" => &["CAs", "CCast"],
            "#Span" => &["CEnds"],
            _ => &["CCast"],
        };
        for one in rust {
            let bound = format!("{one}<{arg}>");
            if !bounds.contains(&bound) {
                bounds.push(bound);
            }
        }
    }
    if let Some(item) = info.iter_item {
        bounds.push(format!("Iterator<Item = {}>", types.rust_type(item)));
    }
    if bounds.is_empty() { info.rust.clone() } else { format!("{}: {}", info.rust, bounds.join(" + ")) }
}

fn write_with(program: &Program, types: &Types, tests: bool, stops: std::collections::HashSet<String>) -> RustCode {
    types.find_any_lives();
    types.in_body.set(false);
    let plain = || program.functions.iter().filter(|function| !function.test);
    let own = plain().flat_map(|function| [function.name.clone(), function.key.clone()]).collect();
    let params = plain().map(|function| (function.key.clone(), function.params.iter().map(|param| param.resolved).collect())).collect();
    let rets = plain().filter(|function| !function.native).map(|function| (function.key.clone(), function.ret_ty)).collect();
    let defaults = plain().map(|function| (function.key.clone(), function.params.iter().map(|param| (param.name.clone(), param.default.clone())).collect())).collect();
    // A function with `const` arguments: for each type argument, the place of the argument that fills it (if it is one).
    let turbofish: std::collections::HashMap<String, Vec<Option<usize>>> = plain()
        .filter_map(|function| {
            let kinds: Vec<Option<usize>> = function
                .generic_ids
                .iter()
                .map(|id| if types.params[*id].fn_const { function.params.iter().position(|param| param.name == types.params[*id].name) } else { None })
                .collect();
            kinds.iter().any(Option::is_some).then(|| (function.key.clone(), kinds))
        })
        .collect();
    // The methods that a child may replace, by the class and their place in the Rust trait (`inherited_method_checks`).
    let bodies = plain()
        .filter(|function| !function.no_body && types.tree.virtuals.contains_key(&function.key))
        .filter_map(|function| types.tree.methods.get(&function.key).map(|(class, place)| (format!("{} {place}", types.structs[*class].name), function.key.clone())))
        .collect();
    let generic = generic_methods(program, types);
    let keeps = keeps_objects(program, types);
    let writer = Writer {
        types,
        stops,
        temps: Cell::new(0),
        at_line: Cell::new(0),
        one_line: Cell::new(false),
        relenting: Cell::new(false),
        written: Cell::new(None),
        by_position: Cell::new(false),
        own,
        params,
        rets,
        defaults,
        turbofish,
        orders_sure: !types.tree.ops.iter().filter_map(|ops| ops.ord_written.as_ref()).any(|(_, key)| program.functions.iter().any(|function| function.key == *key && !crate::mode::std_line(function.line))),
        lets: std::cell::RefCell::new(Vec::new()),
        looks: std::cell::RefCell::new(std::collections::HashMap::new()),
        only_looks: std::cell::Cell::new(false),
        generic,
        keeps,
        bodies,
        gen_self: std::cell::RefCell::new(None),
        lends_any: std::cell::RefCell::default(),
        any_uses: std::cell::RefCell::new(std::collections::BTreeSet::new()),
        down_uses: std::cell::RefCell::new(std::collections::BTreeSet::new()),
        guards: std::cell::RefCell::new(std::collections::HashMap::new()),
        named: std::cell::RefCell::new(std::collections::HashMap::new()),
    };
    writer.find_lenders(program);
    let mut raw = String::from(START);
    if tests {
        raw.push_str(&writer.test_main(program));
    } else {
        // An error that reaches the end is printed, and the program ends with 1 (section 5, "`^`").
        let gives_result = program.functions.iter().any(|function| function.name == "main" && matches!(types.parts(function.ret_ty), Some((Head::Result, _))));
        raw.push_str(if gives_result {
            "fn cmain() { cstart(); let _flush = CFlush; if let Err(error) = f_main() { cflush(); eprintln!(\"error: {}\", cshow(&error)); std::process::exit(1); } }\n"
        } else {
            "fn cmain() { cstart(); let _flush = CFlush; f_main(); }\n"
        });
    }
    for id in 0..types.structs.len() {
        raw.push_str(&writer.struct_def(id));
    }
    for id in 0..types.unions.len() {
        raw.push_str(&writer.union_def(id));
    }
    // The traits of the program, and the types that have them (section 6, step Ga).
    raw.push_str(&writer.traits());
    for function in &program.functions {
        // A `native fn` in a block for `Option` or `Result` is put at each call, so it is no function of its own.
        let at_call = function.native && (function.scope.last().is_some_and(|last| crate::native::at_call(last)) || crate::native::inline(&function.name).is_some());
        if (!function.test || tests) && !function.no_body && !at_call {
            raw.push_str(&writer.function(function));
        }
    }
    // The Rust trait of each `open class`, and its `impl` for every class below it (step Ib).
    raw.push_str(&writer.class_traits(program));
    raw.push_str(&writer.any_impls());
    types.any_lives.take();
    let mut code = split_markers(&raw);
    code.warnings = types.warnings.clone();
    code.no_clone = types.no_clone.clone();
    code.put_away = types.put_away.clone();
    for (key, shown, line) in &types.late {
        let name = fn_name(key);
        let word = |c: Option<char>| c.is_some_and(|c| c.is_alphanumeric() || c == '_');
        if code.text.match_indices(&name).any(|(at, _)| !word(code.text[..at].chars().next_back()) && !word(code.text[at + name.len()..].chars().next())) {
            code.lost.push((shown.clone(), *line));
        }
    }
    code
}

/// The type with every borrow as one that lives as long as the program.
fn for_ever(ty: &str) -> String {
    let mut out = String::new();
    let ty = ty.replace("'_", "'static").replace(ANY_LIFE, "'static");
    let mut rest = ty.chars().peekable();
    while let Some(c) = rest.next() {
        out.push(c);
        if c == '&' && rest.peek() != Some(&'\'') {
            out.push_str("'static ");
        }
    }
    out
}

/// The methods of an `open class` that need the real object: they call an `open` method on `self`, or such a
/// method (step Ib). They become generic over the object, so `.attack()` inside runs a child's version.
fn generic_methods(program: &Program, types: &Types) -> std::collections::HashSet<String> {
    let tree = &types.tree;
    let mut generic = std::collections::HashSet::new();
    loop {
        let mut grew = false;
        for function in &program.functions {
            let Some(&(class, _)) = tree.methods.get(&function.key) else { continue };
            if !tree.open.get(class).copied().unwrap_or(false) || generic.contains(&function.key) || function.no_body {
                continue;
            }
            let mut needs = false;
            function.body.walk(&mut |expr| {
                // `self` that is given away is the real object. A field and a method of the class need only its own part.
                let own = |expr: &Expr| matches!(&expr.kind, ExprKind::Name(name) if name == "self");
                if matches!(&expr.kind, ExprKind::Upcast(inner, _) | ExprKind::Super(inner, _) | ExprKind::Field(inner, _) if own(inner)) {
                    return false;
                }
                needs |= own(expr) && matches!(types.parts(expr.ty), Some((Head::Ref | Head::RefMut, parts)) if matches!(types.parts(parts[0]), Some((Head::AnyClass(_), _))));
                if let ExprKind::Call { name, args, .. } = &expr.kind {
                    let key = name.strip_prefix("glob.").unwrap_or(name);
                    if let Some(first) = args.first() {
                        let (on_self, through_super) = self_rooted(&first.value);
                        if on_self && ((!through_super && tree.virtuals.contains_key(key)) || generic.contains(key)) {
                            needs = true;
                        }
                    }
                }
                true
            });
            if needs {
                generic.insert(function.key.clone());
                grew = true;
            }
        }
        if !grew {
            return generic;
        }
    }
}

/// `Some(Ok(x))` for the cases `Some` and `Ok`.
fn in_cases(cases: &[&str], inner: &str) -> String {
    cases.iter().rev().fold(inner.to_string(), |text, case| format!("{case}({text})"))
}

/// The generic functions that keep a function, or that put a value with their type argument behind a `Box<any X>` which leaves the function, as
/// `fn wrap<T>(x: T) -> Box<any Pet> => Box(Kid(x));` does, and the functions that call them with theirs. The object may live
/// for any time, so what it holds may not be a borrow: `T` is `'static` there.
fn keeps_objects(program: &Program, types: &Types) -> std::collections::HashSet<String> {
    let mut keeps = std::collections::HashSet::new();
    let generic: Vec<&Function> = program.functions.iter().filter(|function| !function.generic_ids.is_empty() && !function.no_body).collect();
    for function in &generic {
        let leaves = function.params.iter().map(|param| param.resolved).chain([function.ret_ty]).any(|ty| types.keeps_any(ty, &mut Vec::new()));
        let mut boxes = false;
        if leaves {
            function.body.walk(&mut |expr| {
                boxes |= matches!(&expr.kind, ExprKind::AnyUp(inner) if !matches!(types.parts(inner.ty), Some((Head::Ref | Head::RefMut, _))) && has_param(types, inner.ty));
                true
            });
        }
        // A kept lambda over its type arguments is `'static` too.
        let functions = function.params.iter().any(|param| types.rust_type(param.resolved).starts_with("std::rc::Rc<dyn Fn"));
        if boxes || functions {
            keeps.insert(function.key.clone());
        }
    }
    let mut grew = !keeps.is_empty();
    while grew {
        grew = false;
        for function in generic.iter().filter(|function| !keeps.contains(&function.key)).copied().collect::<Vec<_>>() {
            let mut calls = false;
            function.body.walk(&mut |expr| {
                if let ExprKind::Call { name, args, .. } = &expr.kind {
                    calls |= keeps.contains(name.strip_prefix("glob.").unwrap_or(name)) && (has_param(types, expr.ty) || args.iter().any(|arg| has_param(types, arg.value.ty)));
                }
                true
            });
            if calls {
                keeps.insert(function.key.clone());
                grew = true;
            }
        }
    }
    keeps
}

/// Is a type argument of the function somewhere in this type?
/// The value that this is a part of: `pair` for `pair.1`.
fn whole_of(expr: &Expr) -> &Expr {
    match &expr.kind {
        ExprKind::Field(inner, _) => whole_of(inner),
        ExprKind::Index(inner, at) if matches!(at.kind, ExprKind::Int(_)) => whole_of(inner),
        _ => expr,
    }
}

fn has_param(types: &Types, ty: Ty) -> bool {
    types.parts(ty).is_some_and(|(head, parts)| matches!(head, Head::Param(_)) || parts.iter().any(|part| has_param(types, *part)))
}

/// `<A, B>`, or nothing for no parts.
fn angle(parts: &[String]) -> String {
    if parts.is_empty() { String::new() } else { format!("<{}>", parts.join(", ")) }
}

/// Puts `given` in the place of the type arguments `names` in the text of a Rust type, all at once: `Vec<P_T>` is `Vec<i32>`.
fn swap_names(text: &str, names: &[String], given: &[String]) -> String {
    let mut out = String::new();
    let mut word = String::new();
    for c in text.chars().chain(['\0']) {
        if c.is_alphanumeric() || c == '_' {
            word.push(c);
            continue;
        }
        match names.iter().position(|name| *name == word) {
            Some(at) => out.push_str(&given[at]),
            None => out.push_str(&word),
        }
        word.clear();
        if c != '\0' {
            out.push(c);
        }
    }
    out
}

/// What stands behind an `any`: a class or a trait, by its place in the tables.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum AnyOf {
    Class(usize),
    Trait(usize),
}

/// Is this the object `self`, maybe as its parent part? And is it a `super` call?
fn self_rooted(value: &Expr) -> (bool, bool) {
    match &value.kind {
        ExprKind::Name(name) => (name == "self", false),
        ExprKind::Upcast(inner, _) => (matches!(&inner.kind, ExprKind::Name(name) if name == "self"), false),
        ExprKind::Super(inner, _) => (matches!(&inner.kind, ExprKind::Name(name) if name == "self"), true),
        _ => (false, false),
    }
}







/// Cuts the markers out, and pairs each Rust line with the C* line of its first marker.
/// A line with no marker belongs to the last one before it. A marker inside a line starts a new Rust line there, so each part of a
/// long expression has its own C* line. Markers stand between two tokens, never inside a text.
fn split_markers(raw: &str) -> RustCode {
    let mut text = String::new();
    let mut lines = Vec::new();
    let mut carried = 0;
    let mut first_on_line = None;
    let mut empty = true;
    // A marker in the middle waits for the next word: a `)` or a `;` stays where it is.
    let mut waiting = false;
    let mut start_of_line = 0;
    let mut chars = raw.chars();
    while let Some(c) = chars.next() {
        match c {
            '\u{1}' => {
                let digits: String = chars.by_ref().take_while(|&d| d != '\u{2}').collect();
                carried = digits.parse().unwrap_or(0);
                if empty {
                    first_on_line = Some(carried);
                } else {
                    waiting = first_on_line.unwrap_or(start_of_line) != carried;
                }
            }
            '\n' => {
                text.push('\n');
                lines.push(first_on_line.take().unwrap_or(start_of_line));
                start_of_line = carried;
                (empty, waiting) = (true, false);
            }
            _ => {
                if waiting && !matches!(c, ' ' | ',' | ';' | ')' | ']' | '}') {
                    text.push('\n');
                    lines.push(first_on_line.replace(carried).unwrap_or(start_of_line));
                    waiting = false;
                }
                empty &= c == ' ';
                text.push(c);
            }
        }
    }
    RustCode { text: crate::own::rust(text), lines, warnings: Vec::new(), no_clone: Default::default(), put_away: Default::default(), lost: Vec::new() }
}

fn marker(line: usize) -> String {
    format!("\u{1}{line}\u{2}")
}

/// The names among `names` that an expression uses.
fn default_names(expr: &Expr, names: &[String]) -> Vec<String> {
    let mut found = Vec::new();
    expr.walk(&mut |inner| {
        // `f(2)` in a default, where `f` is an argument that holds a function, uses it too.
        if let ExprKind::Name(name) | ExprKind::CallValue { name, .. } = &inner.kind {
            if names.contains(name) && !found.contains(name) {
                found.push(name.clone());
            }
        }
        true
    });
    found
}

fn rust_type(prim: Prim) -> &'static str {
    match prim {
        Prim::Str => "String",
        Prim::RefStr => "&str",
        Prim::Ascii => "CAscii",
        Prim::RefAscii => "CARef<'_>",
        Prim::Achar => "char",
        Prim::OutOfRange => "COutOfRange",
        Prim::NotANumber => "CNotANumber",
        Prim::Utf8Error => "CUtf8Error",
        Prim::Void => "()",
        other => other.name(),
    }
}

/// The comparisons that a `struct` or a union gets by `derive`: `PartialEq`, `PartialOrd`, `Eq` and `Hash`, and `Ord`.
struct Compares {
    eq: bool,
    ord: bool,
    key: bool,
    /// The free hash. A class with a written one is a key without it.
    hash: bool,
    total: bool,
}

impl Compares {
    fn derives(&self) -> impl Iterator<Item = &'static str> {
        [(self.eq, "PartialEq"), (self.ord, "PartialOrd"), (self.key, "Eq"), (self.hash, "Hash"), (self.total, "Ord")].into_iter().filter(|(on, _)| *on).map(|(_, name)| name)
    }
}

/// The order of `cmp` for a type of the program (`COrd` in the output).
/// The method of a trait that does what this one of a class does (`Writer::trait_downs`). The place of the way down says the type.
fn trait_way(way: &str) -> &'static str {
    match way { "dn" | "dna" => "dt", "dnm" | "dnam" => "dtm", _ => "dti" }
}

/// `dyn A + 'b` behind a borrow needs brackets.
fn bracketed(ty: &str) -> String {
    if ty.starts_with("dyn ") { format!("({ty})") } else { ty.to_string() }
}

fn order_impl(head: &str, whole: &str, body: &str, sure: bool) -> String {
    format!("impl{head} COrd for {whole} {{ const SURE: bool = {sure}; fn c_ord(&self, other: &Self) -> std::cmp::Ordering {{ {body} }} }}\n")
}

/// The first pair of parts that is not equal decides.
fn order_steps(parts: &[(String, String)]) -> String {
    let steps: String = parts.iter().map(|(a, b)| format!("let order = c_order({a}, {b}); if order.is_ne() {{ return order; }} ")).collect();
    steps + "std::cmp::Ordering::Equal"
}

struct Writer<'a> {
    types: &'a Types,
    /// The functions that may not run (`write_constants`).
    stops: std::collections::HashSet<String>,
    /// Counts the temporary names for `match` arms that compare with a variable.
    temps: Cell<usize>,
    /// The C* line of the text that is written now.
    at_line: Cell<usize>,
    /// Is a default value written now?
    one_line: Cell<bool>,
    /// The call that is written now has its result made into a `&str` already (`relent`).
    relenting: Cell<bool>,
    /// The type that the call of a line writes: `i32` in `x.to.round<i32>()`.
    written: Cell<Option<Ty>>,
    /// The next line is written by position (`position_text`).
    by_position: Cell<bool>,
    /// The names of the program's own functions, which win over `max`, `Map` and the like.
    own: std::collections::HashSet<String>,
    /// The argument types of the program's own functions, to know how to pass a function value.
    params: std::collections::HashMap<String, Vec<Ty>>,
    /// The names and defaults of the arguments of the program's own functions (section 3).
    defaults: std::collections::HashMap<String, Vec<(String, Option<Expr>)>>,
    /// The results of the program's own functions, as they are declared (`relent`).
    rets: std::collections::HashMap<String, Ty>,
    /// Functions with `const` arguments: the place of the argument for each type argument, or None for a type.
    turbofish: std::collections::HashMap<String, Vec<Option<usize>>>,
    orders_sure: bool,
    /// The `let`s that a pattern needs at the start of its body: the parts of an f-string pattern.
    lets: std::cell::RefCell<Vec<String>>,
    /// A `let` that takes `&mut` names out of a list, with the one that a guard can use: it only looks.
    looks: std::cell::RefCell<std::collections::HashMap<String, Vec<String>>>,
    /// Is a pattern written for a guard now? It gives no `&mut`.
    only_looks: std::cell::Cell<bool>,
    /// The methods that are generic over the real object, by key (step Ib).
    generic: std::collections::HashSet<String>,
    /// The generic functions whose type arguments go into an object that is kept behind `any` (`keeps_objects`).
    keeps: std::collections::HashSet<String>,
    /// The key of the version with a body of each method, by its full name.
    bodies: std::collections::HashMap<String, String>,
    /// While a generic method is written: how `self` reaches the class's part, `cb_S_Entity()` or the `_mut` one.
    gen_self: std::cell::RefCell<Option<String>>,
    /// The functions whose result may hold a borrow behind `any` (`find_lenders`).
    lends_any: std::cell::RefCell<std::collections::HashSet<String>>,
    /// Where an object behind `any` is used as one with a trait: the `any` type, the Rust trait, and whether the borrow of it stands
    /// for a type argument, by `&` or by `&mut`. Known when the functions are written, and the Rust traits are written after them.
    any_uses: std::cell::RefCell<std::collections::BTreeSet<(AnyOf, String, Option<bool>)>>,
    /// The ways down that the program uses: the class it starts from, the class it goes to, and the method (`dn`, `din`, ..).
    /// Only these are written. All of them would be the children times the children.
    down_uses: std::cell::RefCell<std::collections::BTreeSet<(usize, usize, &'static str)>>,
    /// `var x = s.look();`: the guard is kept in its own `let` first, and the call writes this instead (B2).
    guards: std::cell::RefCell<std::collections::HashMap<*const Arg, String>>,
    /// The positions that already ran, with the Rust names that hold them (`finish_call`).
    named: std::cell::RefCell<std::collections::HashMap<*const Expr, String>>,
}

/// Puts the receiver and the argument into the Rust of a `native fn` (`src/native.rs`). Each word is put in once, in one
/// pass, so a variable of the program with a name such as `v_f` is left alone.
/// Where a word stands in a Rust text for the first time.
fn word_at(text: &str, word: &str) -> Option<usize> {
    let part_of_name = |letter: char| letter.is_alphanumeric() || letter == '_';
    text.match_indices(word).map(|(at, _)| at).find(|at| !text[..*at].ends_with(part_of_name) && !text[at + word.len()..].starts_with(part_of_name))
}

/// The positions in a place that run something, in the order in which they are written.
fn moving_positions(place: &Expr) -> Vec<&Expr> {
    let mut found = Vec::new();
    let mut root = place;
    while let ExprKind::Field(inner, _) | ExprKind::Dot(inner, _) | ExprKind::Index(inner, _) | ExprKind::Unary(UnOp::BorrowMut | UnOp::Deref, inner)
        | ExprKind::Upcast(inner, _) | ExprKind::Super(inner, _) | ExprKind::Unbox(inner) | ExprKind::AnyUp(inner) = &root.kind
    {
        if let ExprKind::Index(_, index) = &root.kind {
            if !crate::checker::still(index) && !matches!(index.kind, ExprKind::Range { .. } | ExprKind::OpenRange { .. }) {
                found.push(&**index);
            }
        }
        root = inner;
    }
    found.reverse();
    found
}

/// Arguments run in the order of the call. When the Rust line has them in another order, this gives the values and the names of a
/// `match` around the line. A `match` keeps what is made for them until the end, as a call does.
/// `runs` has each argument that runs something: its place in the call, its place in the line, and which of `with` it is.
fn in_call_order(body: &str, with: &mut [(String, String)], mut runs: Vec<(usize, usize, usize)>) -> Option<(String, String)> {
    runs.sort();
    if runs.is_sorted_by_key(|(_, place, _)| *place) {
        return None;
    }
    let names: Vec<String> = (0..runs.len()).map(|at| format!("__o{at}")).collect();
    let mut texts = Vec::new();
    for ((_, _, which), name) in runs.iter().zip(&names) {
        // A list that the line only borrows stays where it is made, so what the line gives may borrow from it.
        let lent = with[*which].0 == "v_self" && body.contains("(v_self)[..]");
        let text = std::mem::replace(&mut with[*which].1, if lent { format!("(*{name})") } else { name.clone() });
        texts.push(if lent { format!("&{text}") } else { text });
    }
    Some((texts.join(", "), names.join(", ")))
}

fn fill_body(body: &str, with: &[(String, String)]) -> String {
    let mut out = String::new();
    let mut rest = body;
    let part_of_name = |letter: char| letter.is_alphanumeric() || letter == '_';
    'next: while let Some(letter) = rest.chars().next() {
        for (word, text) in with {
            if let Some(after) = rest.strip_prefix(word.as_str()) {
                if !after.starts_with(part_of_name) && !out.ends_with(part_of_name) {
                    out.push_str(text);
                    rest = after;
                    continue 'next;
                }
            }
        }
        out.push(letter);
        rest = &rest[letter.len_utf8()..];
    }
    out
}

impl Writer<'_> {
    fn prim(&self, ty: Ty) -> Prim {
        self.types.lent_kind(ty).map_or_else(|| self.types.prim(ty), |text| if text == Prim::Str { Prim::RefStr } else { Prim::RefAscii })
    }

    /// The kind of a type, where a borrowed text is one kind, also when it is a `&T` whose `T` was found to be a text.
    fn kind(&self, ty: Ty) -> K {
        self.types.kind(self.types.lent_kind(ty).map_or(ty, |text| Ty::Prim(if text == Prim::Str { Prim::RefStr } else { Prim::RefAscii })))
    }

    /// `main` for `cstar test`: every test in the order they are written, then the count.
    fn test_main(&self, program: &Program) -> String {
        let all = program.functions.iter().filter(|function| function.test);
        let (slow, tests): (Vec<&Function>, Vec<&Function>) = all.partition(|function| !crate::mode::slow() && self.types.slow.iter().any(|(first, last)| (*first..=*last).contains(&function.line)));
        let left_out = if slow.is_empty() { String::new() } else { format!(", {} left out (`--slow` runs them)", slow.len()) };
        let mut text = String::from("fn cmain() {\n    ctest_start();\n    let mut failed = 0;\n");
        for test in &tests {
            let call = format!("{}()", test_name(&test.name));
            let body = if self.types.resolved(test.ret_ty) == Ty::Prim(Prim::Void) {
                format!("{{ {call}; Ok(()) }}")
            } else {
                format!("{call}.map_err(|error| cshow(&error))")
            };
                text.push_str(&format!("    ctest({:?}, &|| {body}, &mut failed);\n", test.name));
        }
        text.push_str(&format!("    cout(format_args!(\"{} tests, {{failed}} failed{left_out}\\n\"));\n    cflush();\n", tests.len()));
        text.push_str("    if failed > 0 { std::process::exit(1); }\n}\n");
        text
    }

    /// `fn tr_eat(&self, __a0: &str) -> i32`, for a Rust trait or an `impl` of it.
    fn trait_method(&self, method: &crate::types::MethodRust, declared: &crate::types::MethodRust, names: bool) -> String {
        // `declared`: the method as the trait has it, with its own type arguments.
        let own_life = |ty: Ty, of: Ty, text: String| if self.types.names_any_life(of) { self.trait_life(ty, text) } else { text };
        let (mut parts, mut lent_items) = (Vec::new(), false);
        match method.self_kind {
            Some((true, true)) => parts.push("&mut self".to_string()),
            Some((true, false)) => parts.push("&self".to_string()),
            Some((false, _)) => parts.push("self".to_string()),
            None => {}
        }
        for (at, ty) in method.params.iter().enumerate() {
            let name = if names { format!("__a{at}") } else { "_".to_string() };
            // `impl Iterator<i32>`, as in the header of a function: borrowed items get the lifetime `'a`.
            if let Some((Head::Iter, items)) = self.types.parts(*ty) {
                let raw = self.types.rust_raw(items[0]);
                let item = crate::types::with_lifetime(&raw, "'a");
                lent_items |= item != raw;
                parts.push(format!("{name}: impl Iterator<Item = {item}>"));
                continue;
            }
            parts.push(format!("{name}: {}", own_life(*ty, declared.params[at], self.types.rust_raw(*ty))));
        }
        let ret = match self.types.resolved(method.ret) {
            Ty::Prim(Prim::Void) | Ty::Never => String::new(),
            _ => format!(" -> {}", own_life(Ty::Prim(Prim::Void), declared.ret, self.types.rust_raw(method.ret))),
        };
        // A function without `self`, or one that names `Self`, needs a `Sized` type (it is not called through `dyn`).
        let names_self = |text: &str| text.split(|letter: char| !letter.is_alphanumeric() && letter != '_').any(|word| word == "Self");
        let sized = if method.self_kind.is_none() || !method.generics.is_empty() || self.takes_items(method) || names_self(&ret) || method.params.iter().any(|ty| names_self(&self.types.rust_raw(*ty))) { " where Self: Sized" } else { "" };
        let own: Vec<String> = lent_items.then(|| "'a".to_string()).into_iter().chain(method.generics.iter().map(|id| self.param_decl(*id))).collect();
        let own = if own.is_empty() { String::new() } else { format!("<{}>", own.join(", ")) };
        format!("fn {}{own}({}){ret}{sized}", method.rust, parts.join(", "))
    }

    /// The Rust traits of the program, and an `impl` for each type that has one. The methods of an `impl` call
    /// the functions of the class, and wrap the value when the class promises more (section 6).
    fn traits(&self) -> String {
        let mut text = String::new();
        // The function that is called may be one of std, which shows the line of its caller.
        for item in self.types.traits.iter() {
            let supers = if item.supers.is_empty() { String::new() } else { format!(": {}", item.supers.iter().map(|name| crate::types::for_each_life(name)).collect::<Vec<_>>().join(" + ")) };
            let methods: Vec<String> = item.methods.iter().map(|method| format!("    #[track_caller]\n    {};\n", self.trait_method(method, method, false))).collect();
            let params = if item.params.is_empty() { String::new() } else { format!("<{}>", item.params.join(", ")) };
            text.push_str(&format!("#[allow(dead_code)]\ntrait {}{params}{supers} {{\n{}{}}}\n", item.rust, methods.concat(), self.trait_downs(&item.rust, &params, None)));
        }
        for item in &self.types.impls {
            // An unfinished class is never built, and lacks methods (step Ib).
            if matches!(self.types.parts(item.owner), Some((Head::Struct(id), _)) if self.types.tree.unfinished.get(id).copied().unwrap_or(false)) {
                continue;
            }
            let def = self.types.traits.iter().find(|def| def.rust == item.trait_rust).expect("a trait");
            let mut methods = Vec::new();
            for (((index, key, wrap), fronts), up) in item.methods.iter().zip(&item.fronts).zip(&item.ups) {
                // With type arguments, the types of the method are the ones this `impl` fills in.
                let mut method = def.methods[*index].clone();
                if let Some((params, ret)) = item.shapes.get(*index) {
                    method.params = params.clone();
                    method.ret = *ret;
                }
                let method = &method;
                let mut args = Vec::new();
                if method.self_kind.is_some() {
                    // The function of a block on `ascii` takes the borrowed form. (`&String` is a `&str` by itself.)
                    let owned_ascii = matches!(self.types.resolved(item.owner), Ty::Prim(Prim::Ascii));
                    // A function of a block for `Vec` that takes the list itself: a list with a fixed size becomes one.
                    let fixed = matches!(self.types.parts(item.owner), Some((Head::Array(_), _))) && method.self_kind == Some((false, false));
                    // A method of a parent takes the parent's part, unless it takes the real object (step Ib).
                    let part = ".0".repeat(if self.generic.contains(key) { 0 } else { *up });
                    let lent = match method.self_kind { _ if part.is_empty() => "", Some((true, true)) => "&mut ", Some((true, false)) => "&", _ => "" };
                    args.push(if owned_ascii { "self.r()".to_string() } else if fixed { "Vec::from(self)".to_string() } else { format!("{lent}self{part}") });
                }
                let asked = &def.methods[*index].params;
                args.extend((0..method.params.len()).map(|at| format!("{}{}", fronts.get(at).copied().unwrap_or(""), {
                    // A function that takes a `&T` itself takes the `&String` as it is.
                    let own = self.params.get(key).and_then(|params| params.get(at + method.self_kind.is_some() as usize)).copied();
                    let raw = own.is_some_and(|own| self.types.lent_text(own, method.params[at]));
                    // The trait keeps a function that this method only calls.
                    let only_called = own.is_some_and(|own| self.types.parts(own).is_some_and(|(head, _)| matches!(head, Head::Fn { owned: false, .. })));
                    if only_called && self.owned_fn(method.params[at]) {
                        let lend = if self.owned_wrap(method.params[at]) == "Box::new" { "&mut *" } else { "&*" };
                        format!("{lend}{{ __a{at} }}")
                    } else if raw { format!("__a{at}") } else { self.relent(format!("__a{at}"), asked[at], method.params[at]) }
                })));
                // `fn roll(&self, const sides: i32)`: the number stands in the type arguments, and not beside the other arguments.
                let mut fill = String::new();
                if let Some(kinds) = self.turbofish.get(key) {
                    let first = usize::from(method.self_kind.is_some());
                    let number = |at: usize| method.numbers.iter().find(|(place, _)| place + first == at).map(|(_, id)| self.types.params[method.generics[*id]].rust.clone());
                    let given: Vec<String> = kinds.iter().map(|kind| kind.and_then(number).map_or("_".to_string(), |name| format!("{{ {name} }}"))).collect();
                    fill = format!("::<{}>", given.join(", "));
                    args = args.into_iter().enumerate().filter(|(at, _)| !kinds.contains(&Some(*at))).map(|(_, arg)| arg).collect();
                }
                let call = format!("{}{fill}({})", fn_name(key), args.join(", "));
                let body = match wrap {
                    Some(wrap) => format!("{wrap}({call})"),
                    None => call,
                };
                // `H impl Holder<T>` of the method: `T` is what this type gives to the trait.
                let filled = def.ids.iter().copied().zip(item.args.iter().map(|arg| self.types.rust_type(*arg))).collect();
                let before = self.types.filled.replace(filled);
                methods.push(format!("    {} {{ {body} }}\n", self.trait_method(method, &def.methods[*index], true)));
                self.types.filled.replace(before);
            }
            let trait_args = if item.args.is_empty() { String::new() } else { format!("<{}>", item.args.iter().map(|arg| self.types.rust_type(*arg)).collect::<Vec<_>>().join(", ")) };
            let downs = self.trait_downs(&item.trait_rust, &trait_args, Some(item.owner));
            let (mut generics, mut rest) = (self.impl_generics(item.owner), format!("{}{trait_args} for {} {{\n{}{downs}}}\n", item.trait_rust, self.types.rust_type(item.owner), methods.concat()));
            if crate::types::has_life(&rest, ANY_LIFE) {
                if self.gives_objects(&item.trait_rust) {
                    rest = rest.replace(ANY_LIFE, "'static");
                } else {
                    generics = generics.strip_prefix('<').map_or("<'y>".to_string(), |more| format!("<'y, {more}"));
                }
            }
            text.push_str(&format!("impl{generics} {rest}"));
        }
        for item in &self.types.case_impls {
            text.push_str(&self.case_impl(item));
        }
        text.push_str(&self.conversion_impls());
        text
    }

    /// The Rust pattern of each case of a union that holds one value, with `v` for the value.
    fn case_patterns(&self, id: usize) -> Vec<String> {
        (0..self.types.unions[id].cases.len()).map(|case| self.case_text(id, case, vec!["v".to_string()], "_")).collect()
    }

    /// `impl Tr_Speaks for U_Pet`, where each case has the trait: every method asks the value that is there (spec section 7).
    fn case_impl(&self, item: &crate::types::CaseImpl) -> String {
        let def = &self.types.traits[item.trait_at];
        // The type arguments of the trait get names of their own, because the union may use the same ones.
        let names: Vec<String> = def.ids.iter().map(|id| format!("Q{}", self.types.params[*id].rust)).collect();
        let before = self.types.filled.replace(def.ids.iter().copied().zip(names.iter().cloned()).collect());
        let asked: Vec<String> = def.ids.iter().zip(&names).map(|(id, name)| self.param_decl(*id).replacen(&self.types.params[*id].rust, name, 1)).collect();
        let (whole, held, own, patterns, open) = match item.of {
            Some(id) => {
                let info = &self.types.unions[id];
                let (held, lives) = self.name_held(usize::MAX - id, info.cases.iter().map(|case| self.types.rust_type(case.fields[0].1)).collect());
                let params: Vec<String> = info.params.iter().map(|param| self.types.params[*param].rust.clone()).collect();
                let whole = format!("{}{}", info.rust, angle(&[lives.clone(), params].concat()));
                let own = lives.into_iter().chain(info.params.iter().map(|param| self.param_decl(*param))).collect::<Vec<_>>();
                (whole, held, own, self.case_patterns(id), !info.params.is_empty())
            }
            None => ("Result<R_T, R_E>".to_string(), vec!["R_T".to_string(), "R_E".to_string()], vec!["R_T".to_string(), "R_E".to_string()], vec!["Ok(v)".to_string(), "Err(v)".to_string()], true),
        };
        let each = |on: &str, call: &str| format!("match {on} {{ {} }}", patterns.iter().map(|case| format!("{case} => {call}")).collect::<Vec<_>>().join(", "));
        let asks = format!("{}{}", def.rust, angle(&names));
        let mut methods = String::new();
        for method in &def.methods {
            let args: String = (0..method.params.len()).map(|at| format!(", __a{at}")).collect();
            methods.push_str(&format!("    {} {{ {} }}\n", self.trait_method(method, method, true), each("self", &format!("<_ as {asks}>::{}(v{args})", method.rust))));
        }
        // Going down finds the value that is there. The union itself can be meant too.
        for (at, down) in self.types.trait_downs.iter().enumerate().filter(|(_, down)| down.of == item.trait_at) {
            let (target, kept) = match self.types.parts(down.target) {
                Some((Head::AnyClass(id), _)) => (format!("dyn K{}", self.types.structs[id].rust), format!("dyn K{} + 's", self.types.structs[id].rust)),
                _ => (self.types.rust_type(down.target), self.types.rust_type(down.target)),
            };
            let is_it = matches!((self.types.parts(down.target), item.of), (Some((Head::Union(wanted), _)), Some(id)) if wanted == id);
            let answer = |call: &str| if is_it { "Some(self)".to_string() } else { each("self", &format!("v.{call}{at}()")) };
            methods.push_str(&format!("    fn dt{at}(&self) -> Option<&{}> {{ {} }}\n    fn dtm{at}(&mut self) -> Option<&mut {}> {{ {} }}\n", bracketed(&target), answer("dt"), bracketed(&target), answer("dtm")));
            if down.boxed {
                // Only a union whose value goes down is taken apart, so that a later test still finds the union.
                let body = if is_it { "Ok(self)".to_string() } else { format!("if self.dt{at}().is_none() {{ return Err(self); }} {}", each("*self", &format!("Box::new(v).dti{at}()"))) };
                methods.push_str(&format!("    fn dti{at}<'s>(self: Box<Self>) -> Result<Box<{kept}>, Box<dyn {asks} + 's>> where Self: 's {{ {body} }}\n"));
            }
        }
        self.types.filled.replace(before);
        // What a type argument stands for must have the trait. The other types have it.
        let needs: Vec<String> = if open || !names.is_empty() { held.iter().filter(|ty| !matches!(item.of, Some(id) if ty.contains(&self.types.unions[id].rust))).map(|ty| format!("{ty}: {asks}")).collect() } else { Vec::new() };
        let needs = if needs.is_empty() { String::new() } else { format!(" where {}", needs.join(", ")) };
        let mut generics: Vec<String> = own;
        let mut rest = format!("{asks} for {whole}{needs} {{\n{methods}}}\n");
        if self.gives_objects(&def.rust) && generics.iter().any(|name| name == ANY_LIFE) {
            generics.retain(|name| name != ANY_LIFE);
            rest = rest.replace(ANY_LIFE, "'static");
        }
        generics.extend(asked);
        format!("impl{} {rest}", angle(&generics))
    }

    /// The methods that go down from `any` of this trait: in the trait itself they say `None`, and a type that is asked for says
    /// `Some`. `args`: the type arguments of the trait, as `<i32>`. A `Box` that is of another type comes back.
    fn trait_downs(&self, rust: &str, args: &str, owner: Option<Ty>) -> String {
        let mut text = String::new();
        for (at, down) in self.types.trait_downs.iter().enumerate().filter(|(_, down)| self.types.traits[down.of].rust == rust) {
            let (target, held) = match self.types.parts(down.target) {
                Some((Head::AnyClass(id), _)) => (format!("dyn K{}", self.types.structs[id].rust), format!("dyn K{} + 's", self.types.structs[id].rust)),
                _ => (self.types.rust_type(down.target), self.types.rust_type(down.target)),
            };
            let is_it = owner.is_some_and(|owner| match (self.types.parts(down.target), self.types.parts(owner)) {
                (Some((Head::AnyClass(above), _)), Some((Head::Struct(id), _))) => self.below(above, id),
                (Some((Head::Struct(wanted), _)), Some((Head::Struct(id), _))) => wanted == id,
                (Some((Head::Union(wanted), _)), Some((Head::Union(id), _))) => wanted == id,
                (None, None) => self.types.resolved(down.target) == self.types.resolved(owner),
                _ => false,
            });
            if owner.is_none() || is_it {
                let answer = if is_it { "Some(self)" } else { "None" };
                text.push_str(&format!("    fn dt{at}(&self) -> Option<&{}> {{ {answer} }}\n    fn dtm{at}(&mut self) -> Option<&mut {}> {{ {answer} }}\n", bracketed(&target), bracketed(&target)));
            }
            if down.boxed {
                let answer = match owner { None => ";".to_string(), Some(_) => format!(" {{ {}(self) }}", if is_it { "Ok" } else { "Err" }) };
                text.push_str(&format!("    fn dti{at}<'s>(self: Box<Self>) -> Result<Box<{held}>, Box<dyn {rust}{args} + 's>> where Self: 's{answer}\n"));
            }
        }
        text
    }

    /// The type of an argument or a result in the header of a `trait`, where `'y` has no class to belong to: a borrowed object may
    /// hold a borrow, and one that is given away holds none.
    fn trait_life(&self, ty: Ty, text: String) -> String {
        let lent = matches!(self.types.parts(ty), Some((Head::Ref, _)));
        text.replace(ANY_LIFE, if lent { "'_" } else { "'static" })
    }

    /// Has the trait a method that gives an object behind `any` away, or changes a list of them? It says that they hold no borrow,
    /// so a class has this trait only while its own objects hold none.
    fn gives_objects(&self, rust: &str) -> bool {
        let gives = |method: &crate::types::MethodRust| {
            let changed = method.params.iter().filter(|ty| matches!(self.types.parts(**ty), Some((Head::RefMut, _))));
            changed.chain([&method.ret]).any(|ty| self.types.names_any_life(*ty))
        };
        self.types.traits.iter().any(|def| def.rust == rust && def.methods.iter().any(gives))
    }

    /// Writes a body, or a part of one.
    fn in_body<T>(&self, write: impl FnOnce() -> T) -> T {
        let before = self.types.in_body.replace(true);
        let text = write();
        self.types.in_body.set(before);
        text
    }

    fn takes_items(&self, method: &crate::types::MethodRust) -> bool {
        method.params.iter().any(|ty| matches!(self.types.parts(*ty), Some((Head::Iter, _))))
    }

    /// The `impl`s of `CAs` and `CCast` for the types that the `As<T>` and `Cast<T>` bounds of the program name (step GB3):
    /// the conversions that classes wrote, and the ones between simple types.
    fn conversion_impls(&self) -> String {
        let mut text = String::new();
        let mut done: std::collections::HashSet<String> = std::collections::HashSet::new();
        let mut put = |text: &mut String, name: &str, head: &str, from: &str, to: &str, body: String| {
            if !done.insert(format!("{name} {from} {to}")) {
                return;
            }
            let (method, ret) = if name == "CAs" { ("c_as", to.to_string()) } else { ("c_cast", format!("Option<{to}>")) };
            let named = [from, to].iter().any(|text| crate::types::has_life(text, ANY_LIFE));
            let head = match head.strip_prefix('<') {
                _ if !named => head.to_string(),
                Some(rest) => format!("<{ANY_LIFE}, {rest}"),
                None => format!("<{ANY_LIFE}>"),
            };
            text.push_str(&format!("impl{head} {name}<{to}> for {from} {{\n    fn {method}(&self) -> {ret} {{ {body} }}\n}}\n"));
        };
        // A written `as` first: it also is the `Cast`, before a written `cast` of the same two types.
        for cast in [false, true] {
            for conv in self.types.conversions.iter().filter(|conv| (conv.kind >= 2) == cast) {
                let (from, to) = (self.types.rust_type(conv.from), self.types.rust_type(conv.to));
                let name = fn_name(&conv.key);
                let call = if conv.above { self.parent_text(&conv.key) } else if matches!(conv.kind, 0 | 4 | 5) { format!("{name}(self)") } else { format!("{name}(self.clone())") };
                // `impl<T: Clone> CAs<Vec<T>> for Wrap<T>`: a type with type arguments, with the bounds of the class and of the block.
                let head = match self.types.parts(conv.from) {
                    Some((Head::Struct(id), args)) => {
                        let block: Vec<usize> = args.iter().filter_map(|arg| self.types.parts(*arg).and_then(|(head, _)| if let Head::Param(id) = head { Some(id) } else { None })).collect();
                        self.bounded_head(id, &[], &block)
                    }
                    Some((Head::Union(_), _)) => self.impl_generics(conv.from),
                    _ => String::new(),
                };
                let mut froms = vec![(from, call)];
                // A conversion that takes a borrowed text holds for the owned text too: it is lent.
                match self.kind(conv.from) {
                    K::RefStr => froms.push(("String".to_string(), format!("{name}(self.as_str())"))),
                    K::RefAscii => froms.push(("CAscii".to_string(), format!("{name}(self.r())"))),
                    _ => {}
                }
                for (from, call) in froms {
                    match conv.kind {
                        0 | 1 => {
                            put(&mut text, "CAs", &head, &from, &to, call.clone());
                            put(&mut text, "CCast", &head, &from, &to, format!("Some({call})"));
                        }
                        2 | 4 => put(&mut text, "CCast", &head, &from, &to, format!("{call}.ok()")),
                        _ => put(&mut text, "CCast", &head, &from, &to, call),
                    }
                }
            }
        }
        const SIMPLE: [Prim; 18] = [Prim::Str, Prim::RefStr, Prim::Ascii, Prim::RefAscii, Prim::I8, Prim::I16, Prim::I32, Prim::I64, Prim::Isize, Prim::U8, Prim::U16, Prim::U32, Prim::U64, Prim::Usize, Prim::F32, Prim::F64, Prim::Bool, Prim::Char];
        for target in &self.types.conv_targets {
            let Ty::Prim(to) = self.types.resolved(*target) else { continue };
            if to == Prim::Ascii {
                for from in SIMPLE.into_iter().chain([Prim::Achar]).filter(|from| crate::types::free_ascii(*from)) {
                    let a = if from == Prim::RefAscii { "CARef<'_>" } else { rust_type(from) };
                    put(&mut text, "CAs", "", a, rust_type(to), "cown(self.to_string())".to_string());
                    put(&mut text, "CCast", "", a, rust_type(to), "Some(cown(self.to_string()))".to_string());
                }
                continue;
            }
            for from in SIMPLE {
                let (a, b) = (rust_type(from), rust_type(to));
                if crate::types::number_as(from, to) {
                    put(&mut text, "CAs", "", a, b, if from == to { "*self".to_string() } else { format!("*self as {b}") });
                }
                if crate::types::number_cast(from, to) {
                    let body = match (from, from.is_int() && to.is_int()) {
                        (_, true) => format!("<{b}>::try_from(*self).ok()"),
                        (Prim::Str | Prim::RefStr, _) => format!("cparse::<{b}>(self).ok()"),
                        (Prim::Ascii, _) => format!("cparse::<{b}>(self.r().s()).ok()"),
                        (Prim::RefAscii, _) => format!("cparse::<{b}>(self.s()).ok()"),
                        (Prim::Char, _) => format!("<{b}>::try_from(*self as u32).ok()"),
                        _ if from == to => "Some(*self)".to_string(),
                        _ => format!("Some(*self as {b})"),
                    };
                    put(&mut text, "CCast", "", if from == Prim::RefAscii { "CARef<'_>" } else { a }, b, body);
                }
            }
        }
        text
    }

    /// `<P_T: Tr_Drawable + Copy>` for the type arguments of a generic class in `impl<...> Trait for Class<...>`.
    fn impl_generics(&self, owner: Ty) -> String {
        let Some((head, args)) = self.types.parts(owner) else { return String::new() };
        let mut ids: Vec<usize> = args.iter().filter_map(|arg| match self.types.parts(*arg) { Some((Head::Param(id), _)) => Some(id), _ => None }).collect();
        // `[P_T; P___N]`: the size is an argument of the `impl` too.
        ids.extend(head.size().and_then(|size| size.checked_sub(crate::types::SIZE_PARAM)));
        if ids.is_empty() {
            return String::new();
        }
        let parts: Vec<String> = ids.iter().map(|id| self.param_decl(*id)).collect();
        format!("<{}>", parts.join(", "))
    }

    /// `<i32, String>` after the name of a trait, or nothing.
    fn trait_args(&self, args: &[Ty]) -> String {
        if args.is_empty() { String::new() } else { format!("<{}>", args.iter().map(|arg| self.types.rust_type(*arg)).collect::<Vec<_>>().join(", ")) }
    }

    /// `::<i32, _>`: the type arguments of the method itself. Rust finds the ones that cannot be written.
    fn own_fills(&self, fills: &[Fill]) -> String {
        if fills.is_empty() {
            return String::new();
        }
        let shown: Vec<String> = fills.iter().map(|fill| match fill {
            Fill::Type(ty) if matches!(self.types.parts(*ty), Some((Head::Fn { .. } | Head::Iter, _))) => "_".to_string(),
            Fill::Type(ty) => self.types.rust_type(*ty),
            Fill::Number(value) => format!("{{ {} }}", self.expr(value)),
        }).collect();
        format!("::<{}>", shown.join(", "))
    }

    /// `P_T: Tr_Drawable + Copy`: one type argument with its bounds.
    fn param_decl(&self, id: usize) -> String {
        param_decl(self.types, id)
    }

    /// `<P_T: Tr_Drawable + Copy>` for a generic function (section 6).
    fn generics(&self, function: &Function) -> String {
        // `impl Iterator<&str>`: the items are borrowed for `'a` (step Gc).
        let borrowed_items = function.params.iter().any(|param| matches!(self.types.parts(param.resolved), Some((Head::Iter, items)) if crate::types::with_lifetime(&self.types.rust_type(items[0]), "'a") != self.types.rust_type(items[0])));
        let lifetime = if borrowed_items { "'a" } else { "" };
        if function.generic_ids.is_empty() {
            return if borrowed_items { format!("<{lifetime}>") } else { String::new() };
        }
        // A function that keeps a lambda (a `Box<dyn Fn>`) may build another lambda over its type arguments, which is
        // `'static`; so the type arguments are `'static` too (a `Heap<T>.by_key(f)` written in C*).
        let keeps_fn = self.keeps.contains(&function.key);
        let parts: Vec<String> = function
            .generic_ids
            .iter()
            .map(|id| {
                let mut text = self.param_decl(*id);
                // `Shared<any Entity>`: a method that looks through the pointer needs no size.
                if self.types.params[*id].unsized_ok && function.params.first().is_some_and(|param| param.name == "self") {
                    text.push_str(if text.contains(':') { " + ?Sized" } else { ": ?Sized" });
                }
                // A `P impl Iterator<T>` is not held by a lambda, so it may borrow (`(1..).map(fn(x) => x * k)`).
                match (keeps_fn && self.types.params[*id].const_ty.is_none() && self.types.params[*id].iter_item.is_none(), text.contains(':')) {
                    (true, true) => format!("{text} + 'static"),
                    (true, false) => format!("{text}: 'static"),
                    _ => text,
                }
            })
            .collect();
        let lifetime: Vec<String> = if borrowed_items { vec![lifetime.to_string()] } else { Vec::new() };
        format!("<{}>", lifetime.into_iter().chain(parts).collect::<Vec<_>>().join(", "))
    }

    fn function(&self, function: &Function) -> String {
        // A copy for known types (`checker/copies.rs`): the text of the general function with those types in it.
        let filled = function.fills.iter().map(|(id, ty)| (*id, if function.raw_fills.contains(id) { self.types.rust_raw(*ty) } else { self.types.rust_type(*ty) })).collect();
        *self.types.filled.borrow_mut() = filled;
        let text = self.function_text(function);
        self.types.filled.borrow_mut().clear();
        text
    }

    fn function_text(&self, function: &Function) -> String {
        let text = self.function_code(function);
        if !function.global {
            return text;
        }
        // Worked out on first use.
        let ty = for_ever(&self.types.rust_type(function.ret_ty));
        format!("static {}: CGlobal<{ty}> = CGlobal::new({:?}, {});\n{text}", crate::names::global_name(&function.name), function.name, fn_name(&function.key))
    }

    fn function_code(&self, function: &Function) -> String {
        let params: Vec<String> = function
            .params
            .iter()
            .filter(|param| !function.generics.iter().any(|generic| generic.const_ty.is_some() && generic.name == param.name))
            .map(|param| match self.types.parts(param.resolved) {
                // `impl Iterator<i32>` (step Gc).
                // Borrowed items get the lifetime `'a`, which `generics` adds.
                Some((Head::Iter, items)) => {
                    let item = self.types.rust_type(items[0]);
                    let item = crate::types::with_lifetime(&item, "'a");
                    format!("{}: impl Iterator<Item = {item}>", var_name(&param.name))
                }
                _ => format!("{}: {}", var_name(&param.name), self.types.rust_type(param.resolved)),
            })
            .collect();
        let ret = match self.types.resolved(function.ret_ty) {
            Ty::Prim(Prim::Void) => String::new(),
            Ty::Never => " -> !".to_string(),
            // `-> impl Iterator<&mut i32>`: a lazy list that borrows from `self`.
            _ if matches!(self.types.parts(function.ret_ty), Some((Head::Iter, _))) => {
                let Some((_, items)) = self.types.parts(function.ret_ty) else { unreachable!() };
                format!(" -> impl Iterator<Item = {}>", self.types.rust_type(items[0]))
            }
            // What a global borrows, such as a fixed text, lives as long as the program.
            _ if function.global => format!(" -> {}", for_ever(&self.types.rust_type(function.ret_ty))),
            _ => format!(" -> {}", self.types.rust_type(function.ret_ty)),
        };
        let name = if function.test { test_name(&function.name) } else { fn_name(&function.key) };
        let mut generics = self.generics(function);
        let mut params = params;
        let mut ret = ret;
        // A method of a class that holds borrows: the result comes from `self`, so `self` gets the lifetime `'s`, and
        // so does the result (step Db). The other lifetimes stay hidden.
        let self_with_lifetimes = function.params.first().is_some_and(|param| param.name == "self")
            && match self.types.parts(function.params[0].resolved) {
                Some((Head::Ref | Head::RefMut, inner)) => self.types.parts(inner[0]).is_some_and(|(head, _)| self.types.hidden_lifetimes(&head) > 0),
                _ => false,
            };
        let mut result_has_borrow = false;
        if self_with_lifetimes {
            let mut seen = Vec::new();
            result_has_borrow = self.types.borrow_count(function.ret_ty, &mut seen) > 0;
        }
        // A native method with `self` gives its result a borrow from `self`, as Rust's own rule does (N2c).
        if function.native && function.params.first().is_some_and(|param| param.name == "self") && self.types.borrow_count(function.ret_ty, &mut Vec::new()) > 0 {
            result_has_borrow = true;
        }
        // `&self` with other borrowed arguments: Rust's own rule gives the result the lifetime of `self` (spec 13).
        let borrowed_self = function.params.first().is_some_and(|param| param.name == "self")
            && (matches!(self.types.parts(function.params[0].resolved), Some((Head::Ref | Head::RefMut, _))) || matches!(self.kind(function.params[0].resolved), K::RefStr | K::RefAscii));
        if borrowed_self && !self_with_lifetimes && function.from.is_empty() && self.types.borrow_count(function.ret_ty, &mut Vec::new()) > 0
            && function.params[1..].iter().any(|param| self.types.borrow_count(param.resolved, &mut Vec::new()) > 0 || matches!(self.types.parts(param.resolved), Some((Head::Fn { owned: false, .. }, _))))
        {
            result_has_borrow = true;
        }
        // `from a | b`: these arguments and the result get one lifetime (section 13).
        if function.from.iter().any(|name| name.starts_with('=')) {
            result_has_borrow = false;
            let (answer, lives) = (format!("{}>", ret.trim_start_matches(" -> ")), crate::types::with_lifetime(ret.trim_start_matches(" -> "), "'r"));
            for param in params.iter_mut() {
                // The answers of a `memo fn` live as long as the result.
                if let Some(start) = param.strip_suffix(&answer).filter(|start| start.starts_with(&format!("{}: ", var_name(crate::memo::MEMO)))) {
                    *param = format!("{start}{lives}>");
                }
                if function.from.iter().any(|name| param.starts_with(&format!("{}: ", var_name(&name[1..])))) {
                    // A result with one borrow needs only the outer `&` of `t: &mut T`. With the borrows inside `T` tied to it
                    // too, `t` could not be used again after the call.
                    let outer = param.find(": &").filter(|_| self.types.borrow_count(function.ret_ty, &mut Vec::new()) == 1);
                    *param = match outer {
                        Some(at) => format!("{}: &'r {}", &param[..at], &param[at + 3..]),
                        None => crate::types::with_lifetime(param, "'r"),
                    };
                }
            }
            ret = crate::types::with_lifetime(&ret, "'r");
            generics = match generics.strip_prefix('<') {
                Some(rest) => format!("<'r, {rest}"),
                None => "<'r>".to_string(),
            };
        }
        // `fn Names() => default` of a class that holds borrows: they come from nowhere yet, so the caller chooses how long they live.
        let nowhere = crate::types::with_lifetime(&ret, "'n");
        if function.from.is_empty() && nowhere != ret && function.params.iter().all(|param| self.types.borrow_count(param.resolved, &mut Vec::new()) == 0) {
            ret = nowhere;
            generics = match generics.strip_prefix('<') {
                Some(rest) => format!("<'n, {rest}"),
                None => "<'n>".to_string(),
            };
        }
        // A written `fn clone` gives a value that holds the same borrows as `self`, not one that borrows from `self`: Rust's
        // `Clone` asks for exactly that type.
        let cloned = self_with_lifetimes.then(|| self.types.parts(self.peel(function.params[0].resolved).0)).flatten().and_then(|(head, _)| match head {
            Head::Struct(id) if self.types.tree.ops.get(id).is_some_and(|ops| ops.clone_written.as_ref() == Some(&function.key)) => Some(self.lives(id)),
            _ => None,
        });
        if let Some(lives) = cloned.filter(|_| function.from.is_empty()) {
            result_has_borrow = false;
            let put = |text: &str| lives.iter().fold(text.to_string(), |text, life| text.replacen("'_", life, 1));
            params[0] = put(&params[0]);
            ret = put(&ret);
            generics = match generics.strip_prefix('<') {
                Some(rest) => format!("<{}, {rest}", lives.join(", ")),
                None => angle(&lives),
            };
        }
        // `from .history`: the result borrows from what a field borrows, not from `self` (step Dc4).
        let from_life = if result_has_borrow && !function.from.is_empty() {
            match self.types.parts(function.params[0].resolved) {
                Some((Head::Ref | Head::RefMut, inner)) => match self.types.parts(inner[0]) {
                    Some((Head::Struct(id), _)) => self.types.field_lifetime_start(id, &function.from[0]).map(|start| (id, start)),
                    _ => None,
                },
                _ => None,
            }
        } else {
            None
        };
        if let Some((id, start)) = from_life {
            // `self` names the lifetimes of the class: `&'s mut Iter<'l0, 'l1, T>`; the result uses the one of the field.
            let count = self.types.struct_lifetimes(id);
            let mut at = 0;
            let mut named = String::new();
            for part in params[0].split("'_") {
                named.push_str(part);
                if at < count {
                    named.push_str(&format!("'l{at}"));
                    at += 1;
                }
            }
            params[0] = named.replacen("&", "&'s ", 1);
            let mut result = String::new();
            let chars: Vec<char> = ret.replace("'_", &format!("'l{start}")).chars().collect();
            for (index, c) in chars.iter().enumerate() {
                result.push(*c);
                if *c == '&' && chars.get(index + 1) != Some(&'\'') {
                    result.push_str(&format!("'l{start} "));
                }
            }
            ret = result;
            let lifetimes: Vec<String> = std::iter::once("'s".to_string()).chain((0..count).map(|index| format!("'l{index}"))).collect();
            generics = match generics.strip_prefix('<') {
                Some(rest) => format!("<{}, {rest}", lifetimes.join(", ")),
                None => format!("<{}>", lifetimes.join(", ")),
            };
        } else if result_has_borrow {
            params[0] = if params[0].contains("CARef<'_>") { params[0].replace("CARef<'_>", "CARef<'s>") } else { params[0].replacen("&", "&'s ", 1) };
            ret = ret.replace("'_", "'s");
            let mut named = String::new();
            let chars: Vec<char> = ret.chars().collect();
            for (at, c) in chars.iter().enumerate() {
                named.push(*c);
                if *c == '&' && chars.get(at + 1) != Some(&'\'') {
                    named.push_str("'s ");
                }
            }
            ret = named;
            generics = match generics.strip_prefix('<') {
                Some(rest) => format!("<'s, {rest}"),
                None => "<'s>".to_string(),
            };
        } else if self_with_lifetimes && !function.arg_from.is_empty() {
            // `word: &str from .words`: the argument gets the lifetime that the field has, so `self` names its lifetimes (section 13).
            if let Some((Head::Ref | Head::RefMut, inner)) = self.types.parts(function.params[0].resolved) {
                if let Some((Head::Struct(id), _)) = self.types.parts(inner[0]) {
                    let count = self.types.struct_lifetimes(id);
                    let mut at = 0;
                    let mut named = String::new();
                    for part in params[0].split("'_") {
                        named.push_str(part);
                        if at < count {
                            named.push_str(&format!("'l{at}"));
                            at += 1;
                        }
                    }
                    params[0] = named;
                    for (arg, field) in &function.arg_from {
                        let Some(start) = self.types.field_lifetime_start(id, field) else { continue };
                        let prefix = format!("{}: ", var_name(arg));
                        for param in params.iter_mut().filter(|param| param.starts_with(&prefix)) {
                            let chars: Vec<char> = param.replace("'_", &format!("'l{start}")).chars().collect();
                            let mut out = String::new();
                            for (index, c) in chars.iter().enumerate() {
                                out.push(*c);
                                if *c == '&' && chars.get(index + 1) != Some(&'\'') {
                                    out.push_str(&format!("'l{start} "));
                                }
                            }
                            *param = out;
                        }
                    }
                    let lifetimes: Vec<String> = (0..count).map(|index| format!("'l{index}")).collect();
                    generics = match generics.strip_prefix('<') {
                        Some(rest) => format!("<{}, {rest}", lifetimes.join(", ")),
                        None => format!("<{}>", lifetimes.join(", ")),
                    };
                }
            }
        }
        // `word: &str from out`: the argument and what `out` borrows inside get one named lifetime (section 13).
        if function.arg_from.iter().any(|(_, field)| field.starts_with('=')) {
            let mut named: Vec<String> = Vec::new();
            let mut others: Vec<&str> = Vec::new();
            for (arg, field) in function.arg_from.iter().filter(|(_, field)| field.starts_with('=')) {
                let other = &field[1..];
                // Every argument kept in the same `out` shares one lifetime.
                let at = others.iter().position(|seen| *seen == other).unwrap_or_else(|| {
                    others.push(other);
                    others.len() - 1
                });
                let life = format!("'f{at}");
                let word_prefix = format!("{}: ", var_name(arg));
                let other_prefix = format!("{}: ", var_name(other));
                for param in params.iter_mut() {
                    // The first `&` of `out` is the borrow of `out` itself; the ones inside are what it holds.
                    let skip = if param.starts_with(&other_prefix) { 1 } else if param.starts_with(&word_prefix) { 0 } else { continue };
                    let chars: Vec<char> = param.replace("'_", &life).chars().collect();
                    let mut out = String::new();
                    let mut seen = 0;
                    for (index, c) in chars.iter().enumerate() {
                        out.push(*c);
                        if *c == '&' && chars.get(index + 1) != Some(&'\'') {
                            if seen >= skip {
                                out.push_str(&format!("{life} "));
                            }
                            seen += 1;
                        }
                    }
                    *param = out;
                }
                if !named.contains(&life) {
                    named.push(life);
                }
            }
            generics = match generics.strip_prefix('<') {
                Some(rest) => format!("<{}, {rest}", named.join(", ")),
                None => format!("<{}>", named.join(", ")),
            };
        }
        // A method that needs the real object takes it as `X_`, which has the class's trait (step Ib).
        let generic = self.generic.contains(&function.key);
        if generic {
            let (class, _) = self.types.tree.methods[&function.key];
            let rust = &self.types.structs[class].rust;
            let mutable = matches!(self.types.parts(function.params[0].resolved), Some((Head::RefMut, _)));
            params[0] = format!("v_self: &{}X_", if mutable { "mut " } else { "" });
            // The class may hold borrows itself: `<'x0, X_: KS_Named<'x0>>`.
            let lives: Vec<String> = (0..self.types.struct_lifetimes(class)).map(|at| format!("'x{at}")).collect();
            let all: Vec<String> = lives.iter().cloned().chain(self.types.any_life(class)).collect();
            let args = self.types.parts(self.peel(function.params[0].resolved).0).map_or(Vec::new(), |(_, args)| args.iter().map(|arg| self.types.rust_type(*arg)).collect());
            let bound = format!("X_: K{rust}{} + ?Sized", angle(&[all, args].concat()));
            let first = lives.into_iter().chain([bound]).collect::<Vec<_>>().join(", ");
            generics = match generics.strip_prefix('<') {
                Some(rest) => format!("<{first}, {rest}"),
                None => format!("<{first}>"),
            };
            *self.gen_self.borrow_mut() = Some(format!("v_self.cb{}_{rust}()", if mutable { "m" } else { "" }));
        }
        let body = match function.native.then(|| crate::native::body(&function.key).or_else(|| crate::native::body(&function.name))).flatten() {
            Some(text) => text.to_string(),
            None => {
                self.in_body(|| self.block(&function.body))
            }
        };
        let body = self.stopped(&function.key, body);
        if generic {
            *self.gen_self.borrow_mut() = None;
        }
        self.any_life_in(function, &mut params, &mut ret, &mut generics);
        // What stops in the std text, a `!` or an overflow, shows the line of its caller, as the built-in functions do.
        let track = if crate::mode::std_line(function.line) { "#[track_caller] " } else { "" };
        format!("{}{track}fn {}{}({}){} {}\n", marker(function.line), name, generics, params.join(", "), ret, body)
    }

    /// The lifetime `'y` in the header of a function: all objects behind `any` in it live at least that long. A result that
    /// comes `from` an argument lives as long as that argument. So does one with no `from`, when the function puts an object
    /// that holds a borrow into it and only one argument is a borrow (section 13).
    fn any_life_in(&self, function: &Function, params: &mut [String], ret: &mut String, generics: &mut String) {
        let named = |text: &str| crate::types::has_life(text, ANY_LIFE);
        let at_start = |generics: &str, life: &str| match generics.strip_prefix('<') {
            Some(rest) => format!("<{life}, {rest}"),
            None => format!("<{life}>"),
        };
        if named(ret) && !params.iter().any(|param| named(param)) {
            let from = function.from.iter().any(|name| name.starts_with('='));
            let borrows: Vec<usize> = (0..params.len()).filter(|at| params[*at].contains('&') || params[*at].contains("'_")).collect();
            if from {
                *ret = ret.replace(ANY_LIFE, "'r");
            } else if let ([only], true) = (&borrows[..], self.lends_any.borrow().contains(&function.key)) {
                let life = ["'s", "'r"].into_iter().find(|life| crate::types::has_life(&params[*only], life)).unwrap_or_else(|| {
                    *generics = at_start(generics, "'r");
                    "'r"
                });
                params[*only] = crate::types::with_lifetime(&params[*only], life);
                *ret = crate::types::with_lifetime(&ret.replace(ANY_LIFE, life), life);
            }
        }
        // Rust finds the borrow of a result by itself only when the arguments name no other lifetime.
        let unnamed = |text: &str| text.contains("'_") || text.split('&').skip(1).any(|rest| !rest.starts_with("'"));
        if unnamed(ret) && params.iter().any(|param| named(param)) {
            let of_self = function.params.first().is_some_and(|param| param.name == "self") && params[0].contains(": &") && unnamed(&params[0]);
            let source = if of_self { Some(0) } else { (0..params.len()).find(|at| unnamed(&params[*at])) };
            if let Some(at) = source {
                params[at] = if of_self { params[0].replacen('&', "&'s ", 1) } else { crate::types::with_lifetime(&params[at], "'s") };
                *ret = crate::types::with_lifetime(ret, "'s");
                *generics = at_start(generics, "'s");
            }
        }
        let declared = generics.trim_start_matches('<').split([',', '>']).map(str::trim).take_while(|part| part.starts_with("'")).any(|part| part == ANY_LIFE);
        if (named(ret) || named(generics) || params.iter().any(|param| named(param))) && !declared {
            *generics = at_start(generics, ANY_LIFE);
        }
    }

    /// The functions that put an object with a borrow behind `any` into their result, also through a call of another one.
    fn find_lenders(&self, program: &Program) {
        let mut calls = Vec::new();
        for function in program.functions.iter().filter(|function| self.types.names_any_life(function.ret_ty)) {
            let (mut lends, mut called) = (!function.from.is_empty(), Vec::new());
            function.body.walk(&mut |expr| {
                match &expr.kind {
                    ExprKind::AnyUp(inner) => lends |= !matches!(self.types.parts(expr.ty), Some((Head::Ref | Head::RefMut, _))) && self.types.borrow_count(inner.ty, &mut Vec::new()) > 0,
                    ExprKind::Call { name, .. } => called.push(name.strip_prefix("glob.").unwrap_or(name).to_string()),
                    _ => {}
                }
                true
            });
            if lends {
                self.lends_any.borrow_mut().insert(function.key.clone());
            }
            calls.push((function.key.clone(), called));
        }
        loop {
            let mut lenders = self.lends_any.borrow_mut();
            let more: Vec<String> = calls.iter().filter(|(key, called)| !lenders.contains(key) && called.iter().any(|name| lenders.contains(name))).map(|(key, _)| key.clone()).collect();
            if more.is_empty() {
                return;
            }
            lenders.extend(more);
        }
    }

    /// The Rust text of this function, or of its line at a call, with a stop in front when it may not run (`write_constants`).
    fn stopped(&self, key: &str, text: String) -> String {
        if !self.stops.contains(key) {
            return text;
        }
        format!("{{ if true {{ cdump_stop({:?}) }} {text} }}", crate::own::plain(key))
    }

    /// The call of an `as<str>` that the class of an object or a parent wrote. It takes the real object, or that part of it.
    fn parent_text(&self, key: &str) -> String {
        let me = match self.types.tree.methods.get(key) {
            Some((class, _)) if !self.generic.contains(key) => format!("self.cb_{}()", self.types.structs[*class].rust),
            _ => "self".to_string(),
        };
        format!("{}({me})", fn_name(key))
    }

    /// The same for an object behind `any`: an `open fn as<str>` runs the version of the real object.
    fn any_text(&self, key: &str) -> String {
        match (self.types.tree.virtuals.get(key), self.types.tree.methods.get(key)) {
            (Some(root), Some((_, short))) => format!("K{}::o{}(self)", self.types.structs[*root].rust, fn_name(short)),
            _ => self.parent_text(key),
        }
    }

    /// The hidden lifetimes of a class by name: `["'l0", "'l1"]`. The part of the parent comes first in a class, so the
    /// lifetimes of the parent are the first ones of every class below it, with the same names.
    fn lives(&self, id: usize) -> Vec<String> {
        self.types.life_names(id)
    }

    /// `S_Pair<'l0, P_T>`: a class with its hidden lifetimes by name and these type arguments.
    fn class_part(&self, id: usize, args: &[String]) -> String {
        format!("{}{}", self.types.structs[id].rust, angle(&[self.lives(id), args.to_vec()].concat()))
    }

    /// The type arguments of a class as its own Rust names: `["P_T"]`.
    fn own_args(&self, id: usize) -> Vec<String> {
        self.types.structs[id].params.iter().map(|param| self.types.params[*param].rust.clone()).collect()
    }

    /// Has the class, or one below it, type arguments or a borrow in a field? Then an object of it may hold a borrow.
    fn lives_as_args(&self, id: usize) -> bool {
        (0..self.types.structs.len()).any(|below| self.below(id, below) && (!self.types.structs[below].params.is_empty() || !self.lives(below).is_empty()))
    }

    /// `<P_T: Copy>` for the `trait` or the `impl` of a class, with the bounds of the class.
    fn class_head(&self, id: usize) -> String {
        let parts = self.types.structs[id].params.iter().map(|param| self.param_decl(*param));
        angle(&self.lives(id).into_iter().chain(parts).collect::<Vec<_>>())
    }

    /// The class `below` with its type arguments, seen from the class `above` with the arguments `args`. `None` when `above` does not say
    /// what they are, so nothing goes down to that class.
    fn args_below(&self, above: usize, below: usize, args: &[String]) -> Option<String> {
        let places = self.types.tree.downs.get(&(above, below))?;
        Some(self.class_part(below, &places.iter().map(|place| args[*place].clone()).collect::<Vec<_>>()))
    }

    /// The Rust trait of each `open class`: a way to its part of the object, and the methods a child may
    /// replace. Each class below it `impl`s it, each method calling the nearest version (step Ib).
    /// The trait of a class with type arguments has them too: `impl K_Box<i32> for IntBox`.
    fn class_traits(&self, program: &Program) -> String {
        let tree = &self.types.tree;
        let mut text = String::new();
        // `given`: what the type arguments of the class are here.
        let header = |key: &str, given: &[String]| -> Option<(String, String, Vec<(String, String)>, String)> {
            let function = program.functions.iter().find(|function| function.key == key)?;
            let self_kind = if matches!(self.types.parts(function.params[0].resolved), Some((Head::RefMut, _))) { "&mut self" } else { "&self" };
            let names: Vec<String> = self.types.parts(self.peel(function.params[0].resolved).0).map(|(_, args)| args.iter().map(|arg| self.types.rust_type(*arg)).collect()).unwrap_or_default();
            let has_life = tree.methods.get(key).is_some_and(|(class, _)| self.types.any_life(*class).is_some());
            let put = |ty: Ty| {
                let text = swap_names(&self.types.rust_type(ty), &names, given);
                if has_life { text } else { self.trait_life(ty, text) }
            };
            let rest: Vec<(String, String)> = function.params[1..].iter().map(|param| (var_name(&param.name), put(param.resolved))).collect();
            let ret = match self.types.resolved(function.ret_ty) {
                Ty::Prim(Prim::Void) | Ty::Never => String::new(),
                _ => format!(" -> {}", put(function.ret_ty)),
            };
            Some((tree.methods.get(key)?.1.clone(), self_kind.to_string(), rest, ret))
        };
        let sig = |name: &str, self_kind: &str, rest: &[(String, String)], ret: &str| {
            let params: Vec<String> = rest.iter().map(|(param, ty)| format!("{param}: {ty}")).collect();
            let all = std::iter::once(self_kind.to_string()).chain(params).collect::<Vec<_>>().join(", ");
            format!("fn o{}({all}){ret}", fn_name(name))
        };
        // Taking the object down gives it back when it is of another class. An object whose type arguments hold a borrow lives
        // only as long as the borrow, so its `dyn` says for how long.
        let taken = |name: &str, target: &str, from: &str, generic: bool| {
            let (life, dyn_life, bound) = if generic { ("<'s>", " + 's", " where Self: 's") } else { ("", "", "") };
            format!("fn {name}{life}(self: Box<Self>) -> Result<Box<{target}>, Box<dyn {from}{dyn_life}>>{bound}")
        };
        let taken_any = |name: &str, target: &str, from: &str, generic: bool| {
            let target = if generic { format!("dyn {target} + 's") } else { format!("dyn {target}") };
            taken(name, &target, from, generic)
        };
        let mut virtuals: Vec<(&String, &usize)> = tree.virtuals.iter().collect();
        virtuals.sort();
        for id in 0..self.types.structs.len() {
            if !tree.open.get(id).copied().unwrap_or(false) {
                continue;
            }
            let rust = &self.types.structs[id].rust;
            let own = self.own_args(id);
            let (head, generic) = (self.class_head(id), self.lives_as_args(id));
            let parent = tree.above[id].first().filter(|(parent, _)| tree.open.get(*parent).copied().unwrap_or(false)).map(|(parent, args)| format!(": K{}", self.class_part(*parent, &args.iter().map(|arg| self.types.rust_type(*arg)).collect::<Vec<_>>()))).unwrap_or_default();
            let part = self.class_part(id, &own);
            // `&any Entity` where `&any Shape` is asked for: Rust goes up from a trait to one that it builds on.
            let mut builds: Vec<String> = parent.strip_prefix(": ").map(str::to_string).into_iter().collect();
            for (_, rust, _) in self.any_uses.borrow().iter().filter(|(of, _, _)| *of == AnyOf::Class(id)) {
                for item in self.types.impls.iter().filter(|item| item.trait_rust == *rust && self.class_of(item.owner) == Some(id)) {
                    let name = format!("{rust}{}", angle(&item.args.iter().map(|arg| self.types.rust_type(*arg)).collect::<Vec<_>>()));
                    if !builds.contains(&name) {
                        builds.push(name);
                    }
                }
            }
            let parent = if builds.is_empty() { String::new() } else { format!(": {}", builds.join(" + ")) };
            let mut methods = vec![format!("fn up_{rust}(&self) -> &dyn K{part};"), format!("fn upm_{rust}(&mut self) -> &mut dyn K{part};"), format!("fn cb_{rust}(&self) -> &{part};"), format!("fn cbm_{rust}(&mut self) -> &mut {part};")];
            // Each method once: the one declared in this class.
            for (key, root) in &virtuals {
                if **root == id && tree.methods.get(*key).is_some_and(|(class, _)| *class == id) {
                    if let Some((name, self_kind, rest, ret)) = header(key, &own) {
                        methods.push(format!("{};", sig(&name, &self_kind, &rest, &ret)));
                    }
                }
            }
            // Going down (step Ab): a test for each class below, `None` unless the object is of it.
            for below in (0..self.types.structs.len()).filter(|other| self.below(id, *other)) {
                let Some(target) = self.args_below(id, below, &own) else { continue };
                let theirs = &self.types.structs[below].rust;
                for way in self.ways_down(id, below) {
                    methods.push(match way {
                        "dn" => format!("fn dn_{theirs}(&self) -> Option<&{target}> {{ None }}"),
                        "dnm" => format!("fn dnm_{theirs}(&mut self) -> Option<&mut {target}> {{ None }}"),
                        "din" => format!("{};", taken(&format!("din_{theirs}"), &target, &format!("K{part}"), generic)),
                        "dna" => format!("fn dna_{theirs}(&self) -> Option<&dyn K{target}> {{ None }}"),
                        "dnam" => format!("fn dnam_{theirs}(&mut self) -> Option<&mut dyn K{target}> {{ None }}"),
                        _ => format!("{};", taken_any(&format!("dina_{theirs}"), &format!("K{target}"), &format!("K{part}"), generic)),
                    });
                }
            }
            // A class below may keep objects behind `any` that this one does not know: they hold no borrow then.
            let known = |text: String| if self.types.any_life(id).is_some() { text } else { text.replace(ANY_LIFE, "'static") };
            text.push_str(&known(format!("trait K{rust}{head}{parent} {{ {} }}\n", methods.join(" "))));
            // `&any Entity` and `Box<any Entity>` are shown by the function that the class or a parent wrote.
            // Not where the trait of the class builds on a trait that says `As<str>`: that brings it, and shows the real object.
            let brought = self.any_uses.borrow().iter().any(|(of, rust, _)| {
                matches!(of, AnyOf::Class(above) if self.below(*above, id)) && self.types.traits.iter().any(|item| item.rust == *rust && item.shows)
            });
            if let Some(key) = self.types.shown_by(id).filter(|_| !brought) {
                let shown: Vec<String> = self.lives(id).into_iter().chain(self.types.structs[id].params.iter().map(|param| self.show_param_bounded(*param))).collect();
                text.push_str(&format!("impl{} CShow for dyn K{part} + '_ {{ fn show(&self, out: &mut String, _top: bool) {{ out.push_str(&{}); }} }}\n", angle(&shown), self.any_text(key)));
            }
        }
        // Every class that is built `impl`s the trait of each `open` class above it, itself included.
        for id in 0..self.types.structs.len() {
            if tree.unfinished.get(id).copied().unwrap_or(false) {
                continue;
            }
            let whole = self.class_part(id, &self.own_args(id));
            let head = self.class_head(id);
            let line = std::iter::once((id, self.own_args(id))).chain(tree.above[id].iter().map(|(class, args)| (*class, args.iter().map(|arg| self.types.rust_type(*arg)).collect())));
            for (steps, (class, given)) in line.enumerate() {
                if !tree.open.get(class).copied().unwrap_or(false) {
                    continue;
                }
                let theirs = &self.types.structs[class].rust;
                let (part, generic) = (self.class_part(class, &given), self.lives_as_args(class));
                let path = ".0".repeat(steps);
                let mut methods = if steps == 0 {
                    vec![format!("fn cb_{theirs}(&self) -> &{part} {{ self }}"), format!("fn cbm_{theirs}(&mut self) -> &mut {part} {{ self }}")]
                } else {
                    vec![
                        format!("fn cb_{theirs}(&self) -> &{part} {{ &self{path} }}"),
                        format!("fn cbm_{theirs}(&mut self) -> &mut {part} {{ &mut self{path} }}"),
                    ]
                };
                methods.push(format!("fn up_{theirs}(&self) -> &dyn K{part} {{ self }}"));
                methods.push(format!("fn upm_{theirs}(&mut self) -> &mut dyn K{part} {{ self }}"));
                for (key, root) in &virtuals {
                    if **root != class || tree.methods.get(*key).is_none_or(|(owner, _)| *owner != class) {
                        continue;
                    }
                    let Some((name, self_kind, rest, ret)) = header(key, &given) else { continue };
                    let (target, levels) = self.nearest(id, &name);
                    let Some(target) = target else { continue };
                    let args: Vec<String> = rest.iter().map(|(param, _)| param.clone()).collect();
                    let me = if self.generic.contains(&target) || levels == 0 {
                        "self".to_string()
                    } else {
                        format!("{}self{}", if self_kind == "&mut self" { "&mut " } else { "&" }, ".0".repeat(levels))
                    };
                    let call_args = std::iter::once(me).chain(args).collect::<Vec<_>>().join(", ");
                    let call = format!("{}({call_args})", fn_name(&target));
                    let call = tree.wraps.get(&target).map_or(call.clone(), |good| in_cases(good, &call));
                    methods.push(format!("{} {{ {call} }}", sig(&name, &self_kind, &rest, &ret)));
                }
                // Going down: this object is of its own class, and below each `open` class above it.
                for below in (0..self.types.structs.len()).filter(|other| self.below(class, *other)) {
                    let Some(target) = self.args_below(class, below, &given) else { continue };
                    let short = &self.types.structs[below].rust;
                    // The trait says `None` for a borrow, so only a box needs an answer from every class.
                    let (same, is_one) = (below == id, self.below(below, id));
                    let answer = |good: bool| if good { "Ok" } else { "Err" };
                    for way in self.ways_down(class, below) {
                        match way {
                            "dn" if same => methods.push(format!("fn dn_{short}(&self) -> Option<&{target}> {{ Some(self) }}")),
                            "dnm" if same => methods.push(format!("fn dnm_{short}(&mut self) -> Option<&mut {target}> {{ Some(self) }}")),
                            "din" => methods.push(format!("{} {{ {}(self) }}", taken(&format!("din_{short}"), &target, &format!("K{part}"), generic), answer(same))),
                            "dna" if is_one => methods.push(format!("fn dna_{short}(&self) -> Option<&dyn K{target}> {{ Some(self) }}")),
                            "dnam" if is_one => methods.push(format!("fn dnam_{short}(&mut self) -> Option<&mut dyn K{target}> {{ Some(self) }}")),
                            "dina" => methods.push(format!("{} {{ {}(self) }}", taken_any(&format!("dina_{short}"), &format!("K{target}"), &format!("K{part}"), generic), answer(is_one))),
                            _ => {}
                        }
                    }
                }
                let (mut head, mut rest) = (head.clone(), format!("K{part} for {whole} {{ {} }}\n", methods.join(" ")));
                // The Rust trait of the class, or of one above it, may build on a trait that gives such objects away.
                let gives = self.any_uses.borrow().iter().any(|(of, rust, _)| matches!(of, AnyOf::Class(above) if self.below(*above, class)) && self.gives_objects(rust));
                if self.types.any_life(class).is_none() || gives {
                    head = head.replace("<'y>", "").replace("'y, ", "").replace(", 'y>", ">");
                    rest = rest.replace(ANY_LIFE, "'static");
                }
                text.push_str(&format!("impl{head} {rest}"));
            }
        }
        // A union whose cases all hold a child: every method asks the object that is there (spec section 7).
        for (union, above) in &self.types.case_parents {
            let Some((Head::Union(union_id), _)) = self.types.parts(*union) else { continue };
            let patterns = self.case_patterns(union_id);
            let each = |on: &str, call: &str| format!("match {on} {{ {} }}", patterns.iter().map(|case| format!("{case} => {call}")).collect::<Vec<_>>().join(", "));
            for (class, given) in above {
                let (class, given) = (*class, given.iter().map(|arg| self.types.rust_type(*arg)).collect::<Vec<_>>());
                let theirs = &self.types.structs[class].rust;
                let (part, generic) = (self.class_part(class, &given), self.lives_as_args(class));
                let mut methods = vec![
                    format!("fn cb_{theirs}(&self) -> &{part} {{ {} }}", each("self", &format!("v.cb_{theirs}()"))),
                    format!("fn cbm_{theirs}(&mut self) -> &mut {part} {{ {} }}", each("self", &format!("v.cbm_{theirs}()"))),
                    format!("fn up_{theirs}(&self) -> &dyn K{part} {{ self }}"),
                    format!("fn upm_{theirs}(&mut self) -> &mut dyn K{part} {{ self }}"),
                ];
                for (key, root) in &virtuals {
                    if **root != class || tree.methods.get(*key).is_none_or(|(owner, _)| *owner != class) {
                        continue;
                    }
                    let Some((name, self_kind, rest, ret)) = header(key, &given) else { continue };
                    let args: Vec<String> = rest.iter().map(|(param, _)| param.clone()).collect();
                    methods.push(format!("{} {{ {} }}", sig(&name, &self_kind, &rest, &ret), each("self", &format!("v.o{}({})", fn_name(&name), args.join(", ")))));
                }
                for below in (0..self.types.structs.len()).filter(|other| self.below(class, *other)) {
                    let Some(target) = self.args_below(class, below, &given) else { continue };
                    let short = &self.types.structs[below].rust;
                    for way in self.ways_down(class, below) {
                        let (on, value) = if way.starts_with("di") { ("*self", "Box::new(v)") } else { ("self", "v") };
                        let body = each(on, &format!("{value}.{way}_{short}()"));
                        methods.push(match way {
                            "dn" => format!("fn dn_{short}(&self) -> Option<&{target}> {{ {body} }}"),
                            "dnm" => format!("fn dnm_{short}(&mut self) -> Option<&mut {target}> {{ {body} }}"),
                            "dna" => format!("fn dna_{short}(&self) -> Option<&dyn K{target}> {{ {body} }}"),
                            "dnam" => format!("fn dnam_{short}(&mut self) -> Option<&mut dyn K{target}> {{ {body} }}"),
                            "din" => format!("{} {{ {body} }}", taken(&format!("din_{short}"), &target, &format!("K{part}"), generic)),
                            _ => format!("{} {{ {body} }}", taken_any(&format!("dina_{short}"), &format!("K{target}"), &format!("K{part}"), generic)),
                        });
                    }
                }
                text.push_str(&format!("impl K{part} for {} {{ {} }}\n", self.types.rust_type(*union), methods.join(" ")).replace(ANY_LIFE, "'static"));
            }
        }
        text
    }

    /// The ways down from one class to another that the program uses.
    fn ways_down(&self, from: usize, to: usize) -> Vec<&'static str> {
        self.down_uses.borrow().range((from, to, "")..).take_while(|(root, class, _)| (*root, *class) == (from, to)).map(|(_, _, way)| *way).collect()
    }

    /// The name of the method that goes down, which is written because it is used here.
    fn way_down(&self, root: usize, class: usize, way: &'static str) -> String {
        if root == crate::types::TRAIT_ROOT {
            return format!("{}{class}", trait_way(way));
        }
        self.down_uses.borrow_mut().insert((root, class, way));
        format!("{way}_{}", self.types.structs[class].rust)
    }

    /// Is `id` the class `above` or a class below it?
    fn below(&self, above: usize, mut id: usize) -> bool {
        loop {
            if id == above {
                return true;
            }
            match self.types.tree.parents.get(id).copied().flatten() {
                Some(parent) => id = parent,
                None => return false,
            }
        }
    }

    /// An object behind `any` with one borrow in front of it, as a method takes it: `&**x` for an `&&any Entity`.
    fn one_borrow(&self, value: &Expr) -> String {
        if self.any_class(value.ty).is_none() || self.ref_depth(value.ty) < 2 {
            return self.expr(value);
        }
        self.down_view(value, false)
    }

    /// Notes that an object behind `any` goes up to `any` of a trait.
    fn any_use(&self, from: Ty, to: Ty) {
        let inside = |ty: Ty| self.types.parts(ty).and_then(|(_, parts)| parts.first().and_then(|part| self.types.parts(*part)));
        if let (Some((Head::AnyClass(id), _)), Some((Head::AnyTrait(index, _), _))) = (inside(from), inside(to)) {
            self.any_uses.borrow_mut().insert((AnyOf::Class(id), self.types.traits[index].rust.clone(), None));
        }
    }

    /// `bound(shape)`, where `shape` is an `&any Shape` and `bound` takes a `&T`: the borrow itself is the `T`.
    fn lend_any(&self, value: &Expr, target: Ty) -> Option<String> {
        let (Head::Ref | Head::RefMut, wanted) = self.types.parts(target)? else { return None };
        let (Head::Param(id), _) = self.types.parts(wanted[0])? else { return None };
        let (head @ (Head::Ref | Head::RefMut), held) = self.types.parts(value.ty)? else { return None };
        let of = match self.types.parts(held[0])? {
            (Head::AnyClass(class), _) => AnyOf::Class(class),
            (Head::AnyTrait(index, _), _) => AnyOf::Trait(index),
            _ => return None,
        };
        let changes = matches!(self.types.parts(target), Some((Head::RefMut, _)));
        for (bound, _) in &self.types.params[id].bounds {
            let mut left: Vec<String> = self.types.traits.iter().filter(|def| def.name == *bound).map(|def| def.rust.clone()).collect();
            while let Some(rust) = left.pop() {
                let Some(def) = self.types.traits.iter().find(|def| def.rust == rust) else { continue };
                left.extend(def.supers.iter().map(|name| name.split('<').next().unwrap_or(name).to_string()));
                self.any_uses.borrow_mut().insert((of, rust, Some(changes)));
            }
        }
        let text = self.expr(value);
        Some(match (changes, head) {
            (true, _) => format!("&mut &mut *({text})"),
            (false, Head::RefMut) => format!("&&*({text})"),
            (false, _) => format!("&({text})"),
        })
    }

    /// The Rust traits of a borrow of an `any`, where one stands for a type argument (`lend_any`).
    fn any_impls(&self) -> String {
        let mut text = String::new();
        for (of, rust, changes) in self.any_uses.borrow().iter() {
            let Some(changes) = changes else { continue };
            let def = self.types.traits.iter().find(|def| def.rust == *rust).expect("a trait");
            // The object, the generics of the `impl`, and the trait with its type arguments: one for each set of the class.
            let mut sets = Vec::new();
            match of {
                AnyOf::Class(id) => {
                    let part = self.class_part(*id, &self.own_args(*id));
                    for item in self.types.impls.iter().filter(|item| item.trait_rust == *rust && self.class_of(item.owner) == Some(*id)) {
                        let args: Vec<String> = item.args.iter().map(|arg| self.types.rust_type(*arg)).collect();
                        sets.push((format!("K{part}"), self.class_head(*id), format!("{rust}{}", angle(&args)), Some(item)));
                    }
                }
                AnyOf::Trait(index) => {
                    let params: Vec<String> = self.types.traits[*index].ids.iter().map(|id| self.param_decl(*id)).collect();
                    let own = format!("{}{}", self.types.traits[*index].rust, angle(&self.types.traits[*index].params));
                    let asked = if self.types.traits[*index].rust == *rust { own.clone() } else { rust.clone() };
                    sets.push((own, angle(&params), asked, None));
                }
            }
            for (object, head, asked, item) in sets {
                let head = match head.strip_prefix('<') { Some(rest) => format!("<'q, 'r, {rest}"), None => "<'q, 'r>".to_string() };
                let mut methods = String::new();
                for (at, method) in def.methods.iter().enumerate() {
                    let mut method = method.clone();
                    let mut filled = std::collections::HashMap::new();
                    if let Some(item) = item {
                        if let Some((params, ret)) = item.shapes.get(at) {
                            method.params = params.clone();
                            method.ret = *ret;
                        }
                        filled = def.ids.iter().copied().zip(item.args.iter().map(|arg| self.types.rust_type(*arg))).collect();
                    }
                    let writes = method.self_kind == Some((true, true));
                    let args: Vec<String> = (0..method.params.len()).map(|at| format!(", __a{at}")).collect();
                    // A `&T` cannot change, so nothing calls a method with `&mut self` on it. And a function that only borrows its
                    // `T` has no value to give to a method with `self`.
                    let uses_up = matches!(method.self_kind, Some((false, _)));
                    let body = if uses_up || writes && !changes { "unreachable!()".to_string() } else { format!("{rust}::{}({}**self{})", method.rust, if writes { "&mut " } else { "&" }, args.concat()) };
                    let before = self.types.filled.replace(filled);
                    methods.push_str(&format!("    {} {{ {body} }}\n", self.trait_method(&method, &def.methods[at], true)));
                    self.types.filled.replace(before);
                }
                methods.push_str(&self.trait_downs(rust, asked.strip_prefix(rust.as_str()).unwrap_or_default(), Some(Ty::Never)));
                text.push_str(&format!("#[allow(unused_variables)]\nimpl{head} {asked} for &'q {}(dyn {object} + 'r) {{\n{methods}}}\n", if *changes { "mut " } else { "" }));
            }
        }
        text
    }

    fn class_of(&self, ty: Ty) -> Option<usize> {
        match self.types.parts(ty) { Some((Head::Struct(id), _)) => Some(id), _ => None }
    }

    /// The object behind a value of `any` as `&dyn` (or `&mut dyn`): past its borrows and its `Box` (step Ab).
    fn down_view(&self, value: &Expr, mutable: bool) -> String {
        let mut ty = value.ty;
        let mut derefs = 0;
        while let Some((Head::Ref | Head::RefMut | Head::Box, parts)) = self.types.parts(ty) {
            derefs += 1;
            ty = parts[0];
        }
        format!("{}{}({})", if mutable { "&mut " } else { "&" }, "*".repeat(derefs), self.expr(value))
    }

    /// The test or the move that goes down: `KS_Entity::dn_S_Boss(...)`.
    fn down_call(&self, root: usize, class: usize, how: DownHow, arg: &str) -> String {
        let method = match how {
            DownHow::Ref => "dn",
            DownHow::RefMut => "dnm",
            DownHow::Box => "din",
            DownHow::RefAny => "dna",
            DownHow::RefMutAny => "dnam",
            DownHow::BoxAny => "dina",
            DownHow::Joined => unreachable!("a joined error has a `From`"),
        };
        let from = if root == crate::types::TRAIT_ROOT { self.types.traits[self.types.trait_downs[class].of].rust.clone() } else { format!("K{}", self.types.structs[root].rust) };
        format!("{from}::{}({arg})", self.way_down(root, class, method))
    }

    /// The class behind `any`, when this type is one, maybe behind borrows (step A).
    fn any_class(&self, ty: Ty) -> Option<usize> {
        match self.types.parts(self.peel(ty).0) {
            Some((Head::AnyClass(id), _)) => Some(id),
            _ => None,
        }
    }

    /// Is this a union that is opened to the object in it, as a child of a class (`checker/shared.rs`)?
    fn opens_cases(&self, inner: &Expr) -> bool {
        matches!(self.types.parts(self.peel(inner.ty).0), Some((Head::Union(_), _)))
    }

    /// How many borrows are in front of a type.
    fn ref_depth(&self, mut ty: Ty) -> usize {
        let mut depth = 0;
        while let Some((Head::Ref | Head::RefMut, parts)) = self.types.parts(ty) {
            depth += 1;
            ty = parts[0];
        }
        depth
    }

    /// What a field is read from: the object, or through `any` the class's part of it (step A).
    fn field_base(&self, inner: &Expr, place: bool) -> String {
        let text = if place { self.place_text(inner) } else { self.expr(inner) };
        if matches!(&inner.kind, ExprKind::Name(name) if name == "self") && self.any_class(inner.ty).is_some() {
            // The class's own part, whatever the real object is.
            return self.gen_self.borrow().clone().unwrap_or("v_self".to_string());
        }
        match self.any_class(inner.ty) {
            Some(id) => {
                let mutable = place || matches!(self.types.parts(inner.ty), Some((Head::RefMut, _)));
                format!("({text}).cb{}_{}()", if mutable { "m" } else { "" }, self.types.structs[id].rust)
            }
            None => text,
        }
    }

    /// The nearest version with a body of a method, seen from a class: its key and how many steps up it is.
    fn nearest(&self, id: usize, short: &str) -> (Option<String>, usize) {
        let mut at = Some(id);
        let mut levels = 0;
        while let Some(class) = at {
            if let Some(key) = self.bodies.get(&format!("{} {short}", self.types.structs[class].name)) {
                return (Some(key.clone()), levels);
            }
            at = self.types.tree.parents.get(class).copied().flatten();
            levels += 1;
        }
        (None, levels)
    }

    /// A call of a method of a class (step Ib): through the trait when it must run the real object's version, with
    /// the whole object when the method is generic. `None` for an ordinary call.
    fn class_call(&self, name: &str, args: &[Arg]) -> Option<String> {
        let key = name.strip_prefix("glob.").unwrap_or(name);
        self.types.tree.methods.get(key)?;
        // The object: the first one, or in `screen.draw(&circle)` the one that goes to `self`.
        let caller = args.iter().position(|arg| arg.name.as_deref() == Some("self")).unwrap_or(0);
        let first = &args.get(caller)?.value;
        let (on_self, through_super) = self_rooted(first);
        let in_generic = self.gen_self.borrow().is_some();
        let virtual_root = self.types.tree.virtuals.get(key).copied();
        // Through `any` the real class is not known, so a replaceable method goes through the trait (step A).
        if let (ExprKind::Upcast(inner, _), Some(root)) = (&first.kind, virtual_root) {
            if self.any_class(inner.ty).is_some() && !on_self {
                let short = &self.types.tree.methods[key].1;
                let callee = format!("K{}::o{}", self.types.structs[root].rust, fn_name(short));
                let mut changed = args.to_vec();
                changed[caller].value = Expr::new(ExprKind::Name(format!("\u{1}{}", self.one_borrow(inner))), first.line);
                let text = self.call(name, &changed);
                let plain = fn_name(name);
                return Some(self.good_of_call(key, renamed(text, &plain, &callee)));
            }
        }
        let whole = |this: &Self| match &first.kind {
            ExprKind::Upcast(inner, _) | ExprKind::Super(inner, _) if !(on_self && in_generic) => this.one_borrow(inner),
            _ if on_self && in_generic => "v_self".to_string(),
            ExprKind::Name(_) => this.expr(first),
            _ => this.expr(first),
        };
        let (callee, me) = match virtual_root {
            Some(root) if in_generic && on_self && !through_super => {
                let short = &self.types.tree.methods[key].1;
                (format!("K{}::o{}", self.types.structs[root].rust, fn_name(short)), "v_self".to_string())
            }
            _ if self.generic.contains(key) => (fn_name(key), whole(self)),
            _ => return None,
        };
        let mut changed = args.to_vec();
        changed[caller].value = Expr::new(ExprKind::Name(format!("\u{1}{me}")), first.line);
        let text = self.call(name, &changed);
        let plain = fn_name(name);
        let text = renamed(text, &plain, &callee);
        Some(if callee.starts_with('K') { self.good_of_call(key, text) } else { text })
    }

    /// A call through the Rust trait of a method that promises more than the first one: the trait gives an `Option` or a `Result`, and
    /// every class from here on gives the good case.
    fn good_of_call(&self, key: &str, call: String) -> String {
        match self.types.tree.wraps.get(key) {
            Some(good) => format!("match {call} {{ {} => value, _ => unreachable!() }}", in_cases(good, "value")),
            None => call,
        }
    }

    /// `{`, one statement per line, `}`. It has no newline at the end.
    fn block(&self, block: &Block) -> String {
        let mut text = String::from("{\n");
        for stmt in &block.stmts {
            text.push_str(&self.stmt(stmt));
        }
        if let Some(tail) = &block.tail {
            text.push_str(&format!("{}{}\n", self.mark(tail.line), self.expr(tail)));
        }
        text.push('}');
        text
    }

    fn stmt(&self, stmt: &Stmt) -> String {
        let text = self.stmt_text(stmt);
        match stmt {
            // `var _ = lock.edit();` ignores the value. In a block of its own, all that the value holds goes away with it.
            Stmt::Let { constant: false, name, .. } if name == "_" => format!("{{ {} }}\n", text.trim_end()),
            _ => text,
        }
    }

    fn stmt_text(&self, stmt: &Stmt) -> String {
        // `var x = s.look();` and `var Some(x) = s.edit() else`: Rust drops the guard at the end of the statement,
        // so it gets its own `let` first (B2).
        let init = match stmt {
            Stmt::Let { init, .. } | Stmt::LetPat { init, .. } => Some(init),
            _ => None,
        };
        // The call is known by the place of its arguments: the `else` of the same `let` may have a look of its own.
        if let Some(ExprKind::Call { name, args, .. }) = init.map(|init| &init.kind).filter(|kind| !matches!(kind, ExprKind::Call { args, .. } if self.guards.borrow().contains_key(&args.as_ptr()))) {
            if let Some((guard, get)) = crate::native::guard(name.strip_prefix("glob.").unwrap_or(name)) {
                let id = self.temps.get();
                self.temps.set(id + 1);
                let hoist = format!("let mut __g{id} = {};\n", self.at_the_call(name.strip_prefix("glob.").unwrap_or(name), guard, args));
                self.guards.borrow_mut().insert(args.as_ptr(), format!("__g{id}.{get}"));
                let text = self.stmt(stmt);
                self.guards.borrow_mut().remove(&args.as_ptr());
                return format!("{hoist}{text}");
            }
        }
        self.at_line.set(match stmt {
            Stmt::Let { line, .. } | Stmt::LetPat { line, .. } => *line,
            Stmt::Expr { expr, .. } => expr.line,
        });
        match stmt {
            Stmt::Let { constant: true, .. } => String::new(),
            // A kept lazy list has no Rust type to write; Rust works it out (LB4a).
            Stmt::Let { mutable, name, init, line, var_ty, .. } if matches!(self.types.parts(*var_ty), Some((Head::Iter, _))) => {
                format!("{}let {}{} = {};\n", self.mark(*line), if *mutable && name != "_" { "mut " } else { "" }, let_name(name), self.kept_text(init, init.kept_loop.as_deref()))
            }
            Stmt::Let { mutable, name, init, line, var_ty, .. } => {
                // `var x = &make();`: Rust keeps the value as long as `x`, but not that of `make().as_str()`. So it gets a line first.
                // So does the guard of `var x = shared.look!();` with an `ascii` in it.
                let looked = std_line_of(init) && self.prim(*var_ty) == Prim::RefAscii;
                let lent = match &init.kind {
                    ExprKind::Unary(UnOp::Borrow, inner) => Some(&**inner),
                    _ => looked.then_some(init),
                };
                if let (Some(inner), Prim::RefStr | Prim::RefAscii) = (lent, self.prim(*var_ty)) {
                    let made = looked || matches!(whole_of(inner).kind, ExprKind::Call { .. } | ExprKind::Method { .. } | ExprKind::CallValue { .. } | ExprKind::CallField { .. } | ExprKind::FStr(_) | ExprKind::AFStr(_));
                    let mark = self.mark(*line);
                    let text = self.kept_as(init, *var_ty);
                    if let Some((owner, lend)) = [".as_str()", ".r()"].into_iter().find_map(|lend| Some((text.strip_suffix(lend)?, lend))).filter(|_| made) {
                        let id = self.temps.get();
                        self.temps.set(id + 1);
                        let (mutable, name) = (if *mutable && name != "_" { "mut " } else { "" }, let_name(name));
                        return format!("{mark}let __k{id} = &{owner}; let {mutable}{name}: {} = __k{id}{lend};\n", self.types.rust_type(*var_ty));
                    }
                    return format!("{mark}let {}{}: {} = {text};\n", if *mutable && name != "_" { "mut " } else { "" }, let_name(name), self.types.rust_type(*var_ty));
                }
                format!(
                    "{}let {}{}: {} = {};\n",
                    self.mark(*line),
                    if *mutable && name != "_" { "mut " } else { "" },
                    let_name(name),
                    self.types.rust_type(*var_ty),
                    self.kept_as(init, *var_ty)
                )
            }
            Stmt::LetPat { pat, init, otherwise, line } => {
                let mut conds = Vec::new();
                let pattern = self.whole_pattern(pat, &mut conds);
                let lets = self.take_lets();
                let value = self.match_value(init, &[pat]);
                // A guard: the names come out of a `match`.
                if let (true, Some(block)) = (self.guarded(pat) || pat.is_list(), otherwise) {
                    let mut names = Vec::new();
                    Self::pattern_names(pat, &mut names);
                    let outer: Vec<String> =
                        names.iter().map(|(name, mutable)| format!("{}{}, ", if *mutable { "mut " } else { "" }, var_name(name))).collect();
                    let inner: Vec<String> = names.iter().map(|(name, _)| format!("{}, ", var_name(name))).collect();
                    let guard = if conds.is_empty() { String::new() } else { format!(" if {}", conds.join(" && ")) };
                    return format!(
                        "{}let ({}) = match {value} {{ {pattern}{guard} => {{ {lets} ({}) }} _ => {} }};\n",
                        self.mark(*line),
                        outer.concat(),
                        inner.concat(),
                        self.block(block)
                    );
                }
                if pat.is_list() {
                    return format!("{}let {pattern} = {value};{lets}\n", self.mark(*line));
                }
                match otherwise {
                    Some(block) => {
                        format!("{}let {pattern} = ({}) else {};\n", self.mark(*line), self.expr(init), self.block(block))
                    }
                    None => format!("{}let {pattern} = {};{lets}\n", self.mark(*line), self.expr(init)),
                }
            }
            Stmt::Expr { expr, .. } => format!("{}{};\n", self.mark(expr.line), self.expr_statement(expr)),
        }
    }

    /// An expression on its own line needs no brackets.
    fn expr_statement(&self, expr: &Expr) -> String {
        match &expr.kind {
            ExprKind::If { .. } | ExprKind::Block(_) | ExprKind::While { .. } | ExprKind::Loop { .. }
            | ExprKind::For { .. } | ExprKind::IfVar { .. } | ExprKind::WhileVar { .. } | ExprKind::Match { .. }
            | ExprKind::ForEach { .. } | ExprKind::Trust(_) => {
                self.unwrapped(expr)
            }
            _ => self.expr(expr),
        }
    }

    /// An expression with its place: when it stands on another C* line than the text around it, it says so, and so does the text after it.
    fn expr(&self, expr: &Expr) -> String {
        let around = self.at_line.get();
        let plain = matches!(expr.kind, ExprKind::Name(_) | ExprKind::Str(_) | ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Char(_) | ExprKind::None | ExprKind::Unit);
        // What std puts into a call of the program runs on the line of the call, too.
        let of_std = crate::mode::std_line(expr.line) && !crate::mode::std_line(around);
        if plain || of_std || self.one_line.get() || expr.line == 0 || expr.line == around {
            let text = self.placed(expr);
            self.at_line.set(around);
            return text;
        }
        let text = format!("{}{}", self.mark(expr.line), self.placed(expr));
        if around == 0 { text } else { format!("{text}{}", self.mark(around)) }
    }

    /// The marker of a line, and from here on the text is on it.
    fn mark(&self, line: usize) -> String {
        self.at_line.set(line);
        marker(line)
    }

    fn placed(&self, expr: &Expr) -> String {
        if let Some(name) = self.named.borrow().get(&(expr as *const Expr)) {
            return name.clone();
        }
        match &expr.kind {
            ExprKind::If { .. } | ExprKind::Block(_) | ExprKind::While { .. } | ExprKind::Loop { .. }
            | ExprKind::For { .. } | ExprKind::IfVar { .. } | ExprKind::WhileVar { .. } | ExprKind::Match { .. }
            | ExprKind::ForEach { .. } | ExprKind::Trust(_) => {
                format!("({})", self.unwrapped(expr))
            }
            _ => self.simple(expr),
        }
    }

    /// What stands after `else`. A pattern with a test of its own is written as a `match`, and that needs a block there.
    fn after_else(&self, otherwise: &Expr) -> String {
        match &otherwise.kind {
            ExprKind::IfVar { pat, .. } if self.guarded(pat) => format!("{{ {} }}", self.unwrapped(otherwise)),
            ExprKind::If { .. } | ExprKind::IfVar { .. } => self.unwrapped(otherwise),
            ExprKind::Block(block) => self.block(block),
            _ => self.expr(otherwise),
        }
    }

    /// The forms that have a body, written without brackets around them.
    fn unwrapped(&self, expr: &Expr) -> String {
        match &expr.kind {
            ExprKind::If { cond, then, otherwise } => {
                let mut text = format!("if {} {}", self.condition(cond), self.block(then));
                if let Some(otherwise) = otherwise {
                    text.push_str(" else ");
                    text.push_str(&self.after_else(otherwise));
                }
                text
            }
            ExprKind::Block(block) | ExprKind::Trust(block) => self.block(block),
            ExprKind::ForEach { id, pat, iter, body } => {
                let mut conds = Vec::new();
                let pattern = self.whole_pattern(pat, &mut conds);
                let lets = self.take_lets();
                let body = if lets.is_empty() { self.block(body) } else { format!("{{ {lets} {} }}", self.block(body)) };
                format!("'l{id}: for {pattern} in {} {body}", self.for_each_iter(iter))
            }
            ExprKind::IfVar { pat, value, then, otherwise } if self.guarded(pat) => {
                let mut conds = Vec::new();
                let pattern = self.whole_pattern(pat, &mut conds);
                let lets = self.take_lets();
                let otherwise = match otherwise {
                    Some(otherwise) => match &otherwise.kind {
                        ExprKind::Block(block) => self.block(block),
                        _ => format!("{{ {} }}", self.expr(otherwise)),
                    },
                    None => "{}".to_string(),
                };
                format!(
                    "match {} {{ {pattern} if {} => {{ {lets} {} }} _ => {otherwise} }}",
                    self.match_value(value, &[pat]),
                    conds.join(" && "),
                    self.block(then)
                )
            }
            ExprKind::IfVar { pat, value, then, otherwise } => {
                let mut conds = Vec::new();
                let pattern = self.whole_pattern(pat, &mut conds);
                let mut text = format!("if let {pattern} = {} {}", self.match_value(value, &[pat]), self.block(then));
                if let Some(otherwise) = otherwise {
                    text.push_str(" else ");
                    text.push_str(&self.after_else(otherwise));
                }
                text
            }
            ExprKind::WhileVar { id, pat, value, body } if self.guarded(pat) => {
                let mut conds = Vec::new();
                let pattern = self.whole_pattern(pat, &mut conds);
                let lets = self.take_lets();
                format!(
                    "'l{id}: loop {{ match {} {{ {pattern} if {} => {{ {lets} {} }} _ => break 'l{id}, }} }}",
                    self.match_value(value, &[pat]),
                    conds.join(" && "),
                    self.block(body)
                )
            }
            ExprKind::WhileVar { id, pat, value, body } => {
                let mut conds = Vec::new();
                let pattern = self.whole_pattern(pat, &mut conds);
                format!("'l{id}: while let {pattern} = {} {}", self.match_value(value, &[pat]), self.block(body))
            }
            ExprKind::Match { scrutinee, arms } => {
                let pats: Vec<&Pattern> = arms.iter().map(|arm| &arm.pat).collect();
                let mut text = format!("match {} {{\n", self.match_value(scrutinee, &pats));
                let slice = Pattern::all_lists(&pats);
                let mut kept = String::new();
                let around = self.at_line.get();
                for arm in arms {
                    self.at_line.set(arm.line);
                    let mut conds = Vec::new();
                    let pattern = if slice { self.whole_pattern(&arm.pat, &mut conds) } else { self.pattern(&arm.pat, &mut conds) };
                    let parts = self.lets.borrow_mut().drain(..).collect::<Vec<_>>();
                    let mut lets = parts.join(" ");
                    let looks: Vec<String> = parts.iter().flat_map(|part| self.looks.borrow().get(part).cloned().unwrap_or_else(|| vec![part.clone()])).collect();
                    if let Some(guard) = arm.guard.as_ref().filter(|guard| guard.has_pattern()) {
                        conds.extend(Self::lets_in_row(&looks));
                        conds.push(self.condition(guard));
                        let (test, take) = self.pattern_guard(guard, &conds.join(" && "), &mut kept);
                        conds = vec![test];
                        lets.push_str(&take);
                    } else if let Some(guard) = &arm.guard {
                        // The user's guard may use the parts, so they come first.
                        if lets.is_empty() {
                            conds.push(self.expr(guard));
                        } else {
                            conds.push(format!("{{ {} {} }}", looks.join(" "), self.expr(guard)));
                        }
                    }
                    let guard = if conds.is_empty() { String::new() } else { format!(" if {}", conds.join(" && ")) };
                    let body = if lets.is_empty() { self.expr(&arm.body) } else { format!("{{ {lets} {} }}", self.expr(&arm.body)) };
                    text.push_str(&format!("{}{pattern}{guard} => {body},\n", marker(arm.line)));
                }
                self.at_line.set(around);
                // A list inside a pattern is checked by a guard, and Rust does not count those. The checker did.
                if arms.iter().any(|arm| self.guarded(&arm.pat) || !slice && arm.pat.needs_slot(&self.types)) && !arms.iter().any(|arm| matches!(arm.pat.kind, PatKind::Else)) {
                    text.push_str("_ => unreachable!(),\n");
                }
                text.push('}');
                if kept.is_empty() { text } else { format!("{{ {kept}{text} }}") }
            }
            ExprKind::While { id, cond, body } => {
                format!("'l{id}: while {} {}", self.condition(cond), self.block(body))
            }
            ExprKind::Loop { id, body } => format!("'l{id}: loop {}", self.block(body)),
            ExprKind::For { id, name, mutable, from, to, inclusive, after, body, .. } => {
                format!(
                    "'l{id}: for {}{} in {} {}",
                    if *mutable { "mut " } else { "" },
                    var_name(name),
                    self.rust_range(from, to, *inclusive, *after),
                    self.block(body)
                )
            }
            _ => self.expr(expr),
        }
    }

    fn simple(&self, expr: &Expr) -> String {
        let prim = self.prim(expr.ty);
        match &expr.kind {
            ExprKind::Int(value) => {
                if *value < 0 { format!("({value}{})", prim.name()) } else { format!("{value}{}", prim.name()) }
            }
            // `1e3` that became a whole number.
            ExprKind::Float(text) if prim.is_int() => {
                let (mantissa, exponent) = text.split_once(['e', 'E']).unwrap_or((text, "0"));
                let mut value: i128 = mantissa.parse().unwrap_or(0);
                for _ in 0..exponent.trim_start_matches('+').parse::<u32>().unwrap_or(0) {
                    value = value.saturating_mul(10);
                }
                if value < 0 { format!("({value}{})", prim.name()) } else { format!("{value}{}", prim.name()) }
            }
            ExprKind::Float(text) => {
                if text.starts_with('-') { format!("({text}{})", prim.name()) } else { format!("{text}{}", prim.name()) }
            }
            ExprKind::Bool(value) => value.to_string(),
            ExprKind::Char(value) => format!("{value:?}"),
            ExprKind::Str(text) | ExprKind::AsciiStr(text) if prim == Prim::RefAscii => ascii_literal(text),
            ExprKind::Str(text) | ExprKind::AsciiStr(text) if prim == Prim::Ascii => {
                let bytes: Vec<String> = text.bytes().map(|byte| byte.to_string()).collect();
                format!("CAscii(vec![{}])", bytes.join(", "))
            }
            ExprKind::AsciiChar(value) => format!("{value:?}"),
            ExprKind::Str(text) | ExprKind::AsciiStr(text) => {
                if prim == Prim::RefStr { format!("{text:?}") } else { format!("String::from({text:?})") }
            }
            // `af"..."` is made as text, then kept as the bytes of an `ascii`.
            ExprKind::AFStr(parts) => format!("cown({})", self.expr(&Expr::new(ExprKind::FStr(parts.clone()), expr.line))),
            ExprKind::FStr(_) => self.f_str_text(expr),
            // Text written as it is, for a call that the class tree changes (step Ib).
            ExprKind::Name(name) if name.starts_with('\u{1}') => name[1..].to_string(),
            // `self` in a method that is generic over the real object: the class's part of it.
            ExprKind::Name(name) if name == "self" && self.gen_self.borrow().is_some() => match self.any_class(expr.ty) {
                // The real object, as an `&any`.
                Some(class) => format!("v_self.up{}_{}()", if matches!(self.types.parts(expr.ty), Some((Head::RefMut, _))) { "m" } else { "" }, self.types.structs[class].rust),
                None => self.gen_self.borrow().clone().unwrap_or_default(),
            },
            ExprKind::Name(name) => var_name(name),
            ExprKind::Unary(UnOp::Borrow, inner) if matches!(&inner.kind, ExprKind::Index(_, index) if matches!(self.types.parts(index.ty), Some((Head::Range | Head::RangeFrom | Head::RangeTo | Head::RangeFull, _)))) => self.unary_borrow_text(expr),
            ExprKind::Unary(UnOp::Borrow, inner) if matches!(&inner.kind, ExprKind::Index(_, index) if matches!(index.kind, ExprKind::Range { .. } | ExprKind::OpenRange { .. })) => {
                let ExprKind::Index(base, index) = &inner.kind else { unreachable!("checked above") };
                if matches!(self.kind(inner.ty), K::RefAscii) {
                    format!("CARef(&({}).0[{}])", self.expr(base), self.slice_range(index))
                } else {
                    format!("&({})[{}]", self.expr(base), self.slice_range(index))
                }
            }
            ExprKind::Unary(_, _) => self.unary_text(expr),
            ExprKind::Binary(op, left, right) => self.binary(*op, left, right, prim),
            ExprKind::Assign { op: None, target, value } if matches!(target.kind, ExprKind::Tuple(_)) => {
                format!("({} = {})", self.place_text(target), self.expr(value))
            }
            ExprKind::Assign { op: None, target, value } if matches!(&target.kind, ExprKind::Index(base, _) if self.kind(self.peel(base.ty).0) == K::Ascii) => {
                let ExprKind::Index(base, index) = &target.kind else { unreachable!("a letter") };
                format!("{}.put(({}) as i128, {})", self.place_text(base), self.expr(index), self.passed(value, target.ty))
            }
            ExprKind::Assign { .. } => self.assign_text(expr),
            ExprKind::Suffixed(inner, _) => self.expr(inner),
            ExprKind::Cast(inner, name) if name.name == "str" && matches!(self.kind(inner.ty), K::Ascii | K::RefAscii) => {
                format!("({}).s().to_string()", self.expr(inner))
            }
            ExprKind::Cast(inner, name) if name.name == "str" => format!("cshow(&({}))", self.expr(inner)),
            ExprKind::Cast(inner, _) if matches!(self.types.parts(self.peel(inner.ty).0), Some((Head::FixedMap(_), _))) && matches!(self.types.parts(expr.ty), Some((Head::Struct(_), _))) => {
                // `fixed as Map<K, V>`: the `fn [:]` of the class takes the pairs.
                let key = if matches!(self.types.parts(expr.ty), Some((_, parts)) if self.kind(parts[0]) == K::Str) { "k.to_string()" } else { "k.clone()" };
                let Some((Head::Struct(id), _)) = self.types.parts(expr.ty) else { unreachable!("checked: a class") };
                let from = format!("{}.op_pairs", self.types.structs[id].name);
                format!("{}(({}).cpairs().iter().map(|(k, v)| ({key}, v.clone())).collect::<Vec<_>>().into_iter())", fn_name(&from), self.expr(inner))
            }
            // `array as Vec<T>`: the items move into a list.
            ExprKind::Cast(inner, _) if matches!(self.types.parts(inner.ty), Some((Head::Array(_), _))) && matches!(self.types.parts(expr.ty), Some((Head::Vec, _))) => {
                format!("Vec::from({})", self.expr(inner))
            }
            // `facing as i32`: the number of the case (section 7).
            ExprKind::Cast(inner, name) if matches!(self.types.parts(self.peel(inner.ty).0), Some((Head::Union(_), _))) => {
                format!("(({}).c_value() as {})", self.expr(inner), rust_type(Prim::from_name(&name.name).unwrap_or(Prim::Void)))
            }
            // `x as i64` of a `T impl Integer`: a step over the widest type changes nothing in what `as` gives.
            ExprKind::Cast(inner, name) if matches!(self.types.parts(inner.ty), Some((Head::Param(_), _))) => {
                let wide = if self.whole_number(inner.ty) == Some(true) { "CWhole::c_i128" } else { "CDecimal::c_f64" };
                format!("({wide}({}) as {})", self.expr(inner), rust_type(Prim::from_name(&name.name).unwrap_or(Prim::Void)))
            }
            ExprKind::Cast(inner, name) => {
                format!("({} as {})", self.expr(inner), rust_type(Prim::from_name(&name.name).unwrap_or(Prim::Void)))
            }
            ExprKind::CaseLit { union, case, args } => {
                let values: Vec<String> = args.iter().map(|arg| self.expr(arg)).collect();
                let text = self.case_text(*union, *case, values, "std::marker::PhantomData");
                // `U::<String>::Two`: what the values of the case do not say.
                let info = &self.types.unions[*union];
                let open = !self.unused(&info.params, &mut info.cases[*case].fields.iter().map(|(_, ty)| *ty)).is_empty();
                match text.strip_prefix(info.rust.as_str()) {
                    Some(rest) if open => format!("{}{rest}", self.with_args(&info.rust, &self.types.rust_type(expr.ty))),
                    _ => text,
                }
            }
            ExprKind::BoundStatic { owner, trait_rust, trait_args, method, fills, args, first } => {
                let method = format!("{}{}", method_name(method), self.own_fills(fills));
                let values: Vec<String> = args.iter().map(|arg| self.expr(arg)).collect();
                let call = format!("<{} as {trait_rust}{}>::{method}({})", self.types.rust_type(*owner), self.trait_args(trait_args), values.join(", "));
                let Some(first) = first else { return call };
                // A `match` keeps what the values borrow from until the call is done.
                let names: Vec<String> = first.written.iter().map(|(name, _)| var_name(name)).collect();
                let written: Vec<String> = first.written.iter().map(|(_, value)| self.expr(value)).collect();
                let lets: Vec<String> = first.defaults.iter().map(|(name, value)| format!("let {} = {}; ", var_name(name), self.expr(value))).collect();
                format!("(match ({},) {{ ({},) => {{ {}{call} }} }})", written.join(", "), names.join(", "), lets.concat())
            }
            ExprKind::BoundCall { target, method, fills, args, by } => {
                let method = format!("{}{}", method_name(method), self.own_fills(fills));
                let values: Vec<String> = args.iter().map(|arg| self.expr(arg)).collect();
                if let Some(by) = by.as_ref().filter(|_| !self.types.filled.borrow().is_empty()) {
                    let all: Vec<String> = std::iter::once(format!("{}{}", by.lend, self.expr(target))).chain(values).collect();
                    return format!("<{} as {}{}>::{method}({})", self.types.rust_type(by.owner), by.trait_rust, self.trait_args(&by.trait_args), all.join(", "));
                }
                format!("({}).{method}({})", self.expr(target), values.join(", "))
            }
            ExprKind::EnumAll(union) => {
                let info = &self.types.unions[*union];
                let cases: Vec<String> = info.cases.iter().map(|case| format!("{}::{}", info.rust, case_name(&case.name))).collect();
                format!("[{}]", cases.join(", "))
            }
            // A `&T` that is the borrow of a list: said twice, so Rust takes `T` from the arguments and not from the `&[i32]` around it.
            ExprKind::Call { name, opens, .. } if !self.relenting.get() && self.lent_list(self.declared(name, *opens), expr.ty) => {
                self.relenting.set(true);
                let text = self.expr(expr);
                self.relenting.set(false);
                format!("(&{}*{text})", if matches!(self.types.parts(expr.ty), Some((Head::RefMut, _))) { "mut " } else { "" })
            }
            // A std function with `!` (LB13a): the plain call, then opened.
            ExprKind::Call { name, opens, .. } if !self.relenting.replace(false) && self.types.lent_text(self.declared(name, *opens), expr.ty) => {
                self.relenting.set(true);
                let text = self.expr(expr);
                self.relenting.set(false);
                self.relent(text, self.declared(name, *opens), expr.ty)
            }
            ExprKind::Call { name, opens: true, .. } if name.starts_with("std.") => {
                let mut plain = expr.clone();
                if let ExprKind::Call { opens, .. } = &mut plain.kind {
                    *opens = false;
                }
                format!("{}.copen()", self.expr(&plain))
            }
            ExprKind::Call { name, args, opens: true, .. } => format!("{}.copen()", self.call(name, args)),
            ExprKind::CallValue { name, args, opens, .. } => {
                let args: Vec<String> = args.iter().map(|arg| self.expr(&arg.value)).collect();
                let call = format!("{}({})", var_name(name), args.join(", "));
                if *opens { format!("{call}.copen()") } else { call }
            }
            // A kept function is boxed (B1); the types of the arguments are written, as Rust cannot find them.
            ExprKind::FnName(name) if self.text_for_param(name, expr.ty).is_some() && !self.owned_fn(expr.ty) => format!("&{}", self.text_for_param(name, expr.ty).unwrap_or_default()),
            ExprKind::FnName(name) if self.owned_fn(expr.ty) => format!("({}({}) as {})", self.owned_wrap(expr.ty), self.text_for_param(name, expr.ty).unwrap_or_else(|| fn_name(name)), self.types.rust_type(expr.ty)),
            ExprKind::FnName(name) => format!("&{}", self.text_for_param(name, expr.ty).map_or_else(|| fn_name(name), |closure| format!("({closure})"))),
            ExprKind::ConstAssert { .. } | ExprKind::Broken => unreachable!("a program with an error is never written"),
            // With its type, because Rust reads the type of a `Map` from its first values, and there it would be the one closure.
            ExprKind::Lambda { .. } if self.owned_fn(expr.ty) => {
                format!("({}({}) as {})", self.owned_wrap(expr.ty), self.lending(expr, self.typed_callable(expr)), self.types.rust_type(expr.ty))
            }
            // No place asks for the function by its type here (`x: T`), so its own type is written.
            ExprKind::Lambda { mutable, .. } => format!("(&{}({}) as {})", if *mutable { "mut " } else { "" }, self.lending(expr, self.typed_callable(expr)), self.types.rust_type(expr.ty)),
            // `timer.on_end(3)` (B1).
            ExprKind::CallField { .. } => self.call_field_text(expr),
            ExprKind::Call { .. } => self.call_text(expr),
            ExprKind::Tuple(items) if items.is_empty() => "CEmpty".to_string(),
            ExprKind::Tuple(items) => {
                let parts: Vec<String> = items.iter().map(|item| self.expr(item)).collect();
                if parts.len() == 1 { format!("({},)", parts[0]) } else { format!("({})", parts.join(", ")) }
            }
            ExprKind::Field(inner, index) => {
                let place = format!("{}.{}", self.field_base(inner, false), index % STRUCT_FIELD);
                match self.field_function(expr).filter(|own| self.types.lent_text(*own, expr.ty)) {
                    // Rust keeps it with `&String`, so the rest of the program gets one around it that takes a `&str`.
                    Some(own) => self.relent(if self.owned_wrap(expr.ty) == "Box::new" { place } else { format!("{place}.clone()") }, own, expr.ty),
                    None => place,
                }
            }
            // What a `Box` holds, behind its borrows: `(**v_b)` (step A).
            // `Mod<7>(5)`: Rust cannot find a number that only the result type holds, so the type is written.
            // `G<i32>()` builds a class, and nothing else may say what `T` is: `G<i32>().cap()`.
            ExprKind::Typed(inner, _, given) if self.has_const_arg(expr.ty) || !given.iter().any(Option::is_some) && matches!(self.types.parts(expr.ty), Some((Head::Struct(_), parts)) if !parts.is_empty()) => format!("{{ let __t: {} = {}; __t }}", self.types.rust_type(expr.ty), self.expr(inner)),
            // `make<i32>()` is `f_make::<i32>()`: the type may stand nowhere else.
            ExprKind::Typed(_, _, _) => self.typed_text(expr),
            ExprKind::Unbox(inner) if self.opens_cases(inner) => format!("(*(&{}{} as &{}))", "*".repeat(self.ref_depth(inner.ty)), self.expr(inner), bracketed(&self.types.rust_type(expr.ty))),
            ExprKind::Unbox(inner) => format!("({}{})", "*".repeat(self.ref_depth(inner.ty) + 1), self.expr(inner)),
            // `cast<&Boss>(e)`: the test that goes down (step Ab).
            ExprKind::DownCast { value, class, root, how } => {
                let mutable = matches!(how, DownHow::RefMut | DownHow::RefMutAny);
                self.down_call(*root, *class, *how, &self.down_view(value, mutable))
            }
            // Going up: a Rust cast to the `dyn` type (step A).
            // `Shared<Boss>` as `Shared<any Entity>`: the Rust pointer inside goes up.
            ExprKind::AnyUp(inner) if matches!(self.types.parts(expr.ty), Some((Head::Struct(_), _))) => {
                let Some((Head::Struct(id), parts)) = self.types.parts(expr.ty) else { unreachable!("matched above") };
                self.any_use(inner.ty, expr.ty);
                let name = &self.types.structs[id].name;
                let pointer = crate::native::pointer(name).expect("a pointer of std").replace("{}", &self.types.rust_type(parts[0]));
                format!("{}({{ let __p: {pointer} = ({}).0; __p }})", crate::native::class_path(name).expect("a native class"), self.expr(inner))
            }
            ExprKind::Fit(_, _) => self.fit_text(expr),
            ExprKind::AnyUp(inner) => {
                self.any_use(inner.ty, expr.ty);
                format!("({} as {})", self.expr(inner), self.types.rust_type(expr.ty))
            }
            // The parent part of a child, for a method of the parent (step I).
            ExprKind::Upcast(inner, levels) | ExprKind::Super(inner, levels) if self.any_class(inner.ty).is_some() && (self.gen_self.borrow().is_some() || !self_rooted(expr).0) => {
                // Through `any`: the class's part of the real object (step A).
                let mut class = self.any_class(inner.ty).expect("checked");
                for _ in 0..*levels {
                    class = self.types.tree.parents[class].expect("a parent");
                }
                let mutable = matches!(self.types.parts(inner.ty), Some((Head::RefMut, _)));
                let object = if self_rooted(expr).0 { "v_self".to_string() } else { format!("({})", self.expr(inner)) };
                format!("{object}.cb{}_{}()", if mutable { "m" } else { "" }, self.types.structs[class].rust)
            }
            // `self` as the object of its own class, which it is here.
            ExprKind::Upcast(inner, 0) if self_rooted(expr).0 => self.expr(inner),
            ExprKind::Upcast(inner, levels) | ExprKind::Super(inner, levels) => {
                let path = ".0".repeat(*levels);
                match self.types.parts(inner.ty) {
                    Some((Head::RefMut, _)) => format!("&mut ({}){path}", self.expr(inner)),
                    Some((Head::Ref, _)) => format!("&({}){path}", self.expr(inner)),
                    _ => format!("({}){path}", self.expr(inner)),
                }
            }
            // A child is built inside out, its parent first (step I).
            ExprKind::StructLit { fields, id, spread, own, .. } if self.has_parent(*id) => self.child_lit(*id, fields, spread.as_deref(), &self.types.rust_type(*own)),
            ExprKind::StructLit { fields, id, spread: None, own, .. } => self.struct_lit(*id, fields, &self.types.rust_type(*own)),
            // `Boss { other..., hp: 30 }`: Rust's own update form, with the places of the fields.
            ExprKind::StructLit { spread: Some(_), .. } => self.struct_lit_text(expr),
            ExprKind::DefaultOf => match self.types.parts(expr.ty) {
                // A class has no Rust `Default`: its empty one is the `default()` that it wrote.
                Some((Head::Struct(id), _)) => {
                    let class = self.types.structs[id].name.clone();
                    self.call(&format!("{class}.default"), &[])
                }
                _ => "Default::default()".to_string(),
            },
            ExprKind::Some(inner) => format!("Some({})", self.expr(inner)),
            ExprKind::Ok(inner) | ExprKind::Err(inner) => {
                let variant = if matches!(expr.kind, ExprKind::Ok(_)) { "Ok" } else { "Err" };
                let types = match self.types.parts(expr.ty) {
                    Some((_, parts)) => format!("{}, {}", self.types.rust_type(parts[0]), self.types.rust_type(parts[1])),
                    None => "(), ()".to_string(),
                };
                format!("{variant}::<{types}>({})", self.expr(inner))
            }
            // `x^` on a union of your own with `fn ^ => Done;`: the good value, or the other cases are returned (C18).
            ExprKind::HandUp(inner) if self.good_case(inner.ty).is_some() => self.hand_up_text(expr),
            ExprKind::HandUp(inner) => format!("{}?", self.expr(inner)),
            ExprKind::Discard(inner) => format!("drop({})", self.expr(inner)),
            ExprKind::OutOfRange => "COutOfRange".to_string(),
            ExprKind::NotANumber => "CNotANumber".to_string(),
            ExprKind::Unit => "()".to_string(),
            ExprKind::Order(name) => format!("std::cmp::Ordering::{name}"),
            ExprKind::Range { from, to, inclusive, after } if matches!(self.types.parts(expr.ty), Some((Head::Range, _))) => {
                format!("CRange {{ start: {}, end: {}, inclusive: {inclusive}, after: {after} }}", self.expr(from), self.expr(to))
            }
            ExprKind::RangeIter(inner) if matches!(self.types.parts(self.peel(inner.ty).0), Some((Head::DynIter, _))) => self.expr(inner),
            // `&mut r`: the range itself is walked, so what is not taken stays in it.
            ExprKind::RangeIter(inner) if matches!(self.types.parts(inner.ty), Some((Head::RefMut, _))) => format!("(&mut *{})", self.expr(inner)),
            ExprKind::RangeIter(inner) => format!("({}).c_iter()", self.expr(inner)),
            ExprKind::KeepIter(inner) => format!("Box::new({})", self.expr(inner)),
            ExprKind::RangeField(inner, name) => format!("({}).{name}", self.expr(inner)),
            ExprKind::Range { from, to, inclusive, after } => format!("({})", self.rust_range(from, to, *inclusive, *after)),
            ExprKind::OpenRange { from: Some(from), to: None, after, .. } if matches!(self.types.parts(expr.ty), Some((Head::RangeFrom, _))) => {
                format!("CRangeFrom {{ start: {}, over: false, after: {after} }}", self.expr(from))
            }
            ExprKind::OpenRange { from: None, to: Some(to), inclusive, .. } => format!("CRangeTo {{ end: {}, inclusive: {inclusive} }}", self.expr(to)),
            ExprKind::OpenRange { from: None, to: None, .. } => "CRangeFull".to_string(),
            ExprKind::OpenRange { from: Some(from), to: None, after, .. } => format!("{}({})", if *after { "cafter_up" } else { "cup" }, self.expr(from)),
            ExprKind::OpenRange { .. } => unreachable!("an open range is only a part of a list"),
            // `1.cast<Direction>()`: the case with that number, or `None` (section 7).
            ExprKind::CheckedCast { value, marked, .. }
                if matches!(self.types.parts(if *marked { expr.ty } else { self.types.parts(expr.ty).map_or(expr.ty, |(_, parts)| parts[0]) }), Some((Head::Union(_), _))) =>
            {
                let union = if *marked { expr.ty } else { self.types.parts(expr.ty).map_or(expr.ty, |(_, parts)| parts[0]) };
                let call = format!("{}::c_from(({}) as i128)", self.types.rust_type(union), self.expr(value));
                if *marked { format!("{call}.copen()") } else { call }
            }
            // `cast<[i32; 3]>(scores)`: `None` when the list has another number of items.
            ExprKind::CheckedCast { value, marked, .. }
                if matches!(self.types.parts(if *marked { expr.ty } else { self.types.parts(expr.ty).map_or(expr.ty, |(_, parts)| parts[0]) }), Some((Head::Array(_), _))) =>
            {
                let array = if *marked { expr.ty } else { self.types.parts(expr.ty).map_or(expr.ty, |(_, parts)| parts[0]) };
                let owned = matches!(self.types.parts(value.ty), Some((Head::Vec, _)));
                let list = if owned { self.expr(value) } else { format!("&({})[..]", self.expr(value)) };
                let call = format!("<{}>::try_from({list}).ok()", self.types.rust_type(array));
                if *marked { format!("{call}.copen()") } else { call }
            }
            ExprKind::CheckedCast { .. } => self.checked_cast_text(expr),
            ExprKind::None => {
                let inner = match self.types.parts(expr.ty) {
                    Some((_, parts)) => self.types.rust_type(parts[0]),
                    None => "()".to_string(),
                };
                format!("None::<{inner}>")
            }
            ExprKind::ArrayLit(items) if matches!(self.types.parts(expr.ty), Some((Head::Vec, _))) => {
                let parts: Vec<String> = items.iter().map(|item| self.expr(item)).collect();
                if parts.is_empty() {
                    return format!("<{}>::new()", self.types.rust_type(expr.ty));
                }
                format!("vec![{}]", parts.join(", "))
            }
            // An argument for `impl Iterator<T>` (step Gc).
            ExprKind::Spread { how: SpreadHow::Owned, .. } => format!("{}.into_iter()", self.spread_source(expr)),
            ExprKind::Spread { .. } => self.spread_source(expr),
            ExprKind::Limit { prim, name } if name == "PI" => format!("std::{}::consts::PI", prim.name()),
            ExprKind::Limit { prim, name } => format!("{}::{name}", prim.name()),
            // In a copy it is a number, which says its type: `(3usize)`.
            ExprKind::ConstParam { id, .. } => match self.types.params[*id].const_ty {
                Some(prim) if prim.is_int() && self.types.filled.borrow().contains_key(id) => format!("({}{})", self.types.param_rust(*id), prim.name()),
                _ => self.types.param_rust(*id),
            },
            ExprKind::Chain { .. } => self.chain_text(expr),
            ExprKind::MapLit { keys, values, .. } if matches!(self.types.parts(expr.ty), Some((Head::FixedMap(_), _))) => {
                let pairs: Vec<String> = keys
                    .iter()
                    .zip(values)
                    .map(|(key, value)| format!("({}, {})", self.expr(key), self.expr(value.as_ref().expect("a fixed map has no spreads"))))
                    .collect();
                format!("CFixed([{}])", pairs.join(", "))
            }
            ExprKind::MapLit { .. } => self.map_lit_text(expr),
            ExprKind::ArrayLit(items) if items.iter().any(|item| matches!(item.kind, ExprKind::Spread { .. })) => self.array_lit_text(expr),
            ExprKind::ArrayLit(items) => {
                let parts: Vec<String> = items.iter().map(|item| self.expr(item)).collect();
                if parts.is_empty() {
                    return format!("<{}>::default()", self.types.rust_type(expr.ty));
                }
                format!("[{}]", parts.join(", "))
            }
            ExprKind::ArrayFill { value, len } if self.types.copyable(value.ty) => format!("[{}; {}]", self.expr(value), self.known_size(len)),
            ExprKind::ArrayFill { value, len } if value.kind.empty() => format!("carray_with::<_, {{ {} }}>(|| {})", self.known_size(len), self.expr(value)),
            ExprKind::ArrayFill { value, len } => format!("carray::<_, {{ {} }}>({})", self.known_size(len), self.expr(value)),
            ExprKind::VecLit(items) if items.iter().any(|item| matches!(item.kind, ExprKind::Spread { .. })) => {
                self.built_list(expr, items, "push")
            }
            ExprKind::VecLit(items) => {
                if items.is_empty() {
                    return format!("<{}>::new()", self.types.rust_type(expr.ty));
                }
                let parts: Vec<String> = items.iter().map(|item| self.expr(item)).collect();
                format!("vec![{}]", parts.join(", "))
            }
            // `Vec[None; n]` and `Vec[Vec[]; n]` make a new empty value for each place, so they need no `Clone`.
            ExprKind::VecFill { value, count } if value.kind.empty() => {
                format!("cvec_with(|| {}, {})", self.expr(value), self.expr(count))
            }
            ExprKind::VecFill { value, count } => format!("cvec({}, {})", self.expr(value), self.expr(count)),
            ExprKind::Index(base, index) => {
                let (inner, _) = self.peel(base.ty);
                match self.types.parts(inner) {
                    Some((Head::FixedMap(_), _)) => format!("(*{}.cfat({}))", self.expr(base), self.fixed_key(index)),
                    _ if matches!(self.prim(inner), Prim::Ascii | Prim::RefAscii) => format!("{}.at(({}) as i128)", self.expr(base), self.expr(index)),
                    _ => format!("{}[({}) as usize]", self.expr(base), self.expr(index)),
                }
            }
            ExprKind::IndexMany(..) | ExprKind::ClassLit { .. } => unreachable!("the `[]` of a class and `Name[..]` are calls"),
            ExprKind::Method { target, path, args, opens, .. } => {
                let name = path.join(".");
                let text = self.method(expr, target, &name, args, *opens);
                // `x.div.floor!(0)` says what `/` says.
                let divides = matches!(self.kind(target.ty), K::Int) && crate::native::divides_by(&format!("$Num.{name}")).is_some();
                if *opens && divides { format!("{text}.cexpect(\"attempt to divide by zero\")") } else if *opens { format!("{text}.copen()") } else { text }
            }
            ExprKind::Break { target } => format!("break 'l{target}"),
            ExprKind::Continue { target } => format!("continue 'l{target}"),
            ExprKind::Return(None) => "return".to_string(),
            ExprKind::Return(Some(value)) => format!("return {}", self.expr(value)),
            ExprKind::Dot(..) | ExprKind::PatCond { .. } | ExprKind::If { .. } | ExprKind::Block(_) | ExprKind::While { .. }
            | ExprKind::Loop { .. } | ExprKind::For { .. } | ExprKind::IfVar { .. } | ExprKind::WhileVar { .. }
            | ExprKind::Match { .. } | ExprKind::ForEach { .. } | ExprKind::Trust(_) => unreachable!("handled by `expr`"),
        }
    }

    fn f_str_text(&self, expr: &Expr) -> String {
        let ExprKind::FStr(parts) = &expr.kind else { unreachable!("`simple` looked at it") };
        let mut format = String::new();
        let mut args = Vec::new();
        for part in parts {
            match part {
                FPart::Text(text) => {
                    format.push_str("{}");
                    args.push(format!("{text:?}"));
                }
                FPart::Code(code) => {
                    format.push_str(self.placeholder(code));
                    args.push(self.show(code));
                }
                FPart::Format(code, spec) if spec.starts_with('=') => {
                    format.push_str("{}{}");
                    args.push(format!("{:?}", format!("{}=", &spec[1..])));
                    args.push(self.show(code));
                }
                FPart::Format(code, spec) => {
                    // A format works on the text of a value that Rust cannot show by itself.
                    format.push_str(&format!("{{:{spec}}}"));
                    args.push(if self.is_plain(code.ty) || self.whole_number(self.peel(code.ty).0).is_some() { self.expr(code) } else { format!("cshow(&{})", self.expr(code)) });
                }
            }
        }
        format!("format!(\"{format}\", {})", args.join(", "))
    }

    fn unary_borrow_text(&self, expr: &Expr) -> String {
        let ExprKind::Unary(UnOp::Borrow, inner) = &expr.kind else { unreachable!("`simple` looked at it") };
        let ExprKind::Index(base, index) = &inner.kind else { unreachable!("checked above") };
        if matches!(self.kind(inner.ty), K::RefStr) {
            return format!("cstr_part(&({})[..], {})", self.expr(base), self.expr(index));
        }
        if matches!(self.kind(inner.ty), K::RefAscii) {
            return format!("CARef(cpart(&({}).0[..], {}))", self.expr(base), self.expr(index));
        }
        format!("cpart(&({})[..], {})", self.expr(base), self.expr(index))
    }

    /// A value that is written out with literals only.
    fn is_fixed(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Char(_) | ExprKind::Str(_) | ExprKind::AsciiStr(_) | ExprKind::Suffixed(..) => true,
            ExprKind::Unary(UnOp::Neg, inner) => matches!(inner.kind, ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Suffixed(..)),
            ExprKind::Tuple(items) | ExprKind::ArrayLit(items) | ExprKind::CaseLit { args: items, .. } => items.iter().all(|item| self.is_fixed(item)),
            ExprKind::Some(inner) => self.is_fixed(inner),
            ExprKind::StructLit { fields, id, spread: None, .. } => !self.types.tree.ops.get(*id).is_some_and(|ops| ops.drop) && fields.iter().all(|field| self.is_fixed(&field.value)),
            _ => false,
        }
    }

    fn unary_text(&self, expr: &Expr) -> String {
        let ExprKind::Unary(op, inner) = &expr.kind else { unreachable!("`simple` looked at it") };
        if *op == UnOp::Borrow {
            // `&limits.PAIR.1`: a value of literals only lives as long as the program, as in Rust. Rust does not do it by itself
            // for a value with an owned text in it.
            let base = whole_of(inner);
            if let (ExprKind::Str(text), Prim::Str, Prim::RefStr) = (&inner.kind, self.prim(inner.ty), self.types.prim(expr.ty)) {
                return format!("{text:?}");
            }
            if self.is_fixed(base) && !self.types.copyable(base.ty) && [Ask::Send, Ask::Sync].iter().all(|ask| self.types.derives(base.ty, *ask)) && !has_param(self.types, base.ty) && !self.named.borrow().contains_key(&(base as *const Expr)) {
                let ty = self.types.rust_type(base.ty);
                let kept = format!("(*{{ static KEPT: std::sync::LazyLock<{ty}> = std::sync::LazyLock::new(|| {}); &*KEPT }})", self.expr(base));
                self.named.borrow_mut().insert(base as *const Expr, kept);
                let text = self.unary_text(expr);
                self.named.borrow_mut().remove(&(base as *const Expr));
                return text;
            }
        }
        // Borrowing what is already borrowed borrows again through it.
        if *op == UnOp::Borrow && self.prim(inner.ty) == Prim::RefAscii {
            return self.kept_as(inner, inner.ty);
        }
        // `&t` of a `t: &mut str` or a `t: &&str`, as a borrowed text.
        if *op == UnOp::Borrow && matches!(self.prim(expr.ty), Prim::RefStr | Prim::RefAscii) && self.types.lent_kind(inner.ty).is_some() {
            return self.expr(inner);
        }
        if *op == UnOp::Borrow && matches!(self.prim(expr.ty), Prim::RefStr | Prim::RefAscii) {
            let (mut inside, mut stars) = (inner.ty, String::new());
            while let Some((Head::Ref | Head::RefMut, parts)) = self.types.parts(inside).filter(|_| self.types.lent_kind(inside).is_none()) {
                inside = parts[0];
                stars.push('*');
            }
            match self.prim(inside) {
                _ if stars.is_empty() => {}
                Prim::Str => return format!("({}).as_str()", self.expr(inner)),
                Prim::Ascii => return format!("({}).r()", self.expr(inner)),
                _ => return format!("({stars}{})", self.expr(inner)),
            }
        }
        // `&*x` where `x` is a borrow of a text.
        if let (UnOp::Borrow, ExprKind::Unary(UnOp::Deref, from)) = (op, &inner.kind) {
            match self.types.lent_kind(from.ty) {
                Some(Prim::Str) if !matches!(from.kind, ExprKind::Call { .. }) => return format!("cs({})", self.expr(from)),
                Some(Prim::Ascii) => return format!("({}).r()", self.expr(from)),
                _ => {}
            }
        }
        // `&text` is an `&str`, also where Rust would not turn an `&String` into one by itself.
        // ... except for the `&T` of a generic function, where `T` is the owned text (step Ga).
        if *op == UnOp::Borrow && matches!(self.prim(inner.ty), Prim::Str | Prim::Ascii) && matches!(self.types.parts(expr.ty), Some((Head::Ref, _))) {
            return format!("(&{})", self.expr(inner));
        }
        if *op == UnOp::Borrow && self.prim(inner.ty) == Prim::Str {
            return format!("({}).as_str()", self.expr(inner));
        }
        if *op == UnOp::Borrow && self.prim(inner.ty) == Prim::Ascii {
            return format!("{}.r()", self.expr(inner));
        }
        // `*m.get_it()` gives the text itself, so its `&String` stays one.
        if *op == UnOp::Deref && matches!(inner.kind, ExprKind::Call { .. }) {
            self.relenting.set(true);
        }
        // `(&mut it)` on a kept lazy list: Rust's `by_ref` (LB4c).
        if *op == UnOp::BorrowMut && matches!(self.types.parts(self.peel(inner.ty).0), Some((Head::Iter | Head::DynIter, _))) {
            return format!("{}.by_ref()", self.place_text(inner));
        }
        let through = matches!(self.types.parts(inner.ty), Some((Head::Ref | Head::RefMut, _)));
        let symbol = match op {
            UnOp::Neg => "-",
            UnOp::Not => "!",
            UnOp::Borrow if through => "&*",
            UnOp::Borrow => "&",
            UnOp::BorrowMut if through => "&mut *",
            UnOp::BorrowMut => return format!("(&mut {})", self.place_text(inner)),
            UnOp::Deref => "*",
        };
        format!("({symbol}{})", self.expr(inner))
    }

    fn assign_text(&self, expr: &Expr) -> String {
        let ExprKind::Assign { op, target, value } = &expr.kind else { unreachable!("`simple` looked at it") };
        let mut name = self.place_text(target);
        let mut ty = target.ty;
        // `a += 1` on an `&mut` changes what it points to.
        if let (Some(_), Some((Head::RefMut, parts))) = (op, self.types.parts(target.ty)) {
            name = format!("(*{name})");
            ty = parts[0];
        }
        match op {
            None if target.kept_loop.is_some() => format!("({name} = {})", self.kept_text(value, target.kept_loop.as_deref())),
            None => format!("({name} = {})", self.passed(value, ty)),
            Some(op @ (BinOp::Div | BinOp::Rem)) if self.prim(ty).is_int() => {
                format!("({name} = {})", self.binary_text(*op, &name, &self.value_text(value), self.prim(ty)))
            }
            Some(op) => format!("({name} {}= {})", symbol(*op), self.value_text(value)),
        }
    }

    /// The type that the class writes for this field, with its own type arguments, when it is a function.
    fn field_function(&self, field: &Expr) -> Option<Ty> {
        let ExprKind::Field(inner, index) = &field.kind else { return None };
        let Some((Head::Struct(id), _)) = self.types.parts(self.peel(inner.ty).0) else { return None };
        let (_, own) = self.types.structs[id].fields.get(index % STRUCT_FIELD)?;
        matches!(self.types.parts(*own), Some((Head::Fn { .. }, _))).then_some(*own)
    }

    /// `timer.on_end(3)` (B1).
    fn call_field_text(&self, expr: &Expr) -> String {
        let ExprKind::CallField { field, args, .. } = &expr.kind else { unreachable!("`simple` looked at it") };
        // `f: fn(&T) -> &T` in a class where `T` is a text: Rust keeps the function with `&String`.
        let declared = self.field_function(field).and_then(|own| self.types.parts(own)).map(|(_, parts)| parts);
        let params = self.types.parts(self.peel(field.ty).0).map(|(_, mut parts)| {
            parts.pop();
            parts
        });
        let texts: Vec<String> = args
            .iter()
            .enumerate()
            .map(|(index, arg)| match (params.as_ref().and_then(|params| params.get(index)), declared.as_ref().and_then(|parts| parts.get(index))) {
                (Some(param), Some(own)) if self.types.lent_text(*own, *param) => self.passed(&arg.value, *own),
                (Some(param), _) => self.passed(&arg.value, *param),
                _ => self.expr(&arg.value),
            })
            .collect();
        // `(fn() => &s)()`: called where it stands, so no place has to name its type.
        let function = match &field.kind {
            ExprKind::Lambda { .. } => self.lending(field, self.typed_callable(field)),
            ExprKind::Field(inner, index) => format!("{}.{}", self.field_base(inner, false), index % STRUCT_FIELD),
            _ => self.expr(field),
        };
        let text = format!("({function})({})", texts.join(", "));
        match declared.as_ref().and_then(|parts| parts.last()) {
            Some(own) => self.relent(text, *own, expr.ty),
            None => text,
        }
    }

    fn call_text(&self, expr: &Expr) -> String {
        let ExprKind::Call { name, args, .. } = &expr.kind else { unreachable!("`simple` looked at it") };
        if name == "print" {
            return format!("cout({})", self.print(args));
        }
        // The text of `print(.., to: &mut out)`, handed to `out.write` (`Checker::print_to`).
        if name == "print.text" {
            return format!("&std::fmt::format({})", self.print(args));
        }
        if let Some(text) = self.class_call(name, args) {
            return text;
        }
        // `Box(x)` (step A).
        if name == "Box" && args.len() == 1 && !self.own.contains("Box") {
            return format!("Box::new({})", self.expr(&args[0].value));
        }
        // stdout is written out first, so the order stays right on a terminal.
        if name == "print.error" {
            return format!("{{ cflush(); eprint!(\"{{}}\", {}); }}", self.print(args));
        }
        if name == "assert" && !self.own.contains(name) {
            return self.assert(args);
        }
        let text = self.call(name, args);
        // `Vec<i32>.with_capacity(1)`: no argument says what `T` is, so the type is written.
        let name = name.strip_prefix("glob.").unwrap_or(name);
        let mut in_ret = Vec::new();
        self.params_named(self.declared(name, false), &mut in_ret);
        let written = |param: &usize| self.params.get(name).is_none_or(|types| types.iter().any(|ty| self.mentions_param(*ty, *param)));
        if in_ret.iter().all(written) || !matches!(self.types.parts(expr.ty), Some((Head::Vec | Head::Struct(_) | Head::Union(_), _))) { text } else { format!("{{ let __t: {} = {text}; __t }}", self.types.rust_type(expr.ty)) }
    }

    /// `make<i32>()` is `f_make::<i32>()`: the type may stand nowhere else.
    fn typed_text(&self, expr: &Expr) -> String {
        let ExprKind::Typed(inner, _, given) = &expr.kind else { unreachable!("`simple` looked at it") };
        self.written.set(given.iter().flatten().next().copied());
        let text = self.expr(inner);
        let ExprKind::Call { name, .. } = &inner.kind else { return text };
        let front = fn_name(name);
        match text.strip_prefix(&front).filter(|rest| given.iter().any(Option::is_some) && rest.starts_with('(')) {
            Some(rest) => format!("{front}::<{}>{rest}", given.iter().map(|ty| ty.map_or_else(|| "_".to_string(), |ty| self.types.rust_type(ty))).collect::<Vec<_>>().join(", ")),
            None => text,
        }
    }

    fn fit_text(&self, expr: &Expr) -> String {
        let ExprKind::Fit(value, parts) = &expr.kind else { unreachable!("`simple` looked at it") };
        let text = self.expr(value);
        let made = |at: usize| match &parts[at].kind {
            ExprKind::Name(_) => None,
            _ => Some(format!("|__p{at}| {}", self.expr(&parts[at]))),
        };
        let step = |name: &str, at: usize| made(at).map_or(String::new(), |f| format!(".{name}({f})"));
        match self.types.parts(expr.ty) {
            Some((Head::Optional, _)) => format!("({text}){}", step("map", 0)),
            Some((Head::Result, _)) => format!("({text}){}{}", step("map", 0), step("map_err", 1)),
            _ => {
                let names: Vec<String> = (0..parts.len()).map(|at| format!("__p{at}")).collect();
                let items: Vec<String> = parts.iter().map(|part| self.expr(part)).collect();
                format!("(match {text} {{ ({},) => ({},) }})", names.join(", "), items.join(", "))
            }
        }
    }

    /// `Boss { other..., hp: 30 }`: Rust's own update form, with the places of the fields.
    fn struct_lit_text(&self, expr: &Expr) -> String {
        let ExprKind::StructLit { fields, id, spread: Some(base), .. } = &expr.kind else { unreachable!("`simple` looked at it") };
        let info = &self.types.structs[*id];
        let mut parts: Vec<String> = fields
            .iter()
            .map(|init| {
                let at = info.fields.iter().position(|(name, _)| *name == init.name).expect("a checked field");
                format!("{at}: {}", self.expr(&init.value))
            })
            .collect();
        parts.push(format!("..{}", self.expr(base)));
        format!("{} {{ {} }}", info.rust, parts.join(", "))
    }

    /// `x^` on a union of your own with `fn ^ => Done;`: the good value, or the other cases are returned (C18).
    fn hand_up_text(&self, expr: &Expr) -> String {
        let ExprKind::HandUp(inner) = &expr.kind else { unreachable!("`simple` looked at it") };
        let Some((Head::Union(id), _)) = self.types.parts(inner.ty) else { unreachable!("a union") };
        let good = self.good_case(inner.ty).expect("a good case");
        let info = &self.types.unions[id];
        let mut arms = Vec::new();
        for (at, case) in info.cases.iter().enumerate() {
            if at == good {
                arms.push(format!("{} => __good", self.case_text(id, at, vec!["__good".to_string()], "_")));
            } else {
                let names: Vec<String> = (0..case.fields.len()).map(|i| format!("__a{i}")).collect();
                arms.push(format!("{} => return {}", self.case_text(id, at, names.clone(), "_"), self.case_text(id, at, names, "std::marker::PhantomData")));
            }
        }
        format!("match {} {{ {} }}", self.expr(inner), arms.join(", "))
    }

    /// `1.cast<Direction>()`: the case with that number, or `None` (section 7).
    fn checked_cast_text(&self, expr: &Expr) -> String {
        let ExprKind::CheckedCast { value, marked, .. }  = &expr.kind else { unreachable!("`simple` looked at it") };
        let to = if *marked { self.types.rust_type(expr.ty) } else {
            self.types.parts(expr.ty).map_or_else(String::new, |(_, parts)| self.types.rust_type(parts[0]))
        };
        let call = if self.kind(if *marked { expr.ty } else { self.types.parts(expr.ty).map_or(expr.ty, |(_, parts)| parts[0]) }) == K::Char {
            // `cast<char>(97)`: a whole number to a letter.
            format!("{{ let __n = {}; u32::try_from(__n).ok().and_then(char::from_u32).ok_or(COutOfRange) }}", self.expr(value))
        } else if self.kind(if *marked { expr.ty } else { self.types.parts(expr.ty).map_or(expr.ty, |(_, parts)| parts[0]) }) == K::Achar {
            format!("{{ let __n = {}; u8::try_from(__n).ok().filter(u8::is_ascii).map(char::from).ok_or(COutOfRange) }}", self.expr(value))
        } else if self.kind(if *marked { expr.ty } else { self.types.parts(expr.ty).map_or(expr.ty, |(_, parts)| parts[0]) }) == K::Ascii {
            format!("cto_ascii(&({}))", self.expr(value))
        } else if matches!(self.types.parts(self.peel(value.ty).0), Some((Head::Vec | Head::Slice | Head::Array(_), parts)) if parts[0] == Ty::Prim(Prim::U8)) {
            // `cast<str>(bytes)`: Rust's `from_utf8`, with the position of the first bad byte.
            format!("std::str::from_utf8(&({})[..]).map(|__s| __s.to_string()).map_err(|__e| CUtf8Error(__e.valid_up_to()))", self.expr(value))
        } else if matches!(self.kind(self.peel(value.ty).0), K::Str | K::RefStr) {
            format!("cparse::<{to}>(&({}))", self.expr(value))
        } else if matches!(self.kind(self.peel(value.ty).0), K::Ascii | K::RefAscii) {
            format!("cparse::<{to}>(({}).s())", self.expr(value))
        } else {
            format!("ccast::<{}, {to}>({})", self.types.rust_type(value.ty), self.expr(value))
        };
        if *marked { format!("{call}.copen()") } else { call }
    }

    fn chain_text(&self, expr: &Expr) -> String {
        let ExprKind::Chain { ops, items } = &expr.kind else { unreachable!("`simple` looked at it") };
        // The middle is worked out once, and the rest only when the parts before are true.
        let id = self.temps.get();
        self.temps.set(id + 1);
        let name = |at: usize| format!("__k{id}_{at}");
        let mut text = format!("{{ let {} = {}; let {} = {}; {} {} {}", name(0), self.expr(&items[0]), name(1), self.expr(&items[1]), name(0), symbol(ops[0]), name(1));
        for at in 2..items.len() {
            text.push_str(&format!(" && {{ let {} = {}; {} {} {}", name(at), self.expr(&items[at]), name(at - 1), symbol(ops[at - 1]), name(at)));
        }
        for _ in 2..items.len() {
            text.push_str(" }");
        }
        text.push_str(" }");
        text
    }

    fn map_lit_text(&self, expr: &Expr) -> String {
        let ExprKind::MapLit { keys, values, .. } = &expr.kind else { unreachable!("`simple` looked at it") };
        let mut text = format!("{{ let mut __built: {} = Default::default(); ", self.types.rust_type(expr.ty));
        let key_ty = self.types.parts(expr.ty).map(|(_, parts)| parts[0]);
        for (key, value) in keys.iter().zip(values) {
            match value {
                Some(value) => {
                    let key = match key_ty {
                        Some(ty) => self.passed(key, ty),
                        None => self.expr(key),
                    };
                    text.push_str(&format!("__built.insert({key}, {}); ", self.expr(value)));
                }
                None => text.push_str(&format!("__built.extend({}); ", self.spread_source(key))),
            }
        }
        text.push_str("__built }");
        text
    }

    fn array_lit_text(&self, expr: &Expr) -> String {
        let ExprKind::ArrayLit(items) = &expr.kind else { unreachable!("`simple` looked at it") };
        let mut lets = String::new();
        let mut parts = Vec::new();
        for (index, item) in items.iter().enumerate() {
            let ExprKind::Spread { value, how: SpreadHow::Fixed { size, tuple, borrowed } } = &item.kind else {
                parts.push(self.expr(item));
                continue;
            };
            let names: Vec<String> = (0..*size).map(|at| format!("__s{index}_{at}")).collect();
            let (open, close) = if *tuple { ("(", ")") } else { ("[", "]") };
            let source = match &value.kind {
                ExprKind::Unary(UnOp::Borrow, inner) => self.expr(inner),
                _ => self.expr(value),
            };
            let tail = if *tuple && names.len() == 1 { "," } else { "" };
            lets.push_str(&format!("let {open}{}{tail}{close} = {}{source}; ", names.join(", "), if *borrowed { "&" } else { "" }));
            // Items of a borrow that can be copied are copied, and the others stay borrows.
            parts.extend(names.into_iter().map(|name| match borrowed {
                true if self.kind(item.ty) == K::RefStr => format!("{name}.ctext()"),
                true if self.types.copyable(item.ty) && !matches!(self.types.parts(item.ty), Some((Head::Ref, _))) => format!("*{name}"),
                _ => name,
            }));
        }
        format!("{{ {lets}[{}] }}", parts.join(", "))
    }

    /// Takes the borrows off a type.
    fn peel(&self, mut ty: Ty) -> (Ty, bool) {
        let mut borrowed = false;
        while let Some((Head::Ref | Head::RefMut, parts)) = self.types.parts(ty) {
            ty = parts[0];
            borrowed = true;
        }
        (ty, borrowed)
    }

    /// The left side of `=`. A `Map` item is changed through `get_mut`, so a missing key panics.
    /// A place that is changed: the left of `=`, the inside of `&mut`, the receiver of `push`.
    /// Rust's `HashMap` cannot be changed through `[]`, so a `Map` item goes through `get_mut`,
    /// and a missing key panics.
    fn place_text(&self, target: &Expr) -> String {
        match &target.kind {
            // `((a, b), c) = ..`: a tuple of places.
            ExprKind::Tuple(items) => {
                let places: Vec<String> = items.iter().map(|item| self.place_text(item)).collect();
                format!("({}{})", places.join(", "), if places.len() == 1 { "," } else { "" })
            }
            ExprKind::Index(base, key) if matches!(self.types.parts(self.peel(base.ty).0), Some((Head::FixedMap(_), _))) => {
                format!("(*{}.cfat_mut({}))", self.place_text(base), self.fixed_key(key))
            }
            ExprKind::Index(base, index) if matches!(self.types.parts(index.ty), Some((Head::Range | Head::RangeFrom | Head::RangeTo | Head::RangeFull, _))) => {
                format!("(*cpart_mut(&mut {}[..], {}))", self.place_text(base), self.expr(index))
            }
            ExprKind::Index(base, index) if matches!(index.kind, ExprKind::Range { .. } | ExprKind::OpenRange { .. }) => {
                format!("{}[{}]", self.place_text(base), self.slice_range(index))
            }
            ExprKind::Index(base, index) => format!("{}[({}) as usize]", self.place_text(base), self.expr(index)),
            ExprKind::Field(inner, index) => format!("{}.{}", self.field_base(inner, true), index % STRUCT_FIELD),
            ExprKind::RangeField(inner, name) => format!("{}.{name}", self.place_text(inner)),
            ExprKind::Unbox(inner) if self.opens_cases(inner) => format!("(*(&mut {}{} as &mut {}))", "*".repeat(self.ref_depth(inner.ty)), self.place_text(inner), bracketed(&self.types.rust_type(target.ty))),
            ExprKind::Unbox(inner) => format!("({}{})", "*".repeat(self.ref_depth(inner.ty) + 1), self.place_text(inner)),
            ExprKind::Unary(UnOp::Deref, inner) => format!("(*{})", self.expr(inner)),
            _ => self.expr(target),
        }
    }

    /// A key of a fixed map, as the `&K` its methods take. Text keys are `&str`, so a `str` is looked at as one.
    fn fixed_key(&self, key: &Expr) -> String {
        if let ExprKind::Str(text) = &key.kind {
            return format!("&{text:?}");
        }
        if self.prim(key.ty) == Prim::Str { format!("&({}).as_str()", self.expr(key)) } else { format!("&({})", self.value_text(key)) }
    }

    /// The type of a value, with the borrow of a plain value taken off, as the checker does for `+` and `==`.
    fn value_ty(&self, ty: Ty) -> Ty {
        match self.types.parts(ty) {
            Some((Head::Ref | Head::RefMut, parts)) if self.types.parts(parts[0]).is_none() => parts[0],
            Some((Head::Ref | Head::RefMut, parts)) if matches!(self.types.parts(parts[0]), Some((Head::Param(_), _))) && self.types.copyable(parts[0]) => parts[0],
            _ => ty,
        }
    }

    /// A value in `+`, `==` and the like. A borrow of a plain value stands for the value.
    fn value_text(&self, expr: &Expr) -> String {
        if self.value_ty(expr.ty) != expr.ty { format!("(*{})", self.expr(expr)) } else { self.expr(expr) }
    }

    /// An array size, which the checker has made a plain number.
    fn known_size(&self, len: &Expr) -> String {
        match &len.kind {
            ExprKind::Int(size) => size.to_string(),
            _ => self.expr(len),
        }
    }

    /// What `for` loops over. A borrowed list of copyable items gives copies, and a list of texts gives `&str`.
    fn for_each_iter(&self, iter: &Expr) -> String {
        if matches!(self.types.parts(iter.ty), Some((Head::Iter, _))) {
            return self.iter_text(iter);
        }
        if matches!(self.types.parts(self.peel(iter.ty).0), Some((Head::FixedMap(_), _))) {
            return self.line_call("$FixedMap.iter", iter, &[]);
        }
        let text = self.expr(iter);
        match self.kind(self.peel(iter.ty).0) {
            K::Str | K::RefStr => return format!("({text}).chars()"),
            K::Ascii | K::RefAscii => return format!("({text}).letters()"),
            _ => {}
        }
        let Some((Head::Ref, parts)) = self.types.parts(iter.ty) else { return text };
        let Some((_, items)) = self.types.parts(parts[0]) else { return text };
        if self.kind(items[0]) == K::Str {
            format!("({text}).iter().map(|item| item.as_str())")
        } else {
            text
        }
    }

    /// The arguments of a call of a program function. A function value is passed as the argument asks.
    /// A call of a program function. Named arguments go to their place, and a left out argument gets its
    /// default, written here so that it is made fresh (section 3). When the written arguments run in another
    /// order than the function's, or a default uses an earlier argument, the call is a block: the written
    /// arguments are worked out first, in the order they are written, and each argument gets its own name.
    /// A `struct` (section 5): a Rust tuple struct with the `derive`s its fields allow, and its printing.
    /// A kept function: a Rust `Box<dyn Fn>` (B1).
    fn owned_fn(&self, ty: Ty) -> bool {
        matches!(self.types.parts(ty), Some((Head::Fn { owned: true, .. }, _)))
    }

    /// What wraps a kept function: an `Rc` (it can be cloned), or a `Box` for one that changes its own copy.
    fn owned_wrap(&self, ty: Ty) -> &'static str {
        match self.types.parts(ty) {
            Some((Head::Fn { mutable: true, .. }, _)) => "Box::new",
            Some((Head::Fn { sent: true, .. }, _)) => "std::sync::Arc::new",
            _ => "std::rc::Rc::new",
        }
    }

    /// The type arguments that a type names.
    fn params_named(&self, ty: Ty, out: &mut Vec<usize>) {
        if let Some((head, parts)) = self.types.parts(ty) {
            if let Head::Param(id) = head {
                out.push(id);
            }
            parts.iter().for_each(|part| self.params_named(*part, out));
        }
    }

    /// Does this type mention the type parameter?
    fn mentions_param(&self, ty: Ty, param: usize) -> bool {
        match self.types.parts(ty) {
            Some((Head::Param(id), _)) => id == param,
            Some((_, parts)) => parts.iter().any(|part| self.mentions_param(*part, param)),
            None => false,
        }
    }

    /// The type parameters of a class that no field uses, as in `class Id<T> { n: u32; }` (spec issue 115). Rust asks
    /// for a `PhantomData` for them, and its `derive` would put a bound on them, so the impls are written by hand.
    fn unused_params(&self, id: usize) -> Vec<usize> {
        let info = &self.types.structs[id];
        self.unused(&info.params, &mut info.fields.iter().map(|(_, ty)| *ty))
    }

    fn unused(&self, params: &[usize], fields: &mut dyn Iterator<Item = Ty>) -> Vec<usize> {
        let fields: Vec<Ty> = fields.collect();
        params.iter().copied().filter(|param| self.types.params[*param].const_ty.is_none() && !fields.iter().any(|ty| self.mentions_param(*ty, *param))).collect()
    }

    /// `S::<i32>`, for the type `whole` (`S<i32>`), where Rust cannot find the type arguments by itself.
    fn with_args(&self, name: &str, whole: &str) -> String {
        match whole.strip_prefix(name) {
            Some(args) if args.starts_with('<') && !args.contains("impl ") => format!("{name}::{args}"),
            _ => name.to_string(),
        }
    }

    /// The type parameters of a union that no case uses. Its first case has the `PhantomData` for them.
    fn unused_in_union(&self, id: usize) -> Vec<usize> {
        let info = &self.types.unions[id];
        self.unused(&info.params, &mut info.cases.iter().flat_map(|case| case.fields.iter().map(|(_, ty)| *ty)))
    }

    /// A case with its values, or its pattern with the parts: `marker` is what stands for the `PhantomData`.
    fn case_text(&self, union: usize, case: usize, mut parts: Vec<String>, marker: &str) -> String {
        if case == 0 && !self.unused_in_union(union).is_empty() {
            parts.push(marker.to_string());
        }
        let info = &self.types.unions[union];
        let name = format!("{}::{}", info.rust, case_name(&info.cases[case].name));
        if parts.is_empty() { name } else { format!("{name}({})", parts.join(", ")) }
    }

    /// What stands after the values of the fields of an object: a marker for unused type parameters, and the functions that Rust
    /// calls by itself, for an object of the type `whole` (its Rust text).
    fn tail(&self, id: usize, whole: &str) -> Vec<String> {
        let mut parts = Vec::new();
        if !self.unused_params(id).is_empty() {
            parts.push("std::marker::PhantomData".to_string());
        }
        if let Some(keys) = self.types.tables.get(&id) {
            let fills = self.types.table_fills.get(&(whole.to_string(), id)).filter(|fills| fills.len() == keys.len());
            let names: Vec<String> = match fills {
                Some(fills) => fills.iter().map(|key| key.as_ref().map_or("None".to_string(), |key| format!("Some({})", fn_name(key)))).collect(),
                // The name of the general function: `lost` says that this is not supported.
                None => keys.iter().map(|key| format!("Some({})", fn_name(key))).collect(),
            };
            parts.push(format!("CLate(({},))", names.join(", ")));
        }
        parts
    }

    /// How the Rust `impl` of a class names one of its functions: directly, or from the table in the object.
    fn rust_calls(&self, id: usize, key: &str) -> String {
        match self.types.tables.get(&id).and_then(|keys| keys.iter().position(|other| other == key)) {
            Some(at) => {
                let field = self.types.structs[id].fields.len() + usize::from(!self.unused_params(id).is_empty());
                format!("(self.{field}.0.{at}.unwrap())")
            }
            None => fn_name(key),
        }
    }

    /// The type of the table of a class: `CLate<(Option<fn(&S_Bag<P_T>) -> String>,)>`. `whole` is the class with its arguments.
    fn table_type(&self, id: usize, ops: &crate::types::ClassOps, whole: &str, item: &str) -> Option<String> {
        let keys = self.types.tables.get(&id)?;
        let is = |have: Option<&String>, key: &String| have == Some(key);
        let types: Vec<String> = keys
            .iter()
            .map(|key| {
                let text = if is(ops.show_written.as_ref(), key) {
                    format!("fn(&{whole}) -> String")
                } else if is(ops.clone_written.as_ref(), key) {
                    format!("fn(&{whole}) -> {whole}")
                } else if is(ops.hash_written.as_ref(), key) {
                    format!("fn(&{whole}, &mut CHasher)")
                } else if is(ops.drop_key.as_ref(), key) {
                    format!("fn(&mut {whole})")
                } else if is(ops.iter_key.as_ref(), key) {
                    format!("fn(&mut {whole}) -> Option<{item}>")
                } else {
                    format!("fn(&{whole}, &{whole}) -> bool")
                };
                format!("Option<{text}>")
            })
            .collect();
        Some(format!("CLate<({},)>", types.join(", ")))
    }

    /// What all of these fields allow to `derive`.
    fn compares(&self, fields: impl Iterator<Item = Ty> + Clone) -> Compares {
        let all = |ask: Ask| fields.clone().all(|ty| self.types.derives(ty, ask));
        let (ord, key) = (all(Ask::Ord), all(Ask::Key));
        // A class with only a `<` has a Rust `==` too.
        Compares { eq: ord || all(Ask::Eq), ord, key, hash: key, total: key && ord }
    }

    /// The impls of a class with unused type parameters: no bound on those, the bound of the trait on the others.
    fn phantom_impls(&self, id: usize, clone: bool, copy: bool, compares: &Compares) -> String {
        let info = &self.types.structs[id];
        let unused = self.unused_params(id);
        let args = angle(&[self.lives(id), self.own_args(id)].concat());
        let n = info.fields.len();
        let head = |bound: &str| {
            let parts: Vec<String> = info
                .params
                .iter()
                .map(|p| {
                    let name = &self.types.params[*p].rust;
                    if self.types.params[*p].const_ty.is_some() { return self.struct_decl_part(*p, false); }
                    let own = self.param_decl(*p);
                    if unused.contains(p) { own } else if own.contains(':') { format!("{own} + {bound}") } else { format!("{name}: {bound}") }
                })
                .collect();
            format!("impl{}", angle(&[self.lives(id), parts].concat()))
        };
        let rust = &info.rust;
        let each = |f: &dyn Fn(usize) -> String, glue: &str| (0..n).map(f).collect::<Vec<_>>().join(glue);
        let mut text = String::new();
        if clone {
            let fields = each(&|i| format!("self.{i}.clone(), "), "");
            let more = if self.types.tables.contains_key(&id) { format!(", self.{}.clone()", n + 1) } else { String::new() };
            text.push_str(&format!("{} Clone for {rust}{args} {{ fn clone(&self) -> Self {{ {rust}({fields}std::marker::PhantomData{more}) }} }}\n", head("Clone")));
        }
        if copy {
            text.push_str(&format!("{} Copy for {rust}{args} {{}}\n", head("Copy")));
        }
        if compares.eq {
            let same = if n == 0 { "true".to_string() } else { each(&|i| format!("self.{i} == other.{i}"), " && ") };
            text.push_str(&format!("{} PartialEq for {rust}{args} {{ fn eq(&self, other: &Self) -> bool {{ {same} }} }}\n", head("PartialEq")));
        }
        if compares.key {
            text.push_str(&format!("{} Eq for {rust}{args} {{}}\n", head("Eq")));
        }
        if compares.hash {
            let hashes = each(&|i| format!("self.{i}.hash(state);"), " ");
            text.push_str(&format!("{} std::hash::Hash for {rust}{args} {{ fn hash<H: std::hash::Hasher>(&self, state: &mut H) {{ {hashes} }} }}\n", head("std::hash::Hash")));
        }
        if compares.ord {
            let steps = each(&|i| format!("match self.{i}.partial_cmp(&other.{i}) {{ Some(std::cmp::Ordering::Equal) => {{}} other => return other }}"), " ");
            text.push_str(&format!("{} PartialOrd for {rust}{args} {{ fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {{ {steps} Some(std::cmp::Ordering::Equal) }} }}\n", head("PartialOrd")));
        }
        if compares.total {
            let steps = each(&|i| format!("match self.{i}.cmp(&other.{i}) {{ std::cmp::Ordering::Equal => {{}} other => return other }}"), " ");
            text.push_str(&format!("{} Ord for {rust}{args} {{ fn cmp(&self, other: &Self) -> std::cmp::Ordering {{ {steps} std::cmp::Ordering::Equal }} }}\n", head("Ord")));
        }
        text
    }

    fn struct_def(&self, id: usize) -> String {
        let info = &self.types.structs[id];
        // A `native class` is a type of the runtime crate (N2c): an alias for it. The crate says what `print` shows.
        if info.native {
            let names: Vec<String> = info.params.iter().map(|param| self.types.params[*param].rust.clone()).collect();
            let list = if names.is_empty() { String::new() } else { format!("<{}>", names.join(", ")) };
            let path = crate::native::class_path(&info.name).unwrap_or("()");
            // A type with a hidden lifetime is written out where it is used (`types.rs`), and a borrow is in no field.
            return if path.contains("'_") { String::new() } else { format!("type {}{list} = {path}{list};\n", info.rust) };
        }
        let ops = self.types.tree.ops.get(id).cloned().unwrap_or_default();
        // A class gets only what it asks for (section 5): `=> default` is the Rust `derive` (step Oa).
        let mut compares = self.compares(info.fields.iter().map(|(_, ty)| *ty));
        if info.class {
            // The `=> default` of a class below compares the fields of this one too.
            let below = self.types.tree.part_of.get(id).copied().unwrap_or_default();
            let order = ops.ord_default || below[1];
            let some = ops.eq_default || below[0] || order;
            compares = Compares { eq: compares.eq && some, ord: compares.ord && order, key: compares.key && some, hash: compares.key && some && ops.hash_written.is_none(), total: compares.total && order };
        }
        // A child with `fn == => default` has the `hash` of its parent, when that one is written.
        let parent_hash = self.parent_hash(id);
        compares.hash = compares.hash && !parent_hash;
        // A written `==` or ordering gives the Rust traits by hand, below.
        if ops.eq_written.is_some() {
            (compares.eq, compares.key, compares.hash) = (false, false, false);
        }
        if ops.ord_written.is_some() {
            (compares.ord, compares.total) = (false, false);
        }
        // A stored function cannot be cloned (B1).
        let holds_fn = info.fields.iter().any(|(_, ty)| !self.types.derives(*ty, Ask::Clone));
        let mut derives = if holds_fn || ops.clone_written.is_some() { vec![] } else { vec!["Clone"] };
        if (!info.class || ops.copy) && info.fields.iter().all(|(_, ty)| self.types.derives(*ty, Ask::Copy)) {
            derives.push("Copy");
        }
        derives.extend(compares.derives());
        let mut types: Vec<String> = info.fields.iter().map(|(_, ty)| self.types.rust_type(*ty)).collect();
        // Unused type parameters: a marker field, and the impls by hand (spec issue 115).
        let unused = self.unused_params(id);
        let mut manual = String::new();
        if let Some(key) = &ops.clone_written {
            let lifetimes = self.lives(id);
            let head = self.bounded_head(id, &lifetimes, &ops.clone_generics);
            let back: Vec<String> = lifetimes.into_iter().chain(info.params.iter().map(|p| self.types.params[*p].rust.clone())).collect();
            let back = if back.is_empty() { String::new() } else { format!("<{}>", back.join(", ")) };
            manual.push_str(&format!("impl{head} Clone for {}{back} {{ fn clone(&self) -> Self {{ {}(self) }} }}\n", info.rust, self.rust_calls(id, key)));
        }
        if !unused.is_empty() {
            let names: Vec<String> = unused.iter().map(|p| self.types.params[*p].rust.clone()).collect();
            types.push(format!("std::marker::PhantomData<fn() -> ({},)>", names.join(", ")));
            manual += &self.phantom_impls(id, derives.contains(&"Clone"), derives.contains(&"Copy"), &compares);
            derives.clear();
        }
        // A class that holds borrows: each borrow has its own named lifetime on the `struct` (step Db).
        let (types, lifetimes) = self.name_held(id, types);
        let short = info.name.rsplit('.').next().unwrap_or(&info.name);
        let mut show = format!("        out.push_str(\"{short}(\");\n");
        for (index, (name, ty)) in info.fields.iter().enumerate() {
            let comma = if index > 0 { ", " } else { "" };
            // A stored function has no text form; printing such a struct is an error first (B1).
            if let Some(word) = self.types.shown_as(*ty) {
                show.push_str(&format!("        out.push_str(\"{comma}{name}: {word}\");\n"));
                continue;
            }
            show.push_str(&format!("        out.push_str(\"{comma}{name}: \");\n        self.{index}.show(out, false);\n"));
        }
        show.push_str("        out.push(')');\n");
        // A written `as<str>` is how the class is shown (step Oa).
        if let Some(key) = &ops.show_written {
            show = format!("        out.push_str(&{}(self));\n", self.rust_calls(id, key));
        } else if let Some(key) = self.types.shown_by(id) {
            // The nearest parent with an `as<str>` shows the object, with the methods that this class replaced.
            show = format!("        out.push_str(&{});\n", self.parent_text(key));
        }
        // A class with a `drop` has its bounds on the `struct`, as Rust asks for a `Drop` impl (step C9).
        // Also where a type argument has a bound (`K impl Key`): a field such as a `CMap<K, V>` shows only for such a `K`.
        let bounded = ops.drop_key.is_some() || ((ops.show_written.is_some() || info.params.iter().any(|p| self.types.params[*p].const_ty.is_none() && self.param_decl(*p).contains(':'))) && !info.params.is_empty());
        let (front, back, shown) = self.generic_header_lt(&info.params, &lifetimes, bounded);
        // The text form needs `CShow` only of the type parameters that a field uses.
        let shown = if unused.is_empty() || !lifetimes.is_empty() {
            shown
        } else {
            let parts: Vec<String> = info
                .params
                .iter()
                .map(|p| if unused.contains(p) { self.struct_decl_part(*p, bounded) } else if bounded { self.show_param_bounded(*p) } else { self.show_param(*p) })
                .collect();
            format!("<{}>", parts.join(", "))
        };
        // A written `as<str>` asks for the bounds of its block, and nothing about what the fields hold.
        let text_head = if ops.show_written.is_some() { self.bounded_head(id, &lifetimes, &ops.show_generics) } else { shown.clone() };
        let front = front + &self.written_compares(id, &ops, &compares, &lifetimes, &back);
        // The order of `cmp`: its own `<`, or that of each field in turn.
        let front = if ops.ord_written.is_some() {
            front + &order_impl(&self.bounded_head(id, &lifetimes, &ops.ord_generics), &format!("{}{back}", info.rust), "self.cmp(other)", self.orders_are_sure())
        } else if compares.ord {
            let steps: Vec<(String, String)> = (0..info.fields.len()).map(|at| (format!("&self.{at}"), format!("&other.{at}"))).collect();
            front + &order_impl(&self.ordered_head(&info.params, &unused, &lifetimes), &format!("{}{back}", info.rust), &order_steps(&steps), self.orders_are_sure())
        } else {
            front
        };
        // The items of an iterator borrow from the lifetime the field has: `&'l0 T` (step Dc4).
        let item = ops.iter_item.map_or(String::new(), |item| {
            let text = self.types.rust_type(item);
            let Some(life) = ops.iter_life else { return text };
            let chars: Vec<char> = text.chars().collect();
            let mut named = String::new();
            for (index, c) in chars.iter().enumerate() {
                named.push(*c);
                if *c == '&' && chars.get(index + 1) != Some(&'\'') {
                    named.push_str(&format!("'l{life} "));
                }
            }
            named
        });
        let types: Vec<String> = types.into_iter().chain(self.table_type(id, &ops, &format!("{}{back}", info.rust), &item)).collect();
        // `impl Iterator<T>`: the Rust `Iterator` calls the `fn next` the class wrote (step Dc2).
        let front = match (&ops.iter_key, ops.iter_item) {
            (Some(key), Some(_)) => {
                let call = match self.types.tree.methods.get(key).filter(|_| ops.iter_above) {
                    Some((class, _)) if !self.generic.contains(key) => format!("{}(self.cbm_{}())", fn_name(key), self.types.structs[*class].rust),
                    _ => format!("{}(self)", self.rust_calls(id, key)),
                };
                let head = if ops.iter_generics.is_empty() { shown.clone() } else { self.bounded_head(id, &lifetimes, &ops.iter_generics) };
                front + &format!("impl{head} Iterator for {}{back} {{\n    type Item = {item};\n    fn next(&mut self) -> Option<Self::Item> {{\n        {call}\n    }}\n}}\n", info.rust)
            }
            _ => front,
        };
        // `impl Drop`: the Rust `Drop` calls the `fn drop` the class wrote (step Da).
        let front = match &ops.drop_key {
            Some(key) => {
                // The header of this impl is the one of the `struct`: its bounds, and nothing more (step C9).
                let bounds: Vec<String> = lifetimes.iter().cloned().chain(info.params.iter().map(|id| self.struct_decl_part(*id, true))).collect();
                let head = if bounds.is_empty() { String::new() } else { format!("<{}>", bounds.join(", ")) };
                front + &format!("impl{head} Drop for {}{back} {{\n    fn drop(&mut self) {{\n        {}(self);\n    }}\n}}\n", info.rust, self.rust_calls(id, key))
            }
            None => front,
        };
        format!(
            "#[derive({})]\nstruct {}{}({});\nimpl{text_head} CShow for {}{back} {{\n    fn show(&self, out: &mut String, _top: bool) {{\n{show}    }}\n}}\n",
            derives.join(", "),
            info.rust,
            self.struct_decl(&info.params, &lifetimes, bounded),
            types.join(", "),
            info.rust,
        ) + &front
            + &manual
    }

    /// Does this class take its `hash` from its parent? A child with `fn == => default` does, when a `hash` is written above it.
    fn parent_hash(&self, id: usize) -> bool {
        let written = |id: usize| self.types.tree.ops.get(id).is_some_and(|ops| ops.hash_written.is_some());
        let parent = |id: usize| self.types.tree.parents.get(id).copied().flatten();
        self.types.tree.ops.get(id).is_some_and(|ops| ops.eq_default) && !written(id) && std::iter::successors(parent(id), |id| parent(*id)).any(written)
    }

    /// The header of an impl for a class whose function was written in a block with bounds (`Map<K impl Key, V impl Key> {
    /// fn == ... }`). `block` holds the type arguments of that block, in the order of the class: each bound of the block
    /// is added to the bounds of the class.
    fn bounded_head(&self, id: usize, lifetimes: &[String], block: &[usize]) -> String {
        let params = &self.types.structs[id].params;
        let parts: Vec<String> = lifetimes
            .iter()
            .cloned()
            .chain(params.iter().enumerate().map(|(at, p)| {
                let part = self.struct_decl_part(*p, true);
                let asked = block.get(at).filter(|_| block.len() == params.len() && self.types.params[*p].const_ty.is_none()).map(|g| self.param_decl(*g));
                match asked.as_deref().and_then(|asked| asked.split_once(": ")) {
                    Some((_, bounds)) if part.contains(':') => format!("{part} + {bounds}"),
                    Some((_, bounds)) => format!("{part}: {bounds}"),
                    None => part,
                }
            }))
            .collect();
        if parts.is_empty() { String::new() } else { format!("<{}>", parts.join(", ")) }
    }

    /// The type arguments of an `impl COrd` that goes by the parts: each one that a part has must have an order too.
    fn ordered_head(&self, params: &[usize], unused: &[usize], lifetimes: &[String]) -> String {
        let parts: Vec<String> = lifetimes
            .iter()
            .cloned()
            .chain(params.iter().map(|p| {
                let part = self.struct_decl_part(*p, true);
                match part.contains(':') {
                    _ if unused.contains(p) || self.types.params[*p].const_ty.is_some() => part,
                    true => format!("{part} + COrd"),
                    false => format!("{part}: COrd"),
                }
            }))
            .collect();
        angle(&parts)
    }

    /// The Rust `PartialEq`, `Eq`, `PartialOrd` and `Ord` of a class with a written `==` or ordering (step Oa), so
    /// that `sort()` and the like use them. With only an ordering, equal means neither is less.
    fn written_compares(&self, id: usize, ops: &crate::types::ClassOps, compares: &Compares, lifetimes: &[String], back: &str) -> String {
        let rust = &self.types.structs[id].rust;
        let mut text = String::new();
        // A `==` or ordering written in a block with bounds needs the same bounds on the impl.
        let head_eq = self.bounded_head(id, lifetimes, &ops.eq_generics);
        let head_ord = self.bounded_head(id, lifetimes, &ops.ord_generics);
        if let Some(key) = &ops.eq_written {
            let head = &head_eq;
            text.push_str(&format!("impl{head} PartialEq for {rust}{back} {{ fn eq(&self, other: &Self) -> bool {{ {}(self, other) }} }}\nimpl{head} Eq for {rust}{back} {{}}\n", self.rust_calls(id, key)));
        }
        if self.parent_hash(id) {
            let head = self.bounded_head(id, lifetimes, &[]);
            text.push_str(&format!("impl{head} std::hash::Hash for {rust}{back} {{ fn hash<CH: std::hash::Hasher>(&self, state: &mut CH) {{ std::hash::Hash::hash(&self.0, state) }} }}\n"));
        }
        if let Some(key) = &ops.hash_written {
            let head = self.bounded_head(id, lifetimes, &ops.hash_generics);
            text.push_str(&format!("impl{head} std::hash::Hash for {rust}{back} {{ fn hash<CH: std::hash::Hasher>(&self, state: &mut CH) {{ chash(state, |into| {}(self, into)) }} }}\n", self.rust_calls(id, key)));
        }
        if let Some((name, key)) = &ops.ord_written {
            let head = &head_ord;
            let f = self.rust_calls(id, key);
            let less = |a: &str, b: &str| match name.as_str() {
                "op_lt" => format!("{f}({a}, {b})"),
                "op_gt" => format!("{f}({b}, {a})"),
                "op_le" => format!("!{f}({b}, {a})"),
                _ => format!("!{f}({a}, {b})"),
            };
            text.push_str(&format!(
                "impl{head} Ord for {rust}{back} {{ fn cmp(&self, other: &Self) -> std::cmp::Ordering {{ if {} {{ std::cmp::Ordering::Less }} else if {} {{ std::cmp::Ordering::Greater }} else {{ std::cmp::Ordering::Equal }} }} }}\n",
                less("self", "other"),
                less("other", "self")
            ));
            text.push_str(&format!("impl{head} PartialOrd for {rust}{back} {{ fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {{ Some(self.cmp(other)) }} }}\n"));
            if ops.eq_written.is_none() {
                if compares.eq {
                    // A default `==` is derived; `Ord` also needs `Eq`.
                    if !compares.key {
                        text.push_str(&format!("impl{head} Eq for {rust}{back} {{}}\n"));
                    }
                } else {
                    text.push_str(&format!("impl{head} PartialEq for {rust}{back} {{ fn eq(&self, other: &Self) -> bool {{ self.cmp(other) == std::cmp::Ordering::Equal }} }}\nimpl{head} Eq for {rust}{back} {{}}\n"));
                }
            }
        }
        text
    }

    /// No class of the program writes an ordering, so every order is one that Rust's sort takes. A type can hold itself, so this is
    /// asked for the whole program and not for its parts.
    fn orders_are_sure(&self) -> bool {
        self.orders_sure
    }

    /// A `union` or an `enum` (section 7): a Rust `enum` with the `derive`s that all values allow, printing,
    /// and for an `enum` its numbers. The numbers are not Rust discriminants, so `<` follows the list.
    /// `impl From<Missing> for J_Missing_BadNumber`: how `^` puts an error class in a joined error (step Eb).
    fn joined_from(&self, id: usize) -> String {
        let info = &self.types.unions[id];
        if !info.joined {
            return String::new();
        }
        // Each class with the names that its borrows have on the `enum`, as in `union_def`.
        let (classes, lives) = self.name_held(usize::MAX - id, info.cases.iter().map(|case| self.types.rust_type(case.fields[0].1)).collect());
        let whole = format!("{}{}", info.rust, angle(&lives));
        let mut text: String = info
            .cases
            .iter()
            .zip(&classes)
            .map(|(case, class)| format!("impl{} From<{class}> for {whole} {{ fn from(v: {class}) -> Self {{ {}::{}(v) }} }}\n", angle(&lives), info.rust, case_name(&case.name)))
            .collect();
        for (_, boxed, ups) in self.types.joined_ups.iter().filter(|(other, ..)| *other == id) {
            let arms: Vec<String> = info.cases.iter().zip(ups).map(|(case, up)| format!("{}::{}(v) => {}", info.rust, case_name(&case.name), self.in_body(|| self.expr(up)))).collect();
            let life = if lives.is_empty() && !self.types.names_any_life(*boxed) { "" } else { "<'y>" };
            text.push_str(&format!("impl{life} From<{whole}> for {} {{ fn from(v: {whole}) -> Self {{ match v {{ {} }} }} }}\n", self.types.rust_type(*boxed), arms.join(", ")));
        }
        // A smaller joined error goes into this one when `^` hands it up: `A | B` into `A | B | C`.
        for (at, other) in self.types.unions.iter().enumerate() {
            let Some(places) = self.types.joined_place(other, info) else { continue };
            // The smaller one has the lifetimes of its own classes, in its own order.
            let theirs: Vec<String> = places.iter().flat_map(|at| lives_in(&classes[*at])).chain(self.types.any_life(usize::MAX - at)).collect();
            let arms: Vec<String> = other.cases.iter().zip(places).map(|(case, at)| format!("{}::{}(v) => {}::{}(v)", other.rust, case_name(&case.name), info.rust, case_name(&info.cases[at].name))).collect();
            text.push_str(&format!("impl{l} From<{o}> for {whole} {{ fn from(v: {o}) -> Self {{ match v {{ {a} }} }} }}\n", l = angle(&lives), o = format!("{}{}", other.rust, angle(&theirs)), a = arms.join(", ")));
        }
        text
    }

    /// The types that a class or a union holds, with a name for each borrow, and how many names there are (step Db). What
    /// holds its own kind uses its own names again there. In a circle all of them share one name.
    /// `node`: the class, or `usize::MAX - id` for a union.
    fn name_held(&self, node: usize, types: Vec<String>) -> (Vec<String>, Vec<String>) {
        let (named, count) = self.name_borrows(node, types);
        (named, (0..count).map(|at| format!("'l{at}")).chain(self.types.any_life(node)).collect())
    }

    /// `node`: as for `name_held`. The types, and how many borrows they name.
    fn name_borrows(&self, node: usize, types: Vec<String>) -> (Vec<String>, usize) {
        if self.types.circle(node).is_some() {
            let (named, count) = name_lifetimes(types);
            let one = |ty: String| (1..count).rev().fold(ty, |ty, at| ty.replace(&format!("'l{at}"), "'l0"));
            return (named.into_iter().map(one).collect(), count.min(1));
        }
        let (head, rust) = match self.types.structs.get(node) {
            Some(info) => (Head::Struct(node), &info.rust),
            None => (Head::Union(usize::MAX - node), &self.types.unions[usize::MAX - node].rust),
        };
        let count = self.types.hidden_lifetimes(&head);
        if count == 0 {
            return name_lifetimes(types);
        }
        let used = format!("{rust}<{}", vec!["'_"; count].join(", "));
        let again = format!("{rust}<{}", (0..count).map(|at| format!("'l{at}")).collect::<Vec<_>>().join(", "));
        let (named, _) = name_lifetimes(types.iter().map(|ty| swap_name(ty, &used, &again)).collect());
        (named, count)
    }

    fn union_def(&self, id: usize) -> String {
        let info = &self.types.unions[id];
        let fields = || info.cases.iter().flat_map(|case| case.fields.iter());
        let compares = self.compares(fields().map(|(_, ty)| *ty));
        // A stored function and an object behind `any` cannot be cloned, as in a class.
        let unclonable = fields().any(|(_, ty)| !self.types.derives(*ty, Ask::Clone));
        let mut derives = if unclonable { vec![] } else { vec!["Clone"] };
        if fields().all(|(_, ty)| self.types.derives(*ty, Ask::Copy)) {
            derives.push("Copy");
        }
        derives.extend(compares.derives());
        let rust = &info.rust;
        let mut cases = Vec::new();
        let mut show = Vec::new();
        let unused: Vec<String> = self.unused_in_union(id).into_iter().map(|param| self.types.params[param].rust.clone()).collect();
        // Each borrow in a case has its own named lifetime on the `enum`, as in a class (step Db).
        let held: Vec<String> = fields().map(|(_, ty)| self.types.rust_type(*ty)).collect();
        let (named, lifetimes) = self.name_held(usize::MAX - id, held);
        let mut named = named.into_iter();
        let mut good_type = String::new();
        for (index, case) in info.cases.iter().enumerate() {
            let name = &case.name;
            let mut types: Vec<String> = named.by_ref().take(case.fields.len()).collect();
            if info.good == Some(index) {
                good_type = types.first().cloned().unwrap_or_default();
            }
            if index == 0 && !unused.is_empty() {
                types.push(format!("std::marker::PhantomData<fn() -> ({},)>", unused.join(", ")));
            }
            let case_rust = case_name(name);
            cases.push(if types.is_empty() { case_rust } else { format!("{case_rust}({})", types.join(", ")) });
            if case.fields.is_empty() {
                show.push(format!("            {} => out.push_str(\"{name}\"),", self.case_text(id, index, Vec::new(), "_")));
                continue;
            }
            let binds: Vec<String> = (0..case.fields.len()).map(|at| format!("__v{at}")).collect();
            // A joined error is shown as the error that it holds (section 8).
            if info.joined {
                show.push(format!("            {} => __v0.show(out, _top),", self.case_text(id, index, binds, "_")));
                continue;
            }
            let mut body = format!("out.push_str(\"{name}(\");");
            for (at, (field, ty)) in case.fields.iter().enumerate() {
                let comma = if at > 0 { ", " } else { "" };
                let label = field.as_ref().map(|field| format!("{field}: ")).unwrap_or_default();
                // As in a class: a stored function and an object behind `any` have no text form of their own.
                match self.types.shown_as(*ty) {
                    None => body.push_str(&format!(" out.push_str(\"{comma}{label}\"); __v{at}.show(out, false);")),
                    Some(word) => body.push_str(&format!(" let _ = __v{at}; out.push_str(\"{comma}{label}{word}\");")),
                }
            }
            body.push_str(" out.push(')');");
            show.push(format!("            {} => {{ {body} }}", self.case_text(id, index, binds, "_")));
        }
        // With a bound on a type argument (`K impl Key`), a class in a case may ask for it, so the `enum` has it too.
        let bounded = info.params.iter().any(|param| self.types.params[*param].const_ty.is_none() && self.param_decl(*param).contains(':'));
        let (_, back, shown) = self.generic_header_lt(&info.params, &lifetimes, bounded);
        let head = self.struct_decl(&info.params, &lifetimes, bounded);
        let mut text = format!("#[derive({})]\nenum {rust}{head} {{ {} }}\n", derives.join(", "), cases.join(", "));
        text.push_str(&match self.types.union_text(id) {
            // A trait of the union says how it is shown, for the type arguments that the block of the trait takes.
            Some(item) => {
                let args = if item.args.is_empty() { String::new() } else { format!("<{}>", item.args.iter().map(|arg| self.types.rust_type(*arg)).collect::<Vec<_>>().join(", ")) };
                format!("impl{} CShow for {} {{\n    fn show(&self, out: &mut String, _top: bool) {{\n        out.push_str(&{}{}::m_op_as_str(self));\n    }}\n}}\n", self.impl_generics(item.owner), self.types.rust_type(item.owner), item.trait_rust, if args.is_empty() { args } else { format!("::{args}") })
            }
            None => format!(
                "impl{shown} CShow for {rust}{back} {{\n    fn show(&self, out: &mut String, _top: bool) {{\n        match {} {{\n{}\n        }}\n    }}\n}}\n",
                if info.cases.is_empty() { "*self" } else { "self" },
                show.join("\n")
            ),
        });
        // The order of `cmp`: the place in the list of cases, then each value in turn.
        if compares.ord {
            let arms: Vec<String> = info
                .cases
                .iter()
                .enumerate()
                .filter(|(_, case)| !case.fields.is_empty())
                .map(|(index, case)| {
                    let names = |word: &str| (0..case.fields.len()).map(|at| format!("__{word}{at}")).collect::<Vec<_>>();
                    let steps: Vec<(String, String)> = names("a").into_iter().zip(names("b")).collect();
                    format!("({}, {}) => {{ {} }}", self.case_text(id, index, names("a"), "_"), self.case_text(id, index, names("b"), "_"), order_steps(&steps))
                })
                .collect();
            let body = format!("#[allow(unreachable_patterns)] match (self, other) {{ {} _ => self.partial_cmp(other).unwrap_or(std::cmp::Ordering::Equal) }}", arms.join(" "));
            text.push_str(&order_impl(&self.ordered_head(&info.params, &[], &lifetimes), &format!("{rust}{back}"), &body, self.orders_are_sure()));
        }
        // A union with `fn ^` has `Unwrap<T>` (step GB3).
        if let Some(good) = info.good.filter(|good| info.cases[*good].fields.len() == 1) {
            let held = good_type;
            let case = self.case_text(id, good, vec!["good".to_string()], "_");
            text.push_str(&format!("impl{head} CUnwrap<{held}> for {rust}{back} {{\n    fn c_opt(self) -> Option<{held}> {{ match self {{ {case} => Some(good), _ => None }} }}\n}}\n"));
            text.push_str(&format!("impl{head} COpen<{held}> for {rust}{back} {{\n    #[track_caller]\n    fn copen(self) -> {held} {{ match self {{ {case} => good, _ => panic!(\"this `{0}` is not a `{1}`\") }} }}\n}}\n", crate::own::plain(&info.name), info.cases[good].name));
        }
        if info.is_enum {
            let values: Vec<String> = info.cases.iter().map(|case| format!("{rust}::{} => {}", case_name(&case.name), case.value)).collect();
            let back: Vec<String> = info.cases.iter().map(|case| format!("{} => Some({rust}::{}), ", case.value, case_name(&case.name))).collect();
            text.push_str(&format!(
                "impl {rust} {{\n    fn c_value(self) -> i128 {{ match self {{ {} }} }}\n    fn c_from(n: i128) -> Option<{rust}> {{ match n {{ {}_ => None }} }}\n}}\n",
                values.join(", "),
                back.concat()
            ));
        }
        text.push_str(&self.joined_from(id));
        text
    }

    /// `<P_T>` after the name of a generic type, and `<P_T: CShow>` for its printing (step Gb). The first
    /// part is kept for later uses and is empty now.
    /// The same with the hidden lifetimes of a class first: `<'l0, 'l1, T>` (step Db).
    fn generic_header_lt(&self, params: &[usize], lifetimes: &[String], bounded: bool) -> (String, String, String) {
        let lts = lifetimes;
        let names: Vec<String> = params.iter().map(|id| self.types.params[*id].rust.clone()).collect();
        if lts.is_empty() && names.is_empty() {
            return (String::new(), String::new(), String::new());
        }
        let back: Vec<String> = lts.iter().cloned().chain(names.iter().cloned()).collect();
        let shown: Vec<String> = lts.iter().cloned().chain(params.iter().map(|id| if bounded { self.show_param_bounded(*id) } else { self.show_param(*id) })).collect();
        (String::new(), format!("<{}>", back.join(", ")), format!("<{}>", shown.join(", ")))
    }

    /// Is there a number given as a type argument inside this type, such as the `7` of `Mod<7>`?
    fn has_const_arg(&self, ty: Ty) -> bool {
        match self.types.parts(ty) {
            Some((Head::ConstArg(_), _)) => true,
            // `Mod<n>(1)` inside a class or a function with a `const` argument `n`.
            Some((Head::Param(id), _)) => self.types.params[id].const_ty.is_some(),
            Some((_, parts)) => parts.iter().any(|part| self.has_const_arg(*part)),
            None => false,
        }
    }

    /// `P_T: CShow` for a type argument, and `const P_n: i64` for a number.
    fn show_param(&self, id: usize) -> String {
        match self.types.params[id].const_ty {
            Some(prim) => format!("const {}: {}", self.types.params[id].rust, prim.name()),
            None => format!("{}: CShow", self.types.params[id].rust),
        }
    }

    /// `P_T: Copy + CShow`: the bounds of the class and the text form (a class with a `drop`, step C9).
    fn show_param_bounded(&self, id: usize) -> String {
        if self.types.params[id].const_ty.is_some() {
            return self.show_param(id);
        }
        let decl = self.param_decl(id);
        if decl.contains(':') { format!("{decl} + CShow") } else { format!("{decl}: CShow") }
    }

    /// One type argument of a `struct`: with its bounds when `bounded` (a class with a `drop`, step C9).
    fn struct_decl_part(&self, id: usize, bounded: bool) -> String {
        match self.types.params[id].const_ty {
            Some(prim) => format!("const {}: {}", self.types.params[id].rust, prim.name()),
            None if bounded => self.param_decl(id),
            None => self.types.params[id].rust.clone(),
        }
    }

    /// The type arguments after the name where a type is made: `<'l0, P_T, const P_n: i64>`.
    fn struct_decl(&self, params: &[usize], lifetimes: &[String], bounded: bool) -> String {
        let parts: Vec<String> = lifetimes.iter().cloned().chain(params.iter().map(|id| self.struct_decl_part(*id, bounded))).collect();
        if parts.is_empty() { String::new() } else { format!("<{}>", parts.join(", ")) }
    }

    /// `Point { y: 5, x: 0 }`: the fields are worked out in the order they are written, then put in place.
    /// Does this class have a parent? Then its field `0` holds it.
    fn has_parent(&self, id: usize) -> bool {
        self.types.structs[id].fields.first().is_some_and(|(name, _)| name == "#base")
    }

    /// `Boss { name, hp: 60, phase: 1 }` or `Boss { entity..., phase: 1 }`: the values in the written order,
    /// then the object built inside out.
    fn child_lit(&self, id: usize, fields: &[FieldInit], spread: Option<&Expr>, whole: &str) -> String {
        let parent = |id: &usize| self.types.tree.parents.get(*id).copied().flatten();
        let declared = |name: &str| std::iter::successors(Some(id), parent).find_map(|id| self.types.structs[id].fields.iter().find(|(field, _)| field == name));
        let given = |init: &FieldInit| declared(&init.name).map_or_else(|| self.expr(&init.value), |(_, ty)| self.passed(&init.value, *ty));
        let mut values: Vec<String> = fields.iter().map(given).collect();
        let mut names: Vec<String> = (0..fields.len()).map(|index| format!("__s{index}")).collect();
        let from = spread.and_then(|base| match self.types.parts(base.ty) {
            Some((Head::Struct(from), _)) => Some(from),
            _ => None,
        });
        if let Some(base) = spread {
            values.push(self.expr(base));
            names.push("mut __sp".to_string());
        }
        // A child with no fields of its own, such as `BadAge()`, has nothing to put in the order (step E).
        if values.is_empty() {
            return self.child_build(id, fields, from, whole);
        }
        format!("match ({},) {{ ({},) => {} }}", values.join(", "), names.join(", "), self.child_build(id, fields, from, whole))
    }

    /// One level of a child: its parent part, then its own fields. At the class of the spread, the object
    /// that is spread is used, with the written fields set on it.
    fn child_build(&self, id: usize, fields: &[FieldInit], from: Option<usize>, whole: &str) -> String {
        if from == Some(id) {
            let sets: Vec<String> = fields
                .iter()
                .enumerate()
                .filter_map(|(index, init)| self.field_path(id, &init.name).map(|path| format!("__sp{path} = __s{index};")))
                .collect();
            return format!("{{ {} __sp }}", sets.join(" "));
        }
        let info = &self.types.structs[id];
        let parts: Vec<String> = info
            .fields
            .iter()
            .map(|(name, ty)| {
                if name == "#base" {
                    let Some((Head::Struct(parent), _)) = self.types.parts(*ty) else { unreachable!("a parent class") };
                    self.child_build(parent, fields, from, whole)
                } else {
                    let index = fields.iter().position(|init| init.name == *name).expect("a checked field");
                    format!("__s{index}")
                }
            })
            .collect();
        format!("{}({})", info.rust, parts.into_iter().chain(self.tail(id, whole)).collect::<Vec<_>>().join(", "))
    }

    /// Where a field is inside an object of this class: `.1`, or `.0.1` for a field of the parent.
    fn field_path(&self, id: usize, name: &str) -> Option<String> {
        let info = &self.types.structs[id];
        if let Some(index) = info.fields.iter().position(|(field, _)| field == name) {
            return Some(format!(".{index}"));
        }
        let (base, ty) = info.fields.first()?;
        if base != "#base" {
            return None;
        }
        let Some((Head::Struct(parent), _)) = self.types.parts(*ty) else { return None };
        self.field_path(parent, name).map(|path| format!(".0{path}"))
    }

    fn struct_lit(&self, id: usize, fields: &[FieldInit], whole: &str) -> String {
        let info = &self.types.structs[id];
        let at: Vec<usize> = fields.iter().map(|init| info.fields.iter().position(|(name, _)| *name == init.name).expect("a checked field")).collect();
        let given = |init: &FieldInit, at: usize| if matches!(self.types.parts(info.fields[at].1), Some((Head::Fn { .. } | Head::Ref, _))) { self.passed(&init.value, info.fields[at].1) } else { self.expr(&init.value) };
        let values: Vec<String> = fields.iter().zip(&at).map(|(init, at)| given(init, *at)).collect();
        if at.iter().enumerate().all(|(index, place)| index == *place) {
            let name = if self.unused_params(id).is_empty() { info.rust.clone() } else { self.with_args(&info.rust, whole) };
            return format!("{name}({})", values.into_iter().chain(self.tail(id, whole)).collect::<Vec<_>>().join(", "));
        }
        let names: Vec<String> = (0..fields.len()).map(|index| format!("__s{index}")).collect();
        let mut placed = vec![String::new(); info.fields.len()];
        for (index, place) in at.iter().enumerate() {
            placed[*place] = names[index].clone();
        }
        format!("match ({},) {{ ({},) => {}({}) }}", values.join(", "), names.join(", "), info.rust, placed.into_iter().chain(self.tail(id, whole)).collect::<Vec<_>>().join(", "))
    }

    /// The Rust of a std line with the arguments of this call in it.
    fn at_the_call(&self, name: &str, body: &str, args: &[Arg]) -> String {
        let (Some(declared), Some(types)) = (self.defaults.get(name), self.params.get(name)) else { unreachable!("std declares `{name}`") };
        let mut with = Vec::new();
        // The arguments that run something: the place in the call, the place in the Rust line, and which of `with` it is.
        let mut runs = Vec::new();
        for (at, (param, _)) in declared.iter().enumerate() {
            let (index, arg) = args.iter().enumerate().find(|(index, arg)| arg.place().map_or(*index == at, |given| given == param)).expect("such a line has no defaults");
            let arg = &arg.value;
            let function = matches!(self.types.parts(types[at]), Some((Head::Fn { .. }, _)));
            let name = format!("v_{param}");
            if !function && !crate::checker::still(arg) {
                runs.extend(word_at(body, &name).map(|place| (index, place, with.len())));
            }
            with.push((name, if function { self.callable(arg) } else { self.passed(arg, types[at]) }));
        }
        if let Some((texts, names)) = in_call_order(body, &mut with, runs) {
            return format!("(match ({texts},) {{ ({names},) => {} }})", fill_body(body, &with));
        }
        // `file!(v_p)` only says that the argument is a file that is read while compiling.
        if let Some(argument) = crate::native::reads_file(name) {
            let marker = format!("v_{argument}");
            return fill_body(&body.replace(&format!("file!({marker})"), &marker), &with);
        }
        fill_body(body, &with)
    }

    fn call(&self, name: &str, args: &[Arg]) -> String {
        let name = name.strip_prefix("glob.").unwrap_or(name);
        // A line of std whose Rust is put at the call (`native::inline`).
        if let Some((guard, get)) = crate::native::guard(name) {
            if let Some(kept) = self.guards.borrow().get(&args.as_ptr()) {
                return kept.clone();
            }
            return self.stopped(name, format!("{}.{get}", self.at_the_call(name, guard, args)));
        }
        if let Some(body) = crate::native::inline(name) {
            return self.stopped(name, self.at_the_call(name, body, args));
        }
        // `roll(6)` is `roll::<{ 6 }>()`: a `const` argument is a number of the function in Rust.
        if let Some(kinds) = self.turbofish.get(name) {
            let at_const: Vec<usize> = kinds.iter().flatten().copied().collect();
            let given: Vec<String> = kinds
                .iter()
                .map(|kind| match kind {
                    Some(at) => format!("{{ {} }}", self.expr(&args[*at].value)),
                    None => "_".to_string(),
                })
                .collect();
            let types = &self.params[name];
            let rest: Vec<String> = args.iter().enumerate().filter(|(index, _)| !at_const.contains(index)).map(|(index, arg)| self.passed(&arg.value, types[index])).collect();
            return format!("{}::<{}>({})", fn_name(name), given.join(", "), rest.join(", "));
        }
        let Some(declared) = self.defaults.get(name) else { return self.plain_call(name, args) };
        if declared.iter().all(|(_, default)| default.is_none()) && args.iter().all(|arg| arg.name.is_none()) {
            return self.plain_call(name, args);
        }
        let types = &self.params[name];
        let names: Vec<String> = declared.iter().map(|(param, _)| param.clone()).collect();
        // Which written argument fills each argument of the function, as the checker found.
        let slots: Vec<usize> = args
            .iter()
            .enumerate()
            .map(|(index, arg)| match arg.place() {
                Some(wanted) => names.iter().position(|param| param == wanted).expect("the checker found the name"),
                None => index,
            })
            .collect();
        let given = |at: usize| slots.iter().position(|slot| *slot == at);
        let in_order = slots.windows(2).all(|pair| pair[0] < pair[1]);
        let uses_earlier = (0..names.len()).any(|at| {
            given(at).is_none() && declared[at].1.as_ref().is_some_and(|default| !default_names(default, &names[..at]).is_empty())
        });
        if in_order && !uses_earlier {
            let texts: Vec<String> = (0..names.len())
                .map(|at| match given(at) {
                    Some(index) => self.passed(&args[index].value, types[at]),
                    None => self.default_text(declared[at].1.as_ref().expect("the checker found a default"), types[at]),
                })
                .collect();
            return self.finish_call(name, args, texts);
        }
        let id = self.temps.get();
        self.temps.set(id + 1);
        // The written arguments are one tuple that a `match` takes apart: they run in the order they are written,
        // and a temporary that one of them borrows lives until the call is done.
        let values: Vec<String> = args.iter().enumerate().map(|(index, arg)| self.passed(&arg.value, types[slots[index]])).collect();
        let names_of: Vec<String> = (0..args.len()).map(|index| format!("__c{id}_{index}")).collect();
        let mut text = format!("match ({},) {{ ({},) => {{ ", values.join(", "), names_of.join(", "));
        for at in 0..names.len() {
            let value = match given(at) {
                Some(index) => format!("__c{id}_{index}"),
                None => self.default_text(declared[at].1.as_ref().expect("the checker found a default"), types[at]),
            };
            text.push_str(&format!("let {} = {value}; ", var_name(&names[at])));
        }
        let all: Vec<String> = names.iter().map(|param| var_name(param)).collect();
        text.push_str(&format!("{}({}) }} }}", fn_name(name), all.join(", ")));
        format!("({text})")
    }

    /// A default is written at the call, where the type arguments of the function have no name: `<Vec<_>>::new()`.
    fn default_text(&self, default: &Expr, ty: Ty) -> String {
        let holes = self.types.params.iter().enumerate().filter(|(_, param)| param.const_ty.is_none()).map(|(id, _)| (id, "_".to_string())).collect();
        let before = self.types.filled.replace(holes);
        // It stands somewhere else in the program, and runs on the line of the call.
        let (around, one_line) = (self.at_line.get(), self.one_line.replace(true));
        let text = self.passed(default, ty);
        self.one_line.set(one_line);
        self.at_line.set(around);
        self.types.filled.replace(before);
        text
    }

    /// `f(&mut b, g(&b))`: Rust takes the `&mut b` first and refuses the `&b` after it (a method call `b.f(g(&b))` has two-phase
    /// borrows, a plain call does not). When an argument uses the name that `&mut` borrows, the other arguments are worked out first.
    fn plain_call(&self, name: &str, args: &[Arg]) -> String {
        let texts = self.call_arg_texts(name, args);
        self.finish_call(name, args, texts)
    }

    /// An f-string that is read once and not kept: its pieces for Rust's `format_args!`, so that no new `String` is made.
    fn pieces(&self, text: &Expr) -> Option<String> {
        let text = if let ExprKind::Unary(UnOp::Borrow, inner) = &text.kind { inner } else { text };
        let ExprKind::FStr(_) = &text.kind else { return None };
        self.placed(text).strip_prefix("format!(").map(|rest| format!("format_args!({rest}"))
    }

    fn finish_call(&self, name: &str, args: &[Arg], texts: Vec<String>) -> String {
        if let Some(first) = args.first() {
            let written = matches!(first.value.kind, ExprKind::Unary(UnOp::BorrowMut, _));
            let changes = matches!(self.types.parts(first.value.ty), Some((Head::RefMut, _)));
            // A name that holds a `&mut` is lent again with two phases, so it needs nothing.
            // `text.push(f"..")`: a row `~text` takes the pieces, when they do not read what the call changes.
            let row = if args.len() == 2 { crate::native::body(&format!("{}~text", name.split('#').next().unwrap_or(name))) } else { None };
            if written || row.is_some() || (changes && !matches!(first.value.kind, ExprKind::Name(_))) {
                let mut root = &first.value;
                // The part of a parent, and what is behind a `Box`, are places in the same value.
                while let ExprKind::Field(inner, _) | ExprKind::Dot(inner, _) | ExprKind::Index(inner, _) | ExprKind::Unary(UnOp::BorrowMut | UnOp::Deref, inner)
                    | ExprKind::Upcast(inner, _) | ExprKind::Super(inner, _) | ExprKind::Unbox(inner) | ExprKind::AnyUp(inner) = &root.kind
                {
                    root = inner;
                }
                if let ExprKind::Name(root) = &root.kind {
                    let mut used = false;
                    for arg in &args[1..] {
                        arg.value.walk(&mut |inner| {
                            if matches!(&inner.kind, ExprKind::Name(other) if other == root) {
                                used = true;
                            }
                            true
                        });
                    }
                    if let (false, Some(row), Some(pieces)) = (used, row, args.get(1).and_then(|arg| self.pieces(&arg.value))) {
                        let around: Vec<String> = row.split("v_text").map(|part| part.replace("v_self", &texts[0])).collect();
                        return around.join(&pieces);
                    }
                    if used && !matches!(first.value.kind, ExprKind::Name(_)) {
                        // The positions in the place run first, as written: `bags[next()].put(bags[0].size())`.
                        let mut lets = Vec::new();
                        let mut place = texts[0].clone();
                        let positions = moving_positions(&first.value);
                        if !positions.is_empty() {
                            for (at, position) in positions.iter().enumerate() {
                                lets.push(format!("let __p{at} = {};", self.expr(position)));
                            }
                            for (at, position) in positions.iter().enumerate() {
                                self.named.borrow_mut().insert(*position as *const Expr, format!("__p{at}"));
                            }
                            place = match self.params.get(name).and_then(|params| params.first()) {
                                Some(param) => self.passed(&first.value, *param),
                                None => self.expr(&first.value),
                            };
                            for position in positions {
                                self.named.borrow_mut().remove(&(position as *const Expr));
                            }
                        }
                        lets.extend(texts[1..].iter().enumerate().map(|(at, text)| kept_first(at, text)));
                        let names: Vec<String> = (0..texts.len() - 1).map(|at| format!("__h{at}")).collect();
                        let rest = if names.is_empty() { String::new() } else { format!(", {}", names.join(", ")) };
                        return format!("{{ {} {}({place}{rest}) }}", lets.join(" "), fn_name(name));
                    }
                }
            }
        }
        format!("{}({})", fn_name(name), texts.join(", "))
    }

    fn call_arg_texts(&self, name: &str, args: &[Arg]) -> Vec<String> {
        let params = self.params.get(name);
        let texts: Vec<String> = args
            .iter()
            .enumerate()
            .map(|(index, arg)| match params.and_then(|params| params.get(index)) {
                Some(param) => self.passed(&arg.value, *param),
                None => self.expr(&arg.value),
            })
            .collect();
        texts
    }

    /// A value given to a place of type `target`. A function value becomes the `&dyn Fn` or `&mut dyn FnMut` it asks for.
    fn passed(&self, value: &Expr, target: Ty) -> String {
        self.lend_any(value, target).unwrap_or_else(|| self.kept_as(value, target))
    }

    /// The same for a variable: its type is known here, so an `any` stays as it is.
    fn kept_as(&self, value: &Expr, target: Ty) -> String {
        // `&K` with `K = str` is a `&String` in Rust, so a `&str` given for it is made into one, and `&ascii` in the same way. A
        // written `&name` of an owned text lends that text.
        let to_param = matches!(self.types.parts(target), Some((Head::Ref, parts)) if matches!(self.types.parts(parts[0]), Some((Head::Param(_), _))));
        if to_param && matches!(self.prim(value.ty), Prim::RefStr | Prim::RefAscii) {
            return match &value.kind {
                ExprKind::Unary(UnOp::Borrow, inner) if matches!(self.prim(inner.ty), Prim::Str | Prim::Ascii) => format!("(&{})", self.expr(inner)),
                _ if self.prim(value.ty) == Prim::RefStr => format!("&({}).to_string()", self.expr(value)),
                _ => format!("&CAscii(({}).0.to_vec())", self.expr(value)),
            };
        }
        // A name for an `ascii` behind a borrow is a `&CAscii` in Rust: of a pattern, a loop or a `&mut ascii`. `r` lends it as a
        // `CARef`, and leaves a `CARef` as it is.
        // What stands in a `Shared` or a `Lock` is a `&CAscii` too.
        let raw = match &value.kind {
            ExprKind::Name(_) => true,
            _ => std_line_of(value),
        };
        if raw && self.types.lent_kind(target) == Some(Prim::Ascii) {
            return format!("{}.r()", self.expr(value));
        }
        let Some((Head::Fn { mutable: want_mut, owned: want_owned, .. }, parts)) = self.types.parts(target) else { return self.expr(value) };
        // `fn(&T)` where `T` is a text: Rust hands a `&String`, and the function takes a `&str`.
        let takes = self.types.parts(value.ty).map(|(_, parts)| parts).unwrap_or_default();
        if parts.iter().zip(&takes).take(parts.len() - 1).any(|(asked, takes)| self.types.lent_text(*asked, *takes)) {
            let names: Vec<String> = (0..parts.len() - 1).map(|at| format!("__a{at}")).collect();
            let given: Vec<String> = names.iter().enumerate().map(|(at, name)| self.relent(name.clone(), parts[at], takes[at])).collect();
            let typed: Vec<String> = names.iter().enumerate().map(|(at, name)| if want_owned { format!("{name}: {}", self.raw_type(parts[at], takes[at])) } else { name.clone() }).collect();
            let (front, back) = match (want_owned, want_mut) {
                (true, true) => ("Box::new(", ")"),
                (true, false) if self.owned_wrap(target) != "std::rc::Rc::new" => ("std::sync::Arc::new(", ")"),
                (true, false) => ("std::rc::Rc::new(", ")"),
                (false, true) => ("&mut ", ""),
                (false, false) => ("&", ""),
            };
            return match &value.kind {
                ExprKind::Lambda { params, body, .. } => {
                    let lets: Vec<String> = params.iter().zip(&given).map(|(param, text)| format!("let {} = {text};", var_name(&param.name))).collect();
                    format!("{front}{}{back}", self.with_list(value, format!("|{}| {{ {} {} }}", typed.join(", "), lets.join(" "), self.block(body))))
                }
                _ => format!("{front}|{}| ({})({}){back}", typed.join(", "), self.callable(value), given.join(", ")),
            };
        }
        // A kept place takes the boxed function as it is; a borrowed place gets a kept one lent (B1).
        if want_owned {
            return self.expr(value);
        }
        if self.owned_fn(value.ty) && !matches!(value.kind, ExprKind::Lambda { .. } | ExprKind::FnName(_)) {
            let borrow = if want_mut { "&mut *" } else { "&*" };
            return format!("{borrow}{}", self.expr(value));
        }
        let borrow = if want_mut { "&mut " } else { "&" };
        match &value.kind {
            ExprKind::Lambda { .. } => format!("{borrow}{}", self.closure(value)),
            ExprKind::FnName(name) => format!("{borrow}{}", self.text_for_param(name, value.ty).map_or_else(|| fn_name(name), |closure| format!("({closure})"))),
            _ => {
                let have_mut = matches!(self.types.parts(value.ty), Some((Head::Fn { mutable: true, .. }, _)));
                let text = self.expr(value);
                match (have_mut, want_mut) {
                    (true, _) => format!("&mut *{text}"),
                    (false, true) => {
                        // A `fn` where a `mut fn` is asked for: a new closure that calls it.
                        let names: Vec<String> = (0..parts.len() - 1).map(|index| format!("__a{index}")).collect();
                        format!("&mut |{0}| {text}({0})", names.join(", "))
                    }
                    (false, false) => text,
                }
            }
        }
    }

    /// A lambda as a Rust closure. Rust finds the types of its arguments from where the closure goes.
    fn closure(&self, lambda: &Expr) -> String {
        let ExprKind::Lambda { params, body, .. } = &lambda.kind else { return self.expr(lambda) };
        let names: Vec<String> = params.iter().map(|param| var_name(&param.name)).collect();
        self.with_list(lambda, format!("|{}| {}", names.join(", "), self.block(body)))
    }

    /// The result of a function as it is declared, or what is in it where the call opens it.
    fn declared(&self, name: &str, opens: bool) -> Ty {
        let ret = self.rets.get(name.strip_prefix("glob.").unwrap_or(name)).copied().unwrap_or(Ty::Prim(Prim::Void));
        match self.types.parts(ret) {
            Some((Head::Optional | Head::Result, parts)) if opens => parts[0],
            _ => ret,
        }
    }

    /// Is this result a `&T` whose `T` is a list?
    fn lent_list(&self, declared: Ty, actual: Ty) -> bool {
        let part = |ty: Ty| self.types.parts(ty).filter(|(head, _)| matches!(head, Head::Ref | Head::RefMut)).and_then(|(_, parts)| self.types.parts(parts[0]));
        matches!((part(declared), part(actual)), (Some((Head::Param(_), _)), Some((Head::Vec | Head::Array(_), _))))
    }

    /// The Rust type that a place of this declared type has, with the `T` of this use.
    fn raw_type(&self, declared: Ty, actual: Ty) -> String {
        match (self.types.parts(declared), self.types.lent_kind(actual)) {
            (Some((Head::Ref, _)), Some(Prim::Str)) => "&String".to_string(),
            (Some((Head::Ref, _)), Some(_)) => "&CAscii".to_string(),
            _ => self.types.rust_raw(actual),
        }
    }

    /// Every such `&String` in a result made into a `&str`, by the shape of the type.
    fn relent(&self, text: String, declared: Ty, actual: Ty) -> String {
        if !self.types.lent_text(declared, actual) {
            return text;
        }
        let (Some((head, mine)), given) = (self.types.parts(declared), self.types.parts(actual).map(|(_, given)| given).unwrap_or_default()) else { return text };
        let item = |at: usize| format!("|__x| {}", self.relent("__x".to_string(), mine[at], given[at]));
        match head {
            Head::Fn { .. } if self.owned_fn(actual) => {
                let last = mine.len() - 1;
                let names: Vec<String> = (0..last).map(|at| format!("__a{at}")).collect();
                let typed: Vec<String> = names.iter().zip(&given).map(|(name, ty)| format!("{name}: {}", self.types.rust_type(*ty))).collect();
                let back = |at: usize, name: &String| match (self.types.parts(mine[at]), self.types.lent_kind(given[at])) {
                    (Some((Head::Ref, _)), Some(_)) if !self.types.lent_text(mine[at], given[at]) => name.clone(),
                    (Some((Head::Ref, _)), Some(Prim::Str)) => format!("&({name}).to_string()"),
                    (Some((Head::Ref, _)), Some(_)) => format!("&CAscii(({name}).0.to_vec())"),
                    _ => name.clone(),
                };
                let args: Vec<String> = names.iter().enumerate().map(|(at, name)| back(at, name)).collect();
                let call = self.relent(format!("__f({})", args.join(", ")), mine[last], given[last]);
                let wrap = self.owned_wrap(actual);
                let change = if wrap == "Box::new" { "mut " } else { "" };
                format!("({{ let {change}__f = {text}; {wrap}(move |{}| {call}) }} as {})", typed.join(", "), self.types.rust_type(actual))
            }
            Head::Ref => if self.types.lent_kind(actual) == Some(Prim::Ascii) { format!("({text}).r()") } else { format!("cs({text})") },
            Head::Optional | Head::Array(_) | Head::Iter => format!("({text}).map({})", item(0)),
            Head::Result => format!("({text}).map({}).map_err({})", item(0), item(1)),
            Head::DynIter => format!("(Box::new(({text}).map({})) as {})", item(0), self.types.rust_type(actual)),
            Head::Vec => format!("({text}).into_iter().map({}).collect::<Vec<_>>()", item(0)),
            Head::Tuple => {
                let names: Vec<String> = (0..mine.len()).map(|at| format!("__x{at}")).collect();
                let items: Vec<String> = names.iter().enumerate().map(|(at, name)| self.relent(name.clone(), mine[at], given[at])).collect();
                format!("(match {text} {{ ({},) => ({},) }})", names.join(", "), items.join(", "))
            }
            _ => text,
        }
    }

    /// The function `value` called on `name`, a Rust borrow of an `item`.
    fn applied(&self, value: &Expr, name: &str, item: Ty) -> String {
        let param = self.types.parts(value.ty).map(|(_, parts)| parts[0]).expect("a function type");
        let opened = self.opened(name, param, item);
        match &value.kind {
            ExprKind::Lambda { params, body, .. } => format!("({{ let {} = {opened}; {} }})", var_name(&params[0].name), self.block(body)),
            _ => format!("({})({opened})", self.callable(value)),
        }
    }

    /// `text` with the capture list of a lambda (`fn[x = 1](..)`) worked out before it.
    fn with_captures(&self, lambda: &Expr, text: String) -> String {
        let lets = self.capture_lets(lambda);
        if lets.is_empty() { text } else { format!("{{ {lets} {text} }}") }
    }

    fn with_list(&self, lambda: &Expr, closure: String) -> String {
        if !matches!(&lambda.kind, ExprKind::Lambda { captures: Some(_), .. }) {
            return closure;
        }
        format!("{{ {} move {closure} }}", self.capture_lets(lambda))
    }

    fn capture_lets(&self, lambda: &Expr) -> String {
        let ExprKind::Lambda { captures: Some(captures), .. } = &lambda.kind else { return String::new() };
        let lets: Vec<String> = captures
            .iter()
            .map(|capture| format!("let {}{} = {};", if capture.mutable { "mut " } else { "" }, var_name(&capture.name), self.expr(&capture.value)))
            .collect();
        lets.join(" ")
    }

    /// Like `callable`, but a lambda gets the types of its arguments written out, for a closure that Rust cannot
    /// find the types of by itself.
    fn typed_callable(&self, value: &Expr) -> String {
        let ExprKind::Lambda { params, body, .. } = &value.kind else {
            let kept = self.owned_fn(value.ty) && !matches!(value.kind, ExprKind::FnName(_));
            return if kept { self.taking(value) } else { self.callable(value) };
        };
        let types = self.types.parts(value.ty).map(|(_, parts)| parts).unwrap_or_default();
        let names: Vec<String> = params
            .iter()
            .zip(&types)
            .map(|(param, ty)| format!("{}: {}", var_name(&param.name), self.types.rust_type(*ty)))
            .collect();
        self.with_list(value, format!("|{}| {}", names.join(", "), self.block(body)))
    }

    /// `words.map(f)` with `fn f<T>(x: &T)`: `T` is a `String` in Rust, and the list hands out an `&str`, so a closure stands between them.
    fn text_for_param(&self, name: &str, ty: Ty) -> Option<String> {
        let declared = self.params.get(name)?;
        let (_, mut takes) = self.types.parts(ty)?;
        takes.pop();
        let hands = |at: usize| declared.get(at).is_some_and(|to| matches!(self.types.parts(*to), Some((Head::Ref, parts)) if matches!(self.types.parts(parts[0]), Some((Head::Param(_), _)))) && matches!(self.kind(takes[at]), K::RefStr | K::RefAscii));
        // It gets a kept function and only calls it.
        let lends = |at: usize| declared.get(at).is_some_and(|to| matches!(self.types.parts(*to), Some((Head::Fn { owned: false, .. }, _)))) && self.owned_fn(takes[at]);
        if !(0..takes.len()).any(|at| hands(at) || lends(at)) {
            return None;
        }
        let changes = |ty: Ty| matches!(self.types.parts(ty), Some((Head::Fn { mutable: true, .. }, _)));
        let params: Vec<String> = takes.iter().enumerate().map(|(at, ty)| format!("{}__a{at}: {}", if lends(at) && changes(*ty) { "mut " } else { "" }, self.types.rust_type(*ty))).collect();
        let given: Vec<String> = takes
            .iter()
            .enumerate()
            .map(|(at, ty)| match self.kind(*ty) {
                _ if lends(at) => format!("{}*__a{at}", if changes(*ty) { "&mut " } else { "&" }),
                K::RefStr if hands(at) => format!("&__a{at}.to_string()"),
                K::RefAscii if hands(at) => format!("&CAscii(__a{at}.0.to_vec())"),
                _ => format!("__a{at}"),
            })
            .collect();
        Some(format!("|{}| {}({})", params.join(", "), fn_name(name), given.join(", ")))
    }

    /// A closure that gives a borrow of its argument (`fn(x) => x.name`). Rust learns that only from the place that asks for the
    /// function, so the closure goes through a function that says it.
    fn lending(&self, value: &Expr, closure: String) -> String {
        let Some((Head::Fn { mutable: false, .. }, mut parts)) = self.types.parts(value.ty) else { return closure };
        let gives = parts.pop().expect("a function type has a result");
        let count = |ty: Ty| self.types.borrow_count(ty, &mut Vec::new());
        let mut open = Vec::new();
        parts.iter().chain([&gives]).for_each(|ty| self.params_of(*ty, &mut open));
        if count(gives) == 0 || parts.iter().map(|part| count(*part)).sum::<usize>() != 1 || !open.is_empty() {
            return closure;
        }
        let takes: Vec<String> = parts.iter().map(|part| self.types.rust_type(*part)).collect();
        format!("{{ fn __lends<F: Fn({}) -> {}>(f: F) -> F {{ f }} __lends({closure}) }}", takes.join(", "), self.types.rust_type(gives))
    }

    /// The type arguments of the function that is written, which this type names.
    fn params_of(&self, ty: Ty, out: &mut Vec<usize>) {
        match self.types.parts(ty) {
            Some((Head::Param(id), _)) if !self.types.filled.borrow().contains_key(&id) => out.push(id),
            Some((_, parts)) => parts.iter().for_each(|part| self.params_of(*part, out)),
            None => {}
        }
    }

    /// A function value given to a Rust method that takes any closure, such as `map`.
    fn callable(&self, value: &Expr) -> String {
        match &value.kind {
            ExprKind::Lambda { .. } => self.closure(value),
            ExprKind::FnName(name) => self.text_for_param(name, value.ty).unwrap_or_else(|| fn_name(name)),
            // A function that goes to another thread: the closure takes it along.
            _ if matches!(self.types.parts(value.ty), Some((Head::Fn { sent: true, .. }, _))) => self.taking(value),
            _ if matches!(self.types.parts(value.ty), Some((Head::Fn { mutable: true, .. }, _))) => {
                format!("&mut *{}", self.expr(value))
            }
            // Rust calls no `Rc`, so it gets the function inside.
            _ if self.owned_fn(value.ty) => match &value.kind {
                ExprKind::Name(_) | ExprKind::Field(..) => format!("&*{}", self.expr(value)),
                _ => self.taking(value),
            },
            _ => self.expr(value),
        }
    }

    /// A kept function as a closure that takes it along.
    fn taking(&self, value: &Expr) -> String {
        let count = self.types.parts(value.ty).map_or(0, |(_, parts)| parts.len() - 1);
        let names: Vec<String> = (0..count).map(|at| format!("__a{at}")).collect();
        let change = if self.owned_wrap(value.ty) == "Box::new" { "mut " } else { "" };
        format!("{{ let {change}__taken = {}; move |{names}| __taken({names}) }}", self.expr(value), names = names.join(", "))
    }

    /// A function value given to a Rust method that hands it borrows (`filter`, `find`, `sort_by`). Each borrow
    /// `__a0`, `__a1` becomes the argument the C* function takes: a copy, an `&str`, or the borrow itself.
    /// Rust hands a borrow of `item`.
    fn adapted(&self, value: &Expr, item: Ty) -> String {
        self.adapted_over(value, item, false)
    }

    /// `adapted` over the items of a list that is walked as a borrow (`loop_item`).
    fn adapted_loop(&self, value: &Expr, target: &Expr) -> String {
        let (item, over) = self.loop_item(target);
        self.adapted_over(value, item, over)
    }

    fn adapted_over(&self, value: &Expr, item: Ty, over: bool) -> String {
        let params = match self.types.parts(value.ty) {
            Some((_, mut parts)) => {
                parts.pop();
                parts
            }
            None => Vec::new(),
        };
        let names: Vec<String> = (0..params.len()).map(|index| format!("__a{index}")).collect();
        let opened: Vec<String> = params.iter().zip(&names).map(|(param, name)| self.opened_over(name, *param, item, over)).collect();
        match &value.kind {
            ExprKind::Lambda { params: lambda_params, body, .. } => {
                let lets: Vec<String> = lambda_params
                    .iter()
                    .zip(&opened)
                    .map(|(param, text)| format!("let {} = {text};", var_name(&param.name)))
                    .collect();
                self.with_list(value, format!("|{}| {{ {} {} }}", names.join(", "), lets.join(" "), self.block(body)))
            }
            // A call that makes the function runs once, not once for each item.
            ExprKind::Call { .. } | ExprKind::CallValue { .. } | ExprKind::Method { .. } => {
                format!("{{ let mut __made = {}; move |{}| __made({}) }}", self.callable(value), names.join(", "), opened.join(", "))
            }
            _ => format!("|{}| ({})({})", names.join(", "), self.callable(value), opened.join(", ")),
        }
    }

    /// A borrow of `item` from Rust, made into an argument of type `param`: an `&str` for text, a copy of an
    /// item that can be copied, or else the borrow itself.
    fn opened(&self, name: &str, param: Ty, item: Ty) -> String {
        self.opened_over(name, param, item, false)
    }

    /// `over`: the Rust items are borrows of `item` (a list that is walked as a borrow), so Rust hands `&&item`.
    fn opened_over(&self, name: &str, param: Ty, item: Ty, over: bool) -> String {
        let is_ref = |ty: Ty| matches!(self.types.parts(ty), Some((Head::Ref | Head::RefMut, _)));
        if self.kind(param) == K::RefStr {
            format!("{name}.ctext()")
        } else if matches!(self.prim(item), Prim::Str | Prim::Ascii) && self.types.lent_kind(param).is_some() {
            // `fn(&T)` on a list of texts: the function takes a `&str`.
            if self.prim(item) == Prim::Str { format!("{name}.ctext()") } else { format!("{name}.r()") }
        } else if is_ref(param) && over {
            // Lent again, because the item may be a `&mut T`, which cannot be copied out.
            format!("&**{name}")
        } else if is_ref(param) && !is_ref(item) {
            // The function takes the borrow and Rust hands a borrow of the item: pass it on.
            name.to_string()
        } else if over && self.types.copyable(item) {
            format!("**{name}")
        } else if self.types.copyable(item) {
            format!("*{name}")
        } else {
            name.to_string()
        }
    }

    /// The type inside a lazy list, an `Option`, or a list.
    fn inner(&self, ty: Ty) -> Ty {
        self.types.parts(self.peel(ty).0).and_then(|(_, parts)| parts.first().copied()).unwrap_or(ty)
    }

    /// The call of a method that std declares in a block. The checker chose the line, `key`.
    fn line_call(&self, key: &str, target: &Expr, args: &[Arg]) -> String {
        let text = if crate::native::has(key.split('#').next().unwrap_or(key)) { self.block_call(key, target, args) } else { self.block_body_call(key, target, args) };
        text.unwrap_or_else(|| unreachable!("the checker allows only calls that fit, and this is `{key}`"))
    }

    /// The call of a function with a body that std wrote in a block (`Option<T> { pub fn map<U>(self, ..) => .. }`): the
    /// function `Option.map` with the receiver as its first argument. `None` when std has no such function.
    fn block_body_call(&self, key: &str, target: &Expr, args: &[Arg]) -> Option<String> {
        let types = self.params.get(key)?;
        if types.len() != args.len() + 1 {
            return None;
        }
        let borrowed = self.peel(target.ty).1;
        let rest: Vec<String> = args.iter().zip(&types[1..]).map(|(arg, ty)| self.passed(&arg.value, *ty)).collect();
        Some(match self.types.parts(types[0]) {
            // `&mut self`: the other arguments are worked out first, so they may use the place.
            Some((Head::RefMut, _)) => {
                let place = self.place_text(target);
                let first = if borrowed { format!("&mut *{place}") } else { format!("&mut {place}") };
                let lets: Vec<String> = rest.iter().enumerate().map(|(at, text)| kept_first(at, text)).collect();
                let names: Vec<String> = (0..rest.len()).map(|at| format!(", __h{at}")).collect();
                format!("{{ {} {}({first}{}) }}", lets.join(" "), fn_name(key), names.concat())
            }
            Some((Head::Ref, _)) => {
                let first = if borrowed { self.expr(target) } else { format!("&{}", self.expr(target)) };
                format!("{}({})", fn_name(key), [vec![first], rest].concat().join(", "))
            }
            // `self`: a borrow of a value that can be copied gives the copy.
            _ => {
                let first = if borrowed { format!("*{}", self.expr(target)) } else { self.expr(target) };
                format!("{}({})", fn_name(key), [vec![first], rest].concat().join(", "))
            }
        })
    }

    /// The Rust of a call of a `native fn` that std declares in a block (`src/std/core_blocks.cst`): the row in `src/native.rs`,
    /// with the receiver and the arguments put in. `None` when std has no such method with this many arguments. In a row:
    /// - `v_self` is the value, `v_place` the place that changes, `v_mut` an `&mut` of that place;
    /// - `v_name` is the argument `name`. `a_name` is the same for a function that Rust hands a borrow of an item: the
    ///   function of C* gets a copy of what can be copied, an `&str` for text, else the borrow;
    /// - `look!(x)` turns the borrow `x` of an item into that same form, and `look2!(x)` does it for the second type
    ///   argument (the error of a `Result`);
    /// - `t_T` is the Rust type of the items.
    /// `items` are the type arguments of the receiver: the item of a list, or what an `Option` or a `Result` holds.
    /// A function that gives a key of an item of the loop `target`. The key may borrow from the item, so the item is handed on as it is, not
    /// borrowed again.
    /// `own` is what makes the key a value of its own, or empty.
    fn key_function(&self, value: &Expr, target: &Expr, own: &str) -> String {
        // Rust hands a borrow of what the loop gives, and a list gives borrows already.
        let item = self.loop_item(target).0;
        let open = if self.types.copyable(item) || !matches!(self.types.parts(target.ty), Some((Head::Iter, _))) { "*__a0" } else { "__a0" };
        match &value.kind {
            ExprKind::Lambda { params, body, .. } => {
                let body = if own.is_empty() { self.block(body) } else { format!("(|| {})(){own}", self.block(body)) };
                self.with_list(value, format!("|__a0| {{ let {} = {open}; {body} }}", var_name(&params[0].name)))
            }
            _ => format!("|__a0| ({})({open}){own}", self.callable(value)),
        }
    }

    fn block_call(&self, version: &str, target: &Expr, args: &[Arg]) -> Option<String> {
        self.block_line(version, target, args).map(|text| self.stopped(version, text))
    }

    fn block_line(&self, version: &str, target: &Expr, args: &[Arg]) -> Option<String> {
        let typed = self.written.take();
        let by_position = self.by_position.take();
        let key = version.split('#').next().unwrap_or(version);
        let block = self.peel(self.params.get(version)?[0]).0;
        let inner = self.peel(target.ty).0;
        let mut items = self.types.parts(inner).map(|(_, parts)| parts).unwrap_or_default();
        // The row of `src/native.rs` can be for this line alone (`$Iter.max<Integer>`, `[.get<Span>`), or for the number of its arguments.
        let (mut labels, mut number, mut better) = (vec![format!("/{}", args.len())], false, None);
        let loops = matches!(self.types.parts(block), Some((Head::Iter, _)));
        if loops {
            // A second row of a line, for a loop that can be walked from the back, or that knows its length too.
            let (back, exact, _) = self.types.walks_back(target);
            let places = key.strip_prefix("$Iter.").is_some_and(|name| self.types.through_places(name, target));
            better = [(exact, "~exact"), (back, "~back")].into_iter().find_map(|(can, mark)| crate::native::body(&format!("{key}{mark}")).filter(|_| can));
            if places {
                better = crate::native::body(&format!("{key}~place"));
            }
            let of = self.types.parts(block).map(|(_, parts)| parts[0]).expect("a loop");
            let (item, _) = self.loop_item(target);
            let borrowed = matches!(self.types.parts(inner), Some((Head::Vec | Head::Array(_) | Head::Slice, _)));
            labels.push(format!("<{}>", self.types.line_label(of)));
            number = self.types.reads_number(of);
            if number {
                items = vec![self.peel(item).0];
            } else if matches!(self.types.parts(of), Some((Head::Param(_), _))) {
                items = vec![match (self.kind(inner), self.types.parts(inner)) {
                    (K::Str | K::RefStr, _) => Ty::Prim(Prim::Char),
                    (K::Ascii | K::RefAscii, _) => Ty::Prim(Prim::Achar),
                    (_, Some((Head::Param(id), _))) => self.types.params[id].iter_item?,
                    // The items of a list are borrows of its element, which `adapted_loop` knows.
                    (_, parts) => parts?.1[0],
                }];
            } else {
                let mut known: Vec<(usize, Ty)> = self.types.item_shape(of, item, borrowed)?.into_iter().collect();
                known.sort_by_key(|(id, _)| *id);
                items = known.into_iter().map(|(_, ty)| ty).collect();
            }
        } else if let Some(whole) = self.whole_number(inner) {
            labels.push(if whole { "<Integer>" } else { "<Float>" }.to_string());
            items = vec![target.ty];
        } else {
            if self.params[version][1..].iter().any(|ty| self.types.takes_range(*ty)) {
                labels.push("<Span>".to_string());
            }
            // `[i32]` and `Vec<i32>`: the row says the items.
            let of = match self.types.parts(block) {
                Some((Head::Vec | Head::Slice, parts)) => parts[0],
                _ => block,
            };
            labels.push(format!("<{}>", self.types.line_label(of)));
        }
        // The row by position (`$Iter.map~at`), and the one for items that can be a key (`[.unique~key`).
        if by_position {
            better = crate::native::body(&format!("{key}~at"));
        } else if !loops && items.first().is_some_and(|item| self.types.has(self.peel(*item).0, Ask::Key)) {
            better = crate::native::body(&format!("{key}~key"));
        }
        let body = better.or_else(|| labels.iter().find_map(|label| crate::native::body(&format!("{key}{label}")))).or_else(|| crate::native::body(key))?;
        let declared: Vec<&(String, Option<Expr>)> = self.defaults.get(version)?.iter().filter(|(name, _)| name != "self").collect();
        let names: Vec<&str> = declared.iter().map(|(name, _)| name.as_str()).collect();
        // Each argument of the line: by position, by name, or the default that the line gives.
        let by_position = args.iter().take_while(|arg| arg.name.is_none()).count();
        if by_position > names.len() || args.iter().any(|arg| arg.name.as_deref().is_some_and(|name| !names.contains(&name))) {
            return None;
        }
        let mut values: Vec<&Expr> = Vec::new();
        for (at, (name, default)) in declared.iter().enumerate() {
            let given = if at < by_position { Some(&args[at].value) } else { args.iter().find(|arg| arg.name.as_deref() == Some(name.as_str())).map(|arg| &arg.value) };
            values.push(given.or(default.as_ref())?);
        }
        let mut with: Vec<(String, String)> = Vec::new();
        if body.contains("v_place") {
            with.push(("v_place".to_string(), self.place_text(target)));
        }
        if body.contains("v_mut") {
            // Also when the list is itself behind an `&mut`.
            let place = self.place_text(target);
            with.push(("v_mut".to_string(), if self.peel(target.ty).1 { format!("&mut *{place}") } else { format!("&mut {place}") }));
        }
        // The Rust loop over the value: a list, text, a range or a lazy list.
        for word in ["v_it", "v_back", "v_again", "v_held"] {
            if body.contains(word) {
                let it = self.iter_text(target);
                let it = if word == "v_again" && !self.types.starts_again(target) { format!("cagain({it})") } else { it };
                with.push((word.to_string(), if number { self.read_items(target, &it) } else { it }));
            }
        }
        for word in ["v_kept", "v_peek"] {
            if body.contains(word) {
                let kept = matches!(target.kind, ExprKind::Name(_) | ExprKind::Field(..) | ExprKind::Dot(..) | ExprKind::Index(..) | ExprKind::IndexMany(..) | ExprKind::Unary(UnOp::Deref, _));
                with.push((word.to_string(), if kept { self.place_text(target) } else { self.iter_text(target) }));
            }
        }
        if body.contains("v_self") {
            with.push(("v_self".to_string(), self.expr(target)));
        }
        if body.contains("own_self") {
            with.push(("own_self".to_string(), self.own_items(target)));
        }
        if let Some(typed) = typed.filter(|_| body.contains("t_U")) {
            with.push(("t_U".to_string(), self.types.rust_type(typed)));
        }
        if body.contains("t_T") {
            with.push(("t_T".to_string(), self.types.rust_type(items[0])));
        }
        // A function type that the line writes is a function the method calls; a `T` that is a function is a value.
        if body.contains("at_it") {
            with.push(("at_it".to_string(), self.position_text(target)));
        }
        let written = self.params.get(version);
        for (at, (name, value)) in names.iter().zip(values.iter().copied()).enumerate() {
            let called = written.and_then(|types| types.get(at + 1)).is_none_or(|ty| matches!(self.types.parts(*ty), Some((Head::Fn { .. }, _))));
            let function = called && (matches!(self.types.parts(value.ty), Some((Head::Fn { .. }, _))) || matches!(value.kind, ExprKind::Lambda { .. } | ExprKind::FnName(_)));
            if body.contains(&format!("apply!({name},")) {
                continue;
            }
            // What this function gives, as a Rust loop.
            if body.contains(&format!("l_{name}")) && matches!(self.types.parts(value.ty), Some((Head::Fn { .. }, _))) {
                let gives = self.types.parts(value.ty).and_then(|(_, parts)| parts.last().copied()).expect("a function has a result");
                let (inside, lent) = self.peel(gives);
                let text = match self.types.parts(inside) {
                    Some((Head::Range | Head::RangeFrom, _)) => "|__l| __l.c_iter()",
                    Some((_, parts)) if lent && self.kind(parts[0]) == K::Str => "|__l| __l.iter().map(|item| item.as_str())",
                    _ => "|__l| __l",
                };
                with.push((format!("l_{name}"), text.to_string()));
            }
            // `other: impl $Iter<U>`: the Rust loop over the argument.
            if written.and_then(|types| types.get(at + 1)).is_some_and(|ty| matches!(self.types.parts(*ty), Some((Head::Iter, _)))) {
                let it = self.iter_text(value);
                let asked = written.and_then(|types| self.types.parts(types[at + 1])).map(|(_, parts)| parts[0]).expect("a loop");
                with.push((format!("v_{name}"), if self.types.reads_number(asked) { self.read_items(value, &it) } else { it }));
            } else if body.contains(&format!("own_{name}")) {
                with.push((format!("own_{name}"), self.own_items(value)));
            } else if body.contains(&format!("kept_{name}")) {
                // The Rust keeps the function.
                with.push((format!("kept_{name}"), format!("Box::new({})", self.typed_callable(value))));
            } else if body.contains(&format!("typed_{name}")) {
                // The function with the types of its arguments.
                with.push((format!("typed_{name}"), self.typed_callable(value)));
            } else if body.contains(&format!("owned_{name}")) {
                // A key function whose key becomes a value of its own (`$Own<K>`).
                let gives = self.types.parts(value.ty).and_then(|(_, parts)| parts.last().copied());
                let own = match gives.map(|ty| (self.kind(self.peel(ty).0), self.peel(ty).1)) {
                    Some((K::RefStr, _) | (K::Str, true)) => ".to_string()",
                    Some((_, true)) => ".clone()",
                    _ => "",
                };
                with.push((format!("owned_{name}"), self.key_function(value, target, own)));
            } else if body.contains(&format!("k_{name}")) {
                with.push((format!("k_{name}"), self.key_function(value, target, "")));
            } else if body.contains(&format!("a_{name}")) {
                with.push((format!("a_{name}"), if loops { self.adapted_loop(value, target) } else { self.adapted(value, items[0]) }));
            } else if function {
                with.push((format!("v_{name}"), self.callable(value)));
            } else {
                with.push((format!("v_{name}"), self.expr(value)));
            }
        }
        // `zero!(v_b)` only says that the line divides by this argument.
        let body = match body.split_once("zero!(").and_then(|(before, rest)| rest.split_once(')').map(|(name, after)| format!("{before}{name}{after}"))) {
            Some(plain) => std::borrow::Cow::Owned(plain),
            None => std::borrow::Cow::Borrowed(body),
        };
        let body = body.as_ref();
        let mut runs = Vec::new();
        for (index, (word, value)) in std::iter::once(("v_self".to_string(), target)).chain(names.iter().map(|name| format!("v_{name}")).zip(values.iter().copied())).enumerate() {
            let which = with.iter().position(|(other, _)| *other == word);
            if let (Some(which), Some(place), false) = (which, word_at(body, &word), crate::checker::still(value) || matches!(value.kind, ExprKind::Lambda { .. } | ExprKind::FnName(_))) {
                runs.push((index, place, which));
            }
        }
        let ordered = in_call_order(body, &mut with, runs);
        let mut text = fill_body(body, &with);
        if let Some((given, held)) = ordered {
            text = format!("(match ({given},) {{ ({held},) => {text} }})");
        }
        // `apply!(key, __a)` calls the function that was given on `__a`, a borrow of an item. A lambda is written out
        // there, so what it gives may borrow from the item; a Rust closure cannot always say that.
        for (name, value) in names.iter().zip(&values) {
            let word = format!("apply!({name}, ");
            if !body.contains(&word) {
                continue;
            }
            while let Some(start) = text.find(&word) {
                let end = start + text[start..].find(')')?;
                let item = text[start + word.len()..end].to_string();
                text.replace_range(start..=end, &self.applied(value, &item, items[0]));
            }
            text = self.with_captures(value, text);
        }
        // `own!(x)`: the item as a value of its own (`$Own<T>` in the line). `rust!(CScan.of)`: a function of std. `trait!(Zero)`: a trait of std.
        for word in ["own!(", "rust!(", "trait!("] {
            while let Some(at) = text.find(word) {
                let end = at + text[at..].find(')')?;
                let name = text[at + word.len()..end].to_string();
                let new = match word {
                    "own!(" => self.own_item(target, &name),
                    "rust!(" => fn_name(&crate::own::std_fn(&name)),
                    _ => trait_name(&name),
                };
                text.replace_range(at..=end, &new);
            }
        }
        for (word, item) in [("look!(", items.first()), ("look2!(", items.get(1))] {
            while let Some(at) = text.find(word) {
                let end = at + text[at..].find(')')?;
                let name = &text[at + word.len()..end];
                let looked = match self.kind(*item?) {
                    K::Str => format!("{name}.as_str()"),
                    _ if self.types.copyable(*item?) => format!("*{name}"),
                    _ => name.to_string(),
                };
                text.replace_range(at..=end, &looked);
            }
        }
        Some(text)
    }

    /// Is this a whole number (`Some(true)`) or a decimal (`Some(false)`), also as a `T impl Integer` or `T impl Float`?
    fn whole_number(&self, ty: Ty) -> Option<bool> {
        match self.kind(ty) {
            K::Int => Some(true),
            K::Float => Some(false),
            K::Con(Head::Param(id)) if self.types.params[id].int => Some(true),
            K::Con(Head::Param(id)) if self.types.params[id].float => Some(false),
            _ => None,
        }
    }

    /// The lazy list that a variable gets: with its positions when something asks for them.
    fn kept_text(&self, value: &Expr, kept: Option<&crate::ast::KeptLoop>) -> String {
        match (kept.is_some_and(|kept| kept.walked.get()), &value.kind) {
            (true, ExprKind::Name(_)) | (false, _) => self.expr(value),
            (true, _) => format!("{}.walk()", self.position_text(value)),
        }
    }

    /// The items of `target` by position (`CAt`), for what `Types::by_position` allows.
    fn position_text(&self, target: &Expr) -> String {
        match (&target.kind, self.types.parts(self.peel(target.ty).0)) {
            (ExprKind::Range { from, to, inclusive, after }, Some((_, parts))) => {
                let more = |more: bool| if more { " + 1" } else { "" };
                let (from, to, later, more) = (self.expr(from), self.expr(to), more(*after), more(*inclusive));
                format!("cat_range(({from}) as i128{later}, ({to}) as i128{more}, |__m| __m as {})", self.types.rust_type(parts[0]))
            }
            (ExprKind::RangeIter(range), _) => format!("({}).places()", self.expr(range)),
            (ExprKind::Name(_), Some((Head::Iter, _))) => format!("({}).places()", self.expr(target)),
            (ExprKind::Method { target: inner, args, .. }, Some((Head::Iter, _))) => {
                self.by_position.set(true);
                self.line_call(target.line_key.as_ref().expect("a line of std"), inner, args)
            }
            _ => {
                let list = format!("cat_list(&({})[..])", self.expr(target));
                if self.kind(self.inner(target.ty)) == K::Str { format!("{list}.map(|item| item.as_str())") } else { list }
            }
        }
    }

    /// The item that a loop over `target` gives, and whether Rust gives it as a borrow of the list's item.
    /// Are the items of this lazy list borrowed numbers (`&i32`)? Then `sum`, `product`, `max` and `min` read them.
    fn borrowed_numbers(&self, target: &Expr) -> bool {
        let (item, borrowed) = self.loop_item(target);
        borrowed && matches!(self.kind(self.peel(item).0), K::Int | K::Float | K::Bool)
    }

    /// The text of the items, with `.copied()` when they are borrowed numbers.
    fn read_items(&self, target: &Expr, text: &str) -> String {
        if self.borrowed_numbers(target) { format!("{text}.copied()") } else { text.to_string() }
    }

    /// The Rust loop that gives the items of a list as values of their own: a borrowed list keeps its items, so they are copied.
    fn own_items(&self, list: &Expr) -> String {
        let (inner, borrowed) = self.peel(list.ty);
        let text = self.expr(list);
        if borrowed || matches!(self.types.parts(inner), Some((Head::Slice, _))) {
            format!("({text}).iter().{}()", if self.types.copyable(self.inner(inner)) { "copied" } else { "cloned" })
        } else {
            format!("({text}).into_iter()")
        }
    }

    /// The item `x` of a loop as a value of its own: text is copied out, and what is behind a borrow is cloned.
    fn own_item(&self, target: &Expr, x: &str) -> String {
        let (item, borrowed) = self.loop_item(target);
        let (inner, through) = self.peel(item);
        match self.kind(inner) {
            K::RefStr => format!("{x}.to_string()"),
            K::Str if borrowed || through => format!("{x}.to_string()"),
            // An item with no `clone` stays a borrow (`group.by_key`).
            _ if !self.types.has(inner, Ask::Clone) => x.to_string(),
            _ if through || borrowed => {
                // `&&T`: the value behind every `&`. The type of a lazy list's item has them all already.
                let lazy = matches!(self.types.parts(target.ty), Some((Head::Iter, _)));
                let (mut levels, mut at) = (usize::from(borrowed && !lazy), item);
                while let Some((Head::Ref | Head::RefMut, parts)) = self.types.parts(at) {
                    levels += 1;
                    at = parts[0];
                }
                let stars = "*".repeat(levels);
                if self.types.copyable(inner) { format!("{stars}{x}") } else if levels > 1 { format!("({}{x}).clone()", &stars[1..]) } else { format!("{x}.clone()") }
            }
            _ => x.to_string(),
        }
    }

    fn loop_item(&self, target: &Expr) -> (Ty, bool) {
        if let Some((Head::Iter, parts)) = self.types.parts(target.ty) {
            return (parts[0], self.peel(parts[0]).1);
        }
        let (inner, _) = self.peel(target.ty);
        match self.kind(inner) {
            K::Str | K::RefStr => return (Ty::Prim(Prim::Char), false),
            K::Ascii | K::RefAscii => return (Ty::Prim(Prim::Achar), false),
            _ => {}
        }
        let elem = self.types.parts(inner).map_or(inner, |(_, parts)| parts[0]);
        match self.kind(elem) {
            K::Str => (Ty::Prim(Prim::RefStr), false),
            _ => (elem, true),
        }
    }

    /// A lazy list, or a list that a lazy method reads, as a Rust iterator.
    fn iter_text(&self, expr: &Expr) -> String {
        if let ExprKind::Range { .. } | ExprKind::OpenRange { .. } = &expr.kind {
            return self.expr(expr);
        }
        if let (Some((Head::Iter, _)), ExprKind::Method { target, args, .. }, Some(key)) = (self.types.parts(expr.ty), &expr.kind, &expr.line_key) {
            return self.line_call(key, target, args);
        }
        let text = self.expr(expr);
        match self.kind(self.peel(expr.ty).0) {
            K::Str | K::RefStr => return format!("({text}).chars()"),
            K::Ascii | K::RefAscii => return format!("({text}).letters()"),
            _ => {}
        }
        let elem = match self.types.parts(self.peel(expr.ty).0) {
            // A kept lazy list is its own iterator (LB4a).
            Some((Head::Iter, _)) => return text,
            Some((_, parts)) => parts[0],
            None => return text,
        };
        if self.kind(elem) == K::Str {
            format!("({text}).iter().map(|item| item.as_str())")
        } else {
            format!("({text}).iter()")
        }
    }

    /// `target.name(args)` on a list.
    /// When `opens` is set, the result is opened afterwards, so `expr.ty` is the type inside the `Option`.
    fn method(&self, expr: &Expr, target: &Expr, name: &str, args: &[Arg], opens: bool) -> String {
        if matches!(self.types.parts(expr.ty), Some((Head::Iter, _))) && !opens {
            return self.iter_text(expr);
        }
        // The good value of a union, or nothing.
        if name == "#good" {
            return format!("CUnwrap::c_opt({})", self.expr(target));
        }
        if let Some(key) = &expr.line_key {
            return self.line_call(key, target, args);
        }
        if name == "clone" {
            let base = self.expr(target);
            return match self.kind(target.ty) {
                K::RefStr => format!("{base}.to_string()"),
                K::RefAscii => format!("CAscii({base}.0.to_vec())"),
                _ if matches!(self.types.parts(self.peel(target.ty).0), Some((Head::Slice, _))) => format!("({base}).to_vec()"),
                _ => format!("{base}.clone()"),
            };
        }
        unreachable!("the checker allows only these methods, and this is `{name}`")
    }

    fn binary(&self, op: BinOp, left: &Expr, right: &Expr, result: Prim) -> String {
        // Both sides have the same type, so the left one says if this is a whole-number division.
        let operand = self.prim(self.value_ty(left.ty));
        // Two lazy lists compare item by item.
        if matches!(self.types.parts(left.ty), Some((Head::Iter, _))) {
            let how = match op {
                BinOp::Lt => "lt",
                BinOp::Le => "le",
                BinOp::Gt => "gt",
                BinOp::Ge => "ge",
                _ => "eq",
            };
            let compare = format!("{}.{how}({})", self.iter_text(left), self.iter_text(right));
            return if op == BinOp::Ne { format!("(!{compare})") } else { compare };
        }
        // Texts are compared as `&str`, whether each side is a `String` or an `&str`.
        if matches!(operand, Prim::Str | Prim::RefStr) {
            // An item of a list of borrowed texts is a borrow of a borrow in a lambda, and `cs` goes through all of them.
            let text = |side: &Expr| match self.types.parts(side.ty) {
                Some((Head::Ref | Head::RefMut, parts)) if self.kind(parts[0]) != K::Str => format!("cs(&{})", self.expr(side)),
                _ => format!("(&*{})", self.expr(side)),
            };
            return format!("({} {} {})", text(left), symbol(op), text(right));
        }
        // Ascii texts in the same way, as `CARef`.
        if matches!(operand, Prim::Ascii | Prim::RefAscii) {
            return format!("(({}).r() {} ({}).r())", self.expr(left), symbol(op), self.expr(right));
        }
        // `3 + todo!()`: Rust needs the type of a side that never gives a value.
        let side = |side: &Expr, other: &Expr| {
            let text = self.value_text(side);
            match self.kind(side.ty) {
                K::Never if self.kind(other.ty) != K::Never => format!("{{ let __never: {} = {text}; __never }}", self.types.rust_type(self.value_ty(other.ty))),
                _ => text,
            }
        };
        let (left, right) = (side(left, right), side(right, left));
        if matches!(operand, Prim::Achar | Prim::Char) && op == BinOp::Sub {
            return format!("(({left}) as i32 - ({right}) as i32)");
        }
        self.binary_text(op, &left, &right, if matches!(op, BinOp::Div | BinOp::Rem) { operand } else { result })
    }

    fn binary_text(&self, op: BinOp, left: &str, right: &str, operand: Prim) -> String {
        match op {
            BinOp::Div if operand.is_int() => format!("CArith::cdiv({left}, {right})"),
            BinOp::Rem if operand.is_int() => format!("CArith::crem({left}, {right})"),
            _ => format!("({left} {} {right})", symbol(op)),
        }
    }

    /// `{}`, or `{:?}` for decimals, so that `5.0` is shown as `5.0`.
    /// Every value is shown with `{}`. A decimal without a fraction shows as a whole number, as in Rust (section 10).
    fn placeholder(&self, _expr: &Expr) -> &'static str {
        "{}"
    }

    /// A text that is written in the program is shown as it is, without making a `String`.
    fn show(&self, expr: &Expr) -> String {
        match &expr.kind {
            ExprKind::Str(text) => format!("{text:?}"),
            _ if self.is_plain(expr.ty) => self.expr(expr),
            _ => format!("cshow(&{})", self.expr(expr)),
        }
    }

    /// A number, letter, `bool` or text: Rust can show it with `{}`.
    fn is_plain(&self, ty: Ty) -> bool {
        match self.types.resolved(ty) {
            Ty::Prim(Prim::Ordering) => false,
            Ty::Prim(_) | Ty::Var(_) | Ty::Never => true,
            Ty::Con(_) => false,
        }
    }

    /// Does this pattern need a guard or `let`s (a text pattern somewhere in it)?
    fn guarded(&self, pat: &Pattern) -> bool {
        let inside = |part: &Pattern| part.needs_slot(&self.types) || self.guarded(part);
        match &pat.kind {
            PatKind::Lit(value) => matches!(value.kind, ExprKind::Str(_) | ExprKind::AsciiStr(_)),
            PatKind::FStr { .. } | PatKind::Same(_) | PatKind::Equal(..) | PatKind::Down { .. } => true,
            PatKind::Some(inner) | PatKind::Ok(inner) | PatKind::Err(inner) => inside(inner),
            // The sides of `a | b` stand where it stands itself.
            PatKind::Or(alts) => alts.iter().any(|alt| self.guarded(alt)),
            PatKind::Tuple(items) | PatKind::List { items, .. } | PatKind::Case { items, .. } => items.iter().any(inside),
            _ => false,
        }
    }

    /// The names a pattern gives, in the order they appear.
    fn pattern_names(pat: &Pattern, out: &mut Vec<(String, bool)>) {
        match &pat.kind {
            PatKind::Bind { name, mutable, .. } | PatKind::Down { name, mutable, .. } => out.push((name.clone(), *mutable)),
            PatKind::Rest(Some(name)) => out.push((name.clone(), false)),
            PatKind::FStr { parts, .. } => out.extend(parts.iter().filter(|part| !part.compare).map(|part| (part.name.clone(), false))),
            PatKind::Some(inner) | PatKind::Ok(inner) | PatKind::Err(inner) => Self::pattern_names(inner, out),
            PatKind::Tuple(items) | PatKind::List { items, .. } | PatKind::Case { items, .. } => items.iter().for_each(|item| Self::pattern_names(item, out)),
            PatKind::Or(alts) => Self::pattern_names(&alts[0], out),
            _ => {}
        }
    }

    /// Is this a text pattern, or `a | b` of text patterns? They share one name and one guard.
    fn text_pattern(pat: &Pattern) -> bool {
        match &pat.kind {
            PatKind::Lit(value) => matches!(value.kind, ExprKind::Str(_) | ExprKind::AsciiStr(_)),
            PatKind::FStr { .. } => true,
            PatKind::Or(alts) => alts.iter().all(Self::text_pattern),
            _ => false,
        }
    }

    /// A text pattern at a value of type `ty`: a name, a guard that compares `&str`s, and `let`s for its parts.
    fn text_slot(&self, pat: &Pattern, ty: Ty, conds: &mut Vec<String>) -> String {
        let id = self.temps.get();
        self.temps.set(id + 1);
        let name = format!("__m{id}");
        let (inner, _) = self.peel(ty);
        let ascii = matches!(self.kind(inner), K::Ascii | K::RefAscii);
        let borrowed = matches!(self.kind(ty), K::RefStr | K::RefAscii) || self.peel(ty).1;
        let text = if ascii { format!("{name}.s()") } else { format!("cs({name})") };
        let alts: Vec<&Pattern> = match &pat.kind {
            PatKind::Or(alts) => alts.iter().collect(),
            _ => vec![pat],
        };
        let mut names: Vec<String> = Vec::new();
        let mut found = Vec::new();
        Self::pattern_names(alts[0], &mut found);
        names.extend(found.into_iter().map(|(name, _)| name));
        names.sort();
        let matchers: Vec<String> = alts
            .iter()
            .map(|alt| match &alt.kind {
                PatKind::FStr { texts, parts, .. } => {
                    let fixed: Vec<String> = texts.iter().map(|text| format!("{text:?}")).collect();
                    let values: Vec<String> = names
                        .iter()
                        .map(|wanted| {
                            let at = parts.iter().position(|part| part.name == *wanted).expect("the same names");
                            match &parts[at].ty {
                                None if ascii => format!("CARef(__p[{at}].as_bytes())"),
                                None => format!("__p[{at}]"),
                                Some(ty) => format!("cparse::<{ty}>(__p[{at}]).ok()?"),
                            }
                        })
                        .collect();
                    // A part with a plain name must be the text of that variable.
                    let same: Vec<String> = parts
                        .iter()
                        .enumerate()
                        .filter(|(_, part)| part.compare)
                        .map(|(at, part)| if ascii {
                            format!("__p[{at}] == ({}).s()", var_name(&part.name))
                        } else {
                            format!("__p[{at}] == cs(&{})", var_name(&part.name))
                        })
                        .collect();
                    let check = if same.is_empty() { String::new() } else { format!("if !({}) {{ return None; }} ", same.join(" && ")) };
                    format!(
                        "cfmatch({text}, &[{}]).and_then(|__p| {{ {check}Some(({})) }})",
                        fixed.join(", "),
                        values.iter().map(|v| format!("{v}, ")).collect::<String>()
                    )
                }
                PatKind::Lit(value) => {
                    let (ExprKind::Str(literal) | ExprKind::AsciiStr(literal)) = &value.kind else { unreachable!("a text pattern") };
                    format!("({text} == {literal:?}).then_some(())")
                }
                _ => unreachable!("only text patterns share a name"),
            })
            .collect();
        let all = matchers.iter().skip(1).fold(matchers[0].clone(), |all, next| format!("{all}.or_else(|| {next})"));
        if names.is_empty() {
            conds.push(format!("{all}.is_some()"));
        } else {
            conds.push(format!("{all}.is_some()"));
            let bound: Vec<String> = names.iter().map(|name| format!("{}, ", var_name(name))).collect();
            self.lets.borrow_mut().push(format!("let Some(({})) = {all} else {{ unreachable!() }};", bound.concat()));
        }
        if borrowed { name } else { format!("ref {name}") }
    }

    /// The pattern for a whole value. A list pattern looks at a slice there (`match_value`).
    fn whole_pattern(&self, pat: &Pattern, conds: &mut Vec<String>) -> String {
        match &pat.kind {
            PatKind::List { items, .. } => self.list_pattern(pat, items, conds),
            PatKind::Or(alts) if pat.is_list() => {
                let parts: Vec<String> = alts.iter().map(|alt| self.whole_pattern(alt, conds)).collect();
                parts.join(" | ")
            }
            _ => self.pattern(pat, conds),
        }
    }

    /// A list pattern inside another pattern, where the value has the type `ty`. Rust takes an array and a slice apart in place. A `Vec`
    /// and a class get a name first; a guard looks at their items, and a `let` in the arm takes the names out.
    fn list_inside(&self, pat: &Pattern, ty: Ty, conds: &mut Vec<String>) -> String {
        if !pat.needs_slot(&self.types) {
            let mut front = String::new();
            let mut inner = ty;
            while let Some((head @ (Head::Ref | Head::RefMut), parts)) = self.types.parts(inner) {
                front.push_str(if head == Head::Ref { "&" } else { "&mut " });
                inner = parts[0];
            }
            let PatKind::List { items, .. } = &pat.kind else { unreachable!("`a | b` is taken apart before") };
            let whole = self.list_pattern(pat, items, conds);
            return format!("{front}{}", &whole[whole.find('[').expect("a list")..]);
        }
        let (slot, value) = match &pat.kind {
            PatKind::List { kind: ListPat::Seen(name, class, view), .. } => {
                let class = self.types.rust_type(*class);
                let slot = var_name(name);
                (slot.clone(), format!("&({{ let {slot}: &{class} = {slot}; {} }})[..]", self.expr(view)))
            }
            _ => {
                let id = self.temps.get();
                self.temps.set(id + 1);
                (format!("__m{id}"), format!("&__m{id}[..]"))
            }
        };
        // The `let` of this list comes before those of the parts in it.
        let before = self.lets.borrow().len();
        let bound = |pattern: &str| if matches!(pat.kind, PatKind::Or(_)) { format!("({pattern})") } else { pattern.to_string() };
        let mut inside = Vec::new();
        // A guard can only look, so on an `&mut` the pattern is written twice: with `&` for the guard, and with `&mut` for the arm.
        let changes = self.list_changes(pat);
        let temps = self.temps.get();
        let looking = self.only_looks.replace(true);
        let pattern = self.whole_pattern(pat, &mut inside);
        self.only_looks.set(looking);
        let guard = if inside.is_empty() { String::new() } else { format!(" if {}", inside.join(" && ")) };
        conds.push(format!("matches!({value}, {pattern}{guard})"));
        let look = format!("let {} = {value} else {{ unreachable!() }};", bound(&pattern));
        if !changes {
            self.lets.borrow_mut().insert(before, look);
            return format!("ref {slot}");
        }
        let looks: Vec<String> = self.lets.borrow_mut().drain(before..).collect();
        self.temps.set(temps);
        let pattern = self.whole_pattern(pat, &mut Vec::new());
        let taken = format!("let {} = &mut {slot}[..] else {{ unreachable!() }};", bound(&pattern));
        self.looks.borrow_mut().insert(taken.clone(), std::iter::once(look).chain(looks).collect());
        self.lets.borrow_mut().insert(before, taken);
        format!("ref mut {slot}")
    }

    /// Does the arm get `&mut` names from this list pattern?
    fn list_changes(&self, pat: &Pattern) -> bool {
        let pat = if let PatKind::Or(alts) = &pat.kind { &alts[0] } else { pat };
        !self.only_looks.get() && self.types.through_mut(pat.ty)
    }

    /// `&[a, ref rest @ ..]` for a list pattern, matched against a slice. Items that can be copied are copied, but on an `&mut` each name is
    /// an `&mut` of its item.
    fn list_pattern(&self, pat: &Pattern, items: &[Pattern], conds: &mut Vec<String>) -> String {
        let elem = self.types.parts(self.peel(pat.ty).0).map(|(_, parts)| parts[0]).expect("a list");
        let copied = self.types.copyable(elem);
        let changes = self.list_changes(pat);
        let looks = !changes && self.types.through_mut(pat.ty);
        let parts: Vec<String> = items
            .iter()
            .map(|item| match &item.kind {
                PatKind::Rest(Some(name)) => format!("ref {}{} @ ..", if changes { "mut " } else { "" }, var_name(name)),
                PatKind::Rest(None) => "..".to_string(),
                PatKind::Bind { name, .. } if changes || looks => format!("ref {}{}", if changes { "mut " } else { "" }, var_name(name)),
                PatKind::Bind { name, mutable, .. } if !copied => {
                    format!("ref {}{}", if *mutable { "mut " } else { "" }, var_name(name))
                }
                PatKind::Down { .. } => self.down_slot(item, if changes { "ref mut " } else if copied && !looks { "" } else { "ref " }, conds),
                _ if Self::text_pattern(item) => self.text_slot(item, elem, conds),
                PatKind::Some(_) | PatKind::Ok(_) | PatKind::Err(_) | PatKind::Tuple(_) | PatKind::Case { .. } | PatKind::Or(_) | PatKind::List { .. } => self.pattern_inside_borrow(item, elem, changes, conds),
                PatKind::Equal(slot, seen, test) => self.equal_slot(slot, *seen, test, conds),
                _ => self.pattern(item, conds),
            })
            .collect();
        format!("&{}[{}]", if changes { "mut " } else { "" }, parts.join(", "))
    }

    /// The value to match: a list pattern needs a slice, or the array itself.
    /// The condition of an `if`, a `while` or a match line. A row with patterns is a row of `let` in Rust.
    fn condition(&self, cond: &Expr) -> String {
        match &cond.kind {
            ExprKind::Binary(BinOp::And, left, right) if cond.has_pattern() => format!("{} && {}", self.condition(left), self.condition(right)),
            // `var b: Box<Boss> = enemy`: a variable is taken only when the class fits, so it can still be used in the `else`.
            ExprKind::PatCond { pat, value } if matches!((&pat.kind, &value.kind), (PatKind::Down { how: DownHow::Box | DownHow::BoxAny, .. }, ExprKind::Name(_))) => {
                let (test, take, _) = self.goes_down(pat, &self.expr(value));
                format!("{test} && {}", Self::lets_in_row(&[take]).concat())
            }
            ExprKind::PatCond { pat, value } => {
                let mut conds = Vec::new();
                let pattern = self.whole_pattern(pat, &mut conds);
                let lets = self.lets.borrow_mut().drain(..).collect::<Vec<_>>();
                let mut parts = vec![format!("let {pattern} = ({})", self.match_value(value, &[pat]))];
                parts.extend(conds);
                parts.extend(Self::lets_in_row(&lets));
                parts.join(" && ")
            }
            _ => self.expr(cond),
        }
    }

    /// The guard of an arm with a pattern in it. `if let` in a guard needs a newer `rustc` than the rest of the written
    /// Rust. So the names go through a variable in front of the `match`: the guard fills it, and the arm takes them out.
    /// Gives the guard and the `let` for the arm.
    fn pattern_guard(&self, guard: &Expr, row: &str, kept: &mut String) -> (String, String) {
        let mut found = Vec::new();
        Self::condition_names(guard, &mut found);
        // The last one of two equal names is the one that the arm sees.
        let mut names: Vec<(String, bool)> = Vec::new();
        for (name, mutable) in found {
            names.retain(|(other, _)| *other != name);
            names.push((name, mutable));
        }
        if names.is_empty() {
            return (format!("(if {row} {{ true }} else {{ false }})"), String::new());
        }
        let id = self.temps.get();
        self.temps.set(id + 1);
        let values: String = names.iter().map(|(name, _)| format!("{}, ", var_name(name))).collect();
        let binds: String = names.iter().map(|(name, mutable)| format!("{}{}, ", if *mutable { "mut " } else { "" }, var_name(name))).collect();
        kept.push_str(&format!("let mut __k{id} = None; "));
        (
            format!("{{ __k{id} = if {row} {{ Some(({values})) }} else {{ None }}; __k{id}.is_some() }}"),
            format!(" let Some(({binds})) = __k{id} else {{ unreachable!() }};"),
        )
    }

    /// The names that the patterns in a row of `&&` give.
    fn condition_names(cond: &Expr, out: &mut Vec<(String, bool)>) {
        match &cond.kind {
            ExprKind::Binary(BinOp::And, left, right) => {
                Self::condition_names(left, out);
                Self::condition_names(right, out);
            }
            ExprKind::PatCond { pat, .. } => Self::pattern_names(pat, out),
            _ => {}
        }
    }

    /// `let a = b;` as a part of a row of `&&`.
    fn lets_in_row(lets: &[String]) -> Vec<String> {
        lets.iter().map(|line| line.trim_end_matches(';').trim_end_matches(" else { unreachable!() }").to_string()).collect()
    }

    fn match_value(&self, value: &Expr, pats: &[&Pattern]) -> String {
        let list = Pattern::all_lists(pats).then_some(());
        let (inner, how) = self.peel(value.ty);
        let changes = self.types.through_mut(value.ty);
        match list {
            Some(_) if matches!(self.types.parts(inner), Some((Head::Array(_), _))) => {
                if changes { format!("&mut *({})", self.expr(value)) } else if how { self.expr(value) } else { format!("&({})", self.expr(value)) }
            }
            Some(_) => format!("&{}({})[..]", if changes { "mut " } else { "" }, self.expr(value)),
            // Going down lends an `&mut` again, so the name can be used after it.
            None if pats.iter().any(|pat| matches!(pat.kind, PatKind::Down { .. })) && matches!(self.types.parts(value.ty), Some((Head::RefMut, _))) => format!("&mut *({})", self.expr(value)),
            None => self.expr(value),
        }
    }

    /// The `let`s that the patterns written since the last call need.
    fn take_lets(&self) -> String {
        self.lets.borrow_mut().drain(..).collect::<Vec<_>>().join(" ")
    }

    /// A `Vec` or `Set` built one item at a time, with spreads.
    fn built_list(&self, expr: &Expr, items: &[Expr], add: &str) -> String {
        let mut text = format!("{{ let mut __built: {} = Default::default(); ", self.types.rust_type(expr.ty));
        for item in items {
            if matches!(item.kind, ExprKind::Spread { .. }) {
                text.push_str(&format!("__built.extend({}); ", self.spread_source(item)));
            } else {
                text.push_str(&format!("__built.{add}({}); ", self.expr(item)));
            }
        }
        text.push_str("__built }");
        text
    }

    /// What a spread gives to `extend`.
    fn spread_source(&self, item: &Expr) -> String {
        let ExprKind::Spread { value, how } = &item.kind else { unreachable!("a spread") };
        let expr_ty = item.ty;
        let source = match &value.kind {
            ExprKind::Unary(UnOp::Borrow, inner) => inner,
            _ => value,
        };
        match how {
            SpreadHow::Lazy | SpreadHow::Copied => {
                let text = self.iter_text(source);
                let item = |ty: Ty| self.types.parts(ty).filter(|(head, _)| *head == Head::Iter).map(|(_, parts)| parts[0]);
                let Some(have) = item(source.ty) else { return text };
                let want = if matches!(how, SpreadHow::Copied) { item(expr_ty).unwrap_or(have) } else { have };
                match self.taken_part(have, want, "__i") {
                    Some(part) => format!("{text}.map(|__i| {part})"),
                    None => text,
                }
            }
            SpreadHow::Letters { ascii: false } => format!("({}).chars()", self.expr(source)),
            SpreadHow::Letters { ascii: true } => format!("({}).letters()", self.expr(source)),
            SpreadHow::Owned => format!("({})", self.expr(source)),
            SpreadHow::Borrowed { copy: true, .. } => format!("({}).iter().copied()", self.expr(source)),
            SpreadHow::Borrowed { text: true, .. } => format!("({}).iter().map(|item| item.ctext())", self.expr(source)),
            SpreadHow::Borrowed { .. } => format!("({}).iter()", self.expr(source)),
            SpreadHow::Fixed { .. } | SpreadHow::Unknown | SpreadHow::Whole => unreachable!("the checker fills this in"),
        }
    }

    /// `have` as `want`: a copy of what is borrowed, and a `&str` for a borrow of a `str`, which a class with type arguments gives as a
    /// `&String`. `None` when nothing changes.
    fn taken_part(&self, have: Ty, want: Ty, place: &str) -> Option<String> {
        if self.kind(have) == K::RefStr {
            return Some(format!("{place}.ctext()"));
        }
        match (self.types.parts(have), self.types.parts(want)) {
            (Some((Head::Ref, _)), wanted) => (!matches!(wanted, Some((Head::Ref, _)))).then(|| format!("*{place}")),
            (Some((Head::Tuple, have)), Some((Head::Tuple, want))) => {
                let parts: Vec<Option<String>> = have.iter().zip(&want).enumerate().map(|(at, (have, want))| self.taken_part(*have, *want, &format!("{place}.{at}"))).collect();
                parts.iter().any(Option::is_some).then(|| {
                    let parts: Vec<String> = parts.into_iter().enumerate().map(|(at, part)| part.unwrap_or_else(|| format!("{place}.{at}"))).collect();
                    format!("({},)", parts.join(", "))
                })
            }
            _ => None,
        }
    }

    /// The Rust range that a loop goes over. Rust has no sign for a range that leaves out its start, so there a helper steps over it.
    fn rust_range(&self, from: &Expr, to: &Expr, inclusive: bool, after: bool) -> String {
        match (after, inclusive) {
            (false, _) => format!("({})..{}({})", self.expr(from), if inclusive { "=" } else { "" }, self.expr(to)),
            (true, false) => format!("cafter({}, {})", self.expr(from), self.expr(to)),
            (true, true) => format!("cafter_to({}, {})", self.expr(from), self.expr(to)),
        }
    }

    /// The range of a part of a list, in `usize`.
    fn slice_range(&self, range: &Expr) -> String {
        let end = |end: &Option<&Box<Expr>>| end.map_or_else(String::new, |end| format!("(({}) as usize)", self.expr(end)));
        match &range.kind {
            ExprKind::Range { from, to, inclusive, after: true } => format!("cafter_part({}, {}, {inclusive})", end(&Some(from)), end(&Some(to))),
            ExprKind::OpenRange { from: Some(from), after: true, .. } => format!("cafter_rest({})", end(&Some(from))),
            ExprKind::Range { from, to, inclusive, .. } => {
                format!("{}{}{}", end(&Some(from)), if *inclusive { "..=" } else { ".." }, end(&Some(to)))
            }
            ExprKind::OpenRange { from, to, inclusive, .. } => {
                format!("{}{}{}", end(&from.as_ref()), if *inclusive { "..=" } else { ".." }, end(&to.as_ref()))
            }
            _ => unreachable!("a range"),
        }
    }

    /// The Rust pattern for a C* pattern. Names compared with a variable become a guard in `conds`.
    fn pattern(&self, pat: &Pattern, conds: &mut Vec<String>) -> String {
        if Self::text_pattern(pat) {
            return self.text_slot(pat, pat.ty, conds);
        }
        // `Some(x)`, `Ok(x)` and `(a, b)` on a borrow (`&Tree`, `&mut Tree`): the pattern takes the borrow apart
        // with `&` or `&mut`, so the values that can be copied are copied and the others are borrowed (step C17).
        if matches!(pat.kind, PatKind::Some(_) | PatKind::Ok(_) | PatKind::Err(_) | PatKind::Tuple(_)) {
            let front = match self.types.parts(pat.ty) {
                Some((Head::Ref, _)) => "&",
                Some((Head::RefMut, _)) => "&mut ",
                _ => "",
            };
            if !front.is_empty() {
                let inside = self.peel(pat.ty).0;
                return format!("{front}{}", self.pattern_inside_borrow(pat, inside, front == "&mut ", conds));
            }
        }
        match &pat.kind {
            PatKind::Repeat { .. } => unreachable!("the checker made a list of it"),
            PatKind::FStr { .. } => unreachable!("a text pattern"),
            // The name of a `Box` that is only looked at must not take it, and a borrow is its own name.
            PatKind::Down { how, .. } => {
                let taken = matches!(how, DownHow::Box | DownHow::BoxAny) || matches!(self.types.parts(pat.ty), Some((Head::Ref | Head::RefMut, _)));
                self.down_slot(pat, if taken { "" } else if matches!(how, DownHow::RefMut | DownHow::RefMutAny) { "ref mut " } else { "ref " }, conds)
            }
            PatKind::List { .. } => self.list_inside(pat, pat.ty, conds),
            PatKind::Or(_) if pat.needs_slot(&self.types) => self.list_inside(pat, pat.ty, conds),
            PatKind::Rest(_) => "..".to_string(),
            PatKind::Else => "_".to_string(),
            PatKind::Bind { name, mutable, .. } => format!("{}{}", if *mutable { "mut " } else { "" }, var_name(name)),
            PatKind::Lit(value) => self.pattern_literal(value),
            PatKind::Range { from, to, inclusive, .. } => {
                format!("{}{}{}", self.pattern_literal(from), if *inclusive { "..=" } else { ".." }, self.pattern_literal(to))
            }
            PatKind::Same(_) => unreachable!("the checker made a test or a fixed value of it"),
            PatKind::Equal(slot, seen, test) => self.equal_slot(slot, *seen, test, conds),
            PatKind::Some(inner) => format!("Some({})", self.pattern(inner, conds)),
            PatKind::None => "None".to_string(),
            PatKind::Nothing => "()".to_string(),
            PatKind::Ok(inner) => format!("Ok({})", self.pattern(inner, conds)),
            PatKind::Err(inner) => format!("Err({})", self.pattern(inner, conds)),
            PatKind::Tuple(items) if items.is_empty() => "CEmpty".to_string(),
            PatKind::Tuple(items) => {
                let parts: Vec<String> = items.iter().map(|item| self.pattern(item, conds)).collect();
                if parts.len() == 1 { format!("({},)", parts[0]) } else { format!("({})", parts.join(", ")) }
            }
            PatKind::Or(alts) => {
                let parts: Vec<String> = alts.iter().map(|alt| self.pattern(alt, conds)).collect();
                format!("({})", parts.join(" | "))
            }
            // A case (section 7). On a borrow, the pattern takes the borrow apart with `&`, so the values that
            // can be copied are copied and the others are borrowed with `ref`.
            PatKind::Case { items, union, case, .. } => {
                let how = match self.types.parts(pat.ty) {
                    Some((Head::Ref, _)) => Some(false),
                    Some((Head::RefMut, _)) => Some(true),
                    _ => None,
                };
                if let Some(mutable) = how {
                    return format!("{}{}", if mutable { "&mut " } else { "&" }, self.pattern_inside_borrow(pat, self.peel(pat.ty).0, mutable, conds));
                }
                let parts: Vec<String> = items.iter().map(|item| self.pattern(item, conds)).collect();
                self.case_text(*union, *case, parts, "_")
            }
        }
    }

    /// The inside of a pattern that takes a borrow apart. `ty` is the type of the value before the borrow: a name is
    /// bound with `ref mut` on an `&mut`, and on an `&` with `ref`, unless the value can be copied.
    fn pattern_inside_borrow(&self, pat: &Pattern, ty: Ty, mutable_borrow: bool, conds: &mut Vec<String>) -> String {
        let parts = self.types.parts(ty).map(|(_, parts)| parts).unwrap_or_default();
        match &pat.kind {
            PatKind::Bind { name, mutable, .. } => {
                if mutable_borrow {
                    format!("ref mut {}", var_name(name))
                } else if self.types.copyable(ty) {
                    format!("{}{}", if *mutable { "mut " } else { "" }, var_name(name))
                } else {
                    format!("ref {}", var_name(name))
                }
            }
            PatKind::Some(inner) | PatKind::Ok(inner) if !parts.is_empty() => {
                let name = if matches!(pat.kind, PatKind::Some(_)) { "Some" } else { "Ok" };
                format!("{name}({})", self.pattern_inside_borrow(inner, parts[0], mutable_borrow, conds))
            }
            PatKind::Err(inner) if parts.len() == 2 => format!("Err({})", self.pattern_inside_borrow(inner, parts[1], mutable_borrow, conds)),
            PatKind::Tuple(items) if !items.is_empty() && items.len() == parts.len() => {
                let texts: Vec<String> = items.iter().zip(&parts).map(|(item, part)| self.pattern_inside_borrow(item, *part, mutable_borrow, conds)).collect();
                if texts.len() == 1 { format!("({},)", texts[0]) } else { format!("({})", texts.join(", ")) }
            }
            PatKind::Case { items, union, case, .. } => {
                let fields = self.types.case_fields_ro(ty, *case);
                let texts: Vec<String> = items.iter().zip(&fields).map(|(item, field)| self.pattern_inside_borrow(item, *field, mutable_borrow, conds)).collect();
                self.case_text(*union, *case, texts, "_")
            }
            PatKind::List { .. } => self.list_inside(pat, ty, conds),
            PatKind::Or(_) if pat.needs_slot(&self.types) => self.list_inside(pat, ty, conds),
            PatKind::Or(alts) => {
                let texts: Vec<String> = alts.iter().map(|alt| self.pattern_inside_borrow(alt, ty, mutable_borrow, conds)).collect();
                format!("({})", texts.join(" | "))
            }
            PatKind::Equal(slot, seen, test) => self.equal_slot(slot, *seen, test, conds),
            PatKind::Down { .. } => self.down_slot(pat, if mutable_borrow { "ref mut " } else if self.types.copyable(ty) { "" } else { "ref " }, conds),
            // The text stays where it is: `&(_, "x")`.
            _ if Self::text_pattern(pat) => {
                let slot = self.pattern(pat, conds);
                if slot.starts_with("__m") && !self.types.copyable(ty) { format!("ref {slot}") } else { slot }
            }
            _ => self.pattern(pat, conds),
        }
    }

    /// `b: &Boss` in a pattern: a name for the value, a guard with the test for the class, and a `let` that goes down.
    fn down_slot(&self, pat: &Pattern, front: &str, conds: &mut Vec<String>) -> String {
        let id = self.temps.get();
        self.temps.set(id + 1);
        let slot = format!("__m{id}");
        if let PatKind::Down { name, mutable, class, how: DownHow::Joined, .. } = &pat.kind {
            self.lets.borrow_mut().push(format!("let {}{} = {}::from({slot});", if *mutable { "mut " } else { "" }, var_name(name), self.types.unions[*class].rust));
            return slot;
        }
        let (test, take, look) = self.goes_down(pat, &slot);
        conds.push(test);
        if self.only_looks.get() {
            self.lets.borrow_mut().push(look);
        } else {
            self.looks.borrow_mut().insert(take.clone(), vec![look]);
            self.lets.borrow_mut().push(take);
        }
        format!("{front}{slot}")
    }

    /// The test for the class of this value, the `let` that goes down to it, and the same `let` for a guard, which can only look.
    fn goes_down(&self, pat: &Pattern, value: &str) -> (String, String, String) {
        let PatKind::Down { name, mutable, class, how, root, .. } = &pat.kind else { unreachable!("the caller looked at it") };
        let named = |way: &'static str| self.way_down(*root, *class, way);
        let (look, take) = match how {
            DownHow::Ref => ("dn", "dn"),
            DownHow::RefMut => ("dn", "dnm"),
            DownHow::Box => ("dn", ""),
            DownHow::RefAny => ("dna", "dna"),
            DownHow::RefMutAny => ("dna", "dnam"),
            DownHow::BoxAny => ("dna", ""),
            DownHow::Joined => unreachable!("`down_slot` writes it"),
        };
        // Rust goes through any borrows and the `Box` by itself in a method call.
        let look = format!("{value}.{}()", named(look));
        let taken = if take.is_empty() { format!("Ok({}{})", if *mutable { "mut " } else { "" }, var_name(name)) } else { format!("Some({}{})", if *mutable { "mut " } else { "" }, var_name(name)) };
        let take = if take.is_empty() { self.down_call(*root, *class, *how, value) } else { format!("{value}.{}()", named(take)) };
        (format!("{look}.is_some()"), format!("let {taken} = {take} else {{ unreachable!() }};"), format!("let Some({}) = {look} else {{ unreachable!() }};", var_name(name)))
    }

    /// `x` in a pattern: a name for the value, which is only looked at, and a guard with the test.
    fn equal_slot(&self, slot: &str, seen: Ty, test: &Expr, conds: &mut Vec<String>) -> String {
        let name = var_name(slot);
        let look = if self.kind(seen) == K::RefAscii { format!("CARef({name}.s().as_bytes())") } else { name.clone() };
        conds.push(format!("{{ let {name}: {} = {look}; {} }}", self.types.rust_type(seen), self.expr(test)));
        format!("ref {name}")
    }

    /// The good case of a union of your own (`fn ^ => Done;`), when this type is one (step C18).
    fn good_case(&self, ty: Ty) -> Option<usize> {
        match self.types.parts(ty) {
            Some((Head::Union(id), _)) => self.types.unions[id].good,
            _ => None,
        }
    }

    fn pattern_literal(&self, value: &Expr) -> String {
        match &value.kind {
            ExprKind::Int(v) => format!("{v}{}", self.prim(value.ty).name()),
            ExprKind::Char(c) | ExprKind::AsciiChar(c) => format!("{c:?}"),
            ExprKind::Bool(b) => b.to_string(),
            ExprKind::Order(_) => self.expr(value),
            _ => "_".to_string(),
        }
    }

    /// `assert!(check, message)`. A comparison shows both sides, each worked out once.
    fn assert(&self, args: &[Arg]) -> String {
        let message = args.get(1).map(|arg| self.show(&arg.value));
        let check = &args[0].value;
        if let ExprKind::Binary(op, left, right) = &check.kind {
            let lazy = matches!(self.types.parts(left.ty), Some((Head::Iter, _)));
            if matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) && !lazy {
                let operand = self.prim(self.value_ty(left.ty));
                let (l, r) = if matches!(operand, Prim::Str | Prim::RefStr) {
                    (format!("&*{}", self.expr(left)), format!("&*{}", self.expr(right)))
                } else if matches!(operand, Prim::Ascii | Prim::RefAscii) {
                    (format!("({}).r()", self.expr(left)), format!("({}).r()", self.expr(right)))
                } else {
                    (self.value_text(left), self.value_text(right))
                };
                let fail = match &message {
                    Some(text) => format!("panic!(\"assertion failed: {{}} (left {{}}, right {{}})\", {text}, cshow(__left), cshow(__right))"),
                    None => "panic!(\"assertion failed: left {}, right {}\", cshow(__left), cshow(__right))".to_string(),
                };
                return format!("match (&({l}), &({r})) {{ (__left, __right) => if !(*__left {} *__right) {{ {fail} }} }}", symbol(*op));
            }
        }
        let fail = match &message {
            Some(text) => format!("panic!(\"assertion failed: {{}}\", {text})"),
            None => "panic!(\"assertion failed\")".to_string(),
        };
        format!("if !({}) {{ {fail} }}", self.expr(check))
    }

    fn print(&self, args: &[Arg]) -> String {
        let named = |wanted: &str, default: &str| {
            args.iter()
                .find(|arg| arg.name.as_deref() == Some(wanted))
                .map_or_else(|| format!("{default:?}"), |arg| self.show(&arg.value))
        };
        let separator = named("separator", " ");
        let end = named("end", "\n");
        let mut format = String::new();
        let mut values = Vec::new();
        // One f-string alone: nothing else in the call can change what it reads before it is shown.
        if let [Arg { name: None, value }] = args {
            if let Some(pieces) = self.pieces(value) {
                return format!("format_args!(\"{{}}{{}}\", {pieces}, {end})");
            }
        }
        for (index, arg) in args.iter().filter(|arg| arg.name.is_none()).enumerate() {
            if index > 0 {
                format.push_str("{}");
                values.push(separator.clone());
            }
            format.push_str(self.placeholder(&arg.value));
            values.push(self.show(&arg.value));
        }
        format.push_str("{}");
        values.push(end);
        format!("format_args!(\"{format}\", {})", values.join(", "))
    }
}

/// The line that works out an argument before the call. The owner of a borrowed text gets a line of its own, so that it lives as
/// long as the call: Rust keeps the value of `let x = &make();`, not that of `let x = make().as_str();`.
fn kept_first(at: usize, text: &str) -> String {
    // The marker of the line that goes on after the argument is no part of it.
    let ends = text.strip_suffix('\u{2}').and_then(|front| front.rfind('\u{1}')).unwrap_or(text.len());
    match [".as_str()", ".r()"].into_iter().find_map(|lend| Some((text[..ends].strip_suffix(lend)?, lend))) {
        Some((owner, lend)) => format!("let __h{at} = &{owner}; let __h{at} = __h{at}{lend};"),
        None => format!("let __h{at} = {text};"),
    }
}

/// `&ascii` text: the bytes, so that Rust keeps it as `&[u8]`.
fn ascii_literal(text: &str) -> String {
    let bytes: Vec<String> = text.bytes().map(|byte| byte.to_string()).collect();
    format!("CARef(&[{}])", bytes.join(", "))
}

fn symbol(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+", BinOp::Sub => "-", BinOp::Mul => "*", BinOp::Div => "/", BinOp::Rem => "%",
        BinOp::Eq => "==", BinOp::Ne => "!=", BinOp::Lt => "<", BinOp::Le => "<=", BinOp::Gt => ">",
        BinOp::Ge => ">=", BinOp::And => "&&", BinOp::Or => "||",
    }
}

/// Writes `new` for `old`, where `old` is a whole name: `S_T<'_` is no part of `J_S_T<'_`. The trait of a class (`KS_T`) counts.
fn swap_name(text: &str, old: &str, new: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find(old) {
        out.push_str(&rest[..at]);
        let before = out.strip_suffix('K').unwrap_or(&out);
        let whole = !before.ends_with(|c: char| c.is_alphanumeric() || c == '_');
        out.push_str(if whole { new } else { old });
        rest = &rest[at + old.len()..];
    }
    out + rest
}

/// The named lifetimes in a type, in order: `["'l0", "'l1"]` of `S_Pair<'l0, &'l1 str>`.
fn lives_in(ty: &str) -> Vec<String> {
    ty.split("'l").skip(1).map(|rest| format!("'l{}", rest.chars().take_while(char::is_ascii_digit).collect::<String>())).collect()
}

/// Gives each hidden lifetime in the field types of a class its own name: `&str` is `&'l0 str` and `Cursor<'_>` is
/// `Cursor<'l1>` (step Db). Gives the types back with the number of lifetimes.
fn name_lifetimes(types: Vec<String>) -> (Vec<String>, usize) {
    let mut next = 0;
    let named = types
        .iter()
        .map(|text| {
            let chars: Vec<char> = text.chars().collect();
            let mut out = String::new();
            let mut at = 0;
            // The arguments of `Fn(&T, &T)` hold no borrow: they stay as they are, rustc names them itself.
            let mut fn_depth = 0usize;
            while at < chars.len() {
                if fn_depth > 0 {
                    match chars[at] {
                        '(' => fn_depth += 1,
                        ')' => fn_depth -= 1,
                        _ => {}
                    }
                    out.push(chars[at]);
                } else if chars[at] == '(' && out.ends_with("Fn") || chars[at] == '(' && out.ends_with("FnMut") {
                    fn_depth = 1;
                    out.push('(');
                } else if chars[at] == '&' && chars.get(at + 1) != Some(&'\'') {
                    out.push_str(&format!("&'l{next} "));
                    next += 1;
                } else if chars[at] == '\'' && chars.get(at + 1) == Some(&'_') {
                    out.push_str(&format!("'l{next}"));
                    next += 1;
                    at += 1;
                } else {
                    out.push(chars[at]);
                }
                at += 1;
            }
            out
        })
        .collect();
    (named, next)
}

/// The text of a call with another function in it. With arguments in another order the call stands at the end, behind a `match`
/// that works them out, so the last place with the name is the call.
fn renamed(text: String, plain: &str, callee: &str) -> String {
    match text.rfind(plain).filter(|at| *at > 0 && !text.starts_with(plain)) {
        Some(at) => format!("{}{callee}{}", &text[..at], &text[at + plain.len()..]),
        None => text.strip_prefix(plain).map(|rest| format!("{callee}{rest}")).unwrap_or(text),
    }
}

/// Is this a call that std writes as a piece of Rust in its place? What it gives then has the type that Rust has for it.
fn std_line_of(expr: &Expr) -> bool {
    matches!(&expr.kind, ExprKind::Call { name, .. } if crate::native::inline(name.strip_prefix("glob.").unwrap_or(name)).is_some())
}

/// `var _ = f();` ignores the value.
fn let_name(name: &str) -> String {
    if name == "_" { "_".to_string() } else { var_name(name) }
}
