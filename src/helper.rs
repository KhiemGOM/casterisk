//! The helper program (docs/const_fn_plan.md): a constant that the evaluator cannot run is computed by the same program with
//! another `main`. It goes through the same checker, writer and `rustc`, it runs, and it prints the values. Each value comes back
//! as a written literal, so the rest of the compiler sees a constant that the user could have written.

use crate::ast::*;
use crate::error::Error;
use crate::types::{Head, Types};
use crate::writer::RustCode;
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};
use std::io::Read;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

/// What a constant is in the helper: a function with this in front of its last name. No program can write a `$`.
const MARK: &str = "$const_";
/// In front of the class name of an object that the helper made. Its fields were filled by code that may see them.
pub const MADE: &str = "$made.";
/// The mark of `own::OWN` in what the helper prints. The Rust text cannot hold the mark itself.
const OWN_MARK: &str = "!";
/// How long the helper may run.
const SECONDS: u64 = 10;

/// What the checker and the helper tell each other. It stands in the `Program`.
#[derive(Debug, Default)]
pub struct Plan {
    /// The constants that are functions in this program, because it is the helper that computes them.
    pub compute: HashSet<String>,
    /// The constants that a later helper computes. This one does not need them.
    pub wait: HashSet<String>,
    /// The constants whose value is a written literal by now.
    pub written: HashSet<String>,
    /// No helper may run: the program has another error, or the helper itself had one.
    pub off: bool,
    /// Out: the constants that need a helper.
    pub later: Vec<String>,
    /// Out: the constants of `compute` whose value was needed as a number while checking.
    pub needs: BTreeSet<String>,
}

/// A value that a helper gave: its type, when the literal alone does not tell it, and the literal.
pub struct Literal {
    ty: Option<TypeName>,
    value: Expr,
}

pub type Known = HashMap<String, Literal>;

/// Puts the known values in the place of the code of their constants.
pub fn put(program: &mut Program, known: &Known) {
    for item in &mut program.consts {
        if let Some(literal) = known.get(&item.name) {
            item.value = literal.value.clone();
            if item.ty.is_none() {
                item.ty = literal.ty.clone();
            }
            program.plan.written.insert(item.name.clone());
        }
    }
}

/// Computes constants of `later`, at least one of them. `parse` gives the program anew, as it was before any check.
pub fn compute(file: &str, parse: &dyn Fn() -> Program, later: &[String], known: &Known) -> Result<Known, Vec<Error>> {
    let words = Words::of(&parse());
    let mut round: Vec<String> = later.to_vec();
    let mut cut = true;
    loop {
        let mut program = parse();
        put(&mut program, known);
        let reached = words.reached(&round);
        program.plan.wait = later.iter().filter(|name| !round.contains(name)).cloned().collect();
        prepare(&mut program, &round, if cut { Some(&reached) } else { None });
        let (types, errors) = crate::checker::check(&mut program, false);
        // The code of a constant needs the number of another one: that one goes first, with everything that does not need it.
        let needs: Vec<&String> = program.plan.needs.iter().filter(|name| reached.contains(last(name))).collect();
        if let Some(need) = needs.first() {
            let first: Vec<String> = round.iter().filter(|name| {
                let own = words.reached(std::slice::from_ref(name));
                needs.iter().all(|need| !own.contains(last(need)))
            }).cloned().collect();
            if first.is_empty() || first.len() == round.len() {
                let line = program.consts.iter().find(|item| item.name == **need).map_or(1, |item| item.line);
                return Err(vec![Error::new(line, "cycle", format!("`{need}` needs itself to get its value"))]);
            }
            round = first;
            continue;
        }
        // An error that is not shown must not be the only one.
        if !errors.is_empty() && errors.iter().all(|error| error.code == "poisoned") {
            let line = program.functions.iter().find(|function| function.name == function_name(&round[0])).map_or(1, |function| function.line);
            return Err(vec![Error::not_supported(line, "this constant is")]);
        }
        if !errors.is_empty() {
            return Err(errors.into_iter().map(clean).collect());
        }
        match only_const(&program, &types, &round) {
            Ok(()) => {}
            // The words did not show that this function is needed.
            Err(None) if cut => {
                cut = false;
                continue;
            }
            Err(None) => return Err(vec![Error::not_supported(1, "this constant is")]),
            Err(Some(error)) => return Err(vec![clean(error)]),
        }
        let mut wanted = Vec::new();
        for name in &round {
            let function = program.functions.iter().find(|function| function.name == function_name(name)).expect("prepare made it");
            let ty = function.ret_ty;
            holdable(&types, ty, function.line)?;
            wanted.push(Wanted { name: name.clone(), rust: crate::names::fn_name(&function.key), ty: type_name(&types, ty), line: function.line });
        }
        let mut code = crate::writer::write(&program, &types, false);
        add_main(&mut code, &wanted, &types);
        code.text = crate::own::rust(code.text);
        return values(file, &code, &wanted);
    }
}

struct Wanted {
    name: String,
    rust: String,
    ty: Option<TypeName>,
    line: usize,
}

fn last(name: &str) -> &str {
    crate::own::plain(name.rsplit('.').next().unwrap_or(name))
}

/// `Boss.MAX` as a function: `Boss.$const_MAX`.
pub fn function_name(name: &str) -> String {
    match name.rsplit_once('.') {
        Some((place, last)) => format!("{place}.{MARK}{last}"),
        None => format!("{MARK}{name}"),
    }
}

/// Is this function a constant that a helper computes?
pub fn is_constant(function: &str) -> bool {
    last(function).starts_with(MARK)
}

/// The user wrote a constant, so a message speaks of the constant.
fn clean(mut error: Error) -> Error {
    error.message = error.message.replace(MARK, "");
    error
}

// -- Which code a constant can reach -------------------------------------------------------------

/// The words of each part of the program, and which parts a word stands for. A part is a function, a type, a trait, a constant or
/// an `import`. Two parts with one name are both taken, so this may find too much and never too little.
struct Words {
    parts: Vec<HashSet<String>>,
    by_name: HashMap<String, Vec<usize>>,
    consts: HashMap<String, usize>,
}

fn words_in(shown: &str) -> HashSet<String> {
    shown.split(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '?' | '~' | '$' | '#'))).filter(|word| !word.is_empty()).map(str::to_string).collect()
}

impl Words {
    fn of(program: &Program) -> Words {
        let mut all = Words { parts: Vec::new(), by_name: HashMap::new(), consts: HashMap::new() };
        let own = |line: usize| !crate::mode::std_line(line);
        let types: HashSet<&str> = program.structs.iter().map(|decl| last(&decl.name)).chain(program.unions.iter().map(|decl| last(&decl.name))).chain(program.traits.iter().map(|decl| last(&decl.name))).collect();
        for function in program.functions.iter().filter(|function| own(function.line) && !function.test && function.name != "main") {
            // A method also belongs to its type: an operator or a conversion is called without its name.
            let owner = function.scope.last().map(|owner| last(owner)).filter(|owner| types.contains(owner));
            all.add(&[Some(last(&function.name)), owner], &format!("{function:?}"));
        }
        for decl in program.structs.iter().filter(|decl| own(decl.line)) {
            all.add(&[Some(last(&decl.name))], &format!("{decl:?}"));
        }
        for decl in program.unions.iter().filter(|decl| own(decl.line)) {
            all.add(&[Some(last(&decl.name))], &format!("{decl:?}"));
            for case in &decl.cases {
                all.add(&[Some(&case.name)], last(&decl.name));
            }
        }
        for decl in program.traits.iter().filter(|decl| own(decl.line)) {
            all.add(&[Some(last(&decl.name))], &format!("{decl:?}"));
        }
        for block in program.impls.iter().filter(|block| own(block.line)) {
            all.add(&[Some(last(&block.ty))], &format!("{block:?}"));
        }
        for block in program.cond_impls.iter().filter(|block| own(block.line)) {
            let shown = format!("{block:?}");
            for word in words_in(&shown).iter().filter(|word| types.contains(word.as_str())) {
                all.add(&[Some(word)], &shown);
            }
        }
        for alias in program.aliases.iter().filter(|alias| own(alias.line)) {
            all.add(&[alias.name.as_deref()], &format!("{alias:?}"));
        }
        for item in &program.consts {
            let at = all.add(&[Some(last(&item.name))], &format!("{:?} {:?}", item.ty, item.value));
            all.consts.insert(item.name.clone(), at);
        }
        all
    }

    fn add(&mut self, names: &[Option<&str>], shown: &str) -> usize {
        let at = self.parts.len();
        self.parts.push(words_in(shown));
        for name in names.iter().flatten() {
            self.by_name.entry(last(name).to_string()).or_default().push(at);
        }
        at
    }

    /// Every word that the code of these constants can reach.
    fn reached(&self, names: &[String]) -> HashSet<String> {
        let mut open: VecDeque<usize> = names.iter().filter_map(|name| self.consts.get(name).copied()).collect();
        let mut seen: HashSet<usize> = open.iter().copied().collect();
        let mut words = HashSet::new();
        while let Some(at) = open.pop_front() {
            for word in &self.parts[at] {
                if words.insert(word.clone()) {
                    open.extend(self.by_name.get(word).into_iter().flatten().filter(|part| seen.insert(**part)));
                }
            }
        }
        words
    }
}

// -- The helper as a C* program ------------------------------------------------------------------

/// A small piece of C*, parsed.
fn piece(text: &str) -> Program {
    let tokens = crate::lexer::lex_own(text).unwrap_or_default();
    crate::parser::parse(tokens).0
}

/// Code that never gives a value, so it fits every type.
pub fn never(line: usize) -> Expr {
    let mut value = piece("const X = loop { };").consts.remove(0).value;
    value.line = line;
    value
}

/// Makes a function of each constant, and cuts the body of every function that they cannot reach.
fn prepare(program: &mut Program, round: &[String], reached: Option<&HashSet<String>>) {
    let empty = piece("fn x() { loop { } }").functions.remove(0).body;
    let types: HashSet<String> = program.structs.iter().map(|decl| last(&decl.name).to_string()).chain(program.unions.iter().map(|decl| last(&decl.name).to_string())).chain(program.traits.iter().map(|decl| last(&decl.name).to_string())).collect();
    // `cstar` reports a missing `main` for the program itself.
    if !program.functions.iter().any(|function| function.name == "main") {
        program.functions.push(piece("fn main() { }").functions.remove(0));
    }
    program.functions.retain(|function| !function.test);
    for function in &mut program.functions {
        let owner = function.scope.last().map(|owner| last(owner)).filter(|owner| types.contains(*owner));
        let needed = function.name != "main" && reached.is_none_or(|words| words.contains(last(&function.name)) || owner.is_some_and(|owner| words.contains(owner)));
        // A `const fn` may run while the helper itself is compiled, for another constant or a size.
        if needed || function.constant || crate::mode::std_line(function.line) || function.native || function.no_body || function.default_body || function.chooses.is_some() {
            continue;
        }
        // Nobody calls it, so the type that its body would give does not matter.
        if function.ret.as_ref().is_some_and(|ret| ret.name == "#infer") {
            if owner.is_some() {
                continue;
            }
            function.ret = None;
        }
        function.body = Block { line: function.body.line, ..empty.clone() };
    }
    // The program itself checks these, with the real numbers.
    program.const_asserts.clear();
    let shape = piece("const fn x() => 0;").functions.remove(0);
    for name in round {
        let Some(item) = program.consts.iter().find(|item| item.name == *name) else { continue };
        let mut function = shape.clone();
        function.name = function_name(name);
        function.key = function.name.clone();
        function.scope = item.scope.clone();
        function.public = true;
        function.line = item.line;
        if let Some(ty) = &item.ty {
            function.ret = Some(ty.clone());
        }
        function.body = Block { stmts: Vec::new(), tail: Some(Box::new(item.value.clone())), line: item.line };
        program.functions.push(function);
    }
    program.plan.compute = round.iter().cloned().collect();
}

/// Does the code of the constants call only a `const fn`? `Err(None)`: it calls a function whose body was cut.
fn only_const(program: &Program, types: &Types, round: &[String]) -> Result<(), Option<Error>> {
    let functions: HashMap<&str, &Function> = program.functions.iter().map(|function| (function.key.as_str(), function)).collect();
    let cut = |function: &Function| !crate::mode::std_line(function.line) && function.body.tail.is_none() && matches!(&function.body.stmts[..], [Stmt::Expr { expr: Expr { kind: ExprKind::Loop { body, .. }, line: 1, .. }, .. }] if body.stmts.is_empty() && body.tail.is_none());
    let not_const = |name: &str, line: usize| Some(Error::new(line, "not-const", format!("`{}` is not a `const fn`, so it cannot run while compiling", crate::own::plain(name).trim_start_matches('$'))));
    let declared: HashSet<&str> = program.structs.iter().map(|decl| decl.name.as_str()).chain(program.unions.iter().map(|decl| decl.name.as_str())).collect();
    for name in round {
        let root = function_name(name);
        let mut open = vec![(root.clone(), 0)];
        let mut seen: HashSet<String> = HashSet::new();
        // The types that this code can have an object of, and the trait methods that it calls on a type that is not known there.
        let mut made: HashSet<String> = HashSet::new();
        let mut bound: Vec<(String, usize)> = Vec::new();
        loop {
            while let Some((key, from)) = open.pop() {
                let Some(function) = functions.get(key.as_str()) else { continue };
                if cut(function) {
                    return Err(None);
                }
                made.insert(function.scope.join("."));
                let mut calls = Vec::new();
                function.body.walk(&mut |expr| {
                    // A mistake inside std is shown where the program calls it.
                    let line = if crate::mode::std_line(expr.line) { from } else { expr.line };
                    match &expr.kind {
                        ExprKind::Call { name, .. } | ExprKind::FnName(name) => calls.push((name.strip_prefix("glob.").unwrap_or(name).to_string(), line)),
                        ExprKind::BoundCall { method, .. } | ExprKind::BoundStatic { method, .. } => bound.push((method.clone(), line)),
                        ExprKind::StructLit { id, .. } => {
                            made.extend(types.structs.get(*id).map(|info| info.name.clone()));
                        }
                        ExprKind::CaseLit { union, .. } => {
                            made.insert(types.unions[*union].name.clone());
                        }
                        _ => {}
                    }
                    true
                });
                for (called, line) in calls {
                    match functions.get(called.as_str()) {
                        Some(other) if called == root => return Err(Some(Error::new(other.line, "cycle", format!("`{name}` needs itself to get its value")))),
                        // What the checker wrote itself, such as a constructor with `=> default`, only fills fields.
                        Some(other) if other.constant || other.default_body => {
                            if seen.insert(called.clone()) {
                                open.push((called, line));
                            }
                        }
                        Some(other) => return Err(not_const(&other.name, line)),
                        None if called.starts_with("print") => return Err(not_const(&called, line)),
                        None => {}
                    }
                }
            }
            // A trait method: each type that has an object here can be the one that is called.
            for (word, line) in &bound {
                for other in program.functions.iter().filter(|other| !crate::mode::std_line(other.line) && !other.no_body && last(&other.name) == *word) {
                    let owner = other.scope.join(".");
                    if owner.is_empty() || declared.contains(owner.as_str()) && !made.contains(&owner) || cut(other) {
                        continue;
                    }
                    if !other.constant && !other.default_body {
                        return Err(not_const(&other.name, *line));
                    }
                    if seen.insert(other.key.clone()) {
                        open.push((other.key.clone(), *line));
                    }
                }
            }
            if open.is_empty() {
                break;
            }
        }
    }
    Ok(())
}

/// Can a constant hold a value of this type?
fn holdable(types: &Types, ty: Ty, line: usize) -> Result<(), Vec<Error>> {
    let shown = || types.type_text(ty);
    let borrows = || vec![Error::new(line, "not-const", format!("a constant cannot hold a borrow (`{}`); make a value of its own, such as with `.clone()`", types.type_text(ty)))];
    match types.resolved(ty) {
        Ty::Prim(prim) if prim.is_int() || prim.is_float() || matches!(prim, Prim::Bool | Prim::Char | Prim::Str | Prim::Ordering) => return Ok(()),
        // A literal without a type.
        Ty::Var(_) => return Ok(()),
        // What it borrows from ends with the code of the constant.
        Ty::Prim(Prim::RefStr | Prim::RefAscii) => return Err(borrows()),
        Ty::Prim(Prim::Void) => return Err(vec![Error::new(line, "not-const", "this gives nothing, so it has no value")]),
        _ => {}
    }
    match types.parts(ty) {
        Some((Head::Tuple | Head::Optional | Head::Result | Head::Array(_), args)) => args.into_iter().try_for_each(|arg| holdable(types, arg, line)),
        Some((Head::Ref | Head::RefMut, _)) => Err(borrows()),
        Some((Head::Union(id), args)) if args.is_empty() => union_holdable(types, id, line),
        Some((Head::Struct(id), args)) if args.is_empty() => object_holdable(types, id, line),
        Some((Head::Vec | Head::Iter | Head::Slice, _)) => Err(vec![Error::new(line, "not-const", format!("a constant cannot hold a `{}`; an array such as `[1, 2]` can", shown()))]),
        _ => Err(vec![Error::not_supported(line, &format!("a constant of the type `{}` is", shown()))]),
    }
}

fn union_holdable(types: &Types, id: usize, line: usize) -> Result<(), Vec<Error>> {
    types.unions[id].cases.iter().flat_map(|case| &case.fields).try_for_each(|(_, field)| holdable(types, *field, line))
}

/// An object: each field is held, also those of a parent (`#base`).
fn object_holdable(types: &Types, id: usize, line: usize) -> Result<(), Vec<Error>> {
    let info = &types.structs[id];
    if info.native || types.tree.ops.get(id).is_some_and(|ops| ops.drop) {
        let why = if info.native { "is a class of Rust" } else { "has a `drop`" };
        return Err(vec![Error::not_supported(line, &format!("a constant of the type `{}`, which {why}, is", info.name))]);
    }
    for (name, field) in &info.fields {
        holdable(types, *field, line).map_err(|errors| {
            let name = name.trim_start_matches('#');
            errors.into_iter().map(|mut error| {
                if name != "base" && !error.message.contains(" (the field `") {
                    error.message.push_str(&format!(" (the field `{name}` of `{}`)", info.name));
                }
                error
            }).collect::<Vec<_>>()
        })?;
    }
    Ok(())
}

/// The fields of an object with the fields of its parents first, and where each one is in the Rust value.
fn object_fields(types: &Types, id: usize, front: &str, all: &mut Vec<(String, String)>) {
    for (at, (name, ty)) in types.structs[id].fields.iter().enumerate() {
        let place = format!("{front}.{at}");
        match types.parts(*ty) {
            Some((Head::Struct(parent), _)) if name == "#base" => object_fields(types, parent, &place, all),
            _ => all.push((name.clone(), place)),
        }
    }
}

/// The type as the user would write it. A number tells its own type, so it needs none.
fn type_name(types: &Types, ty: Ty) -> Option<TypeName> {
    if !matches!(types.resolved(ty), Ty::Con(_)) {
        return None;
    }
    piece(&format!("const X: {} = 0;", types.type_text(ty))).consts.pop()?.ty
}

// -- Running it ----------------------------------------------------------------------------------

/// The Rust side: how each value is written, and the `main` that writes them. A record is `\u{3}`, what it is, the number of the
/// constant, and the value.
const DUMP: &str = r#"
trait CDump { fn dump(&self, out: &mut String); }
macro_rules! cdump_int { ($($t:ty)*) => { $(impl CDump for $t { fn dump(&self, out: &mut String) { out.push_str(&format!("i {self}{} ", stringify!($t))); } })* } }
cdump_int!(i8 i16 i32 i64 isize u8 u16 u32 u64 usize);
macro_rules! cdump_float { ($($t:ident)*) => { $(impl CDump for $t { fn dump(&self, out: &mut String) {
    let text = if self.is_nan() { format!("{}.NAN", stringify!($t)) } else if *self == $t::INFINITY { format!("{}.INFINITY", stringify!($t)) }
        else if *self == -$t::INFINITY { format!("-{}.INFINITY", stringify!($t)) } else { format!("{self:?}{}", stringify!($t)) };
    out.push_str(&format!("i {text} "));
} })* } }
cdump_float!(f32 f64);
impl CDump for bool { fn dump(&self, out: &mut String) { out.push_str(&format!("i {self} ")); } }
impl CDump for char { fn dump(&self, out: &mut String) { out.push_str(&format!("c {} ", *self as u32)); } }
impl CDump for str { fn dump(&self, out: &mut String) { out.push_str(&format!("s {} {self}", self.len())); } }
impl CDump for String { fn dump(&self, out: &mut String) { self.as_str().dump(out); } }
impl CDump for std::cmp::Ordering { fn dump(&self, out: &mut String) { out.push_str(&format!("o {self:?} ")); } }
impl<T: CDump + ?Sized> CDump for &T { fn dump(&self, out: &mut String) { (**self).dump(out); } }
impl<T: CDump> CDump for Option<T> { fn dump(&self, out: &mut String) { match self { Some(x) => { out.push_str("S "); x.dump(out); } None => out.push_str("N ") } } }
impl<T: CDump, E: CDump> CDump for Result<T, E> { fn dump(&self, out: &mut String) { match self { Ok(x) => { out.push_str("O "); x.dump(out); } Err(x) => { out.push_str("E "); x.dump(out); } } } }
impl<T: CDump, const N: usize> CDump for [T; N] { fn dump(&self, out: &mut String) { out.push_str(&format!("A {N} ")); for x in self { x.dump(out); } } }
macro_rules! cdump_tuple { ($n:literal $($t:ident $at:tt)*) => { impl<$($t: CDump),*> CDump for ($($t,)*) { fn dump(&self, out: &mut String) { out.push_str(concat!("T ", $n, " ")); $(self.$at.dump(out);)* } } } }
cdump_tuple!(1 A 0);
cdump_tuple!(2 A 0 B 1);
cdump_tuple!(3 A 0 B 1 C 2);
cdump_tuple!(4 A 0 B 1 C 2 D 3);
cdump_tuple!(5 A 0 B 1 C 2 D 3 E 4);
cdump_tuple!(6 A 0 B 1 C 2 D 3 E 4 F 5);
cdump_tuple!(7 A 0 B 1 C 2 D 3 E 4 F 5 G 6);
cdump_tuple!(8 A 0 B 1 C 2 D 3 E 4 F 5 G 6 H 7);
cdump_tuple!(9 A 0 B 1 C 2 D 3 E 4 F 5 G 6 H 7 I 8);
cdump_tuple!(10 A 0 B 1 C 2 D 3 E 4 F 5 G 6 H 7 I 8 J 9);
cdump_tuple!(11 A 0 B 1 C 2 D 3 E 4 F 5 G 6 H 7 I 8 J 9 K 10);
cdump_tuple!(12 A 0 B 1 C 2 D 3 E 4 F 5 G 6 H 7 I 8 J 9 K 10 L 11);
static CDUMP_PANIC: std::sync::Mutex<(u32, String)> = std::sync::Mutex::new((0, String::new()));
fn cdump_record(record: String) {
    use std::io::Write;
    let mut out = std::io::stdout().lock();
    let _ = out.write_all(record.as_bytes());
    let _ = out.flush();
}
fn cdump_one(at: usize, make: fn(&mut String)) {
    let made = std::panic::catch_unwind(|| { let mut out = String::new(); make(&mut out); out });
    cdump_record(match made {
        Ok(text) => format!("\u{3}V {at} {} {text}", text.len()),
        Err(_) => { let (line, text) = CDUMP_PANIC.lock().map(|held| held.clone()).unwrap_or_default(); format!("\u{3}P {at} {line} {} {text}", text.len()) }
    });
}
fn cdump_main() {
    std::panic::set_hook(Box::new(|info| {
        let text = info.payload().downcast_ref::<String>().cloned().or(info.payload().downcast_ref::<&str>().map(|text| text.to_string())).unwrap_or_default();
        if let Ok(mut held) = CDUMP_PANIC.lock() { *held = (info.location().map_or(0, |at| at.line()), text); }
    }));
    let _ = std::thread::Builder::new().stack_size(256 << 20).spawn(cdump_all).map(|thread| thread.join());
}
"#;

/// Puts our `main` in the place of the one that the writer made, on the same line, so every line keeps its number.
fn add_main(code: &mut RustCode, wanted: &[Wanted], types: &Types) {
    let start = code.text.find("\nfn cmain() {").map_or(0, |at| at + 1);
    let end = code.text[start..].find('\n').map_or(code.text.len(), |at| start + at);
    code.text.replace_range(start..end, "fn cmain() { cdump_main(); }");
    code.text.push_str(DUMP);
    for (_, info) in types.unions.iter().enumerate().filter(|(id, info)| info.params.is_empty() && !info.cases.is_empty() && union_holdable(types, *id, 0).is_ok()) {
        let mut arms = String::new();
        for case in &info.cases {
            let names: Vec<String> = (0..case.fields.len()).map(|n| format!("x{n}")).collect();
            let held = if names.is_empty() { String::new() } else { format!("({})", names.join(", ")) };
            let each: String = names.iter().map(|name| format!(" {name}.dump(out);")).collect();
            arms.push_str(&format!("{}::{}{held} => {{ out.push_str(\"U {}.{} {} \");{each} }}\n", info.rust, crate::names::case_name(&case.name), info.name.replace(crate::own::OWN, OWN_MARK), case.name, names.len()));
        }
        code.text.push_str(&format!("impl CDump for {} {{ fn dump(&self, out: &mut String) {{ match self {{ {arms} }} }} }}\n", info.rust));
    }
    for (id, info) in types.structs.iter().enumerate().filter(|(id, info)| info.params.is_empty() && object_holdable(types, *id, 0).is_ok()) {
        let mut fields = Vec::new();
        object_fields(types, id, "self", &mut fields);
        let each: String = fields.iter().map(|(name, place)| format!(" out.push_str(\"{name} \"); {place}.dump(out);")).collect();
        code.text.push_str(&format!("impl CDump for {} {{ fn dump(&self, out: &mut String) {{ out.push_str(\"C {} {} \");{each} }} }}\n", info.rust, info.name.replace(crate::own::OWN, OWN_MARK), fields.len()));
    }
    code.text.push_str("fn cdump_all() {\n");
    for (at, one) in wanted.iter().enumerate() {
        code.text.push_str(&format!("    cdump_one({at}, |out| {}().dump(out));\n", one.rust));
    }
    code.text.push_str("}\n");
}

/// The values, from the cache or from the running helper.
fn values(file: &str, code: &RustCode, wanted: &[Wanted]) -> Result<Known, Vec<Error>> {
    let kept = crate::runtime::kept("consts", &code.text);
    if let Some(known) = std::fs::read(&kept).ok().and_then(|bytes| read_all(&bytes, code, wanted).ok()) {
        return Ok(known);
    }
    let (bytes, why) = run(file, code);
    let known = read_all(&bytes, code, wanted).map_err(|(at, error)| vec![error.unwrap_or_else(|| Error::new(wanted[at].line, "not-const", why))])?;
    // Another run may write the same file now, so it is written beside its place and then moved there.
    let beside = kept.with_extension(format!("tmp{}", std::process::id()));
    if kept.parent().is_some_and(|folder| std::fs::create_dir_all(folder).is_ok()) && std::fs::write(&beside, &bytes).is_ok() && std::fs::rename(&beside, &kept).is_err() {
        let _ = std::fs::remove_file(&beside);
    }
    Ok(known)
}

/// Builds and runs the helper: what it wrote, and why there may be no value.
fn run(file: &str, code: &RustCode) -> (Vec<u8>, &'static str) {
    let folder = crate::TempFolder::new();
    let source = folder.0.join("program.rs");
    let program = folder.0.join(format!("program{}", std::env::consts::EXE_SUFFIX));
    if let Err(error) = std::fs::write(&source, &code.text) {
        crate::stop(2, &format!("cannot write {}: {error}", source.display()));
    }
    // It prints the error itself: a borrow error in a `const fn` is an error of the program. An overflow in a constant is an
    // error in a release build too, so the helper always checks.
    if let Err(exit_code) = crate::build(file, code, &source, &program, "overflow-checks=on") {
        drop(folder);
        std::process::exit(exit_code);
    }
    let started = Command::new(&program).stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::null()).spawn();
    let mut child = started.unwrap_or_else(|error| crate::stop(2, &format!("cannot start the program for the constants: {error}")));
    let mut stdout = child.stdout.take().expect("it is piped");
    let reader = std::thread::spawn(move || {
        let mut bytes = Vec::new();
        let _ = stdout.read_to_end(&mut bytes);
        bytes
    });
    let start = Instant::now();
    let mut why = "this calls itself too deep to run while compiling";
    while let Ok(None) = child.try_wait() {
        if start.elapsed() > Duration::from_secs(SECONDS) {
            why = "this takes too long to run while compiling";
            let _ = child.kill();
            let _ = child.wait();
            break;
        }
        std::thread::sleep(Duration::from_millis(5));
    }
    (reader.join().unwrap_or_default(), why)
}

// -- Reading the answer --------------------------------------------------------------------------

/// Every value, or the first constant that has none, with its error if the helper told it.
fn read_all(bytes: &[u8], code: &RustCode, wanted: &[Wanted]) -> Result<Known, (usize, Option<Error>)> {
    let mut answer = Answer { text: std::str::from_utf8(bytes).unwrap_or(""), line: 0 };
    let mut known = Known::new();
    for (at, one) in wanted.iter().enumerate() {
        let missing = || (at, None);
        let kind = answer.word().ok_or_else(missing)?;
        answer.word().filter(|number| *number == at.to_string()).ok_or_else(missing)?;
        match kind {
            "\u{3}V" => {
                answer.word().ok_or_else(missing)?;
                answer.line = one.line;
                let value = answer.value().ok_or_else(missing)?;
                known.insert(one.name.clone(), Literal { ty: one.ty.clone(), value });
            }
            "\u{3}P" => {
                let line = answer.word().and_then(|line| line.parse::<usize>().ok()).ok_or_else(missing)?;
                let message = answer.held().ok_or_else(missing)?;
                let line = line.checked_sub(1).and_then(|line| code.lines.get(line)).copied().filter(|line| *line > 0 && !crate::mode::std_line(*line)).unwrap_or(one.line);
                return Err((at, Some(Error::new(line, "const-panic", format!("this panics while compiling `{}`: {}", one.name, message.lines().next().unwrap_or(""))))));
            }
            _ => return Err(missing()),
        }
    }
    Ok(known)
}

struct Answer<'a> {
    text: &'a str,
    line: usize,
}

impl<'a> Answer<'a> {
    fn word(&mut self) -> Option<&'a str> {
        let (word, rest) = self.text.split_once(' ')?;
        self.text = rest;
        Some(word)
    }

    /// A text with its length in front.
    fn held(&mut self) -> Option<&'a str> {
        let len: usize = self.word()?.parse().ok()?;
        let text = self.text.get(..len)?;
        self.text = &self.text[len..];
        Some(text)
    }

    fn values(&mut self) -> Option<Vec<Expr>> {
        let count: usize = self.word()?.parse().ok()?;
        (0..count).map(|_| self.value()).collect()
    }

    fn value(&mut self) -> Option<Expr> {
        let kind = match self.word()? {
            // A number, as the user would write it: `-3i64`.
            "i" => return written(self.word()?, self.line),
            "c" => ExprKind::Char(char::from_u32(self.word()?.parse().ok()?)?),
            "s" => ExprKind::Str(self.held()?.to_string()),
            "o" => ExprKind::Order(self.word()?.to_string()),
            "S" => ExprKind::Some(Box::new(self.value()?)),
            "N" => ExprKind::None,
            "O" => ExprKind::Ok(Box::new(self.value()?)),
            "E" => ExprKind::Err(Box::new(self.value()?)),
            "T" => ExprKind::Tuple(self.values()?),
            "A" => ExprKind::ArrayLit(self.values()?),
            "U" => {
                let path = self.word()?;
                let held = self.values()?;
                let plain = path.trim_start_matches(OWN_MARK);
                let own = |mut value: Expr| {
                    if plain.len() < path.len() {
                        mark_root(&mut value);
                    }
                    value
                };
                if held.is_empty() {
                    return written(plain, self.line).map(own);
                }
                let mut call = own(written(&format!("{plain}(0)"), self.line)?);
                match &mut call.kind {
                    ExprKind::Method { args, .. } | ExprKind::Call { args, .. } => *args = held.into_iter().map(|value| Arg { name: None, value }).collect(),
                    _ => return None,
                }
                return Some(call);
            }
            "C" => {
                let name = format!("{MADE}{}", self.word()?.replace(OWN_MARK, &crate::own::OWN.to_string()));
                let count: usize = self.word()?.parse().ok()?;
                let line = self.line;
                let fields = (0..count).map(|_| Some(FieldInit { name: self.word()?.to_string(), value: self.value()?, line })).collect::<Option<_>>()?;
                ExprKind::StructLit { name, fields, id: 0, spread: None, own: Ty::Never }
            }
            _ => return None,
        };
        Some(Expr::new(kind, self.line))
    }
}

/// `Way.Up` becomes the one of the program, not the one of std.
fn mark_root(expr: &mut Expr) {
    match &mut expr.kind {
        ExprKind::Dot(inner, _) | ExprKind::Method { target: inner, .. } => mark_root(inner),
        ExprKind::Name(name) => name.insert(0, crate::own::OWN),
        _ => {}
    }
}

/// The expression that this text is, on this line.
fn written(text: &str, line: usize) -> Option<Expr> {
    fn at(expr: &mut Expr, line: usize) {
        expr.line = line;
        match &mut expr.kind {
            ExprKind::Unary(_, inner) | ExprKind::Dot(inner, _) | ExprKind::Method { target: inner, .. } => at(inner, line),
            ExprKind::Suffixed(inner, ty) => {
                ty.line = line;
                at(inner, line);
            }
            _ => {}
        }
    }
    let mut value = piece(&format!("const X = {text};")).consts.pop()?.value;
    at(&mut value, line);
    Some(value)
}
