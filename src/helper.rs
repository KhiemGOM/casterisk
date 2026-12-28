//! The helper program (docs/const_fn_plan.md): a constant that the evaluator cannot run is computed by the same program with
//! another `main`. It goes through the same checker, writer and `rustc`, it runs, and it prints the values. Each value comes back
//! as a written literal, so the rest of the compiler sees a constant that the user could have written.

use crate::ast::*;
use crate::error::Error;
use crate::named::{self, Named};
use crate::types::{Head, Types};
use crate::writer::RustCode;
use std::collections::{HashMap, HashSet, VecDeque};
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
    /// Out: the constants of `compute` whose value was needed as a number while checking, and what needed it.
    pub needs: Vec<(String, By)>,
    /// Out: the uses of a constant of `wait`, and where they are.
    pub waited: Vec<(String, By)>,
    /// Out: what the methods of the traits give that do not say it (`results.rs`).
    pub results: crate::results::Known,
    /// Out: what has an error in its body.
    pub failed: Vec<By>,
    /// What is checked now.
    pub by: By,
}

impl Plan {
    pub fn need(&mut self, name: &str) {
        self.needs.push((name.to_string(), self.by.clone()));
    }
}

/// A declaration of the program.
#[derive(Debug, Default, Clone, PartialEq)]
pub enum By {
    #[default]
    Nothing,
    Function(DeclId),
    Type(String),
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
///
/// The words of the program give a first guess of what each constant needs (`Words`). A word can mean many things, so the guess may
/// name too much. Then the checked program says it (`look`), and only that makes an error.
pub fn compute(file: &str, parse: &dyn Fn() -> Program, later: &[String], known: &Known) -> Result<Known, Vec<Error>> {
    let words = Words::of(&parse());
    let mut round: Vec<String> = later.to_vec();
    loop {
        let reached = words.reached(&round);
        let mut program = parse();
        put(&mut program, known);
        program.plan.wait = later.iter().filter(|name| !round.contains(name)).cloned().collect();
        prepare(&mut program, &round, &|_| true, &|_, function, owner| reached.words.contains(last(&function.name)) || owner.is_some_and(|owner| reached.words.contains(owner)));
        let (types, errors) = crate::checker::check(&mut program, false);
        // The code of a constant needs the number of another one: that one goes first, with everything that does not need it.
        let needs: Vec<&String> = program.plan.needs.iter().map(|(name, _)| name).filter(|name| reached.consts.contains(*name)).collect();
        if !needs.is_empty() {
            let first: Vec<String> = round.iter().filter(|name| {
                let own = words.reached(std::slice::from_ref(name));
                needs.iter().all(|need| !own.consts.contains(*need))
            }).cloned().collect();
            if first.is_empty() || first.len() == round.len() {
                break;
            }
            round = first;
            continue;
        }
        let code: Vec<Code> = round.iter().map(|name| Code::of(&program, &types, name)).collect();
        if !errors.is_empty() || code.iter().any(|code| !code.cut.is_empty() || code.uses(&program.plan.needs).chain(code.uses(&program.plan.waited)).next().is_some()) {
            break;
        }
        if let Some(error) = code.into_iter().find_map(|code| code.wrong) {
            return Err(vec![clean(error)]);
        }
        return run_checked(file, &program, &types, &round);
    }
    let looks: Vec<(&String, Look)> = later.iter().map(|name| (name, look(parse, name, later, known))).collect();
    let mut round = Vec::new();
    let mut bodies = Bodies::default();
    for (name, look) in &looks {
        if let Look::Ready(own) = look {
            round.push((*name).clone());
            bodies.keep.extend(own.keep.iter().copied());
            bodies.leave.extend(own.leave.iter().copied());
        }
    }
    if round.is_empty() {
        return Err(circles(&parse(), &looks).into_iter().chain(looks.into_iter().flat_map(|(_, look)| if let Look::Wrong(errors) = look { errors } else { Vec::new() })).map(clean).collect());
    }
    let (program, types, errors, _) = with(parse, &round, later, known, &bodies);
    if errors.is_empty() { run_checked(file, &program, &types, &round) } else { Err(errors.into_iter().map(clean).collect()) }
}

/// What the checked program says of one constant.
enum Look {
    /// It needs no other constant, and this is the code that it needs.
    Ready(Bodies),
    /// Its code needs the value of this one.
    Needs(String),
    Wrong(Vec<Error>),
}

/// Which bodies a helper has, by the place of the function in the program.
#[derive(Default)]
struct Bodies {
    keep: HashSet<usize>,
    /// A `const fn` is there when nobody is known to need it, for a size. These cannot be: they have an error as long as another
    /// constant has no value.
    leave: HashSet<usize>,
}

/// The checked helper for `round`, and which function stood where. Every body that is not in `bodies` is cut.
fn with(parse: &dyn Fn() -> Program, round: &[String], later: &[String], known: &Known, bodies: &Bodies) -> (Program, Types, Vec<Error>, Vec<DeclId>) {
    let mut program = parse();
    put(&mut program, known);
    program.plan.wait = later.iter().filter(|name| !round.contains(name)).cloned().collect();
    let places = program.functions.iter().map(|function| function.id).collect();
    prepare(&mut program, round, &|at| !bodies.leave.contains(&at), &|at, _, _| bodies.keep.contains(&at));
    let (types, errors) = crate::checker::check(&mut program, false);
    (program, types, errors, places)
}

/// Follows the code of one constant, from its value to each function that a call in it means. Each function is checked only when
/// the code before it calls it, so no name is taken for another one.
fn look(parse: &dyn Fn() -> Program, name: &str, later: &[String], known: &Known) -> Look {
    let mut bodies = Bodies::default();
    loop {
        let (program, types, errors, places) = with(parse, &[name.to_string()], later, known, &bodies);
        let code = Code::of(&program, &types, name);
        if let Some(need) = code.uses(&program.plan.needs).chain(code.uses(&program.plan.waited)).next() {
            return Look::Needs(need.clone());
        }
        let place = |id: &DeclId| places.iter().position(|other| other == id);
        let before = (bodies.keep.len(), bodies.leave.len());
        bodies.keep.extend(code.cut.iter().filter_map(place));
        bodies.leave.extend(program.plan.failed.iter().filter_map(|by| if let By::Function(id) = by { Some(id) } else { None }).filter(|id| !code.functions.contains(id)).filter_map(place));
        if before != (bodies.keep.len(), bodies.leave.len()) {
            continue;
        }
        if !errors.is_empty() {
            // An error that is not shown must not be the only one.
            let hidden = errors.iter().all(|error| error.code == "poisoned");
            let line = program.consts.iter().find(|item| item.name == name).map_or(1, |item| item.line);
            return Look::Wrong(if hidden { vec![Error::bug(line, "a constant stopped with no error that is shown")] } else { errors });
        }
        return match code.wrong {
            Some(error) => Look::Wrong(vec![error]),
            None if !code.cut.is_empty() => Look::Wrong(vec![Error::bug(1, "a constant was cut off")]),
            None => Look::Ready(bodies),
        };
    }
}

fn needs_itself(name: &str, line: usize) -> Error {
    Error::new(line, "cycle", format!("`{name}` needs itself to get its value"))
}

/// The constants that need themselves: each circle once.
fn circles(program: &Program, looks: &[(&String, Look)]) -> Vec<Error> {
    let needs: HashMap<&String, &String> = looks.iter().filter_map(|(name, look)| if let Look::Needs(need) = look { Some((*name, need)) } else { None }).collect();
    let mut told: Vec<Error> = Vec::new();
    let mut seen: HashSet<&String> = HashSet::new();
    for (name, _) in looks {
        let mut way: Vec<&String> = Vec::new();
        let mut at = *name;
        while seen.insert(at) {
            way.push(at);
            let Some(need) = needs.get(at) else { break };
            at = need;
            if let Some(start) = way.iter().position(|name| *name == at) {
                // The one that the first of them asks for.
                let first = program.consts.iter().filter(|item| way[start..].contains(&&item.name)).min_by_key(|item| item.line);
                let asked = first.and_then(|first| program.consts.iter().find(|item| item.name == *needs[&first.name]));
                told.extend(asked.map(|item| needs_itself(&item.name, item.line)));
                break;
            }
        }
    }
    told
}

/// Runs the checked helper, and reads the values.
fn run_checked(file: &str, program: &Program, types: &Types, round: &[String]) -> Result<Known, Vec<Error>> {
    let mut wanted = Vec::new();
    for name in round {
        let function = program.functions.iter().find(|function| function.name == function_name(name)).expect("prepare made it");
        let ty = function.ret_ty;
        holdable(types, ty, function.line)?;
        wanted.push(Wanted { name: name.clone(), rust: crate::names::fn_name(&function.key), ty: type_name(types, ty), line: function.line });
    }
    let mut code = crate::writer::write_constants(program, types);
    add_main(&mut code, &wanted, types);
    code.text = crate::own::rust(code.text);
    values(file, &code, &wanted)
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

/// The name of the constant that a function of the helper computes. Another function keeps its own name.
pub fn constant_name(function: &str) -> String {
    function.replace(MARK, "")
}

/// The user wrote a constant, so a message speaks of the constant.
fn clean(mut error: Error) -> Error {
    error.message = constant_name(&error.message);
    error
}

// -- Which code a constant can reach -------------------------------------------------------------

/// What each part of the program names, and which parts a word stands for. A part is a function, a type, a trait, a constant or
/// an `import`. Two parts with one name are both taken, so this may find too much and never too little.
struct Words {
    parts: Vec<Said>,
    by_name: HashMap<String, Vec<usize>>,
    /// The constants with this last name: the full name and the part.
    consts: HashMap<String, Vec<(String, usize)>>,
    /// The second names, also those of an `import`.
    aliases: HashSet<String>,
}

/// The names in a piece of the program.
#[derive(Default)]
struct Said {
    /// Every word, also a member after a dot.
    words: HashSet<String>,
    /// `a.b.c`, where a constant can stand. A member of a value is not here.
    paths: HashSet<String>,
}

/// What some constants can reach.
struct Reached {
    words: HashSet<String>,
    /// The full names of the constants that something on the way names.
    consts: HashSet<String>,
}

fn said_in(names: impl FnOnce(&mut dyn FnMut(Named))) -> Said {
    let mut said = Said::default();
    let mut add = |text: &str, whole: bool| {
        for path in text.split(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '?' | '~' | '$' | '#' | '.'))).filter(|path| !path.is_empty()) {
            said.words.extend(path.split('.').filter(|word| !word.is_empty()).map(str::to_string));
            if whole {
                said.paths.insert(path.to_string());
            }
        }
    };
    names(&mut |name| match name {
        Named::Path(path) => add(&path, true),
        Named::Type(name) => add(name, true),
        Named::Member(name) => add(name, false),
        // The functions behind them belong to their type, which is a part of its own.
        Named::Operator | Named::Items => {}
    });
    said
}

impl Words {
    fn of(program: &Program) -> Words {
        let mut all = Words { parts: Vec::new(), by_name: HashMap::new(), consts: HashMap::new(), aliases: HashSet::new() };
        let own = |line: usize| !crate::mode::std_line(line);
        let types: HashSet<&str> = program.structs.iter().map(|decl| last(&decl.name)).chain(program.unions.iter().map(|decl| last(&decl.name))).chain(program.traits.iter().map(|decl| last(&decl.name))).collect();
        for function in program.functions.iter().filter(|function| own(function.line) && !function.test && function.name != "main") {
            // A method also belongs to its type: an operator or a conversion is called without its name.
            let owner = function.scope.last().map(|owner| last(owner)).filter(|owner| types.contains(owner));
            let class = program.structs.iter().find(|decl| decl.name == function.scope.join(".")).map_or(&[][..], |decl| &decl.generics);
            all.add(&[Some(last(&function.name)), owner], |see| named::in_function(function, class, see));
        }
        for decl in program.structs.iter().filter(|decl| own(decl.line)) {
            all.add(&[Some(last(&decl.name))], |see| named::in_struct(decl, see));
        }
        for decl in program.unions.iter().filter(|decl| own(decl.line)) {
            all.add(&[Some(last(&decl.name))], |see| named::in_union(decl, see));
            for case in &decl.cases {
                all.add(&[Some(&case.name)], |see| see(Named::Type(last(&decl.name))));
            }
        }
        for decl in program.traits.iter().filter(|decl| own(decl.line)) {
            all.add(&[Some(last(&decl.name))], |see| named::in_trait(decl, see));
        }
        for block in program.impls.iter().filter(|block| own(block.line)) {
            all.add(&[Some(last(&block.ty))], |see| [&block.ty, &block.trait_name].into_iter().chain(&block.functions).for_each(|name| see(Named::Type(name))));
        }
        for block in program.cond_impls.iter().filter(|block| own(block.line)) {
            let mut names = |see: &mut dyn FnMut(Named)| {
                [&block.class].into_iter().chain(block.traits.iter().map(|(name, _)| name)).chain(&block.functions).for_each(|name| see(Named::Type(name)));
                named::in_generics(&block.generics, see);
            };
            for word in said_in(&mut names).words.iter().filter(|word| types.contains(word.as_str())) {
                all.add(&[Some(word)], &mut names);
            }
        }
        for alias in program.aliases.iter().filter(|alias| own(alias.line)) {
            all.aliases.extend(alias.name.clone());
            all.add(&[alias.name.as_deref()], |see| match &alias.target {
                AliasTarget::Path(path) => see(Named::Path(path.join("."))),
                AliasTarget::Type(ty) => named::in_type(ty, see),
            });
        }
        for item in &program.consts {
            let at = all.add(&[], |see| {
                item.ty.iter().for_each(|ty| named::in_type(ty, see));
                named::in_expr(&item.value, see);
            });
            all.consts.entry(last(&item.name).to_string()).or_default().push((item.name.clone(), at));
        }
        all
    }

    fn add(&mut self, names: &[Option<&str>], code: impl FnOnce(&mut dyn FnMut(Named))) -> usize {
        let at = self.parts.len();
        self.parts.push(said_in(code));
        for name in names.iter().flatten() {
            self.by_name.entry(last(name).to_string()).or_default().push(at);
        }
        at
    }

    /// The constants that this path can mean. `B` can be one of any place. In `a.B` the `a` is its `cat` or its class, or a second name.
    fn meant(&self, path: &str) -> Vec<&(String, usize)> {
        let parts: Vec<&str> = path.split('.').map(crate::own::plain).collect();
        let fits = |at: usize, name: &str| {
            let owner = name.rsplit('.').nth(1).map(crate::own::plain);
            at == 0 || parts[at - 1] == "Self" || owner == Some(parts[at - 1]) || self.aliases.contains(parts[at - 1])
        };
        (0..parts.len()).flat_map(|at| self.consts.get(parts[at]).into_iter().flatten().filter(move |(name, _)| fits(at, name)).collect::<Vec<_>>()).collect()
    }

    /// Everything that the code of these constants can reach.
    fn reached(&self, names: &[String]) -> Reached {
        let mut open: VecDeque<usize> = names.iter().filter_map(|name| self.consts.get(last(name))?.iter().find(|(full, _)| full == name).map(|(_, at)| *at)).collect();
        let mut seen: HashSet<usize> = open.iter().copied().collect();
        let mut found = Reached { words: HashSet::new(), consts: HashSet::new() };
        while let Some(at) = open.pop_front() {
            for word in &self.parts[at].words {
                if found.words.insert(word.clone()) {
                    open.extend(self.by_name.get(word).into_iter().flatten().filter(|part| seen.insert(**part)));
                }
            }
            for (name, part) in self.parts[at].paths.iter().flat_map(|path| self.meant(path)) {
                found.consts.insert(name.clone());
                if seen.insert(*part) {
                    open.push_back(*part);
                }
            }
        }
        found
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
/// `free` says if the `const fn` at this place may stay. `reached` gets the place of a function, the function, and the type that it belongs to.
fn prepare(program: &mut Program, round: &[String], free: &dyn Fn(usize) -> bool, reached: &dyn Fn(usize, &Function, Option<&str>) -> bool) {
    let empty = piece("fn x() { loop { } }").functions.remove(0).body;
    let types: HashSet<String> = program.structs.iter().map(|decl| last(&decl.name).to_string()).chain(program.unions.iter().map(|decl| last(&decl.name).to_string())).chain(program.traits.iter().map(|decl| last(&decl.name).to_string())).collect();
    // `cstar` reports a missing `main` for the program itself.
    if !program.functions.iter().any(|function| function.name == "main") {
        program.functions.push(piece("fn main() { }").functions.remove(0));
    }
    for (at, function) in program.functions.iter_mut().enumerate().filter(|(_, function)| !function.test) {
        let owner = function.scope.last().map(|owner| last(owner)).filter(|owner| types.contains(*owner));
        let needed = function.name != "main" && reached(at, function, owner);
        // A `const fn` may run while the helper itself is compiled, for another constant or a size.
        if needed || function.constant && free(at) || crate::mode::std_line(function.line) || function.native || function.no_body || function.default_body || function.chooses.is_some() {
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
    program.functions.retain(|function| !function.test);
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
        function.body = Block { stmts: Vec::new(), tail: Some(Box::new(item.value.clone())), line: item.line, level: None };
        program.functions.push(function);
    }
    program.plan.compute = round.iter().cloned().collect();
}

fn not_const(name: &str, line: usize) -> Error {
    if let Some(name) = name.strip_prefix("var:") {
        return Error::new(line, "not-const", format!("`{name}` is a `var`, so it has no value yet while compiling"));
    }
    // `Point.==`, as the program wrote it.
    let shown = match (crate::checker::op_symbol(last(name)), name.rsplit_once('.')) {
        ("?", _) => name.to_string(),
        (symbol, Some((owner, _))) => format!("{owner}.{symbol}"),
        (symbol, None) => symbol.to_string(),
    };
    Error::new(line, "not-const", format!("`{}` is not a `const fn`, so it cannot run while compiling", crate::own::plain(&shown).trim_start_matches('$')))
}

/// The code that the value of a constant runs, read from the checked program: what each call in it means.
#[derive(Default)]
struct Code {
    functions: HashSet<DeclId>,
    /// The types that this code can have an object of.
    made: HashSet<String>,
    /// The functions that it calls and whose body was cut.
    cut: Vec<DeclId>,
    /// It calls a function that is no `const fn`. A call that is not written is stopped when it runs (`writer::write_constants`).
    wrong: Option<Error>,
}

impl Code {
    fn of(program: &Program, types: &Types, name: &str) -> Code {
        let functions: HashMap<&str, &Function> = program.functions.iter().map(|function| (function.key.as_str(), function)).collect();
        let is_cut = |function: &Function| !crate::mode::std_line(function.line) && function.body.tail.is_none() && matches!(&function.body.stmts[..], [Stmt::Expr { expr: Expr { kind: ExprKind::Loop { body, .. }, line: 1, .. }, .. }] if body.stmts.is_empty() && body.tail.is_none());
        let mut code = Code::default();
        let mut open = vec![(function_name(name), 0)];
        let mut seen: HashSet<String> = open.iter().map(|(key, _)| key.clone()).collect();
        // The trait methods that it calls on a type that is not known there: the trait, the method and the line.
        let mut bound: Vec<(Option<String>, String, usize)> = Vec::new();
        loop {
            while let Some((key, from)) = open.pop() {
                let Some(function) = functions.get(key.as_str()) else { continue };
                code.functions.insert(function.id);
                if is_cut(function) {
                    code.cut.push(function.id);
                    continue;
                }
                code.made.insert(function.scope.join("."));
                let mut calls = Vec::new();
                function.body.walk(&mut |expr| {
                    // A mistake inside std is shown where the program calls it.
                    let line = if crate::mode::std_line(expr.line) { from } else { expr.line };
                    match &expr.kind {
                        ExprKind::Call { name, .. } | ExprKind::FnName(name) => calls.push((name.strip_prefix("glob.").unwrap_or(name).to_string(), line)),
                        ExprKind::BoundCall { method, by, .. } => bound.push((by.as_ref().map(|by| by.trait_rust.clone()), method.clone(), line)),
                        ExprKind::BoundStatic { method, trait_rust, .. } => bound.push((Some(trait_rust.clone()), method.clone(), line)),
                        ExprKind::StructLit { id, .. } => {
                            code.made.extend(types.structs.get(*id).map(|info| info.name.clone()));
                        }
                        ExprKind::CaseLit { union, .. } => {
                            code.made.insert(types.unions[*union].name.clone());
                        }
                        _ => {}
                    }
                    true
                });
                for (called, line) in calls {
                    match functions.get(called.as_str()) {
                        Some(other) if called == function_name(name) => code.wrong = Some(needs_itself(name, other.line)),
                        Some(other) => code.calls(other, line, &mut seen, &mut open),
                        None if called.starts_with("print") => code.wrong = code.wrong.take().or(Some(not_const(&called, line))),
                        None => {}
                    }
                }
            }
            // A trait method: each type that has an object here can be the one that is called.
            for (of, method, line) in &bound {
                for key in given(types, of.as_deref(), method, &code.made) {
                    if let Some(other) = functions.get(key.as_str()).filter(|other| !crate::mode::std_line(other.line) && !other.no_body) {
                        code.calls(other, *line, &mut seen, &mut open);
                    }
                }
            }
            if open.is_empty() {
                return code;
            }
        }
    }

    /// The code calls this function.
    fn calls(&mut self, other: &Function, line: usize, seen: &mut HashSet<String>, open: &mut Vec<(String, usize)>) {
        // What the checker wrote itself, such as a constructor with `=> default`, only fills fields.
        if !other.constant && !other.default_body {
            self.wrong = self.wrong.take().or(Some(not_const(&other.name, line)));
        } else if seen.insert(other.key.clone()) {
            open.push((other.key.clone(), line));
        }
    }

    /// The constants that this code uses, of all the uses in the program.
    fn uses<'a>(&'a self, all: &'a [(String, By)]) -> impl Iterator<Item = &'a String> {
        all.iter().filter(|(_, by)| match by {
            By::Function(id) => self.functions.contains(id),
            By::Type(name) => self.made.contains(name),
            By::Nothing => false,
        }).map(|(name, _)| name)
    }
}

/// The functions that a call of a trait method can mean, for the types that there is an object of: their keys.
fn given(types: &Types, of: Option<&str>, method: &str, made: &HashSet<String>) -> Vec<String> {
    // The trait and those it builds on.
    let mut traits: Vec<&str> = Vec::new();
    let mut open: Vec<&str> = of.into_iter().collect();
    while let Some(name) = open.pop() {
        let name = name.split('<').next().unwrap_or(name);
        if !traits.contains(&name) {
            traits.push(name);
            open.extend(types.traits.iter().filter(|def| def.rust == name).flat_map(|def| def.supers.iter().map(String::as_str)));
        }
    }
    let rust = crate::names::method_name(method);
    let is_made = |owner: Ty| match types.parts(owner) {
        Some((Head::Struct(id), _)) => made.contains(&types.structs[id].name),
        Some((Head::Union(id), _)) => made.contains(&types.unions[id].name),
        _ => true,
    };
    types.impls.iter().filter(|item| (of.is_none() || traits.contains(&item.trait_rust.as_str())) && is_made(item.owner)).flat_map(|item| {
        let def = types.traits.iter().find(|def| def.rust == item.trait_rust);
        item.methods.iter().filter(|(at, ..)| def.is_some_and(|def| def.methods.get(*at).is_some_and(|given| given.rust == rust))).map(|(_, key, _)| key.clone()).collect::<Vec<_>>()
    }).collect()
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
        // Its text keys are literals, so they may be borrows.
        Some((Head::FixedMap(Some(_)), args)) => holdable(types, args[1], line),
        Some((Head::Ref | Head::RefMut, _)) => Err(borrows()),
        // With type arguments: each of them is held, and the fields are looked at with the arguments still open.
        Some((Head::Union(id), args)) => args_holdable(types, &types.unions[id].params, args, line).and_then(|_| union_holdable(types, id, line)),
        Some((Head::Struct(id), args)) => args_holdable(types, &types.structs[id].params, args, line).and_then(|_| object_holdable(types, id, line)),
        Some((Head::Param(_), _)) => Ok(()),
        Some((Head::Vec | Head::Iter | Head::Slice, _)) => Err(vec![Error::new(line, "not-const", format!("a constant cannot hold a `{}`; an array such as `[1, 2]` can", shown()))]),
        _ => Err(vec![Error::not_supported(line, &format!("a constant of the type `{}` is", shown()))]),
    }
}

/// A size (`const n: usize`) is a number, and every other type argument is a type that a constant can hold.
fn args_holdable(types: &Types, params: &[usize], args: Vec<Ty>, line: usize) -> Result<(), Vec<Error>> {
    params.iter().zip(args).filter(|(param, _)| types.params[**param].const_ty.is_none()).try_for_each(|(_, arg)| holdable(types, arg, line))
}

/// `<P_T: CDump, const P_n: usize>` and `<P_T, P_n>`, for the `impl` of a type with type arguments.
fn dump_header(types: &Types, params: &[usize]) -> (String, String) {
    if params.is_empty() {
        return Default::default();
    }
    let rust = |id: &usize| types.params[*id].rust.clone();
    // With the bounds that the type asks for.
    let front = params.iter().map(|id| match (crate::writer::param_decl(types, *id), types.params[*id].const_ty) {
        (decl, Some(_)) => decl,
        (decl, None) => format!("{decl}{} CDump", if decl.contains(": ") { " +" } else { ":" }),
    });
    (format!("<{}>", front.collect::<Vec<_>>().join(", ")), format!("<{}>", params.iter().map(rust).collect::<Vec<_>>().join(", ")))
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
    read_type(&types.type_text(ty)).map(|(ty, _)| ty)
}

/// A type from its text, with the type arguments of the traits in it (`any Gives<i32>`).
pub fn read_type(text: &str) -> Option<(TypeName, HashMap<String, Vec<TypeName>>)> {
    let mut read = piece(&format!("const X: {text} = 0;"));
    Some((read.consts.pop()?.ty?, read.trait_args))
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
impl<K: CDump, V: CDump, const N: usize> CDump for CFixed<K, V, N> { fn dump(&self, out: &mut String) { out.push_str(&format!("M {N} ")); for (k, v) in &self.0 { k.dump(out); v.dump(out); } } }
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
static CDUMP_AT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
// A function that is no `const fn` starts. The program ends here, so nothing else runs, not even a `drop`.
#[track_caller]
fn cdump_stop(name: &str) -> ! {
    let at = CDUMP_AT.load(std::sync::atomic::Ordering::Relaxed);
    cdump_record(format!("\u{3}F {at} {} {} {name}", std::panic::Location::caller().line(), name.len()));
    std::process::exit(0)
}
fn cdump_one(at: usize, make: fn(&mut String)) {
    CDUMP_AT.store(at, std::sync::atomic::Ordering::Relaxed);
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
    for (_, info) in types.unions.iter().enumerate().filter(|(id, info)| !info.cases.is_empty() && union_holdable(types, *id, 0).is_ok()) {
        let mut arms = String::new();
        for case in &info.cases {
            let names: Vec<String> = (0..case.fields.len()).map(|n| format!("x{n}")).collect();
            let held = if names.is_empty() { String::new() } else { format!("({})", names.join(", ")) };
            let each: String = names.iter().map(|name| format!(" {name}.dump(out);")).collect();
            arms.push_str(&format!("{}::{}{held} => {{ out.push_str(\"U {}.{} {} \");{each} }}\n", info.rust, crate::names::case_name(&case.name), info.name.replace(crate::own::OWN, OWN_MARK), case.name, names.len()));
        }
        let (front, back) = dump_header(types, &info.params);
        code.text.push_str(&format!("impl{front} CDump for {}{back} {{ fn dump(&self, out: &mut String) {{ match self {{ {arms} }} }} }}\n", info.rust));
    }
    for (id, info) in types.structs.iter().enumerate().filter(|(id, _)| object_holdable(types, *id, 0).is_ok()) {
        let mut fields = Vec::new();
        object_fields(types, id, "self", &mut fields);
        let each: String = fields.iter().map(|(name, place)| format!(" out.push_str(\"{name} \"); {place}.dump(out);")).collect();
        let (front, back) = dump_header(types, &info.params);
        code.text.push_str(&format!("impl{front} CDump for {}{back} {{ fn dump(&self, out: &mut String) {{ out.push_str(\"C {} {} \");{each} }} }}\n", info.rust, info.name.replace(crate::own::OWN, OWN_MARK), fields.len()));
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
            "\u{3}P" | "\u{3}F" => {
                let line = answer.word().and_then(|line| line.parse::<usize>().ok()).ok_or_else(missing)?;
                let message = answer.held().ok_or_else(missing)?;
                let line = line.checked_sub(1).and_then(|line| code.lines.get(line)).copied().filter(|line| *line > 0 && !crate::mode::std_line(*line)).unwrap_or(one.line);
                if kind == "\u{3}F" {
                    return Err((at, Some(not_const(message, line))));
                }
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
            "M" => {
                let count: usize = self.word()?.parse().ok()?;
                let (mut keys, mut values) = (Vec::new(), Vec::new());
                for _ in 0..count {
                    keys.push(self.value()?);
                    values.push(Some(self.value()?));
                }
                ExprKind::MapLit { keys, values }
            }
            "U" => {
                let path = self.word()?;
                let held = self.values()?;
                // The first name can have a mark that no program can write: the one of `own::OWN`, or the number of a library.
                let (root, rest) = path.split_once('.')?;
                let root = root.replace(OWN_MARK, &crate::own::OWN.to_string());
                let own = |mut value: Expr| {
                    set_root(&mut value, &root);
                    value
                };
                if held.is_empty() {
                    return written(&format!("x.{rest}"), self.line).map(own);
                }
                let mut call = own(written(&format!("x.{rest}(0)"), self.line)?);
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

/// Gives a path its first name.
fn set_root(expr: &mut Expr, root: &str) {
    match &mut expr.kind {
        ExprKind::Dot(inner, _) | ExprKind::Method { target: inner, .. } => set_root(inner, root),
        ExprKind::Name(name) => *name = root.to_string(),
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
