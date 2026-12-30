//! What is known while compiling: the value of a `const`, of a call of a `const fn`, and of the condition of a `const assert`
//! (spec section 6). One evaluator does all three. It reads the small part of C* that a `const fn` may use there: numbers,
//! `bool`, letters, text, `var`, `mut`, `if`, loops, `return` and calls.
//!
//! The rule: a value is the same as in the running program, or it is an error (`docs/const_fn_plan.md`). So each number has its
//! type with it. Constants are read before the functions are checked, and then the type of `mut r = 1;` is not known yet. So
//! every call runs again at the end on the checked body, where every type is known (`const_runs_check`).

use super::names::Meaning;
use super::*;
use std::rc::Rc;

/// A value with its number type. A number from a literal has none yet, and a value that is no number never has one.
#[derive(Clone, Debug)]
pub(super) struct Known {
    pub(super) value: Value,
    pub(super) prim: Option<Prim>,
    /// `&x`: a borrow has the value of the thing, and it matters only for the version that a call takes.
    pub(super) lent: bool,
}

impl Known {
    fn plain(value: Value) -> Known {
        Known { value, prim: None, lent: false }
    }
}

/// The functions that may run while compiling, and the names of the others, for the messages.
#[derive(Default)]
pub(super) struct ConstDefs {
    functions: Rc<Vec<Function>>,
    /// The name of each version, and which one it is, for those that says `const fn`.
    consts: HashSet<(String, DeclId)>,
    /// The full name of every function, `struct` and union.
    names: HashSet<String>,
    /// The variables outside of functions, which are among those names.
    globals: HashSet<String>,
    /// The functions that an `import` names, by the full name they have there.
    imports: HashMap<String, String>,
    /// The calls that ran before the bodies were checked. They run again at the end.
    runs: Vec<Ran>,
}

impl ConstDefs {
    pub(super) fn has(&self, full: &str) -> bool {
        self.names.contains(full)
    }

    /// `import a.f;` and `import a.*;` in the `cat` with the path `place`, which ends in a dot or is empty. The name of the program
    /// itself wins.
    pub(super) fn import(&mut self, place: &str, name: Option<&str>, target: &str) {
        let start = format!("{target}.");
        let pairs: Vec<(String, String)> = match name {
            Some(name) => vec![(format!("{place}{name}"), target.to_string())],
            None => self.names.iter().filter_map(|full| full.strip_prefix(&start).filter(|rest| !rest.contains('.')).map(|short| (format!("{place}{short}"), full.clone()))).collect(),
        };
        self.imports.extend(pairs.into_iter().filter(|(full, target)| !self.names.contains(full) && self.names.contains(target)));
    }
}

/// A call that ran: the version (name and line), the call as it was written with its values, the arguments in the order of the
/// function, the result, and the `cat` where the call stands.
#[derive(Clone, Debug)]
struct Ran {
    name: String,
    at: DeclId,
    written: Vec<(Option<String>, Known)>,
    marked: bool,
    args: Vec<Known>,
    result: Known,
    line: usize,
    scope: Vec<String>,
}

/// How a block ended. A jump has the number of its loop, because `break(2)` leaves two.
enum Flow {
    Normal(Known),
    Break(usize),
    Continue(usize),
    Return(Known),
}

/// The most steps that one value may take. A loop that never ends is an error, not a hang.
const LIMIT: usize = 20_000_000;

type Frame = Vec<HashMap<String, Known>>;

struct Run<'a> {
    checker: &'a mut Checker,
    functions: Rc<Vec<Function>>,
    /// The bodies are checked, so the type of every expression is known.
    typed: bool,
    steps: usize,
    depth: usize,
    /// What the type arguments of the function that runs are: by name, and on a checked body also by their number.
    names: HashMap<String, Prim>,
    fills: HashMap<usize, Ty>,
}

impl Checker {
    /// Remembers the functions as they are written, before their bodies change.
    pub(super) fn const_defs_from(program: &Program) -> ConstDefs {
        let consts: HashSet<(String, DeclId)> = program.functions.iter().filter(|function| function.constant).map(|function| (function.name.clone(), function.id)).collect();
        let mut functions = const_versions(program);
        for function in &mut functions {
            function.key.clear();
        }
        let globals = program.functions.iter().filter(|function| function.global).map(|function| function.name.clone()).collect();
        let names = program.functions.iter().map(|function| &function.name).chain(program.structs.iter().map(|decl| &decl.name)).chain(program.unions.iter().map(|decl| &decl.name));
        ConstDefs { functions: Rc::new(functions), consts, names: names.cloned().collect(), globals, imports: HashMap::new(), runs: Vec::new() }
    }

    /// The versions of a name have their keys now, and checked code calls a version by its key.
    pub(super) fn const_defs_keys(&mut self, program: &Program) {
        let mut functions = (*self.const_defs.functions).clone();
        for function in &mut functions {
            if let Some(same) = program.functions.iter().find(|other| other.name == function.name && other.id == function.id) {
                function.key = same.key.clone();
            }
        }
        self.const_defs.functions = Rc::new(functions);
    }

    /// The value of an expression that must be known while compiling.
    pub(super) fn eval(&mut self, expr: &Expr) -> Result<Value> {
        self.eval_known(expr).map(|known| known.value)
    }

    /// The same, with the type of a number.
    pub(super) fn eval_known(&mut self, expr: &Expr) -> Result<Known> {
        let functions = self.const_defs.functions.clone();
        Run { checker: self, functions, typed: false, steps: 0, depth: 0, names: HashMap::new(), fills: HashMap::new() }.expr(expr, &mut Vec::new())
    }

    /// The value where a type is asked for. `expr` is what gave the value: `1e9` is a whole number in a short form.
    pub(super) fn known_as(&self, expr: &Expr, known: Known, want: Prim) -> Result<Known> {
        let line = expr.line;
        if let (true, None, ExprKind::Float(text)) = (want.is_int(), known.prim, &expr.kind) {
            match whole_short(text) {
                Some(Some(whole)) => return self.fit(Known::plain(Value::Int(whole)), want, line),
                Some(None) => return Err(Error::new(line, "literal-too-big", format!("`{text}` is too big for any whole number type"))),
                None => {}
            }
        }
        self.fit(known, want, line)
    }

    /// The value of the constant that a type names: the `N` of `Mod<N>` and of `[i32; N]`, or a path to it.
    pub(super) fn const_called(&mut self, word: &str, want: Prim, line: usize) -> Result<i128> {
        let mut names = word.split('.');
        let first = Expr::new(ExprKind::Name(names.next().unwrap_or(word).to_string()), line);
        let expr = names.fold(first, |inner, name| Expr::new(ExprKind::Dot(Box::new(inner), name.to_string()), line));
        if matches!(expr.kind, ExprKind::Name(_)) && self.const_at(word).is_none() {
            if self.lookup(word).is_some() {
                return Err(Error::new(line, "not-const", format!("`{word}` is a variable, and this must be known while compiling; make it a `const`")));
            }
            return Err(Error::new(line, "unknown-name", format!("there is no constant or `const` argument called `{word}`")));
        }
        self.const_number(&expr, word, want)
    }

    /// The size `K * 2 - 1` of `[i32; K * 2 - 1]`, kept under its text. `line` is where the type is written this time.
    pub(super) fn long_size(&mut self, text: &str, line: usize) -> Result<i128> {
        let mut size = self.sizes[text].clone();
        size.walk_mut(&mut |part| {
            part.line = line;
            true
        });
        if let Some(error) = self.open_size(&size) {
            return Err(error);
        }
        self.const_number(&size, text, Prim::Usize)
    }

    /// The error for `n + 1` where `n` is a type argument around it: its number is not known here.
    pub(super) fn open_size(&self, size: &Expr) -> Option<Error> {
        let mut open = None;
        size.walk(&mut |part| {
            if let ExprKind::Name(name) = &part.kind {
                if self.type_params.iter().any(|map| map.contains_key(name)) {
                    open = Some(name.clone());
                }
            }
            true
        });
        open.map(|name| Error::not_supported(size.line, &format!("a size that is worked out from `{name}`, which is not known yet here, is")))
    }

    fn const_number(&mut self, expr: &Expr, text: &str, want: Prim) -> Result<i128> {
        let known = self.eval_known(expr)?;
        match self.known_as(expr, known, want)?.value {
            Value::Int(value) => Ok(value),
            _ => Err(Error::new(expr.line, "type-mismatch", format!("`{text}` is not a whole number"))),
        }
    }

    fn fit(&self, known: Known, want: Prim, line: usize) -> Result<Known> {
        if let Some(have) = known.prim.filter(|have| *have != want) {
            let hint = if want.is_int() || want.is_float() { format!(" (write `as {}`)", want.name()) } else { String::new() };
            return Err(Error::new(line, "type-mismatch", format!("this is `{}`, but `{}` is needed here{hint}", have.name(), want.name())));
        }
        self.const_fits(&known.value, want, line)?;
        let value = match known.value {
            Value::Float(v) if want == Prim::F32 => Value::Float(v as f32 as f64),
            value => value,
        };
        Ok(Known { value, prim: (want.is_int() || want.is_float()).then_some(want), lent: known.lent })
    }

    /// Runs every call again on the checked bodies. The type of a variable may come from a line below it, and only now it is
    /// known: `mut r = 200; r = r + 100;` does not fit when a later line makes `r` a `u8`.
    pub(super) fn const_runs_check(&mut self, program: &Program) {
        let runs = std::mem::take(&mut self.const_defs.runs);
        if !self.errors.is_empty() || runs.is_empty() {
            return;
        }
        let functions = self.checked_const_fns(program);
        let mut seen = HashSet::new();
        for ran in runs {
            let Ran { name, at, args, result: before, line, .. } = ran.clone();
            if !seen.insert(format!("{name} {at:?} {:?} {args:?}", ran.written)) {
                continue;
            }
            let Some(index) = functions.iter().position(|function| function.name == name && function.id == at) else { continue };
            // The version that a call in the running program takes, found by the same code.
            let fills = match self.const_call_version(&ran) {
                Ok((key, fills)) if key == functions[index].key => fills,
                Ok((key, _)) => {
                    let message = format!("`{name}` here is the version on line {} while compiling, and a call in the running program takes the one on line {}; write the types of the arguments, such as `5i64`", crate::files::line(functions[index].line), crate::files::line(self.fns[&key].line));
                    self.errors.push(Error::new(line, "type-unknown", message));
                    continue;
                }
                Err(error) => {
                    self.errors.push(error);
                    continue;
                }
            };
            let mut run = Run { checker: self, functions: functions.clone(), typed: true, steps: 0, depth: 0, names: HashMap::new(), fills: HashMap::new() };
            let result = run.run(index, args, line, HashMap::new(), fills);
            match result {
                Ok(after) if format!("{after:?}") == format!("{before:?}") => {}
                Ok(_) => {
                    let message = format!("`{name}` works with a number whose type comes from a later line, or a version that only the whole program tells, and the value depends on it; write the types");
                    self.errors.push(Error::new(line, "type-unknown", message));
                }
                Err(error) => self.errors.push(error),
            }
        }
    }

    /// Checks the call of a constant as if it stood in a function, with its values as literals: which version it is, and what
    /// its type arguments are.
    fn const_call_version(&mut self, ran: &Ran) -> Result<(String, Vec<Ty>)> {
        let line = ran.line;
        let new = |kind: ExprKind| Expr::new(kind, line);
        let literal = |known: &Known| {
            let (text, negative) = match &known.value {
                Value::Int(v) => (ExprKind::Int(v.abs()), *v < 0),
                Value::Float(v) => (ExprKind::Float(format!("{:?}", v.abs())), v.is_sign_negative()),
                Value::Bool(v) => (ExprKind::Bool(*v), false),
                Value::Char(v) => (ExprKind::Char(*v), false),
                Value::Str(v) => (ExprKind::Str(v.clone()), false),
                _ => return None,
            };
            let mut expr = new(text);
            if let Some(prim) = known.prim.filter(|prim| prim.is_int() || prim.is_float()) {
                let name = TypeName { name: prim.name().to_string(), borrowed: false, mutable: false, args: Vec::new(), size: None, line };
                expr = new(ExprKind::Suffixed(Box::new(expr), name));
            }
            if negative {
                expr = new(ExprKind::Unary(UnOp::Neg, Box::new(expr)));
            }
            Some(if known.lent { new(ExprKind::Unary(UnOp::Borrow, Box::new(expr))) } else { expr })
        };
        let mut args = Vec::new();
        for (name, known) in &ran.written {
            let Some(value) = literal(known) else { return Err(Error::new(line, "not-const", "a value of this type cannot be used while compiling; numbers, `bool`, `char` and text can")) };
            args.push(Arg { name: name.clone(), value });
        }
        let mut call = new(ExprKind::Call { name: format!("glob.{}", ran.name), marked: ran.marked, args, opens: false, fills: Vec::new() });
        self.scopes = vec![HashMap::new()];
        self.lambdas.clear();
        self.checks.clear();
        self.unknowns.clear();
        self.trusting = 0;
        let outer = std::mem::replace(&mut self.scope, ran.scope.clone());
        let checked = self.expr(&mut call, None).and_then(|_| self.finish_checks());
        self.scope = outer;
        self.first_panic = None;
        checked?;
        let inner = match call.kind { ExprKind::Typed(inner, ..) => inner.kind, kind => kind };
        let ExprKind::Call { name, fills, .. } = inner else { return Err(Error::bug(line, "a call in a constant that is no call after it was checked")) };
        let key = name.strip_prefix("glob.").unwrap_or(&name).to_string();
        Ok((key, fills.into_iter().map(|fill| self.settled_type(fill)).collect()))
    }

    /// The code of a constant such as `Some(3)` is checked at each use. One that nobody uses is checked here.
    pub(super) fn const_literals_check(&mut self, program: &Program) {
        for (index, item) in program.consts.iter().enumerate() {
            if !matches!(self.const_state[index], ConstState::Done(Value::Written, _)) || crate::mode::std_line(item.line) {
                continue;
            }
            self.scopes = vec![HashMap::new()];
            self.lambdas.clear();
            self.checks.clear();
            self.unknowns.clear();
            self.trusting = 0;
            let outer = std::mem::replace(&mut self.scope, item.scope.clone());
            let checked = self.const_use(&format!("glob.{}", item.name), item.line, None).and_then(|_| self.finish_checks());
            self.scope = outer;
            self.first_panic = None;
            if let Err(error) = checked {
                self.errors.push(error);
            }
        }
    }

    fn checked_const_fns(&self, program: &Program) -> Rc<Vec<Function>> {
        Rc::new(const_versions(program))
    }

    /// Runs one `const assert` with these numbers. The text says why it is false.
    pub(super) fn const_assert_run(&mut self, assert: &crate::ast::ConstAssert, numbers: &[(usize, i64)], functions: &Rc<Vec<Function>>, typed: bool) -> Result<Option<String>> {
        let mut frame = HashMap::new();
        for (id, number) in numbers {
            let (name, Some(prim)) = (self.types.params[*id].name.clone(), self.types.params[*id].const_ty) else { continue };
            let known = match prim {
                Prim::Bool => Known::plain(Value::Bool(*number != 0)),
                Prim::Char => Known::plain(Value::Char(u32::try_from(*number).ok().and_then(char::from_u32).unwrap_or_default())),
                _ => Known { value: Value::Int(*number as i128), prim: Some(prim), lent: false },
            };
            frame.insert(name, known);
        }
        let outer = std::mem::replace(&mut self.scope, assert.class.split('.').filter(|part| !part.is_empty()).map(str::to_string).collect());
        let mut run = Run { checker: self, functions: functions.clone(), typed, steps: 0, depth: 0, names: HashMap::new(), fills: HashMap::new() };
        let mut scopes: Frame = vec![frame];
        let outcome = run.expr(&assert.cond, &mut scopes).and_then(|known| match known.value {
            Value::Bool(true) => Ok(None),
            Value::Bool(false) => match &assert.msg {
                Some(msg) => {
                    let known = run.expr(msg, &mut scopes)?;
                    Ok(Some(show(&known, "").unwrap_or_default()))
                }
                None => Ok(Some(format!("the `const assert` on line {} is false", crate::files::line(assert.line)))),
            },
            _ => Err(Error::new(assert.line, "type-mismatch", "a `const assert` needs a `bool`")),
        });
        self.scope = outer;
        outcome
    }

    /// The functions that a `const assert` can call. With an error in a body, not every type is known.
    pub(super) fn assert_functions(&self, program: &Program) -> (Rc<Vec<Function>>, bool) {
        let typed = self.errors.is_empty();
        (if typed { self.checked_const_fns(program) } else { self.const_defs.functions.clone() }, typed)
    }
}

/// Every version of the names that have a `const fn`. In a block of std text `self` gets its type here: the number of the block, or
/// the text and the letter that the block is for.
fn const_versions(program: &Program) -> Vec<Function> {
    let names: HashSet<&String> = program.functions.iter().filter(|function| function.constant).map(|function| &function.name).collect();
    let mut functions: Vec<Function> = program.functions.iter().filter(|function| names.contains(&function.name)).cloned().collect();
    for function in &mut functions {
        let Some(owner) = std_block(&function.scope) else { continue };
        let cond: Vec<Generic> = function.cond.drain(..).collect();
        let me = if owner == "$Num" { cond.first().or(function.generics.first()).map(|generic| generic.name.clone()).unwrap_or_default() } else { owner.to_string() };
        function.generics.splice(0..0, cond);
        if let Some(param) = function.params.first_mut().filter(|param| param.name == "self") {
            param.ty.name = me;
        }
    }
    functions
}

/// The block of std text for a built-in type that a function stands in.
fn std_block(scope: &[String]) -> Option<&str> {
    match scope {
        [only] if only == "$Num" || crate::native::TEXT_TYPES.contains(&only.as_str()) => Some(only),
        _ => None,
    }
}

/// The text of a value as `f"{x}"` writes it, with what stands after the `:` (`check_format` has the rules).
fn show(known: &Known, format: &str) -> Option<String> {
    let number = matches!(known.value, Value::Int(_) | Value::Float(_));
    let (side, rest) = match format.strip_prefix('<') {
        Some(rest) => ('<', rest),
        None => match format.strip_prefix('>') {
            Some(rest) => ('>', rest),
            None => (if number { '>' } else { '<' }, format),
        },
    };
    let (width, precision) = rest.split_once('.').map_or((rest, None), |(width, precision)| (width, Some(precision)));
    let zeros = number && width.len() > 1 && width.starts_with('0');
    let width: usize = if width.is_empty() { 0 } else { width.parse().ok()? };
    let precision: Option<usize> = match precision {
        Some(digits) => Some(digits.parse().ok()?),
        None => None,
    };
    let text = match (&known.value, precision) {
        (Value::Int(v), None) => v.to_string(),
        (Value::Float(v), None) if known.prim == Some(Prim::F32) => (*v as f32).to_string(),
        (Value::Float(v), None) => v.to_string(),
        (Value::Float(v), Some(digits)) => format!("{v:.digits$}"),
        (Value::Bool(v), None) => v.to_string(),
        (Value::Char(v), None) => v.to_string(),
        (Value::Str(v), None) => v.clone(),
        _ => return None,
    };
    let missing = width.saturating_sub(text.chars().count());
    Some(match (zeros, side) {
        (true, _) if text.starts_with('-') => format!("-{}{}", "0".repeat(missing), &text[1..]),
        (true, _) => "0".repeat(missing) + &text,
        (_, '<') => text + &" ".repeat(missing),
        _ => " ".repeat(missing) + &text,
    })
}

/// `x as T` (spec section 1, "Converting numbers"): a whole number wraps around, and a decimal stops at the ends.
fn cast(known: &Known, to: Prim) -> Option<Known> {
    let whole = match known.value {
        Value::Int(v) => Some(v),
        Value::Bool(v) => Some(v as i128),
        Value::Char(v) => Some(v as i128),
        _ => None,
    };
    let value = match (whole, &known.value) {
        (Some(v), _) if to.is_int() => {
            let (low, high) = to.range();
            Value::Int((v - low).rem_euclid(high - low + 1) + low)
        }
        (Some(v), Value::Int(_)) if to == Prim::F32 => Value::Float(v as f32 as f64),
        (Some(v), Value::Int(_)) if to == Prim::F64 => Value::Float(v as f64),
        // Rust's own `as` cuts the fraction off, gives 0 for NaN and stops at the ends.
        (None, Value::Float(v)) if to.is_int() => Value::Int((*v as i128).clamp(to.range().0, to.range().1)),
        (None, Value::Float(v)) if to == Prim::F32 => Value::Float(*v as f32 as f64),
        (None, Value::Float(v)) if to == Prim::F64 => Value::Float(*v),
        _ => return None,
    };
    Some(Known { value, prim: Some(to), lent: false })
}

/// `a.b.c` as its names, when it is only names.
fn path_of(expr: &Expr) -> Option<Vec<String>> {
    match &expr.kind {
        ExprKind::Name(name) => Some(vec![name.clone()]),
        ExprKind::Dot(inner, name) => {
            let mut path = path_of(inner)?;
            path.push(name.clone());
            Some(path)
        }
        _ => None,
    }
}

/// What is left of a number in this type. The widest number holds a multiple of every type, so a sum that wrapped there stays right.
fn wrapped(value: i128, prim: Prim) -> i128 {
    let (low, high) = prim.range();
    (value.wrapping_sub(low)).rem_euclid(high - low + 1) + low
}

/// The operator of a method such as `op_add`, which is what `+` on a type argument calls.
fn bound_op(method: &str) -> Option<BinOp> {
    Some(match method {
        "op_add" => BinOp::Add,
        "op_sub" => BinOp::Sub,
        "op_mul" => BinOp::Mul,
        "op_div" => BinOp::Div,
        "op_rem" => BinOp::Rem,
        _ => return None,
    })
}

fn find(scopes: &Frame, name: &str) -> Option<Known> {
    scopes.iter().rev().find_map(|scope| scope.get(name).cloned())
}

impl Run<'_> {
    /// This evaluator cannot run it. For a constant of the program a helper program then does it (`helper.rs`), so the message is
    /// for the other places: a `const` inside a function, a size, a `const` argument.
    fn not_const(&self, line: usize, _scopes: &Frame) -> Error {
        self.beyond(Error::new(line, "not-const", "this is too much for the place where it stands; give it a name with a `const` outside of every function, and use that name here"))
    }

    fn beyond(&self, error: Error) -> Error {
        self.checker.const_beyond.set(true);
        error
    }

    /// A literal of a bigger type, when each part of it is known. `parts` are its values.
    fn written<'e>(&mut self, parts: impl IntoIterator<Item = &'e Expr>, line: usize, scopes: &mut Frame) -> Result<Known> {
        if !scopes.is_empty() {
            return Err(self.not_const(line, scopes));
        }
        for part in parts {
            self.expr(part, scopes)?;
        }
        Ok(Known::plain(Value::Written))
    }

    /// Is this the path of a case of a union or an `enum`?
    fn case_of(&self, path: &[String]) -> bool {
        let Some((case, owner)) = path.split_last() else { return false };
        let full = self.checker.full_of(&owner.join("."));
        !owner.is_empty() && self.checker.union_ids.get(&full).is_some_and(|id| self.checker.union_decls[*id].cases.iter().any(|one| one.name == *case))
    }

    fn tick(&mut self, line: usize) -> Result<()> {
        self.steps += 1;
        if self.steps > LIMIT {
            return Err(Error::new(line, "not-const", "this takes too long to run while compiling"));
        }
        Ok(())
    }

    /// A number whose type the checker found: a literal, or a variable that gets its type from a later line.
    fn settle(&mut self, known: Known, ty: Ty, expr: &Expr) -> Result<Known> {
        let ty = if self.typed && !self.fills.is_empty() { self.checker.subst(ty, &self.fills) } else { ty };
        let prim = self.checker.types.prim(self.checker.peel(ty).0);
        if !self.typed || known.prim.is_some() || !matches!(known.value, Value::Int(_) | Value::Float(_)) || !(prim.is_int() || prim.is_float()) {
            return Ok(known);
        }
        self.checker.known_as(expr, known, prim)
    }

    /// The simple type that is written, or why a value of this type cannot be there while compiling.
    fn prim_of(&mut self, name: &TypeName) -> Result<Prim> {
        if name.args.is_empty() && !name.mutable {
            if let Some(prim) = self.names.get(&name.name) {
                return Ok(*prim);
            }
            // `&i32` has the value of the number.
            if let Some(prim) = Prim::from_name(&name.name).filter(|prim| name.borrowed && *prim != Prim::Str) {
                return Ok(prim);
            }
        }
        if name.args.is_empty() && !name.mutable {
            match Prim::from_name(&name.name) {
                Some(Prim::Str) if name.borrowed => return Ok(Prim::RefStr),
                Some(prim) if !name.borrowed => return Ok(prim),
                _ => {}
            }
            if !name.borrowed {
                if let Ok(Ty::Prim(prim)) = self.checker.resolve_type(name) {
                    return Ok(prim);
                }
            }
        }
        Err(self.beyond(Error::new(name.line, "not-const", "a value of this type cannot be used while compiling; numbers, `bool`, `char` and text can")))
    }

    fn block(&mut self, block: &Block, scopes: &mut Frame) -> Result<Flow> {
        scopes.push(HashMap::new());
        self.checker.scope.extend(block.level.clone());
        let result = self.block_inner(block, scopes);
        if block.level.is_some() {
            self.checker.scope.pop();
        }
        scopes.pop();
        result
    }

    fn block_inner(&mut self, block: &Block, scopes: &mut Frame) -> Result<Flow> {
        for stmt in &block.stmts {
            match stmt {
                Stmt::Let { name, init, ty, var_ty, .. } => {
                    let mut known = self.expr(init, scopes)?;
                    if let Some(ty) = ty {
                        let want = self.prim_of(ty)?;
                        known = self.checker.known_as(init, known, want)?;
                    }
                    let known = self.settle(known, *var_ty, init)?;
                    scopes.last_mut().expect("a scope").insert(name.clone(), known);
                }
                Stmt::Expr { expr, .. } => match self.flow(expr, scopes)? {
                    Flow::Normal(_) => {}
                    other => return Ok(other),
                },
                Stmt::LetPat { line, .. } => return Err(self.not_const(*line, scopes)),
            }
        }
        match &block.tail {
            Some(tail) => self.flow(tail, scopes),
            None => Ok(Flow::Normal(Known::plain(Value::Void))),
        }
    }

    fn test(&mut self, cond: &Expr, scopes: &mut Frame) -> Result<bool> {
        match self.expr(cond, scopes)?.value {
            Value::Bool(test) => Ok(test),
            _ => Err(Error::new(cond.line, "type-mismatch", "this must be a `bool`")),
        }
    }

    /// Runs the body of a loop once. Some(flow) when the loop is over, and `flow` is how.
    fn turn(&mut self, id: usize, body: &Block, scopes: &mut Frame) -> Result<Option<Flow>> {
        Ok(match self.block(body, scopes)? {
            Flow::Break(target) if target == id => Some(Flow::Normal(Known::plain(Value::Void))),
            Flow::Continue(target) if target == id => None,
            Flow::Normal(_) => None,
            other => Some(other),
        })
    }

    /// An expression that may `return`, `break` or `continue`.
    fn flow(&mut self, expr: &Expr, scopes: &mut Frame) -> Result<Flow> {
        self.tick(expr.line)?;
        let void = || Flow::Normal(Known::plain(Value::Void));
        match &expr.kind {
            ExprKind::Return(value) => Ok(Flow::Return(match value {
                Some(value) => self.expr(value, scopes)?,
                None => Known::plain(Value::Void),
            })),
            ExprKind::Break { target } => Ok(Flow::Break(*target)),
            ExprKind::Continue { target } => Ok(Flow::Continue(*target)),
            ExprKind::Block(block) | ExprKind::Trust(block) => self.block(block, scopes),
            ExprKind::If { cond, then, otherwise } => {
                if self.test(cond, scopes)? {
                    return self.block(then, scopes);
                }
                match otherwise {
                    Some(otherwise) => self.flow(otherwise, scopes),
                    None => Ok(void()),
                }
            }
            ExprKind::While { id, cond, body } => {
                while self.test(cond, scopes)? {
                    self.tick(expr.line)?;
                    if let Some(flow) = self.turn(*id, body, scopes)? {
                        return Ok(flow);
                    }
                }
                Ok(void())
            }
            ExprKind::Loop { id, body } => loop {
                self.tick(expr.line)?;
                if let Some(flow) = self.turn(*id, body, scopes)? {
                    return Ok(flow);
                }
            },
            ExprKind::For { id, name, from, to, inclusive, after, body, var_ty, .. } => {
                let (low, high) = (self.expr(from, scopes)?, self.expr(to, scopes)?);
                let (low, high) = (self.settle(low, *var_ty, from)?, self.settle(high, *var_ty, to)?);
                let (low, high, prim) = self.same_type(low, high, expr.line)?;
                let (Value::Int(low), Value::Int(high)) = (low, high) else { return Err(self.not_const(expr.line, scopes)) };
                let end = if *inclusive { high + 1 } else { high };
                let mut at = if *after { low + 1 } else { low };
                while at < end {
                    self.tick(expr.line)?;
                    scopes.push(HashMap::from([(name.clone(), Known { value: Value::Int(at), prim, lent: false })]));
                    let flow = self.turn(*id, body, scopes);
                    scopes.pop();
                    if let Some(flow) = flow? {
                        return Ok(flow);
                    }
                    at += 1;
                }
                Ok(void())
            }
            _ => Ok(Flow::Normal(self.expr(expr, scopes)?)),
        }
    }

    /// An expression with a value. `scopes` is empty for a constant of the program: no function is around it.
    fn expr(&mut self, expr: &Expr, scopes: &mut Frame) -> Result<Known> {
        let _file = crate::files::at(expr.line);
        self.tick(expr.line)?;
        let known = self.expr_inner(expr, scopes)?;
        self.settle(known, expr.ty, expr)
    }

    fn expr_inner(&mut self, expr: &Expr, scopes: &mut Frame) -> Result<Known> {
        let line = expr.line;
        // `game.N` where `game` is a variable: a `cat game` further out is not meant.
        let of_value = matches!(expr.kind, ExprKind::Dot(..)) && path_of(expr).is_some_and(|path| self.front_is_value(&path[0], scopes));
        Ok(Known::plain(match &expr.kind {
            ExprKind::Int(v) => Value::Int(*v),
            ExprKind::Float(text) => Value::Float(text.parse().map_err(|_| self.not_const(line, scopes))?),
            ExprKind::Bool(b) => Value::Bool(*b),
            ExprKind::Char(c) => Value::Char(*c),
            ExprKind::Str(text) => Value::Str(text.clone()),
            ExprKind::FStr(parts) => {
                let mut out = String::new();
                for part in parts {
                    let (code, format) = match part {
                        FPart::Text(text) => {
                            out.push_str(text);
                            continue;
                        }
                        FPart::Code(code) => (code, ""),
                        FPart::Format(code, format) => (code, format.as_str()),
                    };
                    let known = self.expr(code, scopes)?;
                    let format = match format.strip_prefix('=') {
                        Some(name) => {
                            out.push_str(&format!("{name}="));
                            ""
                        }
                        None => format,
                    };
                    out.push_str(&show(&known, format).ok_or_else(|| self.not_const(code.line, scopes))?);
                }
                Value::Str(out)
            }
            // `5u8` has its type already, and `1e9u64` is a whole number in a short form.
            ExprKind::Suffixed(inner, name) => {
                let prim = self.prim_of(name)?;
                if let (true, ExprKind::Float(text)) = (prim.is_int(), &inner.kind) {
                    if whole_short(text).is_none() {
                        return Err(Error::new(line, "type-mismatch", format!("`{text}` is a decimal, and a decimal never becomes a whole number")));
                    }
                }
                let value = match (&inner.kind, prim.is_float()) {
                    (ExprKind::Int(v), true) => Value::Float(*v as f64),
                    _ => self.expr_inner(inner, scopes)?.value,
                };
                return self.checker.known_as(inner, Known::plain(value), prim);
            }
            // `i64.MAX` as it is written, and as the checker leaves it.
            ExprKind::Dot(inner, name) if limit_of(inner, name).is_some() => {
                let (prim, name) = limit_of(inner, name).expect("checked above");
                return Ok(Known { value: limit_value(prim, &name), prim: Some(prim), lent: false });
            }
            ExprKind::Limit { prim, name } => return Ok(Known { value: limit_value(*prim, name), prim: Some(*prim), lent: false }),
            ExprKind::Dot(..) => match if of_value { None } else { self.checker.dotted_const(expr, line)? } {
                Some(index) => return self.constant(index),
                None if scopes.is_empty() && !of_value && path_of(expr).is_some_and(|path| self.case_of(&path)) => Value::Written,
                None if scopes.is_empty() => return Err(self.beyond(Error::new(line, "not-const", "this is not a constant, and a constant must be known while compiling"))),
                None => return Err(self.not_const(line, scopes)),
            },
            ExprKind::Name(name) => return self.name(name, line, scopes),
            ExprKind::None | ExprKind::Order(_) => return self.written([], line, scopes),
            ExprKind::Some(inner) | ExprKind::Ok(inner) | ExprKind::Err(inner) if !matches!(inner.kind, ExprKind::Unit) => return self.written([&**inner], line, scopes),
            ExprKind::Tuple(items) | ExprKind::ArrayLit(items) if !items.iter().any(|item| matches!(item.kind, ExprKind::Spread { .. })) => return self.written(items, line, scopes),
            // An object that the helper made.
            ExprKind::StructLit { name, .. } if name.starts_with(crate::helper::MADE) => Value::Written,
            ExprKind::ArrayFill { value, len } => return self.written([&**value, &**len], line, scopes),
            ExprKind::Method { target, path, marked: false, args, .. } if scopes.is_empty() && path_of(target).is_some_and(|front| self.case_of(&[front, path.clone()].concat())) => {
                return self.written(args.iter().map(|arg| &arg.value), line, scopes);
            }
            ExprKind::MapLit { keys, values } if !keys.is_empty() && scopes.is_empty() => {
                let mut seen = HashSet::new();
                for (key, value) in keys.iter().zip(values) {
                    let Some(value) = value else { return Err(self.not_const(line, scopes)) };
                    let mut key = key.clone();
                    self.checker.const_key(&mut key)?;
                    let key = &key;
                    let text = literal_key(key).ok_or_else(|| self.not_const(line, scopes))?;
                    if !seen.insert(text.clone()) {
                        let message = format!("the key {text} is written twice; a fixed map has each key once");
                        return Err(Error::new(key.line, "bad-key", message));
                    }
                    self.expr(value, scopes)?;
                    self.expr(key, scopes)?;
                }
                Value::Written
            }
            // `Regex(r"\d+")`: the pattern is checked here, and each use writes the call again.
            ExprKind::Call { name, args, .. } if scopes.is_empty() && self.checker.pattern_call(name) => {
                self.checker.regex_pattern(args, line)?;
                Value::Written
            }
            ExprKind::Call { name, marked, args, fills, .. } => return self.call(name, *marked, args, fills, line, scopes),
            // `game.speed(3)`: a function in a `cat`.
            ExprKind::Method { target, path, marked, args, .. } => {
                match path_of(target) {
                    Some(mut names) if !self.has_value(target, &names[0], line, scopes)? => {
                        // `game.LIVES.max(3)` and `i8.MIN.abs()`: the first of the names stand for a value.
                        let mut front = (**target).clone();
                        for at in 1..path.len() {
                            front = Expr::new(ExprKind::Dot(Box::new(front), path[at - 1].clone()), target.line);
                            if matches!(self.has_value(&front, &names[0], line, scopes), Ok(true)) {
                                return self.method(&front, &path[at..].join("."), *marked, args, line, scopes);
                            }
                        }
                        if self.front_is_value(&names[0], scopes) {
                            return Err(match self.meaning(&names[0], false, scopes) {
                                Some(Meaning::Const) => self.not_const(line, scopes),
                                meaning => Self::no_constant(&names[0], meaning, line),
                            });
                        }
                        names.extend(path.iter().cloned());
                        return self.call(&names.join("."), *marked, args, &[], line, scopes);
                    }
                    _ => return self.method(target, &path.join("."), *marked, args, line, scopes),
                }
            }
            ExprKind::Cast(inner, to) => {
                let known = self.expr(inner, scopes)?;
                let prim = self.prim_of(to)?;
                if prim == Prim::Str {
                    Value::Str(show(&known, "").ok_or_else(|| self.not_const(line, scopes))?)
                } else {
                    return cast(&known, prim).ok_or_else(|| self.not_const(line, scopes));
                }
            }
            ExprKind::Unary(UnOp::Neg, inner) => {
                // `-128` is one number: 128 alone does not fit in an `i8`.
                let known = if matches!(inner.kind, ExprKind::Int(_) | ExprKind::Float(_)) { self.expr_inner(inner, scopes)? } else { self.expr(inner, scopes)? };
                let value = match known.value {
                    Value::Int(v) => Value::Int(-v),
                    Value::Float(v) => Value::Float(-v),
                    _ => return Err(self.not_const(line, scopes)),
                };
                return self.result(value, known.prim, line);
            }
            ExprKind::Unary(UnOp::Borrow, inner) => return Ok(Known { lent: true, ..self.expr(inner, scopes)? }),
            ExprKind::Unary(UnOp::Deref, inner) => return Ok(Known { lent: false, ..self.expr(inner, scopes)? }),
            // `a + b` where both are a `T`: a method of the bound of `T`, and here the type is known.
            ExprKind::BoundCall { target, method, args, .. } if bound_op(method).is_some() && args.len() < 2 => {
                let (op, left) = (bound_op(method).expect("checked above"), self.expr(target, scopes)?);
                return match args.first() {
                    Some(right) => {
                        let right = self.expr(right, scopes)?;
                        self.binary(op, left, right, line)
                    }
                    None => Err(self.not_const(line, scopes)),
                };
            }
            ExprKind::Unary(UnOp::Not, inner) => Value::Bool(!self.test(inner, scopes)?),
            ExprKind::Binary(BinOp::And, left, right) => Value::Bool(self.test(left, scopes)? && self.test(right, scopes)?),
            ExprKind::Binary(BinOp::Or, left, right) => Value::Bool(self.test(left, scopes)? || self.test(right, scopes)?),
            ExprKind::Binary(op, left, right) => {
                let (left, right) = (self.expr(left, scopes)?, self.expr(right, scopes)?);
                return self.binary(*op, left, right, line);
            }
            ExprKind::Chain { ops, items } => {
                let mut values = Vec::new();
                for item in items {
                    values.push(self.expr(item, scopes)?);
                }
                let mut all = true;
                for (at, op) in ops.iter().enumerate() {
                    all &= matches!(self.binary(*op, values[at].clone(), values[at + 1].clone(), line)?.value, Value::Bool(true));
                }
                Value::Bool(all)
            }
            ExprKind::Assign { op, target, value } => {
                let ExprKind::Name(name) = &target.kind else { return Err(self.not_const(line, scopes)) };
                let new = self.expr(value, scopes)?;
                let Some(old) = find(scopes, name) else { return Err(Error::new(line, "unknown-name", format!("there is no variable called `{name}`"))) };
                let new = match op {
                    Some(op) => self.binary(*op, old, new, line)?,
                    None => match old.prim {
                        Some(prim) => self.checker.known_as(value, new, prim)?,
                        None => new,
                    },
                };
                *scopes.iter_mut().rev().find_map(|scope| scope.get_mut(name)).expect("found above") = new;
                Value::Void
            }
            ExprKind::If { .. } | ExprKind::Block(_) | ExprKind::Trust(_) | ExprKind::While { .. } | ExprKind::Loop { .. } | ExprKind::For { .. } if !scopes.is_empty() => match self.flow(expr, scopes)? {
                Flow::Normal(known) => return Ok(known),
                _ => return Err(Error::new(line, "not-const", "`return`, `break` and `continue` inside a value cannot run while compiling")),
            },
            _ => return Err(self.not_const(line, scopes)),
        }))
    }

    fn constant(&mut self, index: usize) -> Result<Known> {
        let (value, prim) = self.checker.eval_const(index)?;
        Ok(Known { value, prim: prim.filter(|prim| prim.is_int() || prim.is_float()), lent: false })
    }

    fn name(&mut self, name: &str, line: usize, scopes: &Frame) -> Result<Known> {
        if let Some(known) = find(scopes, name) {
            return Ok(known);
        }
        let meaning = self.meaning(name, false, scopes);
        if !matches!(meaning, None | Some(Meaning::Const | Meaning::Param)) {
            return Err(Self::no_constant(name, meaning, line));
        }
        // The body of a `const fn` does not see the names of the function that is being checked.
        let index = if scopes.is_empty() { self.checker.const_at(name) } else { self.checker.const_index.get(&self.checker.full_of(name)).copied() };
        if let Some(index) = index {
            return self.constant(index);
        }
        if scopes.is_empty() && matches!(name, "Less" | "Equal" | "Greater") {
            return Ok(Known::plain(Value::Written));
        }
        if scopes.is_empty() {
            return Err(Self::no_constant(name, meaning, line));
        }
        Err(Error::new(line, "unknown-name", format!("there is no variable, `const` argument or constant called `{name}` here")))
    }

    /// The nearest thing with this name, as `value_named` says it. The body of a `const fn` does not see the variables of the function that
    /// is being checked, and its own ones are in `scopes`. The functions of the program are not all known yet when a size asks for one.
    fn meaning(&self, name: &str, call: bool, scopes: &Frame) -> Option<Meaning> {
        if scopes.is_empty() && !name.starts_with("glob.") {
            if let Some(local) = self.checker.nearest_local(name) {
                return Some(if local.constant.is_some() { Meaning::Const } else { Meaning::Local });
            }
            if self.checker.param_named(name) {
                return Some(Meaning::Param);
            }
        }
        let at = |full: &str| {
            if self.checker.const_defs.globals.contains(full) {
                return Some(Meaning::Global);
            }
            let function = || (self.checker.const_defs.names.contains(full) || self.checker.const_defs.imports.contains_key(full)).then_some(Meaning::Function);
            let found = self.checker.value_named(&format!("glob.{full}"));
            // A function with an `@` can have the name of a constant in the same place.
            if call && found == Some(Meaning::Const) { function().or(found) } else { found.or_else(function) }
        };
        match name.strip_prefix("glob.") {
            Some(full) => at(full),
            None => crate::files::places(&self.checker.scope, name).find_map(|full| at(&full)),
        }
    }

    /// Is the first name of `a.b.c` a value, and no `cat` or type? Then nothing further out with that name is meant.
    fn front_is_value(&self, front: &str, scopes: &Frame) -> bool {
        find(scopes, front).is_some() || matches!(self.meaning(front, false, scopes), Some(Meaning::Local | Meaning::Const | Meaning::Global))
    }

    /// The error for a name that has a meaning, but none that is known while compiling.
    fn no_constant(name: &str, meaning: Option<Meaning>, line: usize) -> Error {
        let name = name.strip_prefix("glob.").unwrap_or(name);
        let what = match meaning {
            Some(Meaning::Function) => "a function, not a constant",
            Some(Meaning::Struct(_) | Meaning::Union(_) | Meaning::TypeAlias) => "a type, not a constant",
            Some(Meaning::Cat) => "a `cat`, not a constant",
            _ => "not a constant",
        };
        Error::new(line, "not-const", format!("`{name}` is {what}, and a constant must be known while compiling"))
    }

    /// Do these names stand for a value? `N` of `N.abs()` does, and `game` of `game.speed()` does not.
    fn has_value(&mut self, target: &Expr, first: &str, line: usize, scopes: &Frame) -> Result<bool> {
        Ok(find(scopes, first).is_some()
            || match &target.kind {
                ExprKind::Name(name) if scopes.is_empty() => self.checker.const_at(name).is_some(),
                ExprKind::Name(name) => self.checker.const_index.contains_key(&self.checker.full_of(name)),
                ExprKind::Dot(inner, name) => limit_of(inner, name).is_some() || self.checker.dotted_const(target, line)?.is_some(),
                _ => false,
            })
    }

    /// `x.abs()`: the line of std text for the type of the value. The line must say `const`, as every function here.
    fn method(&mut self, target: &Expr, word: &str, marked: bool, args: &[Arg], line: usize, scopes: &mut Frame) -> Result<Known> {
        let me = self.expr(target, scopes)?;
        let (owner, shown) = match &me.value {
            Value::Int(_) => ("$Num", "a whole number"),
            Value::Float(_) => ("$Num", "a decimal number"),
            Value::Str(_) => ("str", "a text"),
            Value::Char(_) => ("char", "a letter"),
            _ => return Err(self.not_const(line, scopes)),
        };
        let full = format!("{owner}.{word}");
        let no_method = || Error::new(line, "no-method", format!("{shown} has no method `{word}`"));
        let kind = match &me.value {
            Value::Int(_) => "Float",
            _ => "Integer",
        };
        // The lines for the other kind of number do not count.
        let functions = self.functions.clone();
        let other = |at: &usize| owner == "$Num" && functions[*at].generics.first().is_some_and(|generic| generic.bounds.iter().any(|(bound, _)| bound == kind));
        let versions: Vec<usize> = (0..functions.len()).filter(|at| functions[*at].name == full).filter(|at| !other(at)).collect();
        if versions.is_empty() {
            return Err(if self.checker.const_defs.names.contains(&full) && !functions.iter().any(|function| function.name == full) { Self::not_const_fn(word, line) } else { no_method() });
        }
        // `self` is not counted in the message.
        let most = versions.iter().map(|at| functions[*at].params.len() - 1).max().unwrap_or(0);
        if args.len() > most {
            return Err(Error::new(line, "wrong-argument-count", format!("`{word}` takes {most}, but got {}", args.len())));
        }
        let mut all = vec![Arg { name: None, value: target.clone() }];
        all.extend(args.iter().cloned());
        let mut values = vec![me];
        for arg in args {
            values.push(self.expr(&arg.value, scopes)?);
        }
        // `a.div.floor!(b)`: the line gives an `Option`, and the call with `!` panics like `/` does (`number_method`).
        let divides = crate::native::divides_by(&full).filter(|_| marked).and_then(|name| functions[versions[0]].params.iter().position(|param| param.name == name));
        if divides.and_then(|at| values.get(at)).is_some_and(|by| matches!(by.value, Value::Int(0))) {
            return Err(Error::new(line, "divide-by-zero", "dividing by zero always panics"));
        }
        self.call_one_of(word, marked && divides.is_none(), &versions, &all, values, Vec::new(), line, scopes)
    }

    /// Both values with one type. A literal takes the type of the other side.
    fn same_type(&self, left: Known, right: Known, line: usize) -> Result<(Value, Value, Option<Prim>)> {
        match (left.prim, right.prim) {
            (Some(a), Some(b)) if a != b => {
                let message = format!("both sides of this must have the same type, but one is `{}` and the other `{}`", a.name(), b.name());
                Err(Error::new(line, "type-mismatch", message))
            }
            (None, Some(prim)) => Ok((self.checker.fit(left, prim, line)?.value, right.value, Some(prim))),
            (Some(prim), None) => Ok((left.value, self.checker.fit(right, prim, line)?.value, Some(prim))),
            (prim, _) => Ok((left.value, right.value, prim)),
        }
    }

    /// The result of a calculation has the type of its sides, and it must fit.
    fn result(&self, value: Value, prim: Option<Prim>, line: usize) -> Result<Known> {
        match (&value, prim) {
            (Value::Int(_) | Value::Float(_), Some(prim)) => self.checker.fit(Known::plain(value), prim, line),
            _ => Ok(Known::plain(value)),
        }
    }

    fn binary(&self, op: BinOp, left: Known, right: Known, line: usize) -> Result<Known> {
        if matches!(left.value, Value::Written) || matches!(right.value, Value::Written) {
            return Err(self.not_const(line, &Vec::new()));
        }
        let (left, right, prim) = self.same_type(left, right, line)?;
        // `MIN / -1` wraps. `+`, `-` and `*` that do not fit are an error in both builds: the value is known here.
        if let (Some(prim), Value::Int(a), Value::Int(b), BinOp::Div) = (prim, &left, &right, op) {
            if *b != 0 {
                return Ok(Known { value: Value::Int(wrapped(a.wrapping_div(*b), prim)), prim: Some(prim), lent: false });
            }
        }
        let value = self.checker.eval_binary(op, left, right, line)?;
        self.result(value, prim, line)
    }

    /// The versions of a function, by the name as it is written where the code stands. Checked code has the key of one version.
    fn versions(&self, name: &str) -> Vec<usize> {
        let absolute = name.strip_prefix("glob.");
        let name = absolute.unwrap_or(name);
        if let Some(at) = self.functions.iter().position(|function| function.key == name && (function.key.contains('#') || self.typed && self.depth > 0)) {
            return vec![at];
        }
        // `area.square` with a variant `area.square.half` is a `cat`, and the plain function in it has its name.
        let called = |full: &str| {
            let own = format!("{full}.{}", full.rsplit('.').next().unwrap_or(full));
            let named = |name: &str| (0..self.functions.len()).filter(|at| self.functions[*at].name == name).collect::<Vec<_>>();
            let found = named(full);
            if found.is_empty() { named(&own) } else { found }
        };
        let scope = &self.checker.scope;
        let depths = if absolute.is_some() { 0 } else { scope.len() };
        for full in crate::files::places(&scope[..depths], name) {
            let found = called(&full);
            // A nearer function that is no `const fn` hides one that is.
            if !found.is_empty() || self.checker.const_defs.names.contains(&full) {
                return found;
            }
            if let Some(target) = self.checker.const_defs.imports.get(&full) {
                return called(target);
            }
        }
        // A name that an `import` gave.
        called(&self.checker.full_of(name))
    }

    fn call(&mut self, name: &str, marked: bool, args: &[Arg], written: &[Ty], line: usize, scopes: &mut Frame) -> Result<Known> {
        let short = name.strip_prefix("glob.").unwrap_or(name);
        let short = short.split('#').next().unwrap_or(short);
        // A checked body names one version. Which one is meant for these types is the choice of `copies.rs`.
        let mut fills = Vec::new();
        let mut name = name.to_string();
        if self.typed && self.depth > 0 {
            let key = name.strip_prefix("glob.").unwrap_or(&name).to_string();
            if self.checker.fns.contains_key(&key) {
                let map = self.fills.clone();
                let given = written.iter().map(|fill| self.checker.subst(*fill, &map)).collect::<Vec<_>>();
                let given = given.into_iter().map(|fill| self.checker.settled_type(fill)).collect();
                let (key, given) = self.checker.best_version(&key, given, line)?;
                (name, fills) = (format!("glob.{key}"), given);
            }
        }
        // A checked body names one version already. Everywhere else the nearest thing with the name counts, also when it cannot be called.
        if !(self.typed && self.depth > 0) && !name.contains(['.', '#']) {
            let meaning = self.meaning(&name, true, scopes);
            let value = find(scopes, &name).is_some() || matches!(meaning, Some(Meaning::Local | Meaning::Const | Meaning::Global));
            if value {
                let what = if meaning == Some(Meaning::Const) && find(scopes, &name).is_none() { "constant" } else { "variable" };
                return Err(Error::new(line, "type-mismatch", format!("`{short}` is a {what}, not a function")));
            }
            if matches!(meaning, Some(Meaning::Struct(_) | Meaning::Union(_) | Meaning::TypeAlias)) {
                return Err(self.not_const(line, scopes));
            }
        }
        let versions = self.versions(&name);
        if versions.is_empty() {
            let known = crate::files::places(&self.checker.scope, short).any(|full| {
                self.checker.const_defs.names.contains(&full) || self.checker.const_defs.imports.contains_key(&full)
            });
            // `print` and the like are part of the language and have no text. A path can be a type of the language too.
            if !known && short != "print" && !short.contains('.') {
                return Err(Error::new(line, "unknown-name", format!("there is no function called `{short}`")));
            }
            // A constructor or a case of a union is no function that could say `const`.
            let full = self.checker.full_of(short);
            if self.checker.struct_ids.contains_key(&full) || self.checker.union_ids.contains_key(&full) || self.case_of(&short.split('.').map(str::to_string).collect::<Vec<_>>()) {
                return Err(self.not_const(line, scopes));
            }
            return Err(Self::not_const_fn(short, line));
        }
        let mut values = Vec::new();
        for arg in args {
            values.push(self.expr(&arg.value, scopes)?);
        }
        self.call_one_of(short, marked, &versions, args, values, fills, line, scopes)
    }

    #[allow(clippy::too_many_arguments)]
    fn call_one_of(&mut self, short: &str, marked: bool, versions: &[usize], args: &[Arg], values: Vec<Known>, fills: Vec<Ty>, line: usize, scopes: &Frame) -> Result<Known> {
        let functions = self.functions.clone();
        let (at, slots) = self.pick(short, marked, versions, args, &values, line)?;
        let function = &functions[at];
        if !self.checker.const_defs.consts.contains(&(function.name.clone(), function.id)) {
            return Err(Self::not_const_fn(short, line));
        }
        if scopes.is_empty() && !self.checker.visible(&function.name, function.public) {
            return Err(Error::new(line, "not-visible", format!("`{short}` is not `pub`, so only the code inside its `cat` can use it")));
        }
        if function.generics.iter().any(|generic| generic.const_ty.is_some()) {
            return Err(self.beyond(Error::not_supported(line, &format!("`{short}` has a number as a type argument, and running it while compiling is"))));
        }
        if function.panics && !marked {
            return Err(Error::new(line, "missing-mark", format!("`{short}` can panic, write `{short}!(...)`")));
        }
        if marked && !function.panics {
            return Err(Error::new(line, "wrong-mark", format!("`{short}` cannot panic, so call it as `{short}(...)`")));
        }
        let mut given = self.bind(function, &slots, &values, line)?;
        // A method that does not depend on the size of the number leaves literals without a type as they are.
        let number = function.generics.first().filter(|_| function.native).map(|generic| generic.name.clone()).unwrap_or_default();
        let loose = slots.iter().zip(&values).filter(|(slot, _)| function.params[**slot].ty.name == number).all(|(_, known)| known.prim.is_none() && matches!(known.value, Value::Int(_) | Value::Float(_)));
        let same = slots.iter().zip(&values).filter(|(slot, _)| function.params[**slot].ty.name == number).all(|(_, known)| matches!(known.value, Value::Int(_)) == matches!(values[0].value, Value::Int(_)));
        if !same && !number.is_empty() && std_block(&function.scope) == Some("$Num") {
            return Err(Error::new(line, "type-mismatch", format!("`{short}` needs numbers of one type")));
        }
        if loose && same && super::const_native::open(&function.name, matches!(values.first(), Some(Known { value: Value::Float(_), .. }))) {
            given.remove(&number);
        }
        let around = std::mem::replace(&mut self.names, given.clone());
        // The arguments in the order of the function. One that is left out has its default, which sees the ones before it.
        let ordered = self.in_order(function, &slots, args, &values);
        self.names = around;
        let full = ordered?;
        let result = self.run(at, full.clone(), line, given, fills)?;
        if self.depth == 0 && !self.typed && std_block(&function.scope).is_none() {
            let written = args.iter().map(|arg| arg.name.clone()).zip(values).collect();
            let scope = self.checker.scope.clone();
            self.checker.const_defs.runs.push(Ran { name: function.name.clone(), at: function.id, written, marked, args: full, result: result.clone(), line, scope });
        }
        Ok(result)
    }

    fn in_order(&mut self, function: &Function, slots: &[usize], args: &[Arg], values: &[Known]) -> Result<Vec<Known>> {
        let mut frame: Frame = vec![HashMap::new()];
        let mut full = Vec::new();
        for (index, param) in function.params.iter().enumerate() {
            let known = match slots.iter().position(|slot| *slot == index) {
                // The type of the number stays open (`call_one_of`).
                Some(given) if function.native && function.generics.first().is_some_and(|generic| generic.name == param.ty.name && !self.names.contains_key(&generic.name)) => values[given].clone(),
                Some(given) => {
                    let want = self.prim_of(&param.ty)?;
                    self.checker.known_as(&args[given].value, values[given].clone(), want)?
                }
                None => {
                    let default = param.default.as_ref().expect("fill_arguments asks for it");
                    let outer = std::mem::replace(&mut self.checker.scope, function.scope.clone());
                    let known = self.expr(default, &mut frame).and_then(|known| {
                        let want = self.prim_of(&param.ty)?;
                        self.checker.known_as(default, known, want)
                    });
                    self.checker.scope = outer;
                    known?
                }
            };
            frame[0].insert(param.name.clone(), known.clone());
            full.push(known);
        }
        Ok(full)
    }

    /// What the type arguments of this function are for these values. A literal without a type gives way to a value that has
    /// one, and alone it is an `i32` or an `f64`, as in a normal call.
    fn bind(&self, function: &Function, slots: &[usize], values: &[Known], line: usize) -> Result<HashMap<String, Prim>> {
        let mut names: HashMap<String, Prim> = HashMap::new();
        for literals in [false, true] {
            for (slot, known) in slots.iter().zip(values) {
                let ty = &function.params[*slot].ty;
                let open = matches!(known.value, Value::Int(_) | Value::Float(_)) && known.prim.is_none();
                if !ty.args.is_empty() || !function.generics.iter().any(|generic| generic.name == ty.name) || open != literals {
                    continue;
                }
                let prim = match (&known.value, known.prim) {
                    (_, Some(prim)) => prim,
                    (Value::Int(_), _) => Prim::I32,
                    (Value::Float(_), _) => Prim::F64,
                    (Value::Bool(_), _) => Prim::Bool,
                    (Value::Char(_), _) => Prim::Char,
                    (Value::Str(_), _) => Prim::Str,
                    _ => return Err(self.beyond(Error::new(line, "not-const", "a value of this type cannot be used while compiling; numbers, `bool`, `char` and text can"))),
                };
                match names.get(&ty.name) {
                    Some(have) if *have != prim && !literals => {
                        let message = format!("`{}` of `{}` is `{}` for one argument and `{}` for another", ty.name, function.name.trim_start_matches("$Num."), have.name(), prim.name());
                        return Err(Error::new(line, "type-mismatch", message));
                    }
                    Some(_) => {}
                    None => {
                        names.insert(ty.name.clone(), prim);
                    }
                }
            }
        }
        Ok(names)
    }

    /// Do the simple types have the bounds of the type arguments, as far as it is known before the program is read? What a block
    /// of the program gives to a simple type is not known yet; then `const_runs_check` sees the difference.
    fn bounds_hold(&mut self, function: &Function, names: &HashMap<String, Prim>, line: usize) -> bool {
        let errors = self.checker.errors.len();
        let params = self.checker.generic_params(function);
        self.checker.errors.truncate(errors);
        let Ok(params) = params else { return false };
        names.iter().all(|(name, prim)| match self.checker.types.parts(params[name]) {
            Some((Head::Param(id), _)) => self.checker.check_bound(Ty::Prim(*prim), id, line).is_ok(),
            _ => true,
        })
    }

    /// Is `a` an `over` version that takes fewer types than `b`, by the types as they are written?
    fn narrower(&self, a: &Function, b: &Function) -> bool {
        let bounds = |function: &Function, name: &str| function.generics.iter().find(|generic| generic.name == name).map(|generic| generic.bounds.iter().map(|(bound, _)| bound.clone()).collect::<Vec<_>>());
        a.over
            && a.params.len() == b.params.len()
            && a.params.iter().zip(&b.params).all(|(x, y)| match (bounds(a, &x.ty.name), bounds(b, &y.ty.name)) {
                _ if x.ty.borrowed != y.ty.borrowed => false,
                (Some(mine), Some(theirs)) => theirs.iter().all(|bound| mine.contains(bound)),
                (None, Some(_)) => true,
                (Some(_), None) => false,
                (None, None) => x.ty.name == y.ty.name,
            })
    }

    fn not_const_fn(name: &str, line: usize) -> Error {
        Error::new(line, "not-const", format!("`{name}` is not a `const fn`, so it cannot run while compiling"))
    }

    /// The version that the arguments fit, and the place of each argument in it.
    fn pick(&mut self, name: &str, marked: bool, versions: &[usize], args: &[Arg], values: &[Known], line: usize) -> Result<(usize, Vec<usize>)> {
        let functions = self.functions.clone();
        let mut good = Vec::new();
        let mut wrong = None;
        for at in versions {
            let names: Vec<String> = functions[*at].params.iter().map(|param| param.name.clone()).collect();
            let defaults: Vec<bool> = functions[*at].params.iter().map(|param| param.default.is_some()).collect();
            // A list of arguments is no value of this evaluator, so the helper program runs such a call.
            if functions[*at].params.iter().any(|param| param.many) {
                return Err(self.beyond(Error::new(line, "not-const", format!("`{name}` takes a list of arguments (`...`), so it cannot run while compiling"))));
            }
            match Checker::fill_places(name, &names, &defaults, None, args, line) {
                Ok(slots) => good.push((*at, slots)),
                Err(error) => wrong = Some(error),
            }
        }
        if good.len() > 1 {
            // Several versions: the types decide, then the mark. A literal is an `i32` or an `f64` when that is a version.
            let mut fits = Vec::new();
            for (at, slots) in good {
                let mut exact = true;
                let mut ok = functions[at].panics == marked;
                let Ok(names) = self.bind(&functions[at], &slots, values, line) else { continue };
                ok = ok && self.bounds_hold(&functions[at], &names, line);
                let around = std::mem::replace(&mut self.names, names);
                for (slot, (arg, value)) in slots.iter().zip(args.iter().zip(values)) {
                    let Ok(want) = self.prim_of(&functions[at].params[*slot].ty) else {
                        ok = false;
                        break;
                    };
                    let ty = &functions[at].params[*slot].ty;
                    let generic = self.names.contains_key(&ty.name);
                    ok &= self.checker.known_as(&arg.value, value.clone(), want).is_ok() && (!ty.borrowed || want == Prim::RefStr || value.lent || matches!(arg.value.kind, ExprKind::Str(_)));
                    exact &= value.prim.is_some() || !matches!(value.value, Value::Int(_) | Value::Float(_)) || matches!(want, Prim::I32 | Prim::F64);
                    exact &= !generic;
                }
                self.names = around;
                if ok {
                    fits.push((exact, at, slots));
                }
            }
            // The more specific version first, then the default type of a literal, as in `pick_version`.
            let winner = fits.iter().position(|(_, at, _)| fits.iter().all(|(_, other, _)| other == at || self.narrower(&functions[*at], &functions[*other])));
            if let (Some(winner), true) = (winner, fits.len() > 1) {
                fits = vec![fits.swap_remove(winner)];
            }
            if fits.len() > 1 && fits.iter().filter(|(exact, ..)| *exact).count() == 1 {
                fits.retain(|(exact, ..)| *exact);
            }
            if fits.len() != 1 {
                return Err(Error::new(line, "type-mismatch", format!("no single version of `{name}` takes these arguments; write their types, such as `5i64`")));
            }
            return Ok(fits.pop().map(|(_, at, slots)| (at, slots)).expect("one is left"));
        }
        good.pop().ok_or_else(|| wrong.expect("there is a version, and it did not fit"))
    }

    /// Runs a function on arguments that fit.
    fn run(&mut self, at: usize, args: Vec<Known>, line: usize, mut names: HashMap<String, Prim>, given: Vec<Ty>) -> Result<Known> {
        if self.depth > 200 {
            return Err(Error::new(line, "not-const", "this calls itself too deep to run while compiling"));
        }
        let functions = self.functions.clone();
        let function = &functions[at];
        if function.native {
            let prim = function.generics.first().and_then(|generic| names.get(&generic.name)).copied();
            let word = function.name.strip_prefix("$Num.").or(function.name.strip_prefix("str.")).or(function.name.strip_prefix("char.")).unwrap_or(&function.name);
            match super::const_native::call(&function.name, prim, &args) {
                super::const_native::Answer::Is(known) => return Ok(known),
                super::const_native::Answer::TooBig => {
                    let of = prim.map_or(String::new(), |prim| format!(" in `{}`", prim.name()));
                    return Err(Error::new(line, "literal-too-big", format!("the result of `{word}` does not fit{of}")));
                }
                super::const_native::Answer::TooLong => return Err(Error::new(line, "not-const", format!("the text that `{word}` makes is too long to make while compiling"))),
                super::const_native::Answer::Missing => {}
            }
        }
        if function.no_body || function.native || function.default_body {
            return Err(self.beyond(Error::new(line, "not-const", format!("`{}` has no body that can run while compiling", function.name))));
        }
        let mut frame: Frame = vec![function.params.iter().zip(args).map(|(param, known)| (param.name.clone(), known)).collect()];
        let fills: HashMap<usize, Ty> = function.generic_ids.iter().copied().zip(given).collect();
        for (generic, id) in function.generics.iter().zip(&function.generic_ids) {
            if let Some(Ty::Prim(prim)) = fills.get(id).map(|ty| self.checker.types.resolved(self.checker.peel(*ty).0)) {
                names.insert(generic.name.clone(), if prim == Prim::RefStr { Prim::Str } else { prim });
            }
        }
        let around = (std::mem::replace(&mut self.names, names), std::mem::replace(&mut self.fills, fills));
        let outer = std::mem::replace(&mut self.checker.scope, function.scope.clone());
        self.depth += 1;
        let result = self.block(&function.body, &mut frame).and_then(|flow| {
            let known = match flow {
                Flow::Normal(known) | Flow::Return(known) => known,
                _ => Known::plain(Value::Void),
            };
            let Some(ret) = &function.ret else { return Ok(Known::plain(Value::Void)) };
            let want = self.prim_of(ret)?;
            let line = function.body.tail.as_ref().map_or(function.line, |tail| tail.line);
            let known = Known { lent: ret.borrowed && ret.name != "str", ..known };
            match &function.body.tail {
                Some(tail) => self.checker.known_as(tail, known, want),
                None => self.checker.fit(known, want, line),
            }
        });
        self.depth -= 1;
        (self.names, self.fills) = around;
        self.checker.scope = outer;
        let result = result.map_err(|mut error| {
            // The mistake may be far from the call, so the message names the call that ran.
            if self.depth == 0 && error.line != line && !error.message.is_empty() {
                error.message.push_str(&format!(" (while compiling the call of `{}` on line {})", function.name, crate::files::line(line)));
            }
            error
        })?;
        if matches!(result.value, Value::Void) && self.depth == 0 {
            return Err(Error::new(line, "not-const", format!("`{}` gives nothing, so it has no value", function.name)));
        }
        Ok(result)
    }
}
