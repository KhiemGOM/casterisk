//! Labels (spec section 8): `#[level(3)]` above a function, a class or a statement.
//!
//! `label level(n: i32);` is kept as a function without a body, and `#[level(3)]` as a call of it that never runs. So the names, the
//! types, the defaults, `pub` and `import` follow the rules of every other call, for a label of std and of a program alike. After the
//! check the declarations leave the program, so no label can change what it does.
//!
//! What the labels of std mean for the compiler is in `Meaning`, and nowhere else.

use super::*;

/// Every warning of the compiler: the names that `allow` takes.
const WARNINGS: &[&str] = &["unused-result", "deprecated", "unused-allow", "label-without-effect", "trait-outside-header"];

/// A checked label: which one it is, its values in the order of the declaration, and its place in `Program::labels`.
struct Found {
    name: String,
    values: Vec<Value>,
    at: usize,
}

/// What is left to do when the bodies are checked.
#[derive(Default)]
pub(super) struct Meaning {
    /// The functions whose result matters, by key, and why.
    pub(super) must_use: HashMap<String, String>,
    /// The functions and the types that are old: by key or name, with the text.
    old: HashMap<String, String>,
    /// The lines of each old type itself, where its own name is no use of it.
    old_lines: HashMap<String, (usize, usize)>,
    /// The functions with a `must_use`: its line, and the keys of the function that it stands on.
    must_use_on: Vec<(usize, Vec<String>)>,
    /// Is there a `deprecated` in the program? Then the places that name a type are kept: the line and the full name.
    watch: bool,
    named: std::collections::BTreeSet<(usize, String)>,
    /// The warning that is hidden, on which lines, and was there one?
    allowed: Vec<(String, usize, usize, usize, bool)>,
    /// An `allow` of a name that is no warning, and the line.
    unknown: Vec<(String, usize)>,
}

impl Meaning {
    pub(super) fn new(program: &Program) -> Meaning {
        // By its name only: no label is checked yet.
        let watch = program.labels.iter().any(|label| matches!(&label.call.kind, ExprKind::Call { name, .. } if name == "deprecated"));
        Meaning { watch, ..Meaning::default() }
    }
}

/// Two declarations of one name: the second one goes, so a use means the first.
pub(super) fn unique(program: &mut Program, errors: &mut Vec<Error>) {
    let mut seen: HashMap<String, (usize, bool)> = HashMap::new();
    program.functions.retain(|function| {
        let Some((line, label)) = seen.get(&function.name).copied() else {
            seen.insert(function.name.clone(), (function.line, function.label));
            return true;
        };
        if !(label || function.label) {
            return true;
        }
        errors.push(Error::new(function.line, "name-taken", format!("`{}` is declared on line {} already, and a label has a name of its own", function.name, crate::files::line(line))));
        false
    });
}

/// How to throw the result of this call away: with a `!` when it has one.
pub(super) fn throw_away(call: &Expr) -> &'static str {
    let marked = matches!(call.kind, ExprKind::Call { marked: true, .. } | ExprKind::Method { marked: true, .. });
    if marked { "name!#(...)" } else { "name#(...)" }
}

/// `: the reason`, or nothing for an empty text.
fn after(text: &str) -> String {
    if text.is_empty() { String::new() } else { format!(": {text}") }
}

impl Checker {
    /// The calls of a `must_use` function whose result is lost when nobody looks at this value: the line, the reason as it is
    /// shown, and how to throw it away. A block, an `if` and a `match` give what stands at the end of each way.
    pub(super) fn must_use_lost(&self, expr: &Expr) -> Vec<(usize, String, &'static str)> {
        if self.meaning.must_use.is_empty() {
            return Vec::new();
        }
        if let Some(reason) = called(expr).and_then(|key| self.meaning.must_use.get(&key)) {
            return vec![(expr.line, after(reason), throw_away(expr))];
        }
        expr.kind.ends().into_iter().flat_map(|end| self.must_use_lost(end)).collect()
    }

    /// A type stands here in the text (`fn f(a: &A)`), for `deprecated`.
    pub(super) fn type_is_named(&mut self, head: &Head, line: usize) {
        if !self.meaning.watch || crate::mode::std_line(line) {
            return;
        }
        let name = match head {
            Head::Struct(id) => &self.types.structs[*id].name,
            Head::Union(id) => &self.types.unions[*id].name,
            _ => return,
        };
        // The functions of the type itself are no use of it.
        if !format!("{}.", self.scope.join(".")).starts_with(&format!("{name}.")) {
            self.meaning.named.insert((line, name.clone()));
        }
    }

    /// `#[slwo]`: no label and no function has this name.
    fn no_such_label(&self, program: &Program, label: &Label) -> Option<Error> {
        let ExprKind::Call { name, .. } = &label.call.kind else { return None };
        let full = self.full_of(name);
        let std = |function: &&Function| crate::mode::std_line(function.line) && last_name(&function.name) == name;
        if self.versions.contains_key(&full) || self.fns.contains_key(&full) || self.cats.contains_key(&full) || self.poisoned_fn(name.trim_end_matches(['!', '?'])) || program.functions.iter().filter(|function| function.label).any(|function| std(&function)) {
            return None;
        }
        // A label in a `cat` needs its path, so only one at the top of the file is a guess.
        let near = program.functions.iter().filter(|function| function.label && (crate::mode::std_line(function.line) || !function.name.contains('.')));
        let near = near.map(|function| last_name(&function.name)).find(|other| name.len() > 2 && cases::close_names(other, name));
        let rest = near.map_or("; a program declares one with `label name(..);`".to_string(), |near| format!(", did you mean `{near}`?"));
        Some(Error::new(label.line, "unknown-name", format!("there is no label called `{name}`{rest}")))
    }

    /// Checks every label, before the bodies.
    pub(super) fn labels(&mut self, program: &Program) {
        let mut found = Vec::new();
        for at in 0..program.labels.len() {
            match self.label(program, at) {
                Ok(label) => found.push(label),
                Err(error) => self.errors.push(error),
            }
        }
        for label in found {
            if let Err(error) = self.label_means(program, &label) {
                self.errors.push(error);
            }
        }
    }

    fn label(&mut self, program: &Program, at: usize) -> Result<Found> {
        let label = &program.labels[at];
        let mut call = label.call.clone();
        // A plain name that no label of the program has is a label of std, also when the program has a function with that name.
        if let ExprKind::Call { name, .. } = &mut call.kind {
            let own = program.functions.iter().any(|function| function.label && !crate::mode::std_line(function.line) && last_name(&function.name) == name);
            let mut std = program.functions.iter().filter(|function| function.label && crate::mode::std_line(function.line));
            if let Some(std) = std.find(|function| !own && last_name(&function.name) == name) {
                *name = format!("glob.{}", std.name);
            }
        }
        self.scopes = vec![HashMap::new()];
        self.lambdas.clear();
        self.checks.clear();
        self.unknowns.clear();
        self.trusting = 0;
        let outer = std::mem::replace(&mut self.scope, label.scope.clone());
        let checked = match self.no_such_label(program, label) {
            Some(error) => Err(error),
            None => self.expr(&mut call, None).and_then(|_| self.finish_checks()),
        };
        let result = checked.and_then(|_| self.label_values(program, label, &call));
        self.scope = outer;
        self.first_panic = None;
        // The `cat` of the labels of std has no name in a program.
        result.map(|(name, values)| Found { name, values, at }).map_err(|mut error| {
            error.message = error.message.replace("$labels.", "");
            error
        })
    }

    /// Which label it is, and the value of every argument. A label is read while compiling, so each one is a constant.
    fn label_values(&mut self, program: &Program, label: &Label, call: &Expr) -> Result<(String, Vec<Value>)> {
        let key = called(call).unwrap_or_default();
        let Some(decl) = program.functions.iter().find(|function| function.label && function.key == key) else {
            let shown = if key.is_empty() { "this".to_string() } else { format!("`{key}`") };
            return Err(Error::new(label.line, "wrong-kind", format!("{shown} is not a label; a program declares one with `label name(..);`")));
        };
        let args = match &label.call.kind {
            ExprKind::Call { args, .. } | ExprKind::Method { args, .. } => args,
            _ => unreachable!("the parser makes a call"),
        };
        let mut values = Vec::new();
        for (place, param) in decl.params.iter().enumerate() {
            let given = args.iter().find(|arg| arg.name.as_deref() == Some(&param.name)).or_else(|| args.get(place).filter(|arg| arg.name.is_none()));
            let value = given.map(|arg| &arg.value).or(param.default.as_ref()).ok_or_else(|| Error::poisoned(label.line))?;
            values.push(self.eval(value)?);
        }
        Ok((if crate::mode::std_line(decl.line) { last_name(&decl.name).to_string() } else { String::new() }, values))
    }

    /// What a label of std asks of the compiler. One of the program has no name here, and asks nothing.
    fn label_means(&mut self, program: &Program, found: &Found) -> Result<()> {
        let label = &program.labels[found.at];
        let text = |at: usize| match found.values.get(at) {
            Some(Value::Str(text)) => text.clone(),
            _ => String::new(),
        };
        let functions = || program.functions.iter().filter(|function| function.labels.contains(&found.at));
        let fits = match found.name.as_str() {
            "allow" => {
                let warning = text(0);
                if !WARNINGS.contains(&warning.as_str()) {
                    self.meaning.unknown.push((warning, label.line));
                    return Ok(());
                }
                self.meaning.allowed.push((warning, label.line, label.last, label.line, false));
                Ok(())
            }
            "must_use" => {
                let keys: Vec<String> = functions().filter(|function| !function.test).map(|function| function.key.clone()).collect();
                let fits = !keys.is_empty();
                self.meaning.must_use_on.push((label.line, keys.clone()));
                self.meaning.must_use.extend(keys.into_iter().map(|key| (key, text(0))));
                if fits { Ok(()) } else { Err("a function") }
            }
            "deprecated" => {
                self.meaning.old_lines.extend(label.on.clone().map(|name| (name, (label.line, label.last))));
                let names: Vec<String> = functions().map(|function| function.key.clone()).chain(label.on.clone()).collect();
                let fits = !names.is_empty();
                self.meaning.old.extend(names.into_iter().map(|name| (name, text(0))));
                if fits { Ok(()) } else { Err("a function or a type") }
            }
            "slow" => {
                let any = program.functions.iter().any(|function| function.test && (label.line..=label.last).contains(&function.line));
                if any { Ok(()) } else { Err("a `test fn`") }
            }
            _ => Ok(()),
        };
        let in_trait = program.traits.iter().any(|decl| decl.functions.iter().any(|function| function.labels.contains(&found.at)));
        if let (Err(_), true) = (&fits, in_trait) {
            let message = format!("`{}` on a function of a trait does nothing yet; write it on the function of the class", found.name);
            self.types.warnings.push(Error::new(label.line, "label-without-effect", message));
        } else if let Err(what) = fits {
            // `#[must_use("..")];` covers many functions, and each one has its own reason.
            let one = if found.name == "must_use" { "one function" } else { "one function or type" };
            let (what, shown) = if label.rest && found.name != "slow" { (one, "with a `;`") } else { (what, "here") };
            self.types.warnings.push(Error::new(label.line, "label-without-effect", format!("`{}` is for {what}, so it does nothing {shown}", found.name)));
        }
        if found.name == "slow" {
            self.types.slow.push((label.line, label.last));
        }
        Ok(())
    }

    /// After the bodies: the uses of what is old, the warnings that a label hides, and then the declarations go.
    pub(super) fn labels_done(&mut self, program: &mut Program) {
        let labels: HashSet<&String> = program.functions.iter().filter(|function| function.label).map(|function| &function.key).collect();
        if labels.is_empty() {
            return;
        }
        let mut called_label = Vec::new();
        let mut old = Vec::new();
        for function in program.functions.iter().filter(|function| !crate::mode::std_line(function.line)) {
            function.body.walk(&mut |expr| {
                let name = called(expr).or_else(|| match &expr.kind {
                    ExprKind::FnName(name) => Some(name.strip_prefix("glob.").unwrap_or(name).to_string()),
                    ExprKind::StructLit { id, .. } => self.types.structs.get(*id).map(|class| class.name.clone()),
                    ExprKind::CaseLit { union, .. } | ExprKind::EnumAll(union) => self.types.unions.get(*union).map(|union| union.name.clone()),
                    _ => None,
                });
                let Some(name) = name else { return true };
                if labels.contains(&name) {
                    called_label.push(Error::new(expr.line, "wrong-kind", format!("`{name}` is a label, so it stands in `#[ ]` and cannot be called")));
                }
                // A function of an old class is old too.
                let mut path = name.as_str();
                loop {
                    if let Some(instead) = self.meaning.old.get(path) {
                        let inside = function.key == path || function.name.starts_with(&format!("{path}."));
                        if !inside {
                            let shown = path.split('#').next().unwrap_or(path);
                            old.push(Error::new(expr.line, "deprecated", format!("`{shown}` is deprecated{}", after(instead))));
                        }
                        break;
                    }
                    let Some((front, _)) = path.rsplit_once('.') else { break };
                    path = front;
                }
                true
            });
        }
        for (line, name) in std::mem::take(&mut self.meaning.named) {
            let (Some(instead), Some((first, last))) = (self.meaning.old.get(&name), self.meaning.old_lines.get(&name)) else { continue };
            let message = format!("`{name}` is deprecated{}", after(instead));
            if !(*first..=*last).contains(&line) && !old.iter().any(|warning: &Error| warning.line == line && warning.message == message) {
                old.push(Error::new(line, "deprecated", message));
            }
        }
        // The result type of a function with `=>` is known only now.
        for (line, keys) in std::mem::take(&mut self.meaning.must_use_on) {
            let nothing = |key: &String| self.fns.get(key).is_some_and(|sig| matches!(self.kind(sig.ret), K::Void | K::Never));
            if !keys.is_empty() && keys.iter().all(nothing) {
                self.types.warnings.push(Error::new(line, "label-without-effect", "`must_use` is for a function with a result, so it does nothing here"));
            }
        }
        for (name, line) in std::mem::take(&mut self.meaning.unknown) {
            let rest = if self.errors.iter().any(|error| error.code == name) {
                "an error cannot be hidden".to_string()
            } else {
                format!("there are {}", WARNINGS.iter().map(|name| format!("`{name}`")).collect::<Vec<_>>().join(", "))
            };
            self.errors.push(Error::new(line, "unknown-name", format!("there is no warning called `{name}`; {rest}")));
        }
        self.errors.extend(called_label);
        self.types.warnings.extend(old);
        let mut allowed = std::mem::take(&mut self.meaning.allowed);
        // An `allow` further in is the one that hides a warning.
        allowed.sort_by_key(|(_, first, last, ..)| last - first);
        let mut hide = |warnings: &mut Vec<Error>| warnings.retain(|warning| {
            let Some(allow) = allowed.iter_mut().find(|(name, first, last, ..)| name == warning.code && (*first..=*last).contains(&warning.line)) else { return true };
            allow.4 = true;
            false
        });
        hide(&mut self.types.warnings);
        let mut idle: Vec<Error> = Vec::new();
        for (name, _, _, line, used) in &allowed {
            if !used && name != "unused-allow" {
                idle.push(Error::new(*line, "unused-allow", format!("there is no `{name}` warning here, so this `allow` is not needed")));
            }
        }
        idle.retain(|warning| !allowed.iter().any(|(name, first, last, ..)| name == warning.code && (*first..=*last).contains(&warning.line)));
        self.types.warnings.extend(idle);
        program.functions.retain(|function| !function.label);
    }
}

fn last_name(path: &str) -> &str {
    path.rsplit('.').next().unwrap_or(path)
}

/// The key of the function that this expression calls.
pub(super) fn called(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Call { name, .. } => Some(name.strip_prefix("glob.").unwrap_or(name).to_string()),
        ExprKind::Typed(inner, ..) => called(inner),
        _ => None,
    }
}
