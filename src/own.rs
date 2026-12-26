//! Std text and the text of the program have a scope each (docs/critic_fix_plan.md, F3). A name in std text means the one of std, and
//! a name in the program means first the one of the program. This works on the tokens, before the parser:
//!
//! - A type of the program whose name std text says too gets `OWN` in front, wherever the program means it. So `Vec` or `Map` is always
//!   the one of std, for the parser, the checker and the writer, and nobody has to ask which one it is.
//! - A function of std gets `STD` in front, in std text, when the program has something with that name at its top.
//!
//! No name is written here: the words of std text decide.

use std::collections::{HashMap, HashSet};
use std::sync::Mutex;

use crate::ast::PATTERN_ARG;
use crate::lexer::{FToken, Token, TokenKind};

/// In front of a type of the program. No C* text can hold this letter: the lexer does not take it.
pub const OWN: char = '\u{e0c5}';
/// In front of a function of std.
pub const STD: char = '\u{e0c6}';

/// The marked names at the top of this program: its types, and the functions of std.
static MARKED: Mutex<Option<(HashSet<String>, HashSet<String>)>> = Mutex::new(None);

fn marked(ask: impl Fn(&(HashSet<String>, HashSet<String>)) -> bool) -> bool {
    MARKED.lock().unwrap_or_else(|poisoned| poisoned.into_inner()).as_ref().is_some_and(ask)
}

/// The name under which the program's own type is found at the top. An `import game.*` puts names there that no token says.
pub fn key(name: &str) -> String {
    if marked(|(types, _)| types.contains(name.trim_end_matches('!'))) { format!("{OWN}{name}") } else { name.to_string() }
}

/// The name of a function of std, for a call that the compiler makes itself.
pub fn std_fn(name: &str) -> String {
    let first = name.split('.').next().unwrap_or(name).trim_end_matches('!');
    if marked(|(_, functions)| functions.contains(first)) { format!("{STD}{name}") } else { name.to_string() }
}

/// A name without its mark.
pub fn plain(name: &str) -> &str {
    name.trim_start_matches([OWN, STD])
}

/// A name of std without its mark. The name of a type of the program stays as it is: it is no name of std.
pub fn std_plain(name: &str) -> &str {
    name.trim_start_matches(STD)
}

/// The name of a case without the mark of a type of the program with the same name.
pub fn case(name: &str) -> &str {
    name.trim_start_matches(OWN)
}

/// A message as the user reads it.
pub fn shown(text: &str) -> String {
    let mut text = crate::memo::written(&text.replace([OWN, STD], ""));
    // The `get` or `set` of a property is a function `Person.$set$age` (`checker/props.rs`), and of a view `$get$celsius$kelvin`.
    while let Some(at) = ["$get$", "$set$"].iter().filter_map(|mark| text.find(mark)).min() {
        let name = text[at + 5..].split('`').next().unwrap_or_default().replace('$', ".");
        text.replace_range(at..at + 5 + name.len(), &name);
    }
    // `Grid.get.get` is the default of a catalog: it is called as `Grid.get`. One of std for values that are copied is `$get_copy`.
    if !text.contains('"') {
        let parts: Vec<String> = text.split('`').enumerate().map(|(at, part)| if at % 2 == 1 { called(part) } else { part.to_string() }).collect();
        text = parts.join("`");
    }
    // An argument that is a pattern has no name of its own.
    while let Some(at) = text.find(&format!("`{PATTERN_ARG}")) {
        let number: String = text[at + 1 + PATTERN_ARG.len()..].chars().take_while(char::is_ascii_digit).collect();
        let from = if text[..at].ends_with("the argument ") { at - 4 - "argument ".len() } else { at };
        text.replace_range(from..at + 2 + PATTERN_ARG.len() + number.len(), &format!("argument {number}"));
    }
    text
}

/// The path of a function as a call writes it.
fn called(path: &str) -> String {
    let word = |part: &str| !part.is_empty() && part.chars().all(|c| c.is_alphanumeric() || matches!(c, '_' | '$' | '?' | '!'));
    let mut parts: Vec<&str> = path.split('.').collect();
    if parts.len() < 2 || !parts.iter().all(|part| word(part)) {
        return path.to_string();
    }
    let last = parts.len() - 1;
    if let Some(name) = parts[last].strip_prefix('$').and_then(|name| name.strip_suffix("_copy")) {
        parts[last] = name;
    }
    if parts[last].trim_end_matches('!') == parts[last - 1] {
        parts.remove(last - 1);
    }
    parts.join(".")
}

/// The full path of a name in a scope. Inside a `cat` or a class the path tells the names apart, so there the mark goes. Only
/// a constructor keeps the name of its class as it is.
pub fn join(scope: &[String], name: &str) -> String {
    match scope.last() {
        None => name.to_string(),
        // The name may go on: `Boss.weak`, or with the sign that the parser puts between the parts of a dotted function.
        Some(last) if name.strip_prefix(last.as_str()).is_some_and(|rest| !rest.starts_with(|c: char| c.is_alphanumeric() || c == '_')) => format!("{}.{name}", scope.join(".")),
        Some(_) => format!("{}.{}", scope.join("."), plain(name)),
    }
}

/// The marks in the Rust text. In a name they are words (`S___oMap` beside `S_Map`, `names.rs`), in a text they are gone.
pub fn rust(text: String) -> String {
    let escaped = [format!("\\u{{{:x}}}", OWN as u32), format!("\\u{{{:x}}}", STD as u32)];
    if !text.contains([OWN, STD]) && !escaped.iter().any(|mark| text.contains(mark.as_str())) {
        return text;
    }
    let text = escaped.iter().fold(text, |text, mark| text.replace(mark.as_str(), ""));
    let mut out = String::with_capacity(text.len() + 64);
    for letter in text.chars() {
        let word = if letter == OWN { "__o" } else if letter == STD { "__t" } else {
            out.push(letter);
            continue;
        };
        if out.ends_with(|before: char| before.is_alphanumeric() || before == '_') {
            out.push_str(word);
        }
    }
    out
}

// -- What the program declares -------------------------------------------------------------------

/// A piece of the program between `{` and `}`.
struct Scope {
    /// The path of the `cat`s and classes around it.
    path: Vec<String>,
    /// Items stand here, not statements.
    items: bool,
    /// The class whose body or block this is: `fn` with that name is a constructor.
    class: Option<String>,
    /// The body of a `union`: its cases are no types.
    union: bool,
}

/// An `import`, or an alias of a path.
struct Import {
    scope: Vec<String>,
    path: Vec<String>,
    /// The name that it puts here. Nothing for `*`.
    name: Option<String>,
}

#[derive(Default)]
pub struct Names {
    scopes: Vec<Scope>,
    /// The scope of each token.
    at: Vec<usize>,
    /// The tokens of an `import` that go on a path. They are no names of this scope.
    paths: HashSet<usize>,
    types: HashSet<(Vec<String>, String)>,
    /// Functions, constants and `cat`s.
    others: HashSet<(Vec<String>, String)>,
    imports: Vec<Import>,
}

fn word(token: Option<&Token>) -> Option<&str> {
    match token.map(|token| &token.kind) {
        Some(TokenKind::Name(name)) => Some(name),
        _ => None,
    }
}

fn symbol(token: Option<&Token>, wanted: &str) -> bool {
    matches!(token.map(|token| &token.kind), Some(TokenKind::Symbol(found)) if *found == wanted)
}

impl Names {
    /// Reads what the program declares, and where.
    pub fn of(tokens: &[Token]) -> Names {
        let mut names = Names::default();
        names.scopes.push(Scope { path: Vec::new(), items: true, class: None, union: false });
        let mut open = vec![0usize];
        // What the next `{` opens: the path, and is it a class or a union?
        let mut header: Option<(Vec<String>, Option<String>, bool)> = None;
        // Where the item started.
        let mut start = 0;
        let mut parens = 0i32;
        let mut at = 0;
        while at < tokens.len() {
            let here = *open.last().expect("the file");
            names.at.push(here);
            let before = at.checked_sub(1).and_then(|before| tokens.get(before));
            match &tokens[at].kind {
                TokenKind::Symbol("{") => {
                    let around = &names.scopes[here];
                    let scope = match header.take() {
                        Some((path, class, union)) => Scope { path, items: !union, class, union },
                        None if around.items && word(before) == Some("pub") => Scope { path: around.path.clone(), items: true, class: around.class.clone(), union: false },
                        None => Scope { path: around.path.clone(), items: false, class: if around.items { word(tokens.get(start)).map(str::to_string).filter(|_| around.class.is_none()).or(around.class.clone()) } else { None }, union: false },
                    };
                    names.scopes.push(scope);
                    open.push(names.scopes.len() - 1);
                    start = at + 1;
                }
                TokenKind::Symbol("}") => {
                    if open.len() > 1 {
                        open.pop();
                    }
                    start = at + 1;
                }
                TokenKind::Symbol(";") => {
                    // `cat game;`: the rest of the file is in it.
                    if let Some((path, class, _)) = header.take().filter(|_| word(tokens.get(start)) == Some("cat") || word(tokens.get(start + 1)) == Some("cat")) {
                        names.scopes.push(Scope { path, items: true, class, union: false });
                        *open.last_mut().expect("the file") = names.scopes.len() - 1;
                    }
                    start = at + 1;
                }
                // After the labels `#[..]` an item starts.
                TokenKind::Symbol("]") if symbol(tokens.get(start), "#") => start = at + 1,
                TokenKind::Symbol("(") => parens += 1,
                TokenKind::Symbol(")") => parens -= 1,
                TokenKind::Name(name) if names.scopes[here].items && parens == 0 && !symbol(before, ".") && !symbol(before, "<") => {
                    let next = word(tokens.get(at + 1));
                    let path = names.scopes[here].path.clone();
                    let base = |name: &str| name.trim_end_matches('!').to_string();
                    match (name.as_str(), next) {
                        ("class" | "struct" | "union" | "enum" | "trait", Some(next)) => {
                            let kind = name.as_str();
                            names.types.insert((path.clone(), next.to_string()));
                            let mut inner = path;
                            inner.push(next.to_string());
                            header = Some((inner, (kind == "class").then(|| next.to_string()), matches!(kind, "union" | "enum")));
                            if kind == "trait" {
                                header = None;
                            }
                        }
                        ("cat", Some(_)) => {
                            let mut part = at + 1;
                            if matches!(word(tokens.get(part)), Some("fn" | "var")) && word(tokens.get(part + 1)).is_some() {
                                part += 1;
                            }
                            let mut inner = path;
                            names.others.insert((inner.clone(), word(tokens.get(part)).expect("a name").to_string()));
                            while let Some(name) = word(tokens.get(part)) {
                                inner.push(name.to_string());
                                if !symbol(tokens.get(part + 1), ".") {
                                    break;
                                }
                                part += 2;
                            }
                            header = Some((inner, names.scopes[here].class.clone(), false));
                        }
                        // `label level(n: i32);`
                        ("label", Some(next)) if symbol(tokens.get(at + 2), "(") => {
                            names.others.insert((path, base(next)));
                        }
                        // `var` and `mut` also stand inside a value: `if var Some(x) = y`.
                        (kind @ ("fn" | "const" | "var" | "mut"), Some(next)) if !matches!(next, "fn" | "const" | "native" | "mut") && (kind == "fn" || at == start || matches!(word(before), Some("pub" | "var"))) => {
                            names.others.insert((path, base(next)));
                        }
                        ("syn", Some(next)) => {
                            names.types.insert((path.clone(), next.to_string()));
                            names.others.insert((path.clone(), next.to_string()));
                            // `game.sort syn s;`: the name of a path.
                            names.imports.push(Import { scope: path, path: (start..at).filter_map(|at| word(tokens.get(at))).filter(|word| *word != "pub").map(str::to_string).collect(), name: Some(next.to_string()) });
                        }
                        ("import", _) if at == start || at == start + 1 => {
                            let end = (at..tokens.len()).find(|end| symbol(tokens.get(*end), ";")).unwrap_or(tokens.len());
                            let mut read = at + 1;
                            names.import(tokens, &mut read, end, Vec::new(), &path);
                            while names.at.len() < end.max(at + 1) {
                                names.at.push(here);
                            }
                            at = end.max(at + 1);
                            continue;
                        }
                        _ => {}
                    }
                }
                _ => {}
            }
            at += 1;
        }
        names
    }

    /// `game.{sort syn s, shapes.*}`: one path of an `import`, or a group of them.
    fn import(&mut self, tokens: &[Token], at: &mut usize, end: usize, mut path: Vec<String>, scope: &[String]) {
        while *at < end {
            if symbol(tokens.get(*at), "{") {
                *at += 1;
                while *at < end && !symbol(tokens.get(*at), "}") {
                    let from = *at;
                    self.import(tokens, at, end, path.clone(), scope);
                    if symbol(tokens.get(*at), ",") || *at == from {
                        *at += 1;
                    }
                }
                *at += 1;
                return;
            }
            if symbol(tokens.get(*at), "*") {
                *at += 1;
                self.imports.push(Import { scope: scope.to_vec(), path, name: None });
                return;
            }
            let Some(part) = word(tokens.get(*at)) else { return };
            if !path.is_empty() {
                self.paths.insert(*at);
            }
            path.push(part.to_string());
            *at += 1;
            if !symbol(tokens.get(*at), ".") {
                break;
            }
            *at += 1;
        }
        let mut name = path.last().cloned();
        if matches!(word(tokens.get(*at)), Some("syn" | "as")) {
            name = word(tokens.get(*at + 1)).map(str::to_string);
            *at += 2;
        }
        // A name of std that keeps its name is the one of std.
        if path.first().is_none_or(|first| first != "std") || name != path.last().cloned() {
            self.imports.push(Import { scope: scope.to_vec(), path, name });
        }
    }

    /// The names that the imports bring, as if they were declared where the `import` stands.
    fn follow_imports(&mut self) {
        for import in std::mem::take(&mut self.imports) {
            // The path is looked for from the inside out, as the checker does.
            let targets: Vec<Vec<String>> = (0..=import.scope.len()).rev().map(|depth| import.scope[..depth].iter().chain(&import.path).cloned().collect()).collect();
            let bring = |table: &HashSet<(Vec<String>, String)>| -> Vec<String> {
                match &import.name {
                    Some(name) => targets.iter().filter_map(|target| target.split_last()).any(|(last, before)| table.contains(&(before.to_vec(), last.clone()))).then(|| name.clone()).into_iter().collect(),
                    None => table.iter().filter(|(path, _)| targets.contains(path)).map(|(_, name)| name.clone()).collect(),
                }
            };
            for name in bring(&self.types) {
                self.types.insert((import.scope.clone(), name));
            }
            for name in bring(&self.others) {
                self.others.insert((import.scope.clone(), name));
            }
            // An alias of something in std (`std.time.Duration syn Vec`) is a name of the program.
            if let Some(name) = import.name.filter(|_| import.path.first().is_some_and(|first| first == "std")) {
                self.types.insert((import.scope.clone(), name.clone()));
                self.others.insert((import.scope, name));
            }
        }
    }

    /// The names at the top.
    pub fn top(&self) -> HashSet<String> {
        self.types.iter().chain(&self.others).filter(|(path, _)| path.is_empty()).map(|(_, name)| name.clone()).collect()
    }

    /// Marks the types of the program that `said` (the words of std text) has too, and gives the names that `functions` of std
    /// share with the top of the program.
    pub fn mark(&mut self, tokens: &mut [Token], said: &HashSet<String>, functions: &HashSet<String>) -> HashSet<String> {
        self.follow_imports();
        // A `cat` or a function with the name of a type of std (`cat Vec`) is told apart as a type is. `E` is no such name.
        let type_like = |name: &str| name.starts_with(|c: char| c.is_ascii_uppercase()) && name.contains(|c: char| c.is_ascii_lowercase());
        let mut own: HashMap<String, Vec<Vec<String>>> = HashMap::new();
        for (path, name) in self.types.iter().chain(self.others.iter().filter(|(_, name)| type_like(name))) {
            let known = said.contains(name) || crate::ast::Prim::from_name(name).is_some();
            if known && name.starts_with(|c: char| c.is_ascii_uppercase()) {
                own.entry(name.clone()).or_default().push(path.clone());
            }
        }
        for at in 0..tokens.len() {
            let scope = &self.scopes[self.at.get(at).copied().unwrap_or(0)];
            let means = |name: &str| own.get(name.trim_end_matches('!')).is_some_and(|paths| paths.iter().any(|path| scope.path.starts_with(path)));
            if let TokenKind::FText(parts) | TokenKind::AFText(parts) = &mut tokens[at].kind {
                mark_parts(parts, &means);
                continue;
            }
            let Some(name) = word(tokens.get(at)).filter(|name| means(name)) else { continue };
            let before = at.checked_sub(1).and_then(|before| tokens.get(before));
            let after = tokens.get(at + 1);
            let path = self.paths.contains(&at) || symbol(before, ".") && word(at.checked_sub(2).and_then(|glob| tokens.get(glob))) != Some("glob");
            let function = word(before) == Some("fn") && !scope.path.is_empty() | scope.class.is_some() && scope.class.as_deref() != Some(name.trim_end_matches('!')) && !symbol(after, ".");
            let starts = symbol(before, "{") || symbol(before, ";") || symbol(before, "}") || matches!(word(before), Some("pub" | "prot"));
            let field = symbol(after, ":") && starts;
            let case = scope.union && (symbol(before, "{") || symbol(before, ",")) && !inside_parens(tokens, at);
            if path || function || field || case {
                continue;
            }
            let name = format!("{OWN}{name}");
            tokens[at].kind = TokenKind::Name(name);
        }
        let top: HashSet<String> = own.into_iter().filter(|(_, paths)| paths.iter().any(Vec::is_empty)).map(|(name, _)| name).collect();
        let functions: HashSet<String> = functions.iter().filter(|name| self.others.contains(&(Vec::new(), name.to_string()))).cloned().collect();
        *MARKED.lock().unwrap_or_else(|poisoned| poisoned.into_inner()) = Some((top, functions.clone()));
        functions
    }
}

/// Is this token of a `union` inside the `( )` of a case?
fn inside_parens(tokens: &[Token], at: usize) -> bool {
    let mut depth = 0;
    for token in tokens[..at].iter().rev() {
        match token.kind {
            TokenKind::Symbol(")") => depth += 1,
            TokenKind::Symbol("(") if depth == 0 => return true,
            TokenKind::Symbol("(") => depth -= 1,
            TokenKind::Symbol("{" | "}") => return false,
            _ => {}
        }
    }
    false
}

/// The code in the `{ }` of an f-string. It has no items, so a name after a dot is the only one that means something else.
fn mark_parts(parts: &mut [FToken], means: &dyn Fn(&str) -> bool) {
    for part in parts {
        let FToken::Code(tokens, _) = part else { continue };
        for at in 0..tokens.len() {
            if let TokenKind::FText(parts) | TokenKind::AFText(parts) = &mut tokens[at].kind {
                mark_parts(parts, means);
                continue;
            }
            let path = at > 0 && symbol(tokens.get(at - 1), ".") && word(at.checked_sub(2).and_then(|glob| tokens.get(glob))) != Some("glob");
            if let Some(name) = word(tokens.get(at)).filter(|name| !path && means(name)) {
                let name = format!("{OWN}{name}");
                tokens[at].kind = TokenKind::Name(name);
            }
        }
    }
}

/// Marks these functions of std in std text: where one is declared at the top, and where it is called alone.
pub fn mark_std(tokens: &mut [Token], functions: &HashSet<String>) {
    if functions.is_empty() {
        return;
    }
    let mut depth = 0usize;
    for at in 0..tokens.len() {
        match &mut tokens[at].kind {
            TokenKind::Symbol("{") => depth += 1,
            TokenKind::Symbol("}") => depth = depth.saturating_sub(1),
            TokenKind::FText(parts) | TokenKind::AFText(parts) => {
                for part in parts {
                    if let FToken::Code(tokens, _) = part {
                        mark_std(tokens, functions);
                    }
                }
            }
            _ => {}
        }
        let Some(name) = word(tokens.get(at)).filter(|name| functions.contains(name.trim_end_matches('!'))) else { continue };
        let before = at.checked_sub(1).and_then(|before| tokens.get(before));
        let declared = matches!(word(before), Some("fn" | "label"));
        let called = symbol(tokens.get(at + 1), "(") || symbol(tokens.get(at + 1), "<");
        if if declared { depth == 0 } else { called && !symbol(before, ".") } {
            let name = format!("{STD}{name}");
            tokens[at].kind = TokenKind::Name(name);
        }
    }
}
