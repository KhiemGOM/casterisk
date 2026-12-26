//! Step 2 of compiling: tokens to a tree.

use crate::ast::*;
use crate::error::{Error, Result};
use crate::lexer::{FToken, Token, TokenKind};

/// Words that always mean the language itself. Other words, such as `trust` and `from`,
/// are special only in the place where the spec uses them, so they stay free as names.
/// The words that cannot be names (section 1, "Words that cannot be names").
const KEYWORDS: &[&str] = &[
    "var", "mut", "const", "fn", "class", "impl", "if", "else", "match", "for", "in", "while", "loop", "break",
    "continue", "return", "trust", "as", "import", "self", "super", "glob", "true", "false",
];

/// Words that start something at the top of a file that is not built yet. Everywhere else they are names.
/// How deep code can stand inside code.
const MOST_LEVELS: usize = 1000;

const LATER_ITEMS: &[&str] = &["open", "override", "inher", "prot"];

/// Joins the parts of a dotted function name until `resolve_dotted` has turned it into a catalog.
const DOT: char = '\u{1}';

/// The item of a `for` whose pattern can fail.
pub const EACH_ITEM: &str = "$item";

/// A method of a trait by its short name: `sort.sort`, the default of `cat fn sort`, is `sort`, and `sort.by_key` stays.
pub fn method_name(path: &str) -> String {
    match path.rsplit_once('.') {
        Some((front, last)) if front.rsplit('.').next() == Some(last) => front.to_string(),
        _ => path.to_string(),
    }
}

/// The same type, when a `&` in front is left out.
fn same_type(a: &TypeName, b: &TypeName) -> bool {
    fn inner(a: &TypeName, b: &TypeName) -> bool {
        a.name == b.name && a.borrowed == b.borrowed && a.mutable == b.mutable && a.args.len() == b.args.len() && a.args.iter().zip(&b.args).all(|(a, b)| inner(a, b))
    }
    a.name == b.name && !a.mutable && a.args.len() == b.args.len() && a.args.iter().zip(&b.args).all(|(a, b)| inner(a, b))
}

/// The program, and every syntax error. Parts with an error are left out (step 3b).
pub fn parse(tokens: Vec<Token>) -> (Program, Vec<Error>) {
    // The names of the classes, of the program and of std: `Name[...]` builds one of them.
    let classes = tokens.windows(2).filter_map(|pair| match (&pair[0].kind, &pair[1].kind) {
        (TokenKind::Name(word), TokenKind::Name(name)) if word == "class" => Some(name.clone()),
        _ => None,
    }).collect();
    let mut parser = Parser {
        tokens,
        position: 0,
        deep: 0,
        loops: Vec::new(),
        next_loop: 0,
        in_short_lambda: false,
        scope: Vec::new(),
        levels: vec![Level { kind: None, public_rest: false }],
        trust_rest: false,
        size_decls: None,
        file_cat: false,
        errors: Vec::new(),
        no_struct_lit: false,
        condition_at: None,
        classes,
        class_name: None,
        self_path: None,
        in_trait: false,
        native_next: false,
        native_class: false,
        in_struct: false,
        in_native_class: false,
        property: None,
        property_stored: None,
        property_used: false,
        not_stored: Vec::new(),
        stored_by_view: Vec::new(),
        prot_rest: false,
        cat_kinds: Vec::new(),
        labels: Vec::new(),
        label_next: false,
        trait_args: std::collections::HashMap::new(),
    };
    let mut program = Program { native_types: Vec::new(), consts: Vec::new(), functions: Vec::new(), cats: Vec::new(), aliases: Vec::new(), broken: Vec::new(), structs: Vec::new(), unions: Vec::new(), traits: Vec::new(), impls: Vec::new(), cond_impls: Vec::new(), written_in: Default::default(), trust_fns: Vec::new(), member_syns: Vec::new(), const_asserts: Vec::new(), folder: std::path::PathBuf::new(), trait_args: std::collections::HashMap::new(), plan: Default::default(), labels: Vec::new() };
    while parser.current().kind != TokenKind::End {
        // `cat game;` holds the rest of the program, not the std text that the compiler puts after it.
        if parser.file_cat && crate::mode::std_line(parser.line()) && !crate::mode::dev_native() {
            parser.file_cat = false;
            parser.scope.clear();
            parser.levels.truncate(1);
        }
        parser.item_again(&mut program, false);
    }
    parser.resolve_dotted(&mut program);
    crate::twins::add(&mut program, &mut parser.errors);
    parser.check_class_cats(&program);
    program.trait_args = std::mem::take(&mut parser.trait_args);
    program.labels = std::mem::take(&mut parser.labels);
    (program, parser.errors)
}

/// A type argument of a trait as text, for the name of `impl Holder<i32>`.
pub fn trait_arg_text(ty: &TypeName) -> String {
    let front = match (ty.borrowed, ty.mutable) {
        (false, _) => "",
        (true, false) => "&",
        (true, true) => "&mut ",
    };
    let inner = ty.args.iter().map(trait_arg_text).collect::<Vec<_>>().join(", ");
    // A tuple and a list are written as in the program.
    match ty.name.as_str() {
        "(" => return format!("{front}({inner})"),
        "[" => return format!("{front}[{inner}{}]", ty.size.as_ref().map(|size| format!("; {size:?}")).unwrap_or_default()),
        _ => {}
    }
    let args = if ty.args.is_empty() { String::new() } else { format!("<{inner}>") };
    format!("{front}{}{args}", ty.name)
}

/// What a plain name means inside a pattern.
#[derive(Clone, Copy)]
enum Names {
    /// In a `match` arm: a plain name is compared with that variable, `var x` binds.
    Same,
    /// After `var`, `if var` and `while var`: a plain name binds.
    Bind { mutable: bool },
}

/// `mut n = n;`, first in the body: the argument as a variable that the function can change.
fn own_argument(name: &str, line: usize) -> Stmt {
    let init = Expr::new(ExprKind::Name(name.to_string()), line);
    Stmt::Let { mutable: true, constant: false, name: name.to_string(), ty: None, init, line, var_ty: Ty::Prim(Prim::Void) }
}

struct Parser {
    /// The names after `class`, anywhere in the text.
    classes: std::collections::HashSet<String>,
    /// After `trust;` in this scope: every function written below it is `trust { ... }` as a whole.
    trust_rest: bool,
    /// Every `#[...]` so far.
    labels: Vec<Label>,
    /// The function that is read is a `label`.
    label_next: bool,
    /// While the arguments of a function are read: the sizes that `[T; const n]` makes (spec section 6).
    size_decls: Option<Vec<(String, usize)>>,
    /// The type arguments of the traits in the lists after `impl`, by the name they get there (`Holder<i32>`).
    trait_args: std::collections::HashMap<String, Vec<TypeName>>,
    tokens: Vec<Token>,
    position: usize,
    /// How many levels of code are open around this place.
    deep: usize,
    /// The ids of the loops around the code we are reading, the innermost last.
    loops: Vec<usize>,
    next_loop: usize,
    /// Inside the body of a short lambda, `fn => it`, where another short one is not allowed.
    in_short_lambda: bool,
    /// The `cat`s around the item we are reading, the innermost last (section 4, "Scopes").
    scope: Vec<String>,
    /// For each `cat` level (the file is the first): what it may hold, and if `pub;` made the rest public.
    levels: Vec<Level>,
    /// `cat game;` was written, so the rest of the file is in `game`.
    file_cat: bool,
    /// The syntax errors so far: after one, the parser starts again at the next statement or item (step 3b).
    errors: Vec<Error>,
    /// In the head of `if`, `while`, `for` and `match`, `Name {` starts the block, not a `struct` (as in Rust).
    no_struct_lit: bool,
    /// How deep the condition is that is read now. Only there a pattern can follow a `&&`.
    condition_at: Option<usize>,
    /// The short name of the class whose body is being read: its functions may take `self` (section 5).
    class_name: Option<String>,
    /// The full path of the class around the code, for `Self.f()` (spec issue 105). None in an `impl` block.
    self_path: Option<String>,
    /// Inside a trait, a function may end after its header: `fn draw(&self);` (section 6).
    in_trait: bool,
    /// Set by `native fn` for the `function` call that follows: the body is `;` and Rust supplies it.
    native_next: bool,
    /// Set by `native class` for the `class_item` that follows, and while its body is read.
    native_class: bool,
    /// In a `struct`, where nothing is hidden: no `pub`, `prot`, `open`, `over` and no property.
    in_struct: bool,
    in_native_class: bool,
    /// While the bodies of a property are read: the hidden field that `field` means (step Pa).
    property: Option<String>,
    /// While the get or set of a property is read: its own name, which means the stored value there (step Pb).
    property_stored: Option<String>,
    /// The stored value of a property was used, by its bare name or with `default`.
    property_used: bool,
    /// The properties of this class that store nothing, and the ones that a view uses.
    not_stored: Vec<String>,
    stored_by_view: Vec<String>,
    /// `prot;` or `prot { ... }` in a class: what follows without a mark is `prot`.
    prot_rest: bool,
    /// Each `cat` that was opened: its full path, its kind word and its line (a catalog with the name of a class must be `cat fn`).
    cat_kinds: Vec<(String, Option<&'static str>, usize)>,
}

/// One `cat` level while reading items.
struct Level {
    /// `var` or `fn` for `cat var` and `cat fn`; nothing for a plain `cat`.
    kind: Option<&'static str>,
    /// `pub;` was written: the rest of this level is public.
    public_rest: bool,
}

/// The type arguments that a shape such as `Option<(A, B)>` names: `A` and `B`.
fn shape_names(shape: &[TypeName], found: &mut Vec<Generic>) {
    for part in shape {
        if !part.args.is_empty() {
            shape_names(&part.args, found);
        } else if capital(&part.name) && !found.iter().any(|generic| generic.name == part.name) {
            found.push(Generic { name: part.name.clone(), bounds: Vec::new(), line: part.line, const_ty: None });
        }
    }
}

/// Does the name start with a capital letter, as the name of a type does? The `$` of a name that std keeps for itself
/// is not a letter of the name, and neither is the mark in front of a `Map` of the program (`own.rs`).
fn capital(name: &str) -> bool {
    crate::own::plain(name).trim_start_matches('$').starts_with(|letter: char| letter.is_ascii_uppercase())
}

/// The place in `program.structs` of the class with this path.
fn current_class(program: &Program, path: &[String]) -> Option<usize> {
    let full = path.join(".");
    program.structs.iter().position(|decl| decl.name == full)
}

/// The parents of a class, the nearest first, found by their names as they are written.
fn above(program: &Program, mut class: usize) -> Vec<usize> {
    let mut found = Vec::new();
    while let Some((parent, _)) = &program.structs[class].parent {
        let scope = &program.structs[class].scope;
        let parent = parent.strip_prefix("glob.").unwrap_or(parent);
        let Some(next) = (0..=scope.len()).rev().find_map(|depth| program.structs.iter().position(|decl| decl.name == crate::own::join(&scope[..depth], parent))) else { break };
        if found.contains(&next) || next == class {
            break;
        }
        found.push(next);
        class = next;
    }
    found
}

impl Parser {
    /// `fn sort() {}` with `fn sort.quick() {}` is `cat fn sort { fn sort; fn quick; }`. Every part before the last must exist
    /// (a function, a `cat`, a class), so a typo cannot start a catalog. A function that is found becomes the default of the new
    /// catalog. Inside a class, or beside it, `fn Boss.weak` is a function of `Boss` (spec section 4, rules 5, and "Scopes").
    fn resolve_dotted(&mut self, program: &mut Program) {
        let mut at = 0;
        // The old and the new name of each function, for the blocks that list them.
        let mut moved: Vec<(String, String)> = Vec::new();
        while at < program.functions.len() {
            if !program.functions[at].name.contains(DOT) {
                at += 1;
                continue;
            }
            // `fn map.err(...)` in a block for `Option` or `Result` of std is one method with a dot in its name.
            let in_block = matches!(program.functions[at].scope.as_slice(), [only] if crate::native::built_in_block(only).is_some() || crate::native::TEXT_TYPES.contains(&only.as_str())) && crate::mode::native_allowed(program.functions[at].line);
            // The same in a block for a built-in type: there is no class or `cat` with that name.
            let place = program.functions[at].scope.join(".");
            let listed = |name: &String| program.impls.iter().any(|block| block.functions.contains(name)) || program.cond_impls.iter().any(|block| block.functions.contains(name));
            let in_block = in_block || listed(&program.functions[at].name) && !program.structs.iter().any(|decl| decl.name == place) && !program.unions.iter().any(|decl| decl.name == place);
            if in_block || program.functions[at].native && program.functions[at].scope.last().is_some_and(|last| crate::native::block_owner(last)) {
                let name = program.functions[at].name.replace(DOT, ".");
                moved.push((std::mem::replace(&mut program.functions[at].name, name.clone()), name));
                at += 1;
                continue;
            }
            let line = program.functions[at].line;
            let scope = program.functions[at].scope.clone();
            let own = program.functions[at].name.clone();
            let mut parts: Vec<String> = own.rsplit('.').next().unwrap_or_default().split(DOT).map(str::to_string).collect();
            let last = parts.pop().unwrap_or_default();
            let mut current = scope.clone();
            let mut failed = None;
            for part in &parts {
                let is_type = |path: &str, program: &Program| program.structs.iter().any(|decl| decl.name == path) || program.unions.iter().any(|decl| decl.name == path);
                // Inside the class itself, its own name is the class: `fn Boss.weak` in `class Boss`.
                if current.last() == Some(part) && is_type(&current.join("."), program) {
                    continue;
                }
                let mut next = current.clone();
                next.push(part.clone());
                let full = next.join(".");
                if is_type(&full, program) || program.cats.iter().any(|cat| cat.path == full) {
                    current = next;
                    continue;
                }
                let plain: Vec<usize> = (0..program.functions.len()).filter(|&index| program.functions[index].name == full && program.functions[index].scope == current).collect();
                // `fn eat.fast` in a type where `eat` is the body that its trait brings (`fill_from_traits` puts that one here).
                let has_trait = || program.structs.iter().any(|decl| decl.name == current.join(".") && !decl.traits.is_empty()) || program.impls.iter().any(|block| current.last().is_some_and(|last| block.ty.rsplit('.').next() == Some(last)));
                // `fn go.slow` in a child of the class with `go`: one more variant in the catalog of its parent (section 4, rule 6).
                let of_parent = current_class(program, &current).is_some_and(|class| above(program, class).into_iter().any(|parent| {
                    let theirs = format!("{}.{part}", program.structs[parent].name);
                    program.functions.iter().any(|function| function.name == theirs || function.name.starts_with(&format!("{theirs}{DOT}"))) || program.cats.iter().any(|cat| cat.path == theirs)
                }));
                let from_trait = || program.traits.iter().any(|decl| decl.functions.iter().any(|function| function.name == *part && !function.no_body));
                if plain.is_empty() && !of_parent && !(from_trait() && has_trait()) {
                    failed = Some(full);
                    break;
                }
                for index in plain {
                    program.functions[index].scope = next.clone();
                    program.functions[index].name = format!("{full}.{part}");
                }
                // The default stays as visible as it was: seen in the place where it is written, or `pub`.
                let home = program.written_in.get(&full).cloned().unwrap_or(current);
                program.written_in.insert(format!("{full}.{part}"), home);
                moved.push((full.clone(), format!("{full}.{part}")));
                program.cats.push(Cat { path: full, public: true, line });
                current = next;
            }
            if let Some(full) = failed {
                let variant = format!("{}.{last}", parts.join("."));
                let message = format!("there is no function, `cat` or class `{full}`, so `{variant}` cannot be a variant of it (every part before the last must exist)");
                self.errors.push(Error::new(line, "unknown-name", message));
                program.broken.push(format!("{}.{last}", current.join(".")));
                program.functions.remove(at);
                continue;
            }
            let function = &mut program.functions[at];
            let name = format!("{}.{last}", current.join("."));
            moved.push((std::mem::replace(&mut function.name, name.clone()), name));
            program.written_in.insert(function.name.clone(), scope);
            function.scope = current;
            at += 1;
        }
        let listed = program.impls.iter_mut().flat_map(|block| block.functions.iter_mut());
        for name in listed.chain(program.cond_impls.iter_mut().flat_map(|block| block.functions.iter_mut())) {
            if let Some((_, new)) = moved.iter().find(|(old, _)| old == name) {
                *name = new.clone();
            }
        }
    }

    /// A function with the name of its class is a constructor, so a catalog with that name holds only functions (section 4, rule 5).
    fn check_class_cats(&mut self, program: &Program) {
        for (path, kind, line) in self.cat_kinds.clone() {
            if kind != Some("fn") && program.structs.iter().any(|decl| decl.class && decl.name == path) {
                let short = path.rsplit('.').next().unwrap_or(&path).to_string();
                let message = format!("`{short}` is a class, and the catalog of its constructors holds only functions: write `cat fn {short}`");
                self.errors.push(Error::new(line, "wrong-kind", message));
            }
        }
    }

    fn current(&self) -> &Token {
        &self.tokens[self.position]
    }

    fn peek_kind(&self, ahead: usize) -> &TokenKind {
        let index = (self.position + ahead).min(self.tokens.len() - 1);
        &self.tokens[index].kind
    }

    /// `<Vec<i32>>` at `ahead` tokens from here: the type inside, with every sign turned into `_` so that it can be a part of a
    /// function name (`Vec_i32_`), and how many tokens it takes with its `<` and `>`. Nothing is read. `as<T>` and `cast<T>` use it.
    fn target_ahead(&self, ahead: usize) -> Option<(String, usize)> {
        if !matches!(self.peek_kind(ahead), TokenKind::Symbol("<")) {
            return None;
        }
        let mut depth = 0;
        let mut name = String::new();
        let mut count = 0;
        loop {
            match self.peek_kind(ahead + count) {
                TokenKind::Symbol("<") => {
                    depth += 1;
                    if depth > 1 {
                        name.push('_');
                    }
                }
                TokenKind::Symbol(">") => {
                    depth -= 1;
                    if depth == 0 {
                        count += 1;
                        break;
                    }
                    name.push('_');
                }
                TokenKind::Name(word) => name.push_str(word.trim_end_matches(['?', '!'])),
                TokenKind::Symbol(sign) => name.push_str(&"_".repeat(sign.len())),
                _ => return None,
            }
            count += 1;
        }
        if name.is_empty() { None } else { Some((name, count)) }
    }

    /// After a `[`: is there a `:` before the first `,` or `]` at the same depth? Then it is a map.
    fn map_ahead(&self) -> bool {
        let mut depth = 0;
        for token in &self.tokens[self.position + 1..] {
            match &token.kind {
                TokenKind::Symbol("(" | "[" | "{") => depth += 1,
                TokenKind::Symbol(")" | "]" | "}") if depth == 0 => return false,
                TokenKind::Symbol(")" | "]" | "}") => depth -= 1,
                TokenKind::Symbol(",") if depth == 0 => return false,
                TokenKind::Symbol(":") if depth == 0 => return true,
                TokenKind::End => return false,
                _ => {}
            }
        }
        false
    }

        fn line(&self) -> usize {
        self.current().line
    }

    /// The line of the token before this one: where a missing `;` belongs.
    fn previous_line(&self) -> usize {
        self.tokens[self.position.saturating_sub(1)].line
    }

    /// The last token is always `End`, and we never move past it.
    fn advance(&mut self) -> Token {
        let token = self.current().clone();
        if token.kind != TokenKind::End {
            self.position += 1;
        }
        token
    }

    fn at(&self, symbol: &str) -> bool {
        matches!(&self.current().kind, TokenKind::Symbol(s) if *s == symbol)
    }

    /// Does `fn` or `const fn` stand this many tokens on?
    fn fn_after(&self, at: usize) -> bool {
        let word = |at: usize, text: &str| matches!(self.peek_kind(at), TokenKind::Name(word) if word == text);
        word(at, "fn") || word(at, "const") && word(at + 1, "fn")
    }

    fn at_word(&self, word: &str) -> bool {
        matches!(&self.current().kind, TokenKind::Name(n) if n == word)
    }

    fn accept(&mut self, symbol: &str) -> bool {
        let found = self.at(symbol);
        if found {
            self.advance();
        }
        found
    }

    fn accept_word(&mut self, word: &str) -> bool {
        let found = self.at_word(word);
        if found {
            self.advance();
        }
        found
    }

    fn expect(&mut self, symbol: &str) -> Result<()> {
        if self.accept(symbol) { Ok(()) } else { Err(self.unexpected(&format!("`{symbol}`"))) }
    }

    fn expect_semicolon(&mut self) -> Result<()> {
        if self.accept(";") {
            return Ok(());
        }
        let found = self.describe_current();
        Err(Error::syntax(self.previous_line(), format!("expected `;`, found {found}")))
    }

    fn describe_current(&self) -> String {
        match &self.current().kind {
            TokenKind::Name(name) => format!("`{name}`"),
            TokenKind::Number(number) => format!("`{number}`"),
            TokenKind::Text(_) | TokenKind::FText(_) | TokenKind::AFText(_) | TokenKind::AText(_) => "some text".to_string(),
            TokenKind::Char(_) | TokenKind::AChar(_) => "a letter".to_string(),
            TokenKind::Symbol(symbol) => format!("`{symbol}`"),
            TokenKind::End => "the end of the file".to_string(),
        }
    }

    fn unexpected(&self, wanted: &str) -> Error {
        // `x++` and `--x`: two signs next to each other on one line.
        let sign = |at: usize| self.tokens.get(at).filter(|token| token.line == self.line()).and_then(|token| ["+", "-"].into_iter().find(|sign| token.kind == TokenKind::Symbol(sign)));
        let twice = [self.position.wrapping_sub(2), self.position.wrapping_sub(1)].into_iter().find_map(|at| sign(at).filter(|first| sign(at.wrapping_add(1)) == Some(first)));
        if let Some(sign) = twice {
            return Error::syntax(self.line(), format!("there is no `{sign}{sign}` in C*; write `x {sign}= 1`"));
        }
        Error::syntax(self.line(), format!("expected {wanted}, found {}", self.describe_current()))
    }

    /// Stops with a clear message at C* that this version cannot handle.
    fn reject_keyword(&self) -> Result<()> {
        match &self.current().kind {
            TokenKind::Name(name) if name == "var" && self.condition_at.is_some() => {
                let message = "a pattern is no value: it stands in the condition of an `if`, a `while` or a match line, without brackets around it";
                Err(Error::new(self.line(), "wrong-place", message))
            }
            TokenKind::Name(name) if name == "else" => {
                Err(Error::syntax(self.line(), "this `else` has no `if`: it stands right after the `}` of one, with nothing between them"))
            }
            TokenKind::Name(name) if KEYWORDS.contains(&name.as_str()) => {
                Err(Error::not_supported(self.line(), &format!("`{name}` is")))
            }
            _ => Ok(()),
        }
    }

    /// A name that the user makes up. A keyword cannot be one.
    fn new_name(&mut self, what: &str) -> Result<(String, usize)> {
        let line = self.line();
        match &self.current().kind {
            TokenKind::Name(name) if KEYWORDS.contains(&name.as_str()) => {
                let message = format!("`{name}` is a C* keyword and cannot be a name");
                Err(Error::syntax(line, message))
            }
            TokenKind::Name(name) => {
                let name = name.clone();
                self.advance();
                Ok((name, line))
            }
            _ => Err(self.unexpected(what)),
        }
    }

    /// The name of something new. `Some`, `None`, `Ok` and `Err` always mean the built-in ones, and `i32` is always the number.
    fn not_built_in(&self, name: &str, line: usize, is_type: bool) -> Result<()> {
        let primitive = is_type && name.starts_with(|letter: char| letter.is_ascii_lowercase()) && (Prim::from_name(name).is_some() || crate::native::TEXT_TYPES.contains(&name));
        if crate::mode::native_allowed(line) || !primitive && !matches!(crate::own::plain(name), "Some" | "None" | "Ok" | "Err") {
            return Ok(());
        }
        Err(Error::new(line, "name-taken", format!("`{name}` is built into the language, so nothing else can have this name")))
    }

    /// The type arguments of a function or a type are new names.
    fn new_arguments(&self, generics: Vec<Generic>) -> Result<Vec<Generic>> {
        let taken = |generic: &&Generic| self.not_built_in(&generic.name, generic.line, true).is_err();
        match generics.iter().find(taken) {
            Some(generic) => Err(Error::syntax(generic.line, format!("`{}` is built into the language; type arguments are new names, such as `T`", generic.name))),
            None => Ok(generics),
        }
    }

    /// The name of a new type.
    fn type_item_name(&mut self, what: &str) -> Result<String> {
        let (name, line) = self.plain_name(what)?;
        self.not_built_in(&name, line, true)?;
        Ok(name)
    }

    fn plain_name(&mut self, what: &str) -> Result<(String, usize)> {
        let (name, line) = self.new_name(what)?;
        if name.ends_with('!') {
            let message = format!("`!` marks a function that can panic, so `{name}` cannot name {what}");
            return Err(Error::syntax(line, message));
        }
        if name.ends_with('~') {
            let message = format!("`~` marks a method that gives a new value, so `{name}` cannot name {what}");
            return Err(Error::syntax(line, message));
        }
        Ok((name, line))
    }

    // -- Items -----------------------------------------------------------------------------------

    /// The full path of a name in the current `cat`: `game.spawn`, or just `spawn` at the top.
    fn full_name(&self, name: &str) -> String {
        crate::own::join(&self.scope, name)
    }

    /// A name goes into the scope. Below the top its path tells it apart, so the mark of an own name goes (`own.rs`).
    fn enter(&mut self, name: &str) {
        let name = if self.scope.is_empty() { name } else { crate::own::plain(name) };
        self.scope.push(name.to_string());
    }

    /// `cat fn` holds only functions and `cat var` only variables (section 4, "One `cat`, many kinds").
    fn kind_allows(&self, kind: &str, line: usize) -> Result<()> {
        let level = self.levels.last().expect("the file level");
        match level.kind {
            Some(wanted) if wanted != kind => {
                let what = if wanted == "fn" { "functions" } else { "variables" };
                let message = format!("a `cat {wanted}` holds only {what}");
                Err(Error::new(line, "wrong-kind", message))
            }
            _ => Ok(()),
        }
    }

    /// One item. After a syntax error it notes the error, skips to the next item, and goes on (step 3b).
    fn item_again(&mut self, program: &mut Program, public: bool) {
        let start = self.position;
        let (scope, levels) = (self.scope.len(), self.levels.len());
        let Err(error) = self.item(program, public) else { return };
        self.errors.push(error);
        self.scope.truncate(scope);
        self.levels.truncate(levels);
        self.loops.clear();
        self.in_short_lambda = false;
        // `fn name` with a mistake later: calls of `name` make no new errors.
        let mut at = start;
        while matches!(self.tokens[at].kind, TokenKind::Symbol("#")) {
            at += self.tokens[at..].iter().position(|token| matches!(token.kind, TokenKind::Symbol("]") | TokenKind::End)).unwrap_or(0).max(1);
            at += usize::from(matches!(self.tokens[at].kind, TokenKind::Symbol("]")));
        }
        while matches!(&self.tokens[at].kind, TokenKind::Name(word) if word == "pub" || word == "test" || word == "native") {
            at += 1;
        }
        if matches!(&self.tokens[at].kind, TokenKind::Name(word) if word == "fn" || word == "label") {
            if let TokenKind::Name(name) = &self.tokens[at + 1].kind {
                program.broken.push(self.full_name(name.trim_end_matches(['!', '?'])));
            }
        }
        // Skip to the next word that starts an item, outside every brace, or to the `}` that ends this `cat`.
        self.position = start + 1;
        let mut depth = 0i32;
        let in_program = !crate::mode::std_line(self.tokens[start].line);
        loop {
            // The std text after the program is not a part of the mistake.
            if in_program && self.scope.is_empty() && crate::mode::std_line(self.line()) {
                return;
            }
            match &self.current().kind {
                TokenKind::End => return,
                TokenKind::Symbol("{") => depth += 1,
                TokenKind::Symbol("}") if depth == 0 => return,
                TokenKind::Symbol("}") => depth -= 1,
                TokenKind::Name(word) if depth == 0 && matches!(word.as_str(), "fn" | "const" | "cat" | "import" | "pub" | "test" | "class" | "struct" | "union" | "enum" | "trait")
                    && !(self.position > 0 && matches!(&self.tokens[self.position - 1].kind, TokenKind::Name(before) if before == "native" || before == "open" || before == "memo")) => return,
                // These words also stand inside an item, so only the start of a line of its own counts.
                TokenKind::Name(word) if depth == 0 && matches!(word.as_str(), "var" | "mut" | "memo" | "label") && matches!(&self.tokens[self.position - 1].kind, TokenKind::Symbol(";" | "}")) => return,
                _ => {}
            }
            self.advance();
        }
    }

    fn item(&mut self, program: &mut Program, public: bool) -> Result<()> {
        let public = public || self.levels.last().expect("the file level").public_rest;
        if self.at("#") {
            let Some(first) = self.labels_above()? else { return Ok(()) };
            let functions = program.functions.len();
            let on_function = self.labels_on(first);
            self.item(program, public)?;
            self.labels_end(first, on_function, &mut program.functions[functions..]);
            return Ok(());
        }
        // `label level(n: i32, boss: str = "none");` (section 8, "Labels").
        if self.label_ahead() {
            let mut function = self.label_item()?;
            function.name = self.full_name(&function.name);
            function.scope = self.scope.clone();
            function.public = public;
            program.functions.push(function);
            return Ok(());
        }
        // `trust;` trusts every function below it, up to the end of the scope (a `cat`, or the file).
        if self.at_word("trust") && matches!(self.peek_kind(1), TokenKind::Symbol(";")) {
            self.advance();
            self.advance();
            self.trust_rest = true;
            return Ok(());
        }
        // `pub fn`, `pub { ... }` and `pub;` (section 5, "Privacy").
        if self.at_word("pub") && !matches!(self.peek_kind(1), TokenKind::Symbol("(" | "=" | "." | ":")) {
            self.advance();
            if self.accept(";") {
                self.levels.last_mut().expect("the file level").public_rest = true;
                return Ok(());
            }
            if self.accept("{") {
                while !self.accept("}") {
                    if self.current().kind == TokenKind::End {
                        return Err(Error::syntax(self.line(), "this `pub {` is never closed with `}`"));
                    }
                    self.item_again(program, true);
                }
                return Ok(());
            }
            return self.item(program, true);
        }
        // `native fn f(a: i32) -> i32;`: a signature and no body. Rust supplies the body. Only std may write it (P7).
        if self.at_word("native") && matches!(self.peek_kind(1), TokenKind::Name(_)) {
            let line = self.line();
            if !crate::mode::native_allowed(line) {
                return Err(Error::new(line, "native-not-allowed", "`native` is only for the files of std. A program cannot write it"));
            }
            if matches!(self.peek_kind(1), TokenKind::Name(word) if word == "class") {
                self.advance();
                self.native_class = true;
                let result = self.item(program, public);
                self.native_class = false;
                return result;
            }
            // `native trait Copy { }`: a trait that Rust supplies. Its header and signatures are read as for any trait.
            if matches!(self.peek_kind(1), TokenKind::Name(word) if word == "trait") {
                self.advance();
                let before = program.traits.len();
                let result = self.item(program, public);
                for decl in &mut program.traits[before..] {
                    decl.native = true;
                }
                return result;
            }
            // `native type Vec<T>;`: a type that the compiler makes. Its Rust and its rules are in the compiler, its name is here.
            if matches!(self.peek_kind(1), TokenKind::Name(word) if word == "type") {
                self.advance();
                self.advance();
                let (name, _) = self.plain_name("a type")?;
                let count = self.type_arguments()?.len();
                self.expect(";")?;
                program.native_types.push((name, count));
                return Ok(());
            }
            if !matches!(self.peek_kind(1), TokenKind::Name(word) if word == "fn") {
                return Err(Error::syntax(line, "`native` goes before `fn`"));
            }
            self.advance();
            self.native_next = true;
            let result = self.item(program, public);
            self.native_next = false;
            return result;
        }
        // `over fn` on a free function marks the more specific version of an overload (spec issue 107). `over const fn` too.
        if self.at_word("over") && self.fn_after(1) {
            self.advance();
            let before = program.functions.len();
            self.item(program, public)?;
            for function in &mut program.functions[before..] {
                function.over = true;
            }
            return Ok(());
        }
        if self.at_word("cat") && matches!(self.peek_kind(1), TokenKind::Name(_)) {
            return self.cat(program, public);
        }
        if self.at_word("import") {
            return self.import(program);
        }
        if self.at_word("class") && matches!(self.peek_kind(1), TokenKind::Name(_)) {
            self.kind_allows("class", self.line())?;
            return self.class_item(program, public, false);
        }
        // `open class Entity` (section 5, "Inheritance").
        if self.at_word("open") && matches!(self.peek_kind(1), TokenKind::Name(word) if word == "class") {
            self.kind_allows("class", self.line())?;
            self.advance();
            return self.class_item(program, public, true);
        }
        if self.at_word("struct") && matches!(self.peek_kind(1), TokenKind::Name(_)) {
            self.kind_allows("struct", self.line())?;
            return self.struct_item(program, public);
        }
        if self.at_word("trait") && matches!(self.peek_kind(1), TokenKind::Name(_)) {
            self.kind_allows("trait", self.line())?;
            return self.trait_item(program, public);
        }
        // `i32 impl Drawable { ... }`, and `Vec<T impl A> impl A`, which waits for generics.
        if matches!(self.current().kind, TokenKind::Name(_)) && matches!(self.peek_kind(1), TokenKind::Name(ref word) if word == "impl") {
            return self.impl_block(program);
        }
        // `[T] { native fn fill(&mut self, value: T); }` in std text: a block for every list (docs/core_sig_plan.md, C4).
        // `[T impl Equatable] { .. }` asks more of the items, and `[&str] { .. }` is for lists of that one type.
        if self.at("[") && crate::mode::native_allowed(self.line()) && matches!(self.peek_kind(1), TokenKind::Name(_) | TokenKind::Symbol("&")) {
            let mut at = 2;
            while matches!(self.peek_kind(at), TokenKind::Name(_)) {
                at += 1;
            }
            if matches!(self.peek_kind(at), TokenKind::Symbol("]")) && matches!(self.peek_kind(at + 1), TokenKind::Symbol("{")) {
                return self.conditional_block(program);
            }
        }
        // `str { native fn trim(&self) -> &str; }` in std text: the methods of a type without type arguments.
        if matches!(&self.current().kind, TokenKind::Name(word) if crate::native::TEXT_TYPES.contains(&word.as_str()) || word.starts_with('$') && crate::native::built_in_block(word).is_some()) && matches!(self.peek_kind(1), TokenKind::Symbol("{")) && crate::mode::native_allowed(self.line()) {
            return self.conditional_block(program);
        }
        if matches!(self.current().kind, TokenKind::Name(_)) && matches!(self.peek_kind(1), TokenKind::Symbol("<")) {
            let mut at = 2;
            let mut depth = 1;
            while depth > 0 && !matches!(self.peek_kind(at), TokenKind::End | TokenKind::Symbol("{") | TokenKind::Symbol(";")) {
                match self.peek_kind(at) {
                    TokenKind::Symbol("<") => depth += 1,
                    TokenKind::Symbol(">") => depth -= 1,
                    _ => {}
                }
                at += 1;
            }
            // `Pile<T impl Comparable> { ... }`: the same block with no trait after the header.
            if matches!(self.peek_kind(at), TokenKind::Name(ref word) if word == "impl") || depth == 0 && matches!(self.peek_kind(at), TokenKind::Symbol("{")) {
                return self.conditional_block(program);
            }
        }
        if (self.at_word("union") || self.at_word("enum")) && matches!(self.peek_kind(1), TokenKind::Name(_)) {
            self.kind_allows("union", self.line())?;
            return self.union_item(program, public);
        }
        if self.syn_ahead() {
            return self.syn_item(program, public);
        }
        if self.at_word("test") && matches!(self.peek_kind(1), TokenKind::Name(next) if next == "fn") {
            let line = self.advance().line;
            self.kind_allows("fn", line)?;
            let mut function = self.function()?;
            // A test has no arguments. It makes its values with `arbitrary<T>()` (spec issue 99).
            if !function.params.is_empty() {
                return Err(Error::new(line, "test-argument", "a test has no arguments; make values inside it with `arbitrary<T>()`"));
            }
            function.test = true;
            function.name = self.full_name(&function.name);
            function.scope = self.scope.clone();
            function.public = public;
            program.functions.push(function);
        } else if self.at_word("memo") && matches!(self.peek_kind(1), TokenKind::Name(next) if next == "fn") {
            let line = self.advance().line;
            self.kind_allows("fn", line)?;
            let mut function = self.function()?;
            function.name = self.full_name(&function.name);
            function.scope = self.scope.clone();
            function.public = public;
            program.functions.extend(crate::memo::split(function, program.functions.len())?);
        } else if self.at_word("fn") {
            self.kind_allows("fn", self.line())?;
            let mut function = self.function()?;
            if function.name == "main" && !self.scope.is_empty() {
                return Err(Error::new(function.line, "no-main", "`main` must be outside every `cat`"));
            }
            function.name = self.full_name(&function.name);
            function.scope = self.scope.clone();
            function.public = public;
            program.functions.push(function);
        } else if self.at_word("const") && matches!(self.peek_kind(1), TokenKind::Name(next) if next == "fn" || next == "native") {
            // `const fn`: a function that may run while compiling (section 6). `const native fn` in std text.
            self.advance();
            let before = program.functions.len();
            self.item(program, public)?;
            for function in &mut program.functions[before..] {
                function.constant = true;
            }
        } else if self.at_word("const") || (self.at_word("var") && matches!(self.peek_kind(1), TokenKind::Name(next) if next == "const")) {
            // `var const X` is the long form of `const X` (section 2).
            if self.at_word("var") {
                self.advance();
            }
            self.kind_allows("var", self.line())?;
            let mut item = self.const_item()?;
            item.name = self.full_name(&item.name);
            item.scope = self.scope.clone();
            item.public = public;
            program.consts.push(item);
        } else if self.at_word("mut") || (self.at_word("var") && matches!(self.peek_kind(1), TokenKind::Name(next) if next == "mut")) {
            let message = "a global cannot be `mut`, pass the value as an argument";
            return Err(Error::new(self.line(), "mut-global", message));
        } else if self.at_word("var") {
            // A global is a function that runs once: its body gives the value (section 2, "Globals").
            self.kind_allows("var", self.line())?;
            if !matches!(self.peek_kind(1), TokenKind::Name(_)) {
                return Err(Error::not_supported(self.line(), "a pattern in a global `var` is"));
            }
            let Const { name, ty, value, line, .. } = self.const_item()?;
            let ret = ty.or_else(|| Some(TypeName { name: "#infer".to_string(), borrowed: false, mutable: false, args: Vec::new(), size: None, line }));
            let name = self.full_name(&name);
            let body = Block { stmts: Vec::new(), tail: Some(Box::new(value)), line };
            program.functions.push(Function { key: name.clone(), name, ret, body, line, global: true, scope: self.scope.clone(), public, ..Function::empty() });
        } else {
            self.reject_keyword()?;
            if let TokenKind::Name(name) = &self.current().kind {
                if LATER_ITEMS.contains(&name.as_str()) {
                    return Err(Error::not_supported(self.line(), &format!("`{name}` is")));
                }
            }
            return Err(self.unexpected("`fn`"));
        }
        Ok(())
    }

    fn label_ahead(&self) -> bool {
        self.at_word("label") && matches!(self.peek_kind(1), TokenKind::Name(_)) && matches!(self.peek_kind(2), TokenKind::Symbol("(" | "<" | ";"))
    }

    /// `label level(n: i32);`. It is read as a function without a body. Its arguments are what a constant can be.
    fn label_item(&mut self) -> Result<Function> {
        let line = self.line();
        self.kind_allows("label", line)?;
        let marked = matches!(self.peek_kind(1), TokenKind::Name(name) if name.ends_with(['!', '?']));
        (self.native_next, self.label_next) = (true, true);
        let function = self.function();
        (self.native_next, self.label_next) = (false, false);
        if marked {
            return Err(Error::syntax(line, "a label never runs, so its name has no `!` and no `?`"));
        }
        let mut function = function?;
        if !function.generics.is_empty() || function.ret.is_some() {
            return Err(Error::syntax(line, "a label has only arguments: `label level(n: i32);`"));
        }
        (function.native, function.label) = (false, true);
        if let Some(param) = function.params.iter().find(|param| param.many || param.ty.borrowed || !(param.ty.name == "str" || Prim::from_name(&param.ty.name).is_some())) {
            return Err(Error::not_supported(param.line, "an argument of this type in a label (numbers, `bool`, `char` and `str` work) is"));
        }
        Ok(function)
    }

    /// `#[level(3), slow]`, one or more above the same thing. Gives the first of them, or `None` when only `#[...];` stood here,
    /// which covers the rest of the scope.
    fn labels_above(&mut self) -> Result<Option<usize>> {
        let (start, line) = (self.labels.len(), self.line());
        self.read_labels().map_err(|mut error| {
            self.labels.truncate(start);
            // The file ended inside the label, and the text of std comes next.
            if crate::mode::std_line(error.line) && !crate::mode::std_line(line) {
                error = Error::syntax(line, "this label is never closed with `]`");
            }
            error
        })
    }

    fn read_labels(&mut self) -> Result<Option<usize>> {
        let mut first = None;
        while self.at("#") {
            let start = self.labels.len();
            self.advance();
            self.expect("[")?;
            loop {
                let line = self.line();
                if !matches!(self.current().kind, TokenKind::Name(_)) {
                    return Err(self.unexpected("the name of a label, such as `slow`"));
                }
                let mut call = self.expr()?;
                call.kind = match call.kind {
                    // `#[slow]` is `#[slow()]`.
                    ExprKind::Name(name) => ExprKind::Call { name, marked: false, args: Vec::new(), opens: false, fills: Vec::new() },
                    ExprKind::Dot(target, name) => ExprKind::Method { target, path: vec![name], marked: false, args: Vec::new(), opens: false },
                    kind @ (ExprKind::Call { .. } | ExprKind::Method { .. }) => kind,
                    _ => return Err(Error::syntax(line, "a label is a name with values, such as `#[level(3)]`")),
                };
                self.labels.push(Label { call, scope: self.scope.clone(), line, last: 0, rest: false, on: None });
                // A last comma is fine, as in a call.
                if !self.accept(",") || self.at("]") {
                    break;
                }
            }
            self.expect("]")?;
            if self.accept(";") {
                let last = self.scope_end();
                for label in &mut self.labels[start..] {
                    (label.rest, label.last) = (true, last);
                }
            } else {
                first = first.or(Some(start));
            }
        }
        let ends = self.at("}") || self.current().kind == TokenKind::End || crate::mode::std_line(self.line());
        match first {
            Some(first) if ends => Err(Error::new(self.labels[first].line, "nothing-to-label", "there is nothing below this label; `#[...];` is for the rest of the scope")),
            _ => Ok(first),
        }
    }

    /// The last line of the scope around this place.
    fn scope_end(&self) -> usize {
        let mut depth = 0i32;
        let mut last = self.previous_line();
        for token in &self.tokens[self.position..] {
            match token.kind {
                TokenKind::End => break,
                _ if crate::mode::std_line(token.line) => break,
                TokenKind::Symbol("{") => depth += 1,
                TokenKind::Symbol("}") if depth == 0 => return token.line,
                TokenKind::Symbol("}") => depth -= 1,
                _ => {}
            }
            last = token.line;
        }
        last
    }

    /// What do the labels from `first` on stand on? Notes the name of a type, and tells if it is a function.
    fn labels_on(&mut self, first: usize) -> bool {
        let mut at = 0;
        while matches!(self.peek_kind(at), TokenKind::Name(word) if matches!(word.as_str(), "pub" | "prot" | "open" | "over" | "const" | "trust" | "test" | "memo" | "native")) {
            at += 1;
        }
        let TokenKind::Name(word) = self.peek_kind(at) else { return false };
        let function = word == "fn";
        if let (true, TokenKind::Name(name)) = (matches!(word.as_str(), "class" | "struct" | "union" | "enum"), self.peek_kind(at + 1)) {
            let full = self.full_name(name);
            for label in self.labels[first..].iter_mut().filter(|label| !label.rest) {
                label.on = Some(full.clone());
            }
        }
        function
    }

    /// What the labels from `first` on stand on is read now: they end here. `functions` are the ones that were read.
    fn labels_end(&mut self, first: usize, on_function: bool, functions: &mut [Function]) {
        let last = self.previous_line();
        for at in first..self.labels.len() {
            if self.labels[at].last == 0 {
                self.labels[at].last = last;
                if on_function {
                    functions.iter_mut().for_each(|function| function.labels.push(at));
                }
            }
        }
    }

    /// `struct Point { x: i32; y: i32 = 0; }` (section 5).
    fn struct_item(&mut self, program: &mut Program, public: bool) -> Result<()> {
        let line = self.advance().line;
        let name = self.type_item_name("a `struct`")?;
        let generics = self.type_arguments().and_then(|found| self.new_arguments(found))?;
        let traits = self.trait_list()?;
        self.expect("{")?;
        if !traits.is_empty() || self.function_in_body() {
            return self.struct_with_functions(program, name, generics, traits, public, line);
        }
        let mut fields = Vec::new();
        while !self.accept("}") {
            if self.current().kind == TokenKind::End {
                return Err(Error::syntax(line, "this `struct` is never closed with `}`"));
            }
            let labels = self.labels_above()?;
            if labels.is_none() && self.at("}") {
                continue;
            }
            if self.at_word("pub") || self.at_word("prot") {
                return Err(Error::new(self.line(), "wrong-kind", "everybody sees all of a `struct`, so nothing in it is marked; hidden parts need a `class`"));
            }
            let (field, field_line) = self.plain_name("a field")?;
            self.expect(":")?;
            let ty = self.type_name()?;
            let default = if self.accept("=") { Some(self.expr()?) } else { None };
            self.expect_semicolon()?;
            fields.push(FieldDecl { name: field, ty, default, line: field_line, public: true, prot: false });
            self.labels_end(labels.unwrap_or(self.labels.len()), false, &mut []);
        }
        program.structs.push(StructDecl { name: self.full_name(&name), fields, line, scope: self.scope.clone(), public, class: false, data: false, traits: Vec::new(), generics, open: false, parent: None, parent_args: Vec::new(), native: false });
        Ok(())
    }

    /// `union Command { Hit(target: usize, damage: i32), Enrage }` and `enum Status { Ok = 200, Missing = 404 }`
    /// (section 7). The cases are a list, so they end with a comma.
    fn union_item(&mut self, program: &mut Program, public: bool) -> Result<()> {
        let is_enum = self.at_word("enum");
        let line = self.advance().line;
        let kind = if is_enum { "an `enum`" } else { "a `union`" };
        let name = self.type_item_name(kind)?;
        let generics = if is_enum { Vec::new() } else { self.type_arguments().and_then(|found| self.new_arguments(found))? };
        if self.at("<") {
            return Err(Error::not_supported(line, &format!("{kind} with type arguments is")));
        }
        if self.at_word("impl") {
            return Err(Error::not_supported(line, &format!("{kind} with traits is")));
        }
        self.expect("{")?;
        let mut cases = Vec::new();
        let mut good = Vec::new();
        while !self.accept("}") {
            if self.current().kind == TokenKind::End {
                return Err(Error::syntax(line, format!("this {kind} is never closed with `}}`")));
            }
            let labels = self.labels_above()?;
            if labels.is_none() && self.at("}") {
                continue;
            }
            // `fn ^ => Done;`: which case is the good one (step C18).
            if self.at_word("fn") && matches!(self.peek_kind(1), TokenKind::Symbol("^")) && !is_enum {
                self.advance();
                self.advance();
                self.expect("=>")?;
                let (case, case_line) = self.plain_name("the good case")?;
                self.expect_semicolon()?;
                good.push((case, case_line));
                continue;
            }
            if self.at_word("fn") || self.at_word("pub") {
                return Err(Error::not_supported(self.line(), &format!("a function inside {kind} is")));
            }
            let (case, case_line) = self.plain_name("a case")?;
            let mut fields = Vec::new();
            if self.at("(") {
                if is_enum {
                    let message = format!("a case of an `enum` holds nothing; `{case}(...)` needs a `union`");
                    return Err(Error::new(case_line, "wrong-kind", message));
                }
                self.advance();
                while !self.accept(")") {
                    let named = matches!(self.current().kind, TokenKind::Name(_)) && matches!(self.peek_kind(1), TokenKind::Symbol(":"));
                    let field = if named {
                        let (field, _) = self.plain_name("a value")?;
                        self.advance();
                        Some(field)
                    } else {
                        None
                    };
                    fields.push((field, self.type_name()?));
                    if !self.accept(",") && !self.at(")") {
                        return Err(self.unexpected("`,` or `)`"));
                    }
                }
            }
            let value = if self.accept("=") {
                if !is_enum {
                    return Err(Error::syntax(case_line, "only the cases of an `enum` get a number"));
                }
                Some(self.expr()?)
            } else {
                None
            };
            cases.push(CaseDecl { name: case, fields, value, line: case_line });
            self.labels_end(labels.unwrap_or(self.labels.len()), false, &mut []);
            if !self.accept(",") && !self.at("}") {
                return Err(self.unexpected("`,` or `}`"));
            }
        }
        program.unions.push(UnionDecl { name: self.full_name(&name), cases, line, scope: self.scope.clone(), public, is_enum, generics, good });
        Ok(())
    }

    /// `class Boss { ... }` (section 5): fields, private unless marked, and functions. The class is also a `cat`,
    /// so `Boss.weak(...)` finds its functions and `Boss(...)` its constructor (section 4, rule 5).
    fn class_item(&mut self, program: &mut Program, public: bool, open: bool) -> Result<()> {
        let line = self.advance().line;
        let native = std::mem::take(&mut self.native_class);
        let name = self.type_item_name("a class")?;
        let generics = self.type_arguments().and_then(|found| self.new_arguments(found))?;
        let mut parent_args = Vec::new();
        let parent = if self.at_word("inher") {
            self.advance();
            let parent_line = self.line();
            let (mut parent, _) = self.plain_name("a parent class")?;
            while self.at(".") && matches!(self.peek_kind(1), TokenKind::Name(_)) {
                self.advance();
                parent.push('.');
                parent.push_str(&self.plain_name("a parent class")?.0);
            }
            // `inher Box2<i32>`: the type arguments of the parent.
            if self.accept("<") {
                loop {
                    parent_args.push(self.type_name()?);
                    if !self.accept(",") {
                        break;
                    }
                }
                self.expect(">")?;
            }
            Some((parent, parent_line))
        } else {
            None
        };
        let traits = self.trait_list()?;
        self.expect("{")?;
        let full = self.full_name(&name);
        // A class is a type, and a type is visible everywhere (the class as a `cat` too).
        program.cats.push(Cat { path: full.clone(), public: true, line });
        let outer_class = self.class_name.replace(name.clone());
        let outer_path = self.self_path.replace(full.clone());
        self.enter(&name);
        let mut fields = Vec::new();
        let mut rest_public = false;
        let trusted = self.trust_rest;
        let outer_native = std::mem::replace(&mut self.in_native_class, native);
        let outer_props = (std::mem::take(&mut self.not_stored), std::mem::take(&mut self.stored_by_view), std::mem::replace(&mut self.prot_rest, false));
        let result = self.class_body(program, &mut fields, &mut rest_public, false);
        for name in std::mem::replace(&mut self.not_stored, outer_props.0) {
            if !self.stored_by_view.contains(&name) {
                fields.retain(|field| field.name != name);
            }
        }
        (self.stored_by_view, self.prot_rest) = (outer_props.1, outer_props.2);
        self.in_native_class = outer_native;
        self.trust_rest = trusted;
        self.scope.pop();
        self.class_name = outer_class;
        self.self_path = outer_path;
        result?;
        program.structs.push(StructDecl { name: full, fields, line, scope: self.scope.clone(), public, class: true, data: false, traits, generics, open, parent, parent_args, native });
        Ok(())
    }

    /// Does the body that starts here hold something else than fields?
    fn function_in_body(&self) -> bool {
        let (mut at, mut depth) = (self.position, 0i32);
        let mut starts = true;
        loop {
            match &self.tokens[at].kind {
                TokenKind::End => return false,
                TokenKind::Symbol("}") if depth == 0 => return false,
                TokenKind::Symbol("{" | "(" | "[") => depth += 1,
                TokenKind::Symbol("}" | ")" | "]") => depth -= 1,
                TokenKind::Name(word) if starts && depth == 0 && matches!(word.as_str(), "fn" | "cat" | "const" | "trust" | "test" | "open" | "over") => return !matches!(&self.tokens[at + 1].kind, TokenKind::Symbol(":")),
                _ => {}
            }
            starts = matches!(&self.tokens[at].kind, TokenKind::Symbol(";" | "}" | "]"));
            at += 1;
        }
    }

    /// `struct Point impl Shown { x: i32; fn sum(&self) -> i32 => .x; }`: the body is read as the one of a class, with nothing hidden.
    fn struct_with_functions(&mut self, program: &mut Program, name: String, generics: Vec<Generic>, traits: Vec<(String, bool)>, public: bool, line: usize) -> Result<()> {
        if let Some((found, _)) = traits.iter().find(|(name, _)| name == "Drop" || name == "Copy") {
            let message = if found == "Drop" { "a `struct` has no `drop`; what must be cleaned up is a `class`" } else { "a `struct` is copied by itself when all its fields can be, so it does not say `impl Copy`" };
            return Err(Error::new(line, "wrong-kind", message));
        }
        let full = self.full_name(&name);
        program.cats.push(Cat { path: full.clone(), public: true, line });
        let outer_class = self.class_name.replace(name.clone());
        let outer_path = self.self_path.replace(full.clone());
        let outer_struct = std::mem::replace(&mut self.in_struct, true);
        self.enter(&name);
        let mut fields = Vec::new();
        let mut rest_public = true;
        let trusted = self.trust_rest;
        let (functions, cats, consts) = (program.functions.len(), program.cats.len(), program.consts.len());
        let result = self.class_body(program, &mut fields, &mut rest_public, false);
        // Also in a catalog inside it.
        program.functions[functions..].iter_mut().for_each(|function| function.public = true);
        program.cats[cats..].iter_mut().for_each(|cat| cat.public = true);
        program.consts[consts..].iter_mut().for_each(|item| item.public = true);
        self.trust_rest = trusted;
        self.scope.pop();
        self.in_struct = outer_struct;
        self.class_name = outer_class;
        self.self_path = outer_path;
        result?;
        program.structs.push(StructDecl { name: full, fields, line, scope: self.scope.clone(), public, class: true, data: true, traits, generics, open: false, parent: None, parent_args: Vec::new(), native: false });
        Ok(())
    }

    /// `Matrix<T impl Ring impl Copy, const size: usize> impl Sub { ... }` (spec section 5, program 5): functions of the class
    /// that exist only when the type arguments have these bounds too (step N6).
    fn conditional_block(&mut self, program: &mut Program) -> Result<()> {
        let line = self.line();
        let start = self.position;
        let mut shape: Vec<TypeName> = Vec::new();
        let mut item_bounds = Vec::new();
        // `[T] { .. }` in std text: a block for every list (docs/core_sig_plan.md, C4). `self` is `&[T]` or `&mut [T]`.
        let name = if self.at("[") {
            self.advance();
            shape.push(self.type_name()?);
            item_bounds = self.trait_list_with(false)?;
            self.expect("]")?;
            "[".to_string()
        } else {
            self.plain_name("a class")?.0
        };
        // `Option<Option<T>> { .. }` in std text: a block for a type with that shape inside (docs/core_sig_plan.md, C3b-6).
        // A name in the shape that starts with a capital letter and has no `<` is a type argument of the block.
        // `Option<&T impl Copy> { .. }` in std text: a borrow is a shape too.
        let borrow = crate::mode::native_allowed(line) && self.at("<") && matches!(self.tokens.get(self.position + 1).map(|token| &token.kind), Some(TokenKind::Symbol(symbol)) if *symbol == "&");
        if name == "$Iter" || borrow {
            // What a loop gives, with a shape: `$Iter<&T impl Copy>`, `$Iter<(A, B)>`. The bounds are for every type argument in it.
            self.expect("<")?;
            shape.push(self.type_name()?);
            item_bounds = self.trait_list_with(false)?;
            self.expect(">")?;
        } else if crate::mode::native_allowed(line) {
            let after = self.position;
            self.position = start;
            match self.type_name() {
                Ok(whole) if whole.args.iter().any(|arg| !arg.args.is_empty()) => shape = whole.args,
                _ => self.position = after,
            }
        }
        let generics = if shape.is_empty() {
            self.type_arguments()?
        } else {
            let mut found = Vec::new();
            shape_names(&shape, &mut found);
            // `[T impl Equatable]`: what the block asks of the items.
            for generic in &mut found {
                generic.bounds.extend(item_bounds.iter().cloned());
            }
            found
        };
        let traits = self.trait_list()?;
        self.expect("{")?;
        // The traits after the bounds: the class has them when its type arguments fit (section 6).
        let cond_impl = (!traits.is_empty() && shape.is_empty()).then(|| CondImpl { class: name.clone(), scope: self.scope.clone(), generics: generics.clone(), traits, line, empty: false, functions: Vec::new() });
        let full = self.full_name(&name);
        let outer_class = self.class_name.replace(name.clone());
        let outer_path = self.self_path.replace(full);
        self.enter(&name);
        let before = program.functions.len();
        let mut fields = Vec::new();
        let mut rest_public = false;
        let trusted = self.trust_rest;
        let result = self.class_body(program, &mut fields, &mut rest_public, false);
        self.trust_rest = trusted;
        self.scope.pop();
        self.class_name = outer_class;
        self.self_path = outer_path;
        result?;
        if !fields.is_empty() {
            return Err(Error::new(line, "syntax", "a block like this holds functions only, the fields are in the class"));
        }
        if let Some(mut cond_impl) = cond_impl {
            cond_impl.empty = program.functions.len() == before;
            cond_impl.functions = program.functions[before..].iter().map(|function| function.name.clone()).collect();
            program.cond_impls.push(cond_impl);
        }
        for function in &mut program.functions[before..] {
            function.cond = generics.clone();
            // `self` in a block with a shape has that shape: `Option<Option<T>>`.
            if let Some(param) = function.params.first_mut().filter(|param| !shape.is_empty() && param.name == "self") {
                param.ty.args = shape.clone();
            }
        }
        Ok(())
    }

    /// `<T impl Drawable, U>` after a name (section 6): the type arguments with their bounds.
    fn type_arguments(&mut self) -> Result<Vec<Generic>> {
        let mut generics = Vec::new();
        if self.accept("<") {
            while !self.accept(">") {
                // `const n: i64`: a number given while compiling (section 6).
                if self.at_word("const") {
                    let generic_line = self.advance().line;
                    let (name, _) = self.plain_name("a name for the number")?;
                    self.expect(":")?;
                    let ty = self.plain_name("the type of the number")?.0;
                    generics.push(Generic { name, bounds: Vec::new(), line: generic_line, const_ty: Some(ty) });
                    if !self.accept(",") && !self.at(">") {
                        return Err(self.unexpected("`,` or `>`"));
                    }
                    continue;
                }
                let (generic, generic_line) = self.plain_name("a type argument")?;
                let bounds = self.trait_list_with(false)?;
                generics.push(Generic { name: generic, bounds, line: generic_line, const_ty: None });
                if !self.accept(",") && !self.at(">") {
                    return Err(self.unexpected("`,` or `>`"));
                }
            }
        }
        Ok(generics)
    }

    /// `impl A, B!` or `impl A impl B!` after a header (section 6): the traits, each with its `!`.
    fn trait_list(&mut self) -> Result<Vec<(String, bool)>> {
        self.trait_list_with(true)
    }

    /// Inside `< >` a comma starts the next parameter, so `commas` is false there (section 6).
    fn trait_list_with(&mut self, commas: bool) -> Result<Vec<(String, bool)>> {
        let mut traits = Vec::new();
        while self.accept_word("impl") {
            loop {
                // The last name may end in `!`: `impl Loader!` (section 6, "A trait with `!`").
                let mut name = String::new();
                loop {
                    let TokenKind::Name(part) = self.current().kind.clone() else { return Err(self.unexpected("a trait")) };
                    if KEYWORDS.contains(&part.trim_end_matches('!')) {
                        return Err(self.unexpected("a trait"));
                    }
                    self.advance();
                    name = if name.is_empty() { part } else { format!("{name}.{part}") };
                    if name.ends_with('!') || !(self.at(".") && matches!(self.peek_kind(1), TokenKind::Name(_))) {
                        break;
                    }
                    self.advance();
                }
                // `impl Loader!<i32>`: the mark stands before the type arguments, as in `read!<i32>()`.
                let mut marked = name.ends_with('!');
                if marked {
                    name.pop();
                }
                // `impl Holder<i32>`, `impl Has<(i32, i32)>`: a trait with type arguments. The arguments are kept apart, and the
                // name carries their text, so two lists with the same arguments agree. Any type may stand there.
                if self.at("<") {
                    self.advance();
                    let mut args = Vec::new();
                    loop {
                        args.push(self.type_name()?);
                        if !self.accept(",") {
                            break;
                        }
                    }
                    self.expect(">")?;
                    name = format!("{name}<{}>", args.iter().map(trait_arg_text).collect::<Vec<_>>().join(", "));
                    self.trait_args.insert(name.clone(), args);
                }
                if name.ends_with('!') {
                    name.pop();
                    marked = true;
                }
                traits.push((name, marked));
                if !commas || !self.accept(",") {
                    break;
                }
            }
        }
        Ok(traits)
    }

    /// `trait Drawable { fn draw(&self) -> str; fn twice(&self) -> str => ...; }` (section 6).
    fn trait_item(&mut self, program: &mut Program, public: bool) -> Result<()> {
        let line = self.advance().line;
        let (name, _) = (self.type_item_name("a trait")?, 0);
        // `trait Holder<T, U>`: only names. A bound on one of them, or a number, waits.
        let mut params: Vec<String> = Vec::new();
        if self.at("<") {
            for generic in self.type_arguments()? {
                if generic.const_ty.is_some() || !generic.bounds.is_empty() {
                    return Err(Error::not_supported(generic.line, "a number or a bound on a type argument of a trait is"));
                }
                if Prim::from_name(&generic.name).is_some() {
                    let message = format!("`{}` is a type; the type arguments of a trait are new names, such as `T`", generic.name);
                    return Err(Error::syntax(generic.line, message));
                }
                if params.contains(&generic.name) {
                    let message = format!("the trait already has a type argument called `{}`", generic.name);
                    return Err(Error::new(generic.line, "name-taken", message));
                }
                params.push(generic.name);
            }
        }
        // `trait NamedHolder<T> impl Holder<T>, Named`: a parent may take type arguments, and they may be the ones of this trait.
        let parents: Vec<String> = self.trait_list()?.into_iter().map(|(parent, _)| parent).collect();
        self.expect("{")?;
        let full = self.full_name(&name);
        let outer_class = self.class_name.replace(name.clone());
        let outer_trait = std::mem::replace(&mut self.in_trait, true);
        let mut functions = Vec::new();
        let result = (|| -> Result<()> {
            while !self.accept("}") {
                if self.current().kind == TokenKind::End {
                    return Err(Error::syntax(line, "this trait is never closed with `}`"));
                }
                // `cat fn sort { fn sort(&mut self); fn by_key(..); }`: the trait asks for the variants `sort` and `sort.by_key`.
                if self.at_word("cat") && matches!(self.peek_kind(1), TokenKind::Name(word) if word == "fn") {
                    self.trait_cat("", &mut functions)?;
                    continue;
                }
                if self.at_word("cat") || self.at_word("const") {
                    return Err(Error::not_supported(self.line(), "a `cat var` or a constant inside a trait is"));
                }
                let labels = self.labels_above()?;
                if labels.is_none() && self.at("}") {
                    continue;
                }
                if !self.at_word("fn") {
                    return Err(self.unexpected("`fn`"));
                }
                let mut function = self.function()?;
                self.labels_end(labels.unwrap_or(self.labels.len()), true, std::slice::from_mut(&mut function));
                function.public = true;
                // `fn eat.fast(..)`: the long form of a `cat fn eat { }`.
                function.name = method_name(&function.name.replace(DOT, "."));
                functions.push(function);
            }
            Ok(())
        })();
        self.class_name = outer_class;
        self.in_trait = outer_trait;
        result?;
        program.traits.push(TraitDecl { name: full, parents, functions, line, scope: self.scope.clone(), public, structure: false, params, marked_parents: Vec::new(), param_bounds: Vec::new(), native: false });
        Ok(())
    }

    /// `cat fn sort { ... }` inside a trait (spec section 6, [P]): each function in it is a method the trait asks for, with the
    /// name of the catalog in front, as a class with that catalog has them: `sort.sort` (called as `x.sort()`) and `sort.by_key`.
    fn trait_cat(&mut self, prefix: &str, functions: &mut Vec<Function>) -> Result<()> {
        let line = self.advance().line;
        self.advance();
        let (name, _) = self.plain_name("a `cat`")?;
        let prefix = format!("{prefix}{name}.");
        self.expect("{")?;
        while !self.accept("}") {
            if self.current().kind == TokenKind::End {
                return Err(Error::syntax(line, "this `cat` is never closed with `}`"));
            }
            if self.at_word("cat") && matches!(self.peek_kind(1), TokenKind::Name(word) if word == "fn") {
                self.trait_cat(&prefix, functions)?;
                continue;
            }
            if !self.at_word("fn") {
                return Err(self.unexpected("`fn`"));
            }
            let mut function = self.function()?;
            function.public = true;
            function.name = method_name(&format!("{prefix}{}", function.name.replace(DOT, ".")));
            functions.push(function);
        }
        Ok(())
    }

    /// `i32 impl Drawable { fn draw(&self) { ... } }` (section 6): the functions are methods of `i32`.
    fn impl_block(&mut self, program: &mut Program) -> Result<()> {
        let line = self.line();
        let (ty, _) = self.plain_name("a type")?;
        let mut traits = self.trait_list()?;
        if traits.len() != 1 {
            return Err(Error::syntax(line, "a type gets one trait at a time: `i32 impl Drawable { ... }`"));
        }
        let (trait_name, marked) = traits.remove(0);
        self.expect("{")?;
        let outer_class = self.class_name.replace(ty.clone());
        let outer_path = self.self_path.take();
        self.enter(&ty);
        let mut names = Vec::new();
        let result = (|| -> Result<()> {
            while !self.accept("}") {
                if self.current().kind == TokenKind::End {
                    return Err(Error::syntax(line, "this `impl` is never closed with `}`"));
                }
                let labels = self.labels_above()?;
                if labels.is_none() && self.at("}") {
                    continue;
                }
                if !self.at_word("fn") {
                    return Err(Error::new(self.line(), "wrong-kind", "an `impl` of a type that exists holds only the methods of its trait"));
                }
                let mut function = self.function()?;
                self.labels_end(labels.unwrap_or(self.labels.len()), true, std::slice::from_mut(&mut function));
                // `fn eat.fast(..)` is one method with a dot in its name, as in the trait.
                function.name = self.full_name(&function.name.replace(DOT, "."));
                function.scope = self.scope.clone();
                function.public = true;
                names.push(function.name.clone());
                program.functions.push(function);
            }
            Ok(())
        })();
        self.scope.pop();
        self.class_name = outer_class;
        self.self_path = outer_path;
        result?;
        program.impls.push(ImplBlock { ty, trait_name, marked, functions: names, line, scope: self.scope.clone() });
        Ok(())
    }

    /// The members of a class, up to its `}`. `pub;` makes the rest public, and `pub { ... }` a group.
    fn class_body(&mut self, program: &mut Program, fields: &mut Vec<FieldDecl>, rest_public: &mut bool, group: bool) -> Result<()> {
        // The labels on the member that is read: the first of them, whether it is a function, and how many functions there were.
        let mut labels: Option<(usize, bool, usize)> = None;
        loop {
            if let Some((first, on_function, functions)) = labels.take() {
                self.labels_end(first, on_function, &mut program.functions[functions..]);
            }
            if self.accept("}") {
                return Ok(());
            }
            if self.current().kind == TokenKind::End {
                return Err(Error::syntax(self.line(), "this class is never closed with `}`"));
            }
            if self.at("#") {
                match self.labels_above() {
                    Ok(Some(first)) => labels = Some((first, self.labels_on(first), program.functions.len())),
                    Ok(None) => continue,
                    Err(error) => {
                        self.errors.push(error);
                        while !matches!(self.current().kind, TokenKind::End | TokenKind::Symbol("}" | ";" | "]")) {
                            self.advance();
                        }
                        if !self.at("}") {
                            self.advance();
                        }
                        continue;
                    }
                }
            }
            if self.label_ahead() {
                return Err(Error::not_supported(self.line(), "a `label` inside a class is"));
            }
            let mut public = *rest_public || group;
            // `open: i32;`: a word of the language is a normal name before a `:`.
            let field_next = matches!(self.peek_kind(1), TokenKind::Symbol(":"));
            let marked = !field_next && ["pub", "prot", "open", "over"].into_iter().any(|word| self.at_word(word));
            if self.in_struct && (marked || self.property_ahead(true)) {
                return Err(Error::new(self.line(), "wrong-kind", "everybody sees all of a `struct` and it has no children, so nothing in it is marked and it has no properties; that needs a `class`"));
            }
            if self.at_word("trust") && matches!(self.peek_kind(1), TokenKind::Symbol(";")) {
                self.advance();
                self.advance();
                self.trust_rest = true;
                continue;
            }
            // `trust { ... }`: the same for what is written in it.
            if self.at_word("trust") && matches!(self.peek_kind(1), TokenKind::Symbol("{")) {
                self.advance();
                self.advance();
                let outer = std::mem::replace(&mut self.trust_rest, true);
                let read = self.class_body(program, fields, rest_public, group);
                self.trust_rest = outer;
                read?;
                continue;
            }
            // A mark in a block of the same kind adds nothing, and `pub;` cannot be switched again.
            if marked && public && !self.in_struct && (self.at_word("pub") || self.at_word("prot") && matches!(self.peek_kind(1), TokenKind::Symbol(";" | "{"))) {
                let message = if self.at_word("prot") {
                    "everything below `pub;` is `pub`, and it cannot be switched again".to_string()
                } else if group {
                    "everything in `pub { }` is `pub`, so the second `pub` adds nothing; leave it out".to_string()
                } else {
                    "everything below `pub;` is `pub`, so the second `pub` adds nothing; leave it out".to_string()
                };
                self.errors.push(Error::new(self.line(), "double-mark", message));
            }
            if self.at_word("pub") && !field_next {
                self.advance();
                if self.accept(";") {
                    *rest_public = true;
                    continue;
                }
                if self.accept("{") {
                    self.class_body(program, fields, rest_public, true)?;
                    continue;
                }
                public = true;
            }
            // `prot hp: i32;` and `prot fn power(...)` (section 5, "Privacy").
            if !field_next && self.at_word("prot") && matches!(self.peek_kind(1), TokenKind::Symbol(";" | "{")) {
                self.advance();
                let whole = self.accept(";");
                if !whole {
                    self.advance();
                }
                if public {
                    // The error is said above.
                    if whole { continue } else { self.class_body(program, fields, rest_public, group)?; continue }
                }
                let outer = std::mem::replace(&mut self.prot_rest, true);
                if whole {
                    continue;
                }
                let read = self.class_body(program, fields, rest_public, group);
                self.prot_rest = outer;
                read?;
                continue;
            }
            let prot = !public && !field_next && self.at_word("prot") && matches!(self.peek_kind(1), TokenKind::Name(_)) && !matches!(self.peek_kind(1), TokenKind::Name(word) if word == "prot");
            if prot {
                self.advance();
            }
            let prot = prot || self.prot_rest && !public;
            // `open fn attack` and `over fn attack` (section 5, "Inheritance").
            let open = self.at_word("open") && matches!(self.peek_kind(1), TokenKind::Name(word) if word == "fn");
            let over = self.at_word("over") && matches!(self.peek_kind(1), TokenKind::Name(word) if word == "fn");
            if open || over {
                self.advance();
            }
            // `trust fn invertible?(&self) -> bool => ...;`: the compiler believes the answer (section 5, "Algebra").
            let trusted = self.at_word("trust") && matches!(self.peek_kind(1), TokenKind::Name(word) if word == "fn");
            if trusted {
                self.advance();
            }
            // `native fn some?(&self) -> bool;` in a block for `Option` or `Result` of std (docs/core_sig_plan.md, C3b).
            if self.at_word("native") && matches!(self.peek_kind(1), TokenKind::Name(word) if word == "fn") && !self.in_native_class {
                let line = self.line();
                if !crate::mode::native_allowed(line) {
                    return Err(Error::new(line, "native-not-allowed", "`native` is only for the files of std. A program cannot write it"));
                }
                self.advance();
                self.native_next = true;
            }
            // `cat hp: i32 = 60 { fn get => default; fn set => default; }`: a property (step Pa).
            // `cat celsius.kelvin: i32 { ... }`: a view of a property, in its catalog (step Pb2).
            let property_start = self.property_ahead(true);
            if property_start {
                if let Err(error) = self.property(program, fields, public, prot, None) {
                    self.errors.push(error);
                }
                continue;
            }
            // `cat fn iter { fn &(&self) -> ...; }` inside a class: a catalog of the class's methods (step Dc3).
            if self.at_word("cat") && matches!(self.peek_kind(1), TokenKind::Name(word) if word == "fn") {
                if let Err(error) = self.cat(program, public) {
                    self.errors.push(error);
                }
                continue;
            }
            // `const assert(cond, text);` (section 6).
            if self.at_word("const") && matches!(self.peek_kind(1), TokenKind::Name(next) if next == "assert") {
                let line = self.advance().line;
                self.advance();
                self.expect("(")?;
                let cond = self.expr()?;
                let msg = if self.accept(",") { Some(self.expr()?) } else { None };
                self.expect(")")?;
                self.expect_semicolon()?;
                program.const_asserts.push(ConstAssert { class: self.scope.join("."), cond, msg, line });
                continue;
            }
            // `over const fn size(..)`: the word is read there.
            if !prot && self.at_word("over") && self.fn_after(1) {
                self.item(program, public)?;
                continue;
            }
            if !(prot || open || over) && self.at_word("memo") && self.fn_after(1) {
                self.item(program, public)?;
                continue;
            }
            // `const MAX_HP = 100;`: an item of the class, like a function without `self` (section 2).
            if !(prot || open || over) && (self.at_word("const") || (self.at_word("var") && matches!(self.peek_kind(1), TokenKind::Name(next) if next == "const"))) {
                self.item(program, public)?;
                continue;
            }
            if self.at_word("const") {
                return Err(Error::not_supported(self.line(), "a `prot`, `open` or `over` constant is"));
            }
            for word in ["prot", "open", "over", "cat", "class", "struct"] {
                if self.at_word(word) && !field_next {
                    return Err(Error::not_supported(self.line(), &format!("`{word}` inside a class is")));
                }
            }
            if self.at_word("fn") || self.at_word("test") && !field_next {
                let start = self.position;
                let before = program.functions.len();
                let result = self.item(program, public);
                for function in &mut program.functions[before..] {
                    function.prot |= prot;
                    function.open |= open;
                    function.over |= over;
                    if trusted {
                        program.trust_fns.push(function.name.clone());
                    }
                }
                if let Err(error) = result {
                    self.errors.push(error);
                    self.position = start + 1;
                    while !matches!(self.current().kind, TokenKind::End) && !self.at("}") && !self.at_word("fn") && !self.at_word("pub") {
                        self.advance();
                    }
                }
                continue;
            }
            if self.in_native_class {
                return Err(Error::new(self.line(), "native-field", "a `native class` has no fields. Rust holds what it needs"));
            }
            if let Some(count) = self.member_syn_ahead() {
                let line = self.line();
                let mut names = [String::new(), String::new()];
                let mut side = 0;
                for _ in 1..count {
                    match &self.advance().kind {
                        TokenKind::Name(word) if word == "syn" => side = 1,
                        TokenKind::Name(word) => names[side].push_str(word),
                        _ => names[side].push('.'),
                    }
                }
                self.expect_semicolon()?;
                let [real, alias] = names;
                program.member_syns.push(MemberSyn { scope: self.scope.join("."), real, alias, line, public });
                continue;
            }
            let (field, field_line) = self.plain_name("a field")?;
            self.expect(":")?;
            let ty = self.type_name()?;
            let default = if self.accept("=") { Some(self.expr()?) } else { None };
            self.expect_semicolon()?;
            fields.push(FieldDecl { name: field, ty, default, line: field_line, public, prot });
        }
    }

    /// Is the member here `sort~ syn sorted;`, a second name for a method? Gives how many tokens it takes.
    fn member_syn_ahead(&self) -> Option<usize> {
        let path = |mut at: usize| loop {
            let TokenKind::Name(word) = self.peek_kind(at) else { return None };
            if KEYWORDS.contains(&word.as_str()) {
                return None;
            }
            at += 1;
            if !matches!(self.peek_kind(at), TokenKind::Symbol(".")) {
                return Some(at);
            }
            at += 1;
        };
        let middle = path(0)?;
        if !matches!(self.peek_kind(middle), TokenKind::Name(word) if word == "syn") {
            return None;
        }
        let end = path(middle + 1)?;
        matches!(self.peek_kind(end), TokenKind::Symbol(";")).then_some(end + 1)
    }

    /// After `Name`: is `{` the start of `Name { x: 1 }`? Not in the head of `if` and the like, and only when
    /// what follows looks like fields: `}`, or a name followed by `:`, `,` or `}`.
    fn struct_lit_ahead(&self, word: &str) -> bool {
        if self.no_struct_lit || !capital(word) || !self.at("{") {
            return false;
        }
        match self.peek_kind(1) {
            TokenKind::Symbol("}") => true,
            TokenKind::Name(_) if matches!(self.peek_kind(2), TokenKind::Symbol(":" | "," | "}" | "...")) => true,
            // `Boss { game.Entity(name, 60)..., phase: 1 }`: a spread that is a longer expression (step I).
            TokenKind::Name(_) if matches!(self.peek_kind(2), TokenKind::Symbol("." | "(" | "{" | "<")) => self.spread_from(1),
            _ => false,
        }
    }

    /// Is there a `...` from `at` tokens on, before the first `,`, `;` or `}` outside brackets?
    fn spread_from(&self, mut at: usize) -> bool {
        let mut depth = 0usize;
        loop {
            match self.peek_kind(at) {
                TokenKind::End => return false,
                TokenKind::Symbol("(" | "[" | "{") => depth += 1,
                TokenKind::Symbol(")" | "]") => depth = depth.saturating_sub(1),
                TokenKind::Symbol("}") if depth == 0 => return false,
                TokenKind::Symbol("}") => depth -= 1,
                TokenKind::Symbol("," | ";") if depth == 0 => return false,
                TokenKind::Symbol("...") if depth == 0 => return true,
                _ => {}
            }
            at += 1;
        }
    }

    /// `Point { x: 1, y }` after the name.
    fn struct_lit(&mut self, name: String, line: usize) -> Result<Expr> {
        self.expect("{")?;
        let mut fields = Vec::new();
        let saved = std::mem::replace(&mut self.no_struct_lit, false);
        let mut spread = None;
        while !self.accept("}") {
            // `Boss { other..., hp: 30 }` (section 5).
            // The object may be any expression: `game.Entity(name, 60)...` (step I).
            if self.spread_from(0) {
                let base = self.expr()?;
                let dots = self.line();
                self.expect("...")?;
                if spread.is_some() {
                    self.errors.push(Error::syntax(dots, "one object is spread into a class literal: the second would fill every field again"));
                }
                spread = Some(Box::new(base));
                if !self.accept(",") && !self.at("}") {
                    self.no_struct_lit = saved;
                    return Err(self.unexpected("`,` or `}`"));
                }
                continue;
            }
            let (field, field_line) = self.plain_name("a field")?;
            let value = if self.accept(":") { self.expr()? } else { Expr::new(ExprKind::Name(field.clone()), field_line) };
            fields.push(FieldInit { name: field, value, line: field_line });
            if !self.accept(",") && !self.at("}") {
                self.no_struct_lit = saved;
                return Err(self.unexpected("`,` or `}`"));
            }
        }
        self.no_struct_lit = saved;
        Ok(Expr::new(ExprKind::StructLit { name, fields, id: 0, spread, own: Ty::Never }, line))
    }

    /// Is the item here `real syn alias;`? A `syn` comes before the `;` at the same depth.
    fn syn_ahead(&self) -> bool {
        let mut depth = 0i32;
        for token in &self.tokens[self.position..] {
            match &token.kind {
                TokenKind::Symbol("(" | "[" | "<") => depth += 1,
                TokenKind::Symbol(")" | "]" | ">") => depth -= 1,
                TokenKind::Symbol(";") if depth <= 0 => return false,
                TokenKind::Symbol("{" | "}" | "=" | "=>") | TokenKind::End => return false,
                TokenKind::Name(word) if word == "syn" && depth == 0 => return true,
                _ => {}
            }
        }
        false
    }

    /// `geometry.shapes syn sh;` and `(i32, i32) syn Point;` (section 4, "Aliases").
    fn syn_item(&mut self, program: &mut Program, public: bool) -> Result<()> {
        let line = self.line();
        // `impl Add, Zero syn AddMonoid;`: a name for a list of traits (section 5, "Algebra").
        if self.at_word("impl") {
            self.advance();
            let mut parents = Vec::new();
            let mut marked_parents = Vec::new();
            let mut param_bounds: Vec<(String, String, bool)> = Vec::new();
            loop {
                // A part of a structure may carry the mark: `impl Domain, Rem! syn Euclidean;`.
                let mut name = self.new_name("a trait")?.0;
                let marked = name.ends_with('!');
                if marked {
                    name.pop();
                }
                while self.at(".") && matches!(self.peek_kind(1), TokenKind::Name(_)) {
                    self.advance();
                    name = format!("{name}.{}", self.plain_name("a trait")?.0);
                }
                // `impl Group, Scale<F> syn Module<F>;`: a part may take type arguments, as in a header.
                if self.at("<") {
                    self.advance();
                    let mut args = Vec::new();
                    loop {
                        let arg = self.type_name()?;
                        // `Module<F impl Field>`: the structure asks this of its own `F`.
                        for (bound, bound_marked) in self.trait_list_with(false)? {
                            param_bounds.push((arg.name.clone(), bound, bound_marked));
                        }
                        args.push(arg);
                        if !self.accept(",") {
                            break;
                        }
                    }
                    self.expect(">")?;
                    name = format!("{name}<{}>", args.iter().map(trait_arg_text).collect::<Vec<_>>().join(", "));
                    self.trait_args.insert(name.clone(), args);
                }
                if marked {
                    marked_parents.push(name.clone());
                }
                parents.push(name);
                if !self.accept(",") {
                    break;
                }
            }
            if !self.accept_word("syn") {
                return Err(self.unexpected("`syn`"));
            }
            let name = self.type_item_name("a structure")?;
            // The names in `< >` are new names, as for a trait.
            let mut params: Vec<String> = Vec::new();
            for generic in self.type_arguments()? {
                if generic.const_ty.is_some() || !generic.bounds.is_empty() {
                    return Err(Error::not_supported(generic.line, "a number or a bound on a type argument of a structure is"));
                }
                if params.contains(&generic.name) {
                    let message = format!("the structure already has a type argument called `{}`", generic.name);
                    return Err(Error::new(generic.line, "name-taken", message));
                }
                params.push(generic.name);
            }
            if let Some((other, _, _)) = param_bounds.iter().find(|(name, _, _)| !params.contains(name)) {
                let message = format!("`{other}` is not a type argument of `{name}`, so nothing can be asked of it here");
                return Err(Error::new(line, "unknown-name", message));
            }
            self.expect_semicolon()?;
            let full = self.full_name(&name);
            program.traits.push(TraitDecl { name: full, parents, functions: Vec::new(), line, scope: self.scope.clone(), public, structure: true, params, marked_parents, param_bounds, native: false });
            return Ok(());
        }
        // Names with dots between them are a path; anything else is a type.
        let mut ahead = self.position;
        let mut path_like = matches!(self.tokens[ahead].kind, TokenKind::Name(_));
        while path_like {
            ahead += 1;
            match &self.tokens[ahead].kind {
                TokenKind::Symbol(".") if matches!(self.tokens[ahead + 1].kind, TokenKind::Name(_)) => ahead += 1,
                TokenKind::Name(word) if word == "syn" => break,
                _ => path_like = false,
            }
        }
        let target = if path_like {
            let mut path = vec![self.plain_name("an alias")?.0];
            while self.accept(".") {
                path.push(self.plain_name("an alias")?.0);
            }
            AliasTarget::Path(path)
        } else {
            AliasTarget::Type(self.type_name()?)
        };
        if !self.accept_word("syn") {
            return Err(self.unexpected("`syn`"));
        }
        let name = self.type_item_name("an alias")?;
        // `Map<str, T> syn Names<T>;`: the names that the type arguments of the alias will take.
        let mut params: Vec<String> = Vec::new();
        if self.accept("<") {
            loop {
                let (param, param_line) = self.plain_name("a type argument name")?;
                if crate::ast::Prim::from_name(&param).is_some() {
                    let message = format!("`{param}` is a type; the type arguments of an alias are new names, such as `T`");
                    return Err(Error::syntax(param_line, message));
                }
                if params.contains(&param) {
                    return Err(Error::new(param_line, "name-taken", format!("the alias already has a type argument called `{param}`")));
                }
                params.push(param);
                if !self.accept(",") {
                    break;
                }
            }
            self.expect(">")?;
        }
        self.expect_semicolon()?;
        program.aliases.push(Alias { target, name: Some(name), line, scope: self.scope.clone(), public, params });
        Ok(())
    }

    /// `import a.b.f;`, `import a.b.*;`, `import a.b.f syn g;`, `import a.b.f as g;`, and groups in braces,
    /// `import a.{b, c.d syn e};`, which are one `import` for each name (section 4).
    fn import(&mut self, program: &mut Program) -> Result<()> {
        let line = self.advance().line;
        let items = self.import_items(Vec::new(), line)?;
        self.expect_semicolon()?;
        let mut names: Vec<&str> = Vec::new();
        for (_, _, name) in &items {
            if let Some(name) = name {
                if names.contains(&name.as_str()) {
                    let message = format!("`{name}` is imported twice in this `import`");
                    return Err(Error::new(line, "name-taken", message));
                }
                names.push(name);
            }
        }
        for (path, star, name) in items {
            if path.len() == 1 && !star {
                let message = format!("`import {}` names a `cat` or a member of one, such as `import {}.name`", path[0], path[0]);
                return Err(Error::syntax(line, message));
            }
            program.aliases.push(Alias { target: AliasTarget::Path(path), name, line, scope: self.scope.clone(), public: false, params: Vec::new() });
        }
        Ok(())
    }

    /// The names of one `import`, after `prefix`: a path, a path with `.*`, or a group in braces.
    #[allow(clippy::type_complexity)]
    fn import_items(&mut self, prefix: Vec<String>, line: usize) -> Result<Vec<(Vec<String>, bool, Option<String>)>> {
        let mut path = prefix;
        loop {
            if !path.is_empty() && self.accept("{") {
                if self.at("}") {
                    return Err(Error::syntax(line, "the braces of an `import` are empty; name at least one thing"));
                }
                let mut items = Vec::new();
                loop {
                    items.extend(self.import_items(path.clone(), line)?);
                    if self.accept(",") {
                        if self.accept("}") {
                            break;
                        }
                        continue;
                    }
                    self.expect("}")?;
                    break;
                }
                if self.at_word("syn") || self.at_word("as") {
                    let message = "a group of imports cannot have one alias; give the scope a short name instead, such as `a.b syn m;`";
                    return Err(Error::syntax(line, message));
                }
                return Ok(items);
            }
            if !path.is_empty() && self.accept("*") {
                return Ok(vec![(path, true, None)]);
            }
            path.push(self.plain_name("an import")?.0);
            if !self.accept(".") {
                break;
            }
        }
        let name = if self.accept_word("syn") || self.accept_word("as") {
            Some(self.plain_name("an alias")?.0)
        } else {
            path.last().cloned()
        };
        Ok(vec![(path, false, name)])
    }

    /// `cat game { ... }`, `cat fn sort { ... }`, `cat core.game { ... }` and `cat game;` (section 4).
    fn cat(&mut self, program: &mut Program, public: bool) -> Result<()> {
        let line = self.advance().line;
        let mut kind = None;
        if let (TokenKind::Name(word), TokenKind::Name(_)) = (&self.current().kind, self.peek_kind(1)) {
            match word.as_str() {
                "fn" => kind = Some("fn"),
                "var" => kind = Some("var"),
                "class" | "trait" | "enum" | "union" | "struct" => {
                    return Err(Error::not_supported(line, &format!("`cat {word}` is")));
                }
                _ => {}
            }
            if kind.is_some() {
                self.advance();
            }
        }
        // A `cat` inside a `cat fn` must hold functions too.
        if let Some(outer) = self.levels.last().expect("the file level").kind {
            if kind != Some(outer) {
                let what = if outer == "fn" { "functions" } else { "variables" };
                return Err(Error::new(line, "wrong-kind", format!("a `cat {outer}` holds only {what}, so a `cat` inside it is `cat {outer}` too")));
            }
        }
        let (first, first_line) = self.plain_name("a `cat`")?;
        self.not_built_in(&first, first_line, false)?;
        // `cat fn Boss { fn Boss(...); fn weak(...); }` in `class Boss`: the catalog of its constructors (section 4, rule 5). It is
        // the class itself, so `fn weak` is `fn Boss.weak`.
        if self.at("{") && self.class_name.as_deref().is_some_and(|class| crate::own::plain(class) == crate::own::plain(&first)) && self.scope.last().is_some_and(|last| crate::own::plain(last) == crate::own::plain(&first)) {
            if kind != Some("fn") {
                return Err(Error::new(line, "wrong-kind", format!("`{first}` is a class, and the catalog of its constructors holds only functions: write `cat fn {first}`")));
            }
            self.advance();
            self.levels.push(Level { kind, public_rest: false });
            let trusted = self.trust_rest;
            while !self.accept("}") {
                if self.current().kind == TokenKind::End {
                    return Err(Error::syntax(line, "this `cat` is never closed with `}`"));
                }
                self.item_again(program, false);
            }
            self.trust_rest = trusted;
            self.levels.pop();
            return Ok(());
        }
        let mut path = vec![first];
        while self.accept(".") {
            path.push(self.plain_name("a `cat`")?.0);
        }
        let file_wide = self.at(";");
        if file_wide && (!self.scope.is_empty() || self.levels.len() > 1 || self.file_cat) {
            return Err(Error::not_supported(line, "`cat name;` inside another `cat`, or twice in a file, is"));
        }
        let depth = self.scope.len();
        // `cat core.game` makes `core` too, as a public `cat`; the `pub` belongs to `game` (spec issue 54).
        for (index, part) in path.iter().enumerate() {
            self.enter(part);
            let full = self.scope.join(".");
            let last = index + 1 == path.len();
            program.cats.push(Cat { path: full, public: if last { public } else { true }, line });
        }
        self.cat_kinds.push((self.scope.join("."), kind, line));
        if file_wide {
            self.advance();
            self.file_cat = true;
            self.levels.push(Level { kind, public_rest: false });
            return Ok(());
        }
        self.expect("{")?;
        self.levels.push(Level { kind, public_rest: false });
        let trusted = self.trust_rest;
        while !self.accept("}") {
            if self.current().kind == TokenKind::End {
                return Err(Error::syntax(line, "this `cat` is never closed with `}`"));
            }
            self.item_again(program, false);
        }
        self.trust_rest = trusted;
        self.levels.pop();
        self.scope.truncate(depth);
        Ok(())
    }

    fn const_item(&mut self) -> Result<Const> {
        let line = self.advance().line;
        let (name, _) = self.plain_name("a constant")?;
        self.not_built_in(&name, line, false)?;
        let ty = if self.accept(":") { Some(self.type_name()?) } else { None };
        self.expect("=")?;
        let value = self.expr()?;
        self.expect_semicolon()?;
        Ok(Const { name, ty, value, line, scope: Vec::new(), public: false })
    }

    /// After a `(`: the `,)` of `(,)`, the tuple with no items (section 3).
    fn empty_tuple(&mut self) -> bool {
        let found = self.at(",") && matches!(self.peek_kind(1), TokenKind::Symbol(")"));
        if found {
            self.advance();
            self.advance();
        }
        found
    }

    fn type_name(&mut self) -> Result<TypeName> {
        self.type_name_with(true)
    }

    /// After `as`, a `<` is left alone, so the caller can say "put the cast in brackets".
    fn type_name_with(&mut self, generics: bool) -> Result<TypeName> {
        let line = self.line();
        if self.at_word("impl") {
            // `-> impl Iterator<&mut i32>`: what a function gives back is a lazy list of those items (the `iter.&mut` of your
            // own class). The checker finds the trait by its declaration, and says which traits work here.
            if generics && matches!(self.peek_kind(1), TokenKind::Name(_)) {
                self.advance();
                let mut ty = self.type_name()?;
                ty.name = format!("impl {}", ty.name);
                return Ok(ty);
            }
            return Err(Error::not_supported(line, "`impl` as a type here (it works for an argument) is"));
        }
        // There is no `move` (spec section 3): the compiler reads a function to find a kept lambda.
        if self.at_word("move") && matches!(self.peek_kind(1), TokenKind::Name(next) if next == "fn" || next == "fn!" || next == "mut") {
            return Err(Error::syntax(line, "there is no `move`: a lambda says what it owns with its list, as in `fn(x; name) => ...`"));
        }
        // `$sent fn` and `$shared fn`: a function that a thread runs once. `$kept fn`: one that a native piece keeps. Only std
        // can write them.
        for word in ["$sent", "$shared", "$kept"] {
            if self.accept_word(word) {
                let mut ty = self.type_name()?;
                ty.name = format!("{word} {}", ty.name);
                return Ok(ty);
            }
        }
        // The lexer reads `fn!` as one name.
        let fn_mut = self.at_word("mut") && matches!(self.peek_kind(1), TokenKind::Name(word) if word == "fn" || word == "fn!");
        if fn_mut || self.at_word("fn") || self.at_word("fn!") {
            if !generics {
                return Err(Error::not_supported(line, "function types here are"));
            }
            if fn_mut {
                self.advance();
            }
            let panics = self.advance().kind == TokenKind::Name("fn!".to_string());
            self.expect("(")?;
            let mut args = Vec::new();
            while !self.accept(")") {
                args.push(self.type_name()?);
                if !self.accept(",") && !self.at(")") {
                    return Err(self.unexpected("`,` or `)`"));
                }
            }
            let ret = if self.accept("->") {
                self.type_name()?
            } else {
                TypeName { name: "void".to_string(), borrowed: false, mutable: false, args: Vec::new(), size: None, line }
            };
            args.push(ret);
            let name = format!("{}fn{}", if fn_mut { "mut " } else { "" }, if panics { "!" } else { "" });
            // `action: fn(i32) from .on_end` lets a kept lambda borrow (section 13).
            if self.at_word("from") {
                self.errors.push(Error::not_supported(line, "`from` after a function type (section 13) is"));
                self.advance();
                self.accept(".");
                self.advance();
            }
            return Ok(TypeName { name, borrowed: false, mutable: false, args, size: None, line });
        }
        // `Mod<7>`: a number where a type argument stands (section 6).
        let minus = generics && self.at("-") && matches!(self.peek_kind(1), TokenKind::Number(_));
        if let TokenKind::Number(text) = self.peek_kind(minus as usize).clone() {
            if generics && text.chars().all(|c| c.is_ascii_digit()) {
                if minus {
                    self.advance();
                }
                self.advance();
                let text = format!("{}{text}", if minus { "-" } else { "" });
                return Ok(TypeName { name: format!("#const:{text}"), borrowed: false, mutable: false, args: Vec::new(), size: None, line });
            }
        }
        let borrowed = self.accept("&");
        let mutable = borrowed && self.accept_word("mut");
        // `&any Entity`, `Box<any Named>` (section 5, "`any`").
        if self.at_word("any") && matches!(self.peek_kind(1), TokenKind::Name(_)) {
            self.advance();
            let inner = self.type_name()?;
            return Ok(TypeName { name: "any".to_string(), borrowed, mutable, args: vec![inner], size: None, line });
        }
        if self.at("[") {
            if !generics {
                return Err(Error::not_supported(line, "array types here are"));
            }
            self.advance();
            let elem = self.type_name()?;
            // `[T; n; m]` is `[[T; m]; n]`: the first number is the outer one (spec section 9). A name is a `const` argument.
            let mut sizes: Vec<(Option<usize>, Option<String>)> = Vec::new();
            while self.accept(";") {
                match self.current().kind.clone() {
                    TokenKind::Number(text) => {
                        self.advance();
                        match text.parse::<usize>() {
                            Ok(size) => sizes.push((Some(size), None)),
                            Err(_) => return Err(Error::syntax(line, format!("`{text}` is not an array size"))),
                        }
                    }
                    TokenKind::Name(word) if word == "const" && matches!(self.peek_kind(1), TokenKind::Name(_)) => {
                        self.advance();
                        let (name, name_line) = self.plain_name("a name for the size")?;
                        match self.size_decls.as_mut() {
                            Some(decls) => decls.push((name.clone(), name_line)),
                            _ => return Err(Error::syntax(name_line, "`const n` as a size is read from an argument, so it stands in the type of an argument")),
                        }
                        sizes.push((None, Some(name)));
                    }
                    TokenKind::Name(mut word) => {
                        self.advance();
                        // `set.SIZE`: a constant in a `cat` or a class.
                        while self.at(".") && matches!(self.peek_kind(1), TokenKind::Name(_)) {
                            self.advance();
                            word.push('.');
                            word.push_str(&self.plain_name("a size")?.0);
                        }
                        sizes.push((None, Some(word)));
                    }
                    _ => return Err(self.unexpected("a size")),
                }
            }
            self.expect("]")?;
            if sizes.is_empty() {
                return Ok(TypeName { name: "[".to_string(), borrowed, mutable, args: vec![elem], size: None, line });
            }
            let mut ty = elem;
            for (at, (size, word)) in sizes.into_iter().enumerate().rev() {
                let (borrowed, mutable) = if at == 0 { (borrowed, mutable) } else { (false, false) };
                let mut args = vec![ty];
                if let Some(word) = word {
                    args.push(TypeName { name: format!("#size:{word}"), borrowed: false, mutable: false, args: Vec::new(), size: None, line });
                }
                ty = TypeName { name: "[".to_string(), borrowed, mutable, args, size, line };
            }
            return Ok(ty);
        }
        if self.at("(") {
            if !generics {
                return Err(Error::not_supported(line, "tuple types here are"));
            }
            self.advance();
            if self.empty_tuple() {
                return Ok(TypeName { name: "(".to_string(), borrowed, mutable, args: Vec::new(), size: None, line });
            }
            let mut args = Vec::new();
            let mut trailing = false;
            while !self.accept(")") {
                args.push(self.type_name()?);
                trailing = self.accept(",");
                if !trailing && !self.at(")") {
                    return Err(self.unexpected("`,` or `)`"));
                }
            }
            if args.is_empty() {
                return Err(Error::syntax(line, "`()` is not a type, write `void` or leave the type out"));
            }
            if args.len() == 1 && !trailing {
                // `(i32)` is just brackets.
                return Ok(args.pop().expect("one type"));
            }
            return Ok(TypeName { name: "(".to_string(), borrowed, mutable, args, size: None, line });
        }
        let (mut name, _) = self.new_name("a type")?;
        // `geo.Point`: a type inside a `cat` (section 4).
        while self.at(".") && matches!(self.peek_kind(1), TokenKind::Name(_)) {
            self.advance();
            name.push('.');
            name.push_str(&self.plain_name("a type")?.0);
        }
        let mut args = Vec::new();
        if generics && self.at("<") {
            // Any type may take type arguments; the checker says if it takes these (step Gb).
            self.advance();
            args.push(self.joined_type()?);
            while self.accept(",") {
                args.push(self.joined_type()?);
            }
            if !self.accept(">") {
                return Err(self.unexpected("`>`"));
            }
        }
        Ok(TypeName { name, borrowed, mutable, args, size: None, line })
    }

    /// Is a property next? `cat age: T`, `var cat age: T` (the full form) and, with `dotted`, `cat age.view: T` too.
    fn property_ahead(&self, dotted: bool) -> bool {
        let skip = if self.at_word("var") && matches!(self.peek_kind(1), TokenKind::Name(word) if word == "cat") { 1 } else { 0 };
        if !matches!(self.peek_kind(skip), TokenKind::Name(word) if word == "cat") {
            return false;
        }
        if !matches!(self.peek_kind(1 + skip), TokenKind::Name(_)) {
            return false;
        }
        matches!(self.peek_kind(2 + skip), TokenKind::Symbol(":"))
            || (dotted && matches!(self.peek_kind(2 + skip), TokenKind::Symbol(".")) && matches!(self.peek_kind(3 + skip), TokenKind::Name(_)) && matches!(self.peek_kind(4 + skip), TokenKind::Symbol(":")))
    }

    /// `cat age: i32 = 0 { fn get => default; fn set(value) => field = max(value, 0); }` in a class (step Pa). The stored
    /// value is the hidden field `#age`; `get` and `set` become the methods `$get$age` and `$set$age`.
    fn property(&mut self, program: &mut Program, fields: &mut Vec<FieldDecl>, public: bool, prot: bool, parent: Option<String>) -> Result<()> {
        // `var cat age: ...` is the full form of `cat age: ...`.
        if self.at_word("var") {
            self.advance();
        }
        let line = self.advance().line;
        let (first, name_line) = self.plain_name("a property")?;
        // A view stores nothing: its accessors work on the stored value of `name`. Its methods are `$get$name$view`.
        // It is written `cat celsius.kelvin: ...` or, in the full form, `cat kelvin: ...` inside the body of `celsius`.
        let (name, view) = match parent.clone() {
            Some(outer) => (outer, Some(first)),
            None if self.accept(".") => (first, Some(self.plain_name("a view")?.0)),
            None => (first, None),
        };
        self.expect(":")?;
        let ty = self.type_name()?;
        let init = if self.accept("=") { Some(self.expr()?) } else { None };
        if view.is_some() && init.is_some() {
            return Err(Error::syntax(name_line, "a view stores nothing, so it has no start value; give it to the property it belongs to"));
        }
        self.expect("{")?;
        let hidden = format!("#{name}");
        let suffix = match &view {
            Some(view) => format!("{name}${view}"),
            None => name.clone(),
        };
        let class = self.class_name.clone().expect("a class body");
        let outer_used = std::mem::replace(&mut self.property_used, init.is_some());
        if view.is_none() {
            fields.push(FieldDecl { name: hidden.clone(), ty: ty.clone(), default: init, line: name_line, public: false, prot: false });
        }
        let outer = self.property.replace(hidden.clone());
        let result = (|| -> Result<()> {
            let (mut got, mut set, mut got_ref) = (false, false, false);
            while !self.accept("}") {
                if self.current().kind == TokenKind::End {
                    return Err(Error::syntax(line, "this property is never closed with `}`"));
                }
                // The full form of a view: `cat kelvin: i32 { ... }` in the body of the property (step Pb2).
                if self.property_ahead(false) {
                    if view.is_some() {
                        return Err(Error::syntax(self.line(), "a view is one level deep: it holds no other view"));
                    }
                    self.property(program, fields, public, prot, Some(name.clone()))?;
                    continue;
                }
                let mut member_public = public;
                let mut member_prot = prot;
                if self.accept_word("pub") {
                    (member_public, member_prot) = (true, false);
                } else if self.at_word("prot") {
                    self.advance();
                    member_prot = true;
                    member_public = false;
                }
                if !self.at_word("fn") {
                    return Err(self.unexpected("`fn get` or `fn set`"));
                }
                // `fn in_months(&self) -> i32`: a function in the scope of the property, used as `person.age.in_months()`.
                if !matches!(self.peek_kind(1), TokenKind::Name(which) if matches!(which.trim_end_matches('!'), "get" | "set")) {
                    self.property_stored = Some(name.clone());
                    let mut function = self.function()?;
                    self.property_stored = None;
                    if function.params.first().is_none_or(|param| param.name != "self") {
                        return Err(Error::syntax(function.line, "a function in a property works on the object, so its first argument is `&self` or `&mut self`"));
                    }
                    function.name = self.full_name(&format!("$in${suffix}${}", function.name));
                    function.key = function.name.clone();
                    function.scope = self.scope.clone();
                    function.public = member_public;
                    function.prot = member_prot;
                    program.functions.push(function);
                    continue;
                }
                let fn_line = self.advance().line;
                // `fn get!` and `fn set!` can panic, and so mark the function that reads or writes the property (step Pc).
                let (which, _) = self.new_name("`get` or `set`")?;
                let panics = which.ends_with('!');
                let which = which.trim_end_matches('!').to_string();
                if which != "get" && which != "set" {
                    return Err(Error::syntax(fn_line, format!("a property has `get` and `set`, not `{which}`")));
                }
                let is_get = which == "get";
                // `fn get.&`: `p.pos.&` borrows the stored value, where `p.pos` may give a copy. It is the same value, not
                // another property. There is no `get.&mut`: a change would skip the `set`.
                let by_ref = self.at(".") && matches!(self.peek_kind(1), TokenKind::Symbol("&"));
                let mut left_out = false;
                if by_ref {
                    self.advance();
                    self.advance();
                    // These errors do not stop the class: the rest of it is still read.
                    if self.accept_word("mut") {
                        self.errors.push(Error::syntax(fn_line, "a property has no `get.&mut`, because a change would skip its `set`"));
                        left_out = true;
                    } else if !is_get || view.is_some() {
                        self.errors.push(Error::syntax(fn_line, "only the `get` of a property has a `.&`"));
                        left_out = true;
                    } else if got_ref {
                        self.errors.push(Error::syntax(fn_line, "a property has one `get.&`"));
                        left_out = true;
                    }
                } else if (is_get && got) || (!is_get && set) {
                    return Err(Error::syntax(fn_line, format!("a property has one `{which}`")));
                }
                let mut arg = "value".to_string();
                if self.accept("(") {
                    if !self.at(")") {
                        arg = self.plain_name("an argument")?.0;
                    }
                    self.expect(")")?;
                }
                // `fn get -> &Point`: the getter says by hand what it gives, the type of the property or a borrow of it.
                let written = if is_get && !by_ref && self.at("->") {
                    self.advance();
                    let written = self.type_name()?;
                    if !same_type(&written, &ty) {
                        let message = format!("a getter gives the type of the property or a borrow of it, `{0}` or `&{0}`", trait_arg_text(&ty));
                        self.errors.push(Error::new(written.line, "type-mismatch", message));
                        None
                    } else {
                        Some(written)
                    }
                } else {
                    None
                };
                // An argument with the name of the property wins over the stored value, as any local would.
                self.property_stored = if is_get || arg != name { Some(name.clone()) } else { None };
                let this = |mutable: bool| Param {
                    name: "self".to_string(),
                    ty: TypeName { name: class.clone(), borrowed: true, mutable, args: Vec::new(), size: None, line: fn_line },
                    line: fn_line,
                    default: None,
                    dot: true,
                    resolved: Ty::Prim(Prim::Void),
                    many: false,
                };
                let field = Expr::new(ExprKind::Dot(Box::new(Expr::new(ExprKind::Name("self".to_string()), fn_line)), hidden.clone()), fn_line);
                let (params, ret, body) = if is_get {
                    let (value, ret) = if self.accept("=>") {
                        if self.at_word("default") && matches!(self.peek_kind(1), TokenKind::Symbol(";")) {
                            self.property_used = true;
                            self.advance();
                            self.expect_semicolon()?;
                            let borrow = Expr::new(ExprKind::Unary(UnOp::Borrow, Box::new(field.clone())), fn_line);
                            let look = |name: &str| TypeName { name: name.to_string(), borrowed: false, mutable: false, args: vec![ty.clone()], size: None, line: fn_line };
                            match written {
                                // `get.&`: always a borrow (`#borrow`).
                                None if by_ref && !ty.borrowed => (Some(borrow), look("#borrow")),
                                Some(written) if written.borrowed => (Some(borrow), written),
                                Some(written) => (Some(field), written),
                                // The checker picks: a copy of what can be copied, a borrow of the rest (`#look`).
                                None if ty.borrowed => (Some(borrow), TypeName { borrowed: true, ..ty.clone() }),
                                None => (Some(borrow), TypeName { name: "#look".to_string(), borrowed: false, mutable: false, args: vec![ty.clone()], size: None, line: fn_line }),
                            }
                        } else {
                            let value = self.expr()?;
                            self.expect_semicolon()?;
                            (Some(value), written.unwrap_or_else(|| ty.clone()))
                        }
                    } else {
                        (None, written.unwrap_or_else(|| ty.clone()))
                    };
                    let body = match value {
                        Some(value) => Block { stmts: Vec::new(), tail: Some(Box::new(value)), line: fn_line },
                        None => self.block()?,
                    };
                    (vec![this(false)], Some(ret), body)
                } else {
                    let value_param = Param { name: arg.clone(), ty: ty.clone(), line: fn_line, default: None, dot: false, resolved: Ty::Prim(Prim::Void), many: false };
                    let body = if self.accept("=>") {
                        let expr = if self.at_word("default") && matches!(self.peek_kind(1), TokenKind::Symbol(";")) {
                            self.advance();
                            self.property_used = true;
                            let value = Expr::new(ExprKind::Name(arg.clone()), fn_line);
                            Expr::new(ExprKind::Assign { op: None, target: Box::new(field), value: Box::new(value) }, fn_line)
                        } else {
                            self.expr()?
                        };
                        self.expect_semicolon()?;
                        Block { stmts: vec![Stmt::Expr { expr, must_be_void: false }], tail: None, line: fn_line }
                    } else {
                        self.block()?
                    };
                    (vec![this(true), value_param], None, body)
                };
                // A second `get.&`, or a `.&` in a wrong place, was reported: it is read and left out.
                if left_out {
                    continue;
                }
                if by_ref {
                    got_ref = true;
                } else if is_get {
                    got = true;
                } else {
                    set = true;
                }
                let short = if by_ref { format!("$get${suffix}$&") } else { format!("${which}${suffix}") };
                let mut function = Function {
                    name: short.clone(), panics, params, ret, body, line: fn_line, ret_ty: Ty::Prim(Prim::Void), test: false, key: short.clone(),
                    scope: Vec::new(), public: false, default_body: false, all_fields: false, no_body: false, constant: false, global: false, memo: None, native: false, chooses: None, generics: Vec::new(), generic_ids: Vec::new(), fills: Vec::new(),
                    prot: false, open: false, over: false, passes_on: false, from: Vec::new(), arg_from: Vec::new(), cond: Vec::new(), label: false, labels: Vec::new(),
                };
                function.name = self.full_name(&short);
                function.scope = self.scope.clone();
                function.public = member_public;
                function.prot = member_prot;
                program.functions.push(function);
            }
            Ok(())
        })();
        self.property = outer;
        self.property_stored = None;
        let used = std::mem::replace(&mut self.property_used, outer_used);
        if view.is_some() {
            // The view works on the stored value of the property, which so has one.
            self.property_used |= used;
            if used && parent.is_none() {
                self.stored_by_view.push(hidden);
            }
        } else if !used {
            // "A property that uses neither stores nothing" (section 5). A view written later may still use it.
            self.not_stored.push(hidden);
        }
        result
    }

    /// A type argument, or several joined with `|`: `Missing | BadNumber` (step Eb).
    fn joined_type(&mut self) -> Result<TypeName> {
        let first = self.type_name()?;
        if !self.at("|") {
            return Ok(first);
        }
        let line = first.line;
        let mut alts = vec![first];
        while self.accept("|") {
            alts.push(self.type_name()?);
        }
        Ok(TypeName { name: "|".to_string(), borrowed: false, mutable: false, args: alts, size: None, line })
    }

    /// The name of an operator after `fn`, as the method it becomes: `+` is `op_add` (step Oa).
    fn operator_name(&mut self) -> Option<String> {
        // `fn as<T>` and `fn cast<T>`: `as` counts as a name after `fn`. `fn as<str>` is the one `f"{x}"` uses.
        if self.at_word("as") || self.at_word("cast") {
            if let Some((target, count)) = self.target_ahead(1) {
                let name = format!("op_{}_{target}", if self.at_word("as") { "as" } else { "cast" });
                for _ in 0..=count {
                    self.advance();
                }
                return Some(name);
            }
        }
        // `fn [,]`, `fn [:]` and `fn [;]`: the class builds itself from a list, from pairs or from a repeated value.
        if self.at("[") && matches!(self.peek_kind(2), TokenKind::Symbol("]")) {
            let name = match self.peek_kind(1) {
                TokenKind::Symbol(",") => Some("op_list"),
                TokenKind::Symbol(":") => Some("op_pairs"),
                TokenKind::Symbol(";") => Some("op_fill"),
                _ => None,
            };
            if let Some(name) = name {
                self.advance();
                self.advance();
                self.advance();
                return Some(name.to_string());
            }
        }
        // `fn []!(&self, i: usize)`: the index operator (step Obb). A `&mut self` one is `op_index_mut`, set later.
        if self.at("[") && matches!(self.peek_kind(1), TokenKind::Symbol("]")) {
            self.advance();
            self.advance();
            let marked = self.accept("!");
            return Some(if marked { "op_index!" } else { "op_index" }.to_string());
        }
        let TokenKind::Symbol(symbol) = self.current().kind else { return None };
        let name = match symbol {
            "+" => "op_add",
            "-" => "op_sub",
            "*" => "op_mul",
            "/" => "op_div",
            "%" => "op_rem",
            "==" => "op_eq",
            "<" => "op_lt",
            ">" => "op_gt",
            "<=" => "op_le",
            ">=" => "op_ge",
            "+=" => "op_add_assign",
            "-=" => "op_sub_assign",
            "*=" => "op_mul_assign",
            "/=" => "op_div_assign",
            "%=" => "op_rem_assign",
            _ => return None,
        };
        self.advance();
        // `fn /!` and `fn +!`: an operator that can panic (section 5).
        let marked = self.accept("!");
        Some(if marked { format!("{name}!") } else { name.to_string() })
    }

    fn function(&mut self) -> Result<Function> {
        let line = self.advance().line;
        let mut native = std::mem::take(&mut self.native_next) || self.in_native_class;
        // `fn &` and `fn &mut`: variants named after types (section 4). The lexer reads `mut!` as one name.
        let (mut name, _) = if self.accept("&") {
            if self.accept_word("mut") {
                ("&mut".to_string(), line)
            } else if self.accept_word("mut!") {
                ("&mut!".to_string(), line)
            } else {
                ("&".to_string(), line)
            }
        } else if let Some(op) = self.operator_name() {
            // `fn +(&self, other: &Vec2)`, `fn ==`, `fn as<str>` (section 5, "Operators", step Oa).
            (op, line)
        } else {
            let (name, line) = self.new_name("a function name")?;
            self.not_built_in(name.trim_end_matches('!'), line, false)?;
            (name, line)
        };
        // `fn sort.quick`, `fn Boss.weak`: the parts are joined with a mark that `resolve_dotted` reads (spec section 4, "Scopes").
        // `native fn get.&(&self)` and `native fn get.&mut(&mut self)` in a block for `Option` or `Result` of std.
        let in_block = native && self.scope.last().is_some_and(|last| crate::native::block_owner(last));
        while self.at(".") && (matches!(self.peek_kind(1), TokenKind::Name(_)) || in_block && matches!(self.peek_kind(1), TokenKind::Symbol("&"))) {
            self.advance();
            let part = if self.accept("&") {
                if self.accept_word("mut") { "&mut".to_string() } else { "&".to_string() }
            } else {
                self.new_name("a function name")?.0
            };
            name = format!("{name}{DOT}{part}");
        }
        let panics = name.ends_with('!');
        if panics {
            name.pop();
        }
        // `fn show<T impl Drawable, U>` (section 6).
        let mut generics = Vec::new();
        if self.accept("<") {
            while !self.accept(">") {
                if self.at_word("const") && matches!(self.peek_kind(1), TokenKind::Name(_)) && matches!(self.peek_kind(2), TokenKind::Symbol(":")) {
                    let generic_line = self.advance().line;
                    let (name, _) = self.plain_name("a name for the number")?;
                    self.expect(":")?;
                    let ty = self.plain_name("the type of the number")?.0;
                    generics.push(Generic { name, bounds: Vec::new(), line: generic_line, const_ty: Some(ty) });
                    if !self.accept(",") && !self.at(">") {
                        return Err(self.unexpected("`,` or `>`"));
                    }
                    continue;
                }
                if self.at_word("const") {
                    return Err(Error::not_supported(self.line(), "a `const` argument of a function is"));
                }
                let (generic, generic_line) = self.plain_name("a type argument")?;
                if generic == "const" {
                    return Err(Error::not_supported(generic_line, "a `const` type argument is"));
                }
                let bounds = self.trait_list_with(false)?;
                generics.push(Generic { name: generic, bounds, line: generic_line, const_ty: None });
                if !self.accept(",") && !self.at(">") {
                    return Err(self.unexpected("`,` or `>`"));
                }
            }
        }
        let mut generics = self.new_arguments(generics)?;
        // `fn Circle => default;` leaves out the brackets (section 5).
        let bare = self.at("=>");
        if !bare {
            self.expect("(")?;
        }
        let mut arg_from: Vec<(String, String)> = Vec::new();
        let mut params: Vec<Param> = Vec::new();
        let mut opened: Vec<Stmt> = Vec::new();
        let mut changed: Vec<Stmt> = Vec::new();
        self.size_decls = Some(Vec::new());
        while !bare && !self.accept(")") {
            // `self`, `&self` and `&mut self` first: a method of the class (section 5). It works like `@`.
            let self_at = self.position;
            let borrowed = self.accept("&");
            let mutable = borrowed && self.accept_word("mut");
            if params.is_empty() && self.at_word("self") {
                let self_line = self.advance().line;
                let Some(class) = self.class_name.clone() else {
                    return Err(Error::syntax(self_line, "`self` is only for the functions of a class"));
                };
                let ty = TypeName { name: class, borrowed, mutable, args: Vec::new(), size: None, line: self_line };
                params.push(Param { name: "self".to_string(), ty, line: self_line, resolved: Ty::Prim(Prim::Void), many: false, default: None, dot: true });
                if !self.accept(",") && !self.at(")") {
                    return Err(self.unexpected("`,` or `)`"));
                }
                continue;
            }
            self.position = self_at;
            if self.at_word("mut") && matches!(self.peek_kind(1), TokenKind::Name(next) if next == "self") {
                return Err(Error::not_supported(self.line(), "`mut self` is; write `mut` and another name in the body, such as `mut grown = self;`, and that"));
            }
            let changes = self.mut_argument();
            // `const sides: i32`: a value the caller gives while compiling (spec section 6).
            if self.at_word("const") && matches!(self.peek_kind(1), TokenKind::Name(_)) && matches!(self.peek_kind(2), TokenKind::Symbol(":")) {
                let const_line = self.advance().line;
                let (param, _) = self.plain_name("a name for the number")?;
                self.expect(":")?;
                let ty_at = self.position;
                let ty = self.plain_name("the type of the number")?.0;
                self.position = ty_at;
                let ty_name = self.type_name()?;
                if self.at("=") {
                    return Err(Error::not_supported(const_line, "a default for a `const` argument is"));
                }
                generics.push(Generic { name: param.clone(), bounds: Vec::new(), line: const_line, const_ty: Some(ty) });
                params.push(Param { name: param, ty: ty_name, line: const_line, resolved: Ty::Prim(Prim::Void), many: false, default: None, dot: false });
                if !self.accept(",") && !self.at(")") {
                    return Err(self.unexpected("`,` or `)`"));
                }
                continue;
            }
            let dot = self.accept("@");
            let pat_line = self.line();
            let (param, param_line) = match self.pattern_argument(params.len() + 1, &mut opened)? {
                Some(name) => (name, pat_line),
                None => self.plain_name("an argument")?,
            };
            if changes {
                changed.push(own_argument(&param, param_line));
            }
            self.expect(":")?;
            // `shape: &impl Drawable` is a type argument with that bound (section 6).
            let type_at = self.position;
            let borrowed = self.accept("&");
            let mutable = borrowed && self.accept_word("mut");
            // `numbers: impl Iterator<i32>` is written the same way. The checker finds that trait by its declaration and
            // makes the argument a lazy list (`lazy_arguments`).
            let ty = if self.at_word("impl") {
                // A comma ends the argument here, so more traits are written `impl A impl B`.
                let bounds = self.trait_list_with(false)?;
                let generic = format!("impl#{}", generics.len());
                generics.push(Generic { name: generic.clone(), bounds, line: param_line, const_ty: None });
                TypeName { name: generic, borrowed, mutable, args: Vec::new(), size: None, line: param_line }
            } else {
                self.position = type_at;
                self.type_name()?
            };
            // `numbers: i32...`: every argument from here on, as a `&[i32]` (section 3).
            let many = self.accept("...");
            let ty = if many { TypeName { name: "[".to_string(), borrowed: true, mutable: false, args: vec![ty], size: None, line: param_line } } else { ty };
            // `word: &str from .words`: the argument is kept in that field, so it lives as long as what the field borrows (section 13).
            if self.at_word("from") {
                self.advance();
                if self.accept(".") {
                    arg_from.push((param.clone(), self.plain_name("a field")?.0));
                } else {
                    // `word: &str from out`: kept in another argument. It is written `=out` here.
                    arg_from.push((param.clone(), format!("={}", self.plain_name("an argument")?.0)));
                }
            }
            if many && self.at("=") {
                return Err(Error::syntax(param_line, format!("`{param}` takes at least one argument, so it has no default")));
            }
            let default = if self.accept("=") { Some(self.expr()?) } else { None };
            if let Some(before) = params.iter().find(|before| before.many && default.is_none()) {
                let message = format!("`{}` takes every argument that is left, so it comes last; only an argument with a default can stand after it, and a call gives it by its name", before.name);
                return Err(Error::new(param_line, "many-not-last", message));
            }
            params.push(Param { name: param, ty, line: param_line, resolved: Ty::Prim(Prim::Void), default, dot, many });
            if !self.accept(",") && !self.at(")") {
                return Err(self.unexpected("`,` or `)`"));
            }
        }
        // `[T; const n]` in an argument makes `n` a `const` type argument of the function.
        for (name, line) in self.size_decls.take().unwrap_or_default() {
            if !generics.iter().any(|generic| generic.name == name) {
                generics.push(Generic { name, bounds: Vec::new(), line, const_ty: Some("usize".to_string()) });
            }
        }
        let mut ret = if self.accept("->") { Some(self.type_name()?) } else { None };
        // `-> Option<&T> from .history`: the result lives as long as what that field borrows (step Dc4).
        let mut from = Vec::new();
        if ret.is_some() && self.at_word("from") && matches!(self.peek_kind(1), TokenKind::Symbol(".")) {
            self.advance();
            loop {
                self.expect(".")?;
                from.push(self.plain_name("a field")?.0);
                if !self.accept("|") {
                    break;
                }
            }
        }
        // `-> &str from a | b`: the result borrows from these arguments (section 13). They are written `=a` here.
        if ret.is_some() && self.at_word("from") && matches!(self.peek_kind(1), TokenKind::Name(_)) {
            self.advance();
            loop {
                let name = if self.accept_word("self") { "self".to_string() } else { self.plain_name("an argument")?.0 };
                from.push(format!("={name}"));
                if !self.accept("|") {
                    break;
                }
            }
        }
        // A constructor needs no `->`: it gives its class (section 3).
        let constructor = self.class_name.as_deref() == Some(name.as_str());
        if constructor && ret.is_none() {
            let class = name.clone();
            ret = Some(TypeName { name: class, borrowed: false, mutable: false, args: Vec::new(), size: None, line });
        }
        self.loops.clear();
        let mut default_body = false;
        let mut no_body = false;
        let mut chooses = None;
        // `fn show => Loud.show;` takes the body of one trait (section 6).
        if bare && matches!(self.peek_kind(1), TokenKind::Name(_)) && matches!(self.peek_kind(2), TokenKind::Symbol("."))
            && matches!(self.peek_kind(3), TokenKind::Name(ref method) if *method == name) && matches!(self.peek_kind(4), TokenKind::Symbol(";"))
        {
            let TokenKind::Name(owner) = self.peek_kind(1).clone() else { unreachable!() };
            for _ in 0..5 {
                self.advance();
            }
            chooses = Some(owner);
        }
        let body = if chooses.is_some() {
            Block { stmts: Vec::new(), tail: None, line }
        } else if native && !self.at("=>") {
            if self.at("{") {
                if self.label_next {
                    return Err(Error::syntax(self.line(), "a label has no body, it never runs: end it with `;`"));
                }
                return Err(Error::new(self.line(), "native-body", "a `native fn` has no body: end it with `;`. Rust supplies the body"));
            }
            self.expect(";")?;
            Block { stmts: Vec::new(), tail: None, line }
        } else if self.in_trait && self.at(";") {
            self.advance();
            no_body = true;
            Block { stmts: Vec::new(), tail: None, line }
        } else if self.at("=>") {
            let arrow = self.advance().line;
            // A line of a `native class` may also be plain C* over its other lines.
            native = native && matches!(self.peek_kind(0), TokenKind::Name(word) if word == "delete" || word == "default");
            if self.at_word("delete") {
                // `fn clone(&self) => delete;`: forbids what the class would get (step Obc1). Kept as a marker body.
                self.advance();
                if !self.at(";") {
                    return Err(Error::syntax(arrow, "`=> delete` has no body"));
                }
                self.expect_semicolon()?;
                default_body = true;
                Block { stmts: Vec::new(), tail: Some(Box::new(Expr::new(ExprKind::Name("#delete".to_string()), arrow))), line: arrow }
            } else if self.at_word("default") && matches!(self.peek_kind(1), TokenKind::Symbol(";")) {
                // `fn == => default;`, `fn clone => default;`, `fn as<str> => default;` (step Oa).
                let default_op = name.starts_with("op_") || name == "clone" || name == "hash" && self.class_name.is_some() || name.ends_with('~');
                // In std text a method of a trait may say it too: every class takes the trait, and the checker writes the body (`auto_traits`).
                // `fn default => default;` gives the class with every field at its default (section 5).
                let default_fn = name == "default" && self.class_name.is_some();
                if !constructor && !default_op && !default_fn && !crate::mode::native_allowed(arrow) {
                    return Err(Error::not_supported(arrow, "`=> default` on anything but a constructor, an operator, `clone`, `default` or `as<str>` is"));
                }
                if default_fn && ret.is_none() {
                    ret = Some(TypeName { name: "Self".to_string(), borrowed: false, mutable: false, args: Vec::new(), size: None, line });
                }
                self.advance();
                self.expect_semicolon()?;
                default_body = true;
                Block { stmts: Vec::new(), tail: None, line: arrow }
            } else {
                // The type of the body is the return type (spec section 3, [P]): the checker reads `#infer`.
                if ret.is_none() {
                    ret = Some(TypeName { name: "#infer".to_string(), borrowed: false, mutable: false, args: Vec::new(), size: None, line: arrow });
                }
                let value = self.expr()?;
                self.expect_semicolon()?;
                Block { stmts: Vec::new(), tail: Some(Box::new(value)), line: arrow }
            }
        } else {
            if bare {
                return Err(self.unexpected("`(`"));
            }
            self.block()?
        };
        Self::argument_names(&opened, params.iter().map(|param| param.name.clone()))?;
        let mut body = body;
        if let Some(Stmt::Let { line, name, .. }) = changed.first() {
            if no_body || native || default_body || chooses.is_some() {
                return Err(Error::new(*line, "wrong-place", format!("this function has no body here, so nothing can change `{name}`; leave out the `mut`, and write it where the body is")));
            }
            body.stmts.splice(0..0, changed);
        }
        if let Some(Stmt::LetPat { line, .. }) = opened.first() {
            if no_body || native || default_body || chooses.is_some() {
                return Err(Error::syntax(*line, "this function has no body here, so an argument cannot be taken apart; give it a name"));
            }
            body.stmts.splice(0..0, opened);
        }
        // `fn -(&self)` is the minus with one side (section 5).
        let name = if name == "op_sub" && params.len() == 1 && params[0].name == "self" { "op_neg".to_string() } else { name };
        let name = if name == "op_index" && params.first().is_some_and(|param| param.name == "self" && param.ty.mutable) { "op_index_mut".to_string() } else { name };
        let key = name.clone();
        // After `trust;` the whole body is a `trust { ... }`.
        let body = if self.trust_rest && !default_body && !no_body && !native && chooses.is_none() {
            let body_line = body.line;
            Block { stmts: Vec::new(), tail: Some(Box::new(Expr::new(ExprKind::Trust(body), body_line))), line: body_line }
        } else {
            body
        };
        Ok(Function { name, panics, params, ret, body, line, key, default_body, all_fields: default_body && constructor && bare, no_body, native, chooses, generics, from, arg_from, ..Function::empty() })
    }

    // -- Statements ------------------------------------------------------------------------------

    fn block_like_start(&self) -> bool {
        self.at("{")
            || self.at_word("if")
            || self.at_word("while")
            || self.at_word("for")
            || self.at_word("loop")
            || self.at_word("match")
            || (self.at_word("trust") && matches!(self.peek_kind(1), TokenKind::Symbol("{")))
    }

    fn block(&mut self) -> Result<Block> {
        let start = self.line();
        self.expect("{")?;
        self.block_rest(start)
    }

    /// The statements of a block after its `{`, up to and with its `}`.
    fn block_rest(&mut self, start: usize) -> Result<Block> {
        self.nested(|this| this.block_inside(start))
    }

    fn block_inside(&mut self, start: usize) -> Result<Block> {
        let mut stmts = Vec::new();
        let mut labels: Option<usize> = None;
        loop {
            if let Some(first) = labels.take() {
                self.labels_end(first, false, &mut []);
            }
            if self.accept("}") {
                return Ok(Block { stmts, tail: None, line: start });
            }
            if self.at("#") {
                match self.labels_above() {
                    Ok(None) => continue,
                    Ok(found) => labels = found,
                    Err(error) => {
                        self.errors.push(error);
                        while !matches!(self.current().kind, TokenKind::End | TokenKind::Symbol("}" | ";" | "]")) {
                            self.advance();
                        }
                        if !self.at("}") {
                            self.advance();
                        }
                        continue;
                    }
                }
            }
            // A block of the program that runs into the std text after it was never closed.
            let ran_out = !crate::mode::std_line(start) && crate::mode::std_line(self.line());
            if self.current().kind == TokenKind::End || ran_out {
                return Err(Error::syntax(start, "this `{` is never closed with `}`"));
            }
            if self.accept(";") {
                continue;
            }
            // `pub;` and `prot;` make names visible, so they mean nothing in the code of a function.
            if (self.at_word("pub") || self.at_word("prot")) && matches!(self.peek_kind(1), TokenKind::Symbol(";")) {
                return Err(Error::syntax(self.line(), "`pub;` and `prot;` stand in a class, a `cat` or at the top of a file, not in the code of a function"));
            }
            // `trust;` is `trust { ... }` around the rest of the block.
            if self.at_word("trust") && matches!(self.peek_kind(1), TokenKind::Symbol(";")) {
                let line = self.line();
                self.advance();
                self.advance();
                let inner = self.block_rest(line)?;
                if let Some(first) = labels.take() {
                    self.labels_end(first, false, &mut []);
                }
                let expr = Expr::new(ExprKind::Trust(inner), line);
                return Ok(Block { stmts, tail: Some(Box::new(expr)), line: start });
            }
            let at = self.position;
            let (loops, short) = (self.loops.len(), self.in_short_lambda);
            match self.statement(&mut stmts, start) {
                Ok(Some(block)) => {
                    if let Some(first) = labels.take() {
                        self.labels_end(first, false, &mut []);
                    }
                    return Ok(block);
                }
                Ok(None) => {}
                Err(error) => {
                    // Step 3b: note it, skip to the end of the statement, and go on.
                    self.errors.push(error);
                    self.loops.truncate(loops);
                    self.in_short_lambda = short;
                    self.position = at;
                    let line = self.line();
                    // `var x 5;`: `x` is still made, so its uses make no new errors.
                    let mut name_at = at + 1;
                    if matches!(&self.tokens[at].kind, TokenKind::Name(word) if word == "var" || word == "mut") {
                        if matches!(&self.tokens[name_at].kind, TokenKind::Name(word) if word == "mut") {
                            name_at += 1;
                        }
                        let mut names = Vec::new();
                        match &self.tokens[name_at].kind {
                            TokenKind::Name(name) if !matches!(&self.tokens[name_at + 1].kind, TokenKind::Symbol("(" | "." | "{")) => names.push(name.clone()),
                            // `var (x, y) = ...`: the names of the pattern, when the pattern itself can be read.
                            _ => {
                                self.position = at + 1;
                                if let Ok(pat) = self.pattern(Names::Bind { mutable: true }) {
                                    pat.names(&mut names);
                                }
                                self.position = at;
                            }
                        }
                        for name in names {
                            let init = Expr::new(ExprKind::Broken, line);
                            stmts.push(Stmt::Let { mutable: true, constant: false, name, ty: None, init, line, var_ty: Ty::Prim(Prim::Void) });
                        }
                    }
                    // The block keeps a mark of the hole, so its result is not checked against what is missing.
                    stmts.push(Stmt::Expr { expr: Expr::new(ExprKind::Broken, line), must_be_void: false });
                    let mut depth = 0i32;
                    loop {
                        match &self.current().kind {
                            TokenKind::End => return Err(Error::poisoned(start)),
                            TokenKind::Symbol("{") => depth += 1,
                            TokenKind::Symbol("}") if depth == 0 => break,
                            TokenKind::Symbol("}") => depth -= 1,
                            TokenKind::Symbol(";") if depth == 0 => {
                                self.advance();
                                break;
                            }
                            _ => {}
                        }
                        self.advance();
                    }
                }
            }
        }
    }

    /// One statement of a block, or its last expression: then the block is done.
    fn statement(&mut self, stmts: &mut Vec<Stmt>, start: usize) -> Result<Option<Block>> {
        {
            let var_const = self.at_word("var") && matches!(self.peek_kind(1), TokenKind::Name(next) if next == "const");
            if self.at_word("import") {
                return Err(Error::not_supported(self.line(), "an `import` inside a function is"));
            }
            if (self.at_word("var") || self.at_word("mut")) && !var_const {
                stmts.push(self.let_statement()?);
            } else if self.at("(") && self.new_names_ahead() {
                self.assign_with_names(stmts)?;
            } else if self.at_word("const") || var_const {
                // `var const X` is the long form of `const X` (section 2).
                if var_const {
                    self.advance();
                }
                let item = self.const_item()?;
                stmts.push(Stmt::Let { mutable: false, constant: true, name: item.name, ty: item.ty, init: item.value, line: item.line, var_ty: Ty::Prim(Prim::Void) });
            } else if self.at_word("let") && matches!(self.peek_kind(1), TokenKind::Name(_)) {
                let changes = matches!(self.peek_kind(1), TokenKind::Name(next) if next == "mut");
                let message = format!("there is no `let` in C*; write `{} x = ...`", if changes { "mut" } else { "var" });
                return Err(Error::syntax(self.line(), message));
            } else if !self.at_word("syn") && self.syn_ahead() {
                let line = self.line();
                self.errors.push(Error::not_supported(line, "a `syn` inside a function, and not next to it, is"));
                while !self.accept(";") {
                    self.advance();
                }
            } else if self.item_ahead() {
                let what = self.describe_current();
                return Err(Error::syntax(self.line(), format!("{what} cannot stand inside a function; write it outside, beside the function")));
            } else if self.block_like_start() {
                let expr = self.primary()?;
                if self.accept("}") {
                    return Ok(Some(Block { stmts: std::mem::take(stmts), tail: Some(Box::new(expr)), line: start }));
                }
                let semicolon = self.accept(";");
                stmts.push(Stmt::Expr { expr, must_be_void: !semicolon });
            } else {
                let expr = self.expr()?;
                if self.accept(";") {
                    stmts.push(Stmt::Expr { expr, must_be_void: false });
                } else if self.accept("}") {
                    return Ok(Some(Block { stmts: std::mem::take(stmts), tail: Some(Box::new(expr)), line: start }));
                } else {
                    let found = self.describe_current();
                    return Err(Error::syntax(self.previous_line(), format!("expected `;`, found {found}")));
                }
            }
        }
        Ok(None)
    }

    /// `struct P {`, `fn helper(`, `cat tools {`: something that has a place of its own in the file.
    fn item_ahead(&self) -> bool {
        let TokenKind::Name(word) = &self.current().kind else { return false };
        let named = matches!(self.peek_kind(1), TokenKind::Name(next) if !KEYWORDS.contains(&next.as_str()));
        named && matches!(word.as_str(), "struct" | "class" | "union" | "enum" | "trait" | "fn" | "cat" | "label") && matches!(self.peek_kind(2), TokenKind::Symbol("{" | "(" | "<") | TokenKind::Name(_))
    }

    /// `(best, var index) = ...` and `(_, b) = ...`: a tuple before a `=`, with a new name or a `_` in it.
    fn new_names_ahead(&self) -> bool {
        let (mut depth, mut at, mut new) = (0, 0, false);
        loop {
            match self.peek_kind(at) {
                TokenKind::Symbol("(" | "[" | "{") => depth += 1,
                TokenKind::Symbol(")" | "]" | "}") => depth -= 1,
                TokenKind::Symbol(";") | TokenKind::End => return false,
                TokenKind::Name(word) if depth == 1 && matches!(self.peek_kind(at - 1), TokenKind::Symbol("(" | ",")) => {
                    new |= matches!(word.as_str(), "var" | "mut") || word == "_" && matches!(self.peek_kind(at + 1), TokenKind::Symbol("," | ")"));
                }
                _ => {}
            }
            at += 1;
            if depth == 0 {
                return new && matches!(self.peek_kind(at), TokenKind::Symbol("="));
            }
        }
    }

    /// `(best, var index) = find_best();` is `var ($set0, index) = find_best(); best = $set0;` (section 7).
    fn assign_with_names(&mut self, stmts: &mut Vec<Stmt>) -> Result<()> {
        let line = self.line();
        self.expect("(")?;
        let (mut items, mut places) = (Vec::new(), Vec::new());
        while !self.accept(")") {
            let make = |kind| Pattern { kind, line, ty: Ty::Prim(Prim::Void) };
            if self.at_word("var") || self.at_word("mut") || self.at_word("_") {
                items.push(self.pattern_top(Names::Same)?);
            } else {
                let name = format!("{SET_PART}{line}_{}", places.len());
                places.push((self.expr()?, name.clone()));
                items.push(make(PatKind::Bind { name, mutable: false }));
            }
            if !self.accept(",") && !self.at(")") {
                return Err(self.unexpected("`,` or `)`"));
            }
        }
        self.expect("=")?;
        let init = self.expr()?;
        self.expect_semicolon()?;
        stmts.push(Stmt::LetPat { pat: Pattern { kind: PatKind::Tuple(items), line, ty: Ty::Prim(Prim::Void) }, init, otherwise: None, line });
        for (target, name) in places {
            let value = Box::new(Expr::new(ExprKind::Name(name), line));
            let expr = Expr::new(ExprKind::Assign { op: None, target: Box::new(target), value }, line);
            stmts.push(Stmt::Expr { expr, must_be_void: false });
        }
        Ok(())
    }

    fn let_statement(&mut self) -> Result<Stmt> {
        let mut mutable = self.advance().kind == TokenKind::Name("mut".to_string());
        // `var mut x` is the long form of `mut x` (section 2).
        if !mutable && self.accept_word("mut") {
            mutable = true;
        }
        let list_start = self.at("[") || self.at("&") || (self.at_word("Vec") && matches!(self.peek_kind(1), TokenKind::Symbol("[")));
        let text_start = matches!(self.current().kind, TokenKind::FText(_) | TokenKind::AFText(_));
        // `var Heal(amount) = ... else { ... };`: a case of a union (section 7).
        let case_start = matches!(self.current().kind, TokenKind::Name(_)) && (matches!(self.peek_kind(1), TokenKind::Symbol("(")) || self.dotted_case_ahead(false));
        if self.at("(") || self.at_word("Some") || self.at_word("None") || self.at_word("Ok") || self.at_word("Err") || list_start || text_start || case_start {
            let line = self.line();
            let pat = self.pattern_top(Names::Bind { mutable })?;
            self.expect("=")?;
            let init = self.expr()?;
            let otherwise = if self.accept_word("else") { Some(self.block()?) } else { None };
            self.expect_semicolon()?;
            return Ok(Stmt::LetPat { pat, init, otherwise, line });
        }
        let (name, line) = self.plain_name("a variable")?;
        let ty = if self.accept(":") { Some(self.type_name()?) } else { None };
        if !self.at("=") {
            return Err(Error::syntax(line, format!("`{name}` needs a value: write `= ...`")));
        }
        self.advance();
        let init = self.expr()?;
        self.expect_semicolon()?;
        Ok(Stmt::Let { mutable, constant: false, name, ty, init, line, var_ty: Ty::Prim(Prim::Void) })
    }

    // -- Expressions -----------------------------------------------------------------------------

    /// The lowest level: assignment.
    fn expr(&mut self) -> Result<Expr> {
        self.nested(Self::expr_inside)
    }

    /// Runs one level of code inside code. The compiler and `rustc` need memory for each level, so there is a limit.
    fn nested<T>(&mut self, read: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        self.too_deep(self.deep)?;
        self.deep += 1;
        let result = read(self);
        self.deep -= 1;
        result
    }

    fn too_deep(&self, levels: usize) -> Result<()> {
        if levels < MOST_LEVELS {
            return Ok(());
        }
        Err(Error::not_supported(self.line(), "code this deep, one part inside the other, is"))
    }

    fn expr_inside(&mut self) -> Result<Expr> {
        // `..3` and `..=3`: a range without a start.
        if self.at("..") || self.at("..=") {
            let line = self.line();
            let inclusive = self.advance().kind == TokenKind::Symbol("..=");
            // `..` alone is every position (`RangeFull`).
            if !inclusive && (self.at(")") || self.at(",") || self.at(";") || self.at("]") || self.at("}")) {
                return Ok(Expr::new(ExprKind::OpenRange { from: None, to: None, inclusive: false }, line));
            }
            let to = self.binary(1)?;
            return Ok(Expr::new(ExprKind::OpenRange { from: None, to: Some(Box::new(to)), inclusive }, line));
        }
        let target = self.binary(1)?;
        // `a..b` as a value. `for i in a..b` reads its own range.
        if self.at("..") || self.at("..=") {
            let inclusive = self.advance().kind == TokenKind::Symbol("..=");
            let line = target.line;
            if self.at(")") || self.at(",") || self.at(";") || self.at("]") {
                if inclusive {
                    return Err(Error::syntax(line, "`..=` needs an end"));
                }
                return Ok(Expr::new(ExprKind::OpenRange { from: Some(Box::new(target)), to: None, inclusive }, line));
            }
            let to = self.binary(1)?;
            return Ok(Expr::new(ExprKind::Range { from: Box::new(target), to: Box::new(to), inclusive }, line));
        }
        let op = match &self.current().kind {
            TokenKind::Symbol("=") => None,
            TokenKind::Symbol("+=") => Some(BinOp::Add),
            TokenKind::Symbol("-=") => Some(BinOp::Sub),
            TokenKind::Symbol("*=") => Some(BinOp::Mul),
            TokenKind::Symbol("/=") => Some(BinOp::Div),
            TokenKind::Symbol("%=") => Some(BinOp::Rem),
            _ => return Ok(target),
        };
        let line = self.advance().line;
        let value = self.expr()?;
        let kind = ExprKind::Assign { op, target: Box::new(target), value: Box::new(value) };
        Ok(Expr::new(kind, line))
    }

    /// The operator at the current token, with its level. Higher binds tighter.
    fn binary_operator(&self) -> Option<(BinOp, u8)> {
        let TokenKind::Symbol(symbol) = &self.current().kind else { return None };
        Some(match *symbol {
            "||" => (BinOp::Or, 1),
            "&&" => (BinOp::And, 2),
            "==" => (BinOp::Eq, 3),
            "!=" => (BinOp::Ne, 3),
            "<" => (BinOp::Lt, 3),
            "<=" => (BinOp::Le, 3),
            ">" => (BinOp::Gt, 3),
            ">=" => (BinOp::Ge, 3),
            "+" => (BinOp::Add, 4),
            "-" => (BinOp::Sub, 4),
            "*" => (BinOp::Mul, 5),
            "/" => (BinOp::Div, 5),
            "%" => (BinOp::Rem, 5),
            _ => return None,
        })
    }

    /// `item in a`, with the `in` already read. A range on the right is a comparison: `x in a..b` is
    /// `a <= x < b`. Anything else is `a.has?(item)`; the checker fills in the rest (step Oba).
    fn in_operator(&mut self, item: Expr, line: usize) -> Result<Expr> {
        let compare = |op: BinOp, left: Expr, right: Expr| Expr::new(ExprKind::Binary(op, Box::new(left), Box::new(right)), line);
        let open_end = |parser: &Self| parser.at(")") || parser.at(",") || parser.at(";") || parser.at("]") || parser.at("{") || parser.at("}") || parser.at("&&") || parser.at("||");
        if self.at("..") || self.at("..=") {
            let inclusive = self.advance().kind == TokenKind::Symbol("..=");
            let to = self.binary(4)?;
            return Ok(compare(if inclusive { BinOp::Le } else { BinOp::Lt }, item, to));
        }
        let right = self.binary(4)?;
        if self.at("..") || self.at("..=") {
            let inclusive = self.advance().kind == TokenKind::Symbol("..=");
            if open_end(self) {
                if inclusive {
                    return Err(Error::syntax(line, "`..=` needs an end"));
                }
                return Ok(compare(BinOp::Ge, item, right));
            }
            let to = self.binary(4)?;
            let ops = vec![BinOp::Le, if inclusive { BinOp::Le } else { BinOp::Lt }];
            return Ok(Expr::new(ExprKind::Chain { ops, items: vec![right, item, to] }, line));
        }
        let args = vec![Arg { name: None, value: item }];
        Ok(Expr::new(ExprKind::Method { target: Box::new(right), path: vec!["#in".to_string()], marked: false, args, opens: false }, line))
    }

    fn binary(&mut self, min_level: u8) -> Result<Expr> {
        let mut left = self.unary()?;
        let mut steps = self.deep;
        loop {
            self.too_deep(steps)?;
            steps += 1;
            if self.at("&") || self.at("|") || self.at("^") {
                let message = "there are no bit operators, use the `bit` catalog, such as `a.bit.and(b)`";
                return Err(Error::new(self.line(), "no-bit-operator", message));
            }
            // `x in a`: binds like `==`, and is read as `a.has?(x)` (step Oba).
            if self.at_word("in") && min_level <= 3 {
                let line = self.advance().line;
                left = self.in_operator(left, line)?;
                continue;
            }
            let Some((op, level)) = self.binary_operator() else { return Ok(left) };
            if level < min_level {
                return Ok(left);
            }
            // `a && var Some(x) = b`: a pattern is the next part of a condition (`condition_row`).
            if op == BinOp::And && matches!(self.tokens.get(self.position + 1).map(|token| &token.kind), Some(TokenKind::Name(word)) if word == "var") {
                if self.condition_at == Some(self.deep) {
                    return Ok(left);
                }
                let message = "a pattern is no value: it stands in the condition of an `if`, a `while` or a match line, without brackets around it";
                return Err(Error::new(self.line(), "wrong-place", message));
            }
            let line = self.advance().line;
            let right = self.binary(level + 1)?;
            // `0 <= r < rows`: comparisons in a row form one chain (section 2).
            let compare = |op: BinOp| matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq | BinOp::Ne);
            if compare(op) && self.binary_operator().is_some_and(|(next, _)| compare(next)) {
                let (mut ops, mut items) = (vec![op], vec![left, right]);
                while let Some((next, next_level)) = self.binary_operator().filter(|(next, _)| compare(*next)) {
                    self.advance();
                    ops.push(next);
                    items.push(self.binary(next_level + 1)?);
                }
                left = Expr::new(ExprKind::Chain { ops, items }, line);
                continue;
            }
            left = Expr::new(ExprKind::Binary(op, Box::new(left), Box::new(right)), line);
        }
    }

    /// A value with the signs in front of it, and then `as T`: `-x as u8` is `(-x) as u8`.
    fn unary(&mut self) -> Result<Expr> {
        let operand = self.signed()?;
        self.cast_loop(operand)
    }

    fn signed(&mut self) -> Result<Expr> {
        self.nested(Self::signed_inside)
    }

    fn signed_inside(&mut self) -> Result<Expr> {
        let line = self.line();
        if self.at("-") {
            self.advance();
            // `-5` is one number, so that `-2147483648` fits an `i32`.
            let followed_by_dot = matches!(self.peek_kind(1), TokenKind::Symbol("."));
            if let TokenKind::Number(text) = self.current().kind.clone() {
                if !followed_by_dot {
                    self.advance();
                    let literal = self.number(&format!("-{text}"), line)?;
                    return Ok(literal);
                }
            }
            let operand = self.signed()?;
            return Ok(Expr::new(ExprKind::Unary(UnOp::Neg, Box::new(operand)), line));
        } else if self.at("!") {
            self.advance();
            let operand = self.signed()?;
            return Ok(Expr::new(ExprKind::Unary(UnOp::Not, Box::new(operand)), line));
        } else if self.at("*") {
            self.advance();
            let operand = self.signed()?;
            return Ok(Expr::new(ExprKind::Unary(UnOp::Deref, Box::new(operand)), line));
        } else if self.at("&") {
            self.advance();
            let op = if self.accept_word("mut") { UnOp::BorrowMut } else { UnOp::Borrow };
            let operand = self.signed()?;
            return Ok(Expr::new(ExprKind::Unary(op, Box::new(operand)), line));
        } else {
            self.postfix()
        }
    }

    /// `x as T`. It binds tighter than `*`, and looser than the sign.
    fn cast_loop(&mut self, mut operand: Expr) -> Result<Expr> {
        while self.at_word("as") {
            let line = self.advance().line;
            // `array as Vec<i32>`, `fixed as Map<K, V>`: after `as`, a `<` starts the types of the type (section 9).
            let start = self.position;
            let ty = match self.type_name_with(true) {
                Ok(ty) => ty,
                Err(error) => {
                    // `n as i64 < limit`: no types follow the `<`, so the cast needs brackets.
                    self.position = start;
                    self.type_name_with(false)?;
                    if !self.at("<") {
                        return Err(error);
                    }
                    let message = "after `as T`, `<` could start types: put the cast in brackets, `(x as T) < n`";
                    return Err(Error::syntax(self.line(), message));
                }
            };
            operand = Expr::new(ExprKind::Cast(Box::new(operand), ty), line);
        }
        Ok(operand)
    }

    fn postfix(&mut self) -> Result<Expr> {
        let mut expr = self.primary()?;
        let mut steps = self.deep;
        loop {
            self.too_deep(steps)?;
            steps += 1;
            // `name<T>(..)` and `x.name<T>(..)`: a built-in call with a written type (sections 2, 5 and 10).
            if let Some(call) = self.written_call(&expr)? {
                expr = call;
                continue;
            }
            // `Stack<str>(3)`: the type arguments of a generic class or `struct` written on the call (step Dc). Only
            // when `>(` follows a capital name; else `<` compares.
            let mut typed: Option<TypeName> = None;
            // `tools.make<i32>()` and `words.read<i32>()` say the type arguments of the function in the same way.
            if let (true, Some(name)) = (self.at("<"), Self::dotted_name(&expr)) {
                if !matches!(name.as_str(), "Some" | "Ok" | "Err") {
                    let (line, saved) = (expr.line, self.position);
                    // `print(a < b, c > (d))`: a small name that is no built-in type is a variable, so `<` compares.
                    let small = |arg: &TypeName| {
                        let last = |text: &str| text.rsplit('.').next().unwrap_or_default().to_string();
                        !capital(&last(&name)) && arg.args.is_empty() && last(&arg.name).starts_with(|c: char| c.is_lowercase() || c == '_') && arg.name != "ascii" && crate::ast::Prim::from_name(&arg.name).is_none()
                    };
                    self.advance();
                    let mut args = Vec::new();
                    let mut ok = true;
                    loop {
                        match self.type_name() {
                            Ok(arg) if !small(&arg) => args.push(arg),
                            _ => {
                                ok = false;
                                break;
                            }
                        }
                        if !self.accept(",") {
                            break;
                        }
                    }
                    let closed = ok && self.accept(">");
                    // A type before the dot: its last name starts with a capital.
                    let on_type = closed && capital(name.rsplit('.').next().unwrap_or_default()) && self.at(".") && matches!(self.peek_kind(1), TokenKind::Name(_));
                    if closed && (self.at("(") || self.at("#")) {
                        typed = Some(TypeName { name, borrowed: false, mutable: false, args, size: None, line });
                    } else if on_type {
                        // `Queue<Step>.by(f)` and `Dice<6>.NAME`: the type arguments, then a function or a constant of the class.
                        let mut found = expr.clone();
                        while self.at(".") && matches!(self.peek_kind(1), TokenKind::Name(_)) {
                            self.advance();
                            let part_line = self.current().line;
                            let TokenKind::Name(part) = self.advance().kind.clone() else { unreachable!("checked above") };
                            found = Expr::new(ExprKind::Dot(Box::new(found), part), part_line);
                        }
                        if self.at("(") {
                            found = self.call(found)?;
                        }
                        let found_line = found.line;
                        let written = TypeName { name, borrowed: false, mutable: false, args, size: None, line };
                        expr = Expr::new(ExprKind::Typed(Box::new(found), written, Vec::new()), found_line);
                        continue;
                    } else {
                        self.position = saved;
                    }
                }
            }
            // `name#(...)`: what the call gives is thrown away on purpose (section 3).
            let thrown = self.at("#") && matches!(self.peek_kind(1), TokenKind::Symbol("("));
            if thrown {
                self.advance();
            }
            if self.at("(") {
                expr = self.call(expr)?;
                if let Some(ty) = typed.take() {
                    let line = expr.line;
                    expr = Expr::new(ExprKind::Typed(Box::new(expr), ty, Vec::new()), line);
                }
                if thrown {
                    let line = expr.line;
                    return Ok(Expr::new(ExprKind::Discard(Box::new(expr)), line));
                }
            } else if self.at("^") {
                // `a ^ b` would be a bit operator, which C* does not have. `x^ as i64` is fine.
                let line = self.advance().line;
                let operand_follows = match &self.current().kind {
                    TokenKind::Name(word) => !matches!(word.as_str(), "as" | "else"),
                    TokenKind::Number(_) | TokenKind::Text(_) | TokenKind::Char(_) | TokenKind::AText(_)
                    | TokenKind::AChar(_) | TokenKind::FText(_) | TokenKind::AFText(_) => true,
                    TokenKind::Symbol(symbol) => *symbol == "(",
                    _ => false,
                };
                if operand_follows {
                    let message = "there are no bit operators, use the `bit` catalog, such as `a.bit.xor(b)`";
                    return Err(Error::new(line, "no-bit-operator", message));
                }
                expr = Expr::new(ExprKind::HandUp(Box::new(expr)), line);
            } else if self.at("[") {
                let line = self.advance().line;
                let index = self.expr()?;
                if self.accept(",") {
                    let col = self.expr()?;
                    if self.at(",") {
                        return Err(Error::not_supported(line, "indexing with three positions is"));
                    }
                    self.expect("]")?;
                    expr = Expr::new(ExprKind::Index2(Box::new(expr), Box::new(index), Box::new(col)), line);
                    continue;
                }
                self.expect("]")?;
                expr = Expr::new(ExprKind::Index(Box::new(expr), Box::new(index)), line);
            } else if self.at(".") {
                let line = self.advance().line;
                if self.at("&") {
                    self.advance();
                    // `first.&mut!()`: the lexer reads `mut!` as one name, and the mark belongs to the last part.
                    let name = if self.accept_word("mut") {
                        "&mut"
                    } else if self.accept_word("mut!") {
                        "&mut!"
                    } else {
                        "&"
                    }
                    .to_string();
                    expr = Expr::new(ExprKind::Dot(Box::new(expr), name), line);
                    continue;
                }
                match &self.current().kind {
                    TokenKind::Name(name) => {
                        let name = name.clone();
                        self.advance();
                        // `game.Boss { ... }`: a `struct` or class by its path (sections 4 and 5).
                        if self.struct_lit_ahead(&name) {
                            let mut path = vec![name.clone()];
                            let mut root = &expr;
                            while let ExprKind::Dot(inner, part) = &root.kind {
                                path.insert(0, part.clone());
                                root = inner;
                            }
                            if let ExprKind::Name(first) = &root.kind {
                                path.insert(0, first.clone());
                                expr = self.struct_lit(path.join("."), line)?;
                                continue;
                            }
                        }
                        expr = Expr::new(ExprKind::Dot(Box::new(expr), name), line);
                    }
                    TokenKind::Number(text) => {
                        let text = text.clone();
                        self.advance();
                        // `x.0.1` is lexed as `x`, `.`, `0.1`.
                        for part in text.split('.') {
                            let Ok(index) = part.parse::<usize>() else {
                                return Err(Error::syntax(line, format!("`.{text}` is not a tuple field")));
                            };
                            expr = Expr::new(ExprKind::Field(Box::new(expr), index), line);
                        }
                    }
                    _ => return Err(self.unexpected("a name after `.`")),
                }
            } else {
                return Ok(expr);
            }
        }
    }

    /// A built-in call with a written type: names, then `<T>`, then `(`. `expr` is what was read so far. The names
    /// are in `builtins.rs`. When the type or the `(` is missing, `<` compares, so a variable can have such a name.
    fn written_call(&mut self, expr: &Expr) -> Result<Option<Expr>> {
        if !self.at("<") {
            return Ok(None);
        }
        let mut path = Vec::new();
        let mut root = expr;
        while let ExprKind::Dot(inner, name) = &root.kind {
            path.insert(0, name.clone());
            root = inner;
        }
        let whole = if let ExprKind::Name(name) = &root.kind {
            path.insert(0, name.clone());
            true
        } else {
            false
        };
        let Some((entry, used)) = crate::builtins::find(&path, whole) else { return Ok(None) };
        let marked = path.last().is_some_and(|last| last.ends_with('!'));
        let Some((target, count)) = self.target_ahead(0) else { return Ok(None) };
        let plain = count == 3 && matches!(self.peek_kind(1), TokenKind::Name(_));
        let saved = self.position;
        let Ok(ty) = self.cast_type() else {
            self.position = saved;
            return Ok(None);
        };
        if !self.at("(") {
            // A name with the mark is only for calls. And after the type nothing else can follow when the line ends here.
            if marked || matches!(self.current().kind, TokenKind::Symbol(";" | ")" | "," | "}" | "]")) {
                return Err(self.unexpected("`(`"));
            }
            self.position = saved;
            return Ok(None);
        }
        // The value before the names, if there is one.
        let mut value = Some(expr.clone());
        for _ in 0..used {
            value = match value.map(|value| value.kind) {
                Some(ExprKind::Dot(inner, _)) => Some(*inner),
                _ => None,
            };
        }
        let (args, named) = if value.is_some() && entry.empty_after_value {
            self.expect("(")?;
            self.expect(")")?;
            (Vec::new(), false)
        } else {
            self.arguments()?
        };
        let written = crate::builtins::WrittenType { ty, target, plain };
        crate::builtins::written(entry, value, marked, written, args, named, expr.line).map(Some)
    }

    /// The names of `make`, `tools.make` or `x.items.read`, with no `!`. What stands before the first name (`f().read`) is left out.
    fn dotted_name(expr: &Expr) -> Option<String> {
        match &expr.kind {
            ExprKind::Name(name) => Some(name.trim_end_matches('!').to_string()),
            ExprKind::Dot(inner, name) => {
                let name = name.trim_end_matches('!');
                Some(Self::dotted_name(inner).map_or_else(|| name.to_string(), |front| format!("{front}.{name}")))
            }
            _ => None,
        }
    }

    fn call(&mut self, callee: Expr) -> Result<Expr> {
        let line = self.line();
        let (mut args, named) = self.arguments()?;
        // The calls that the language builds in by name are in `builtins.rs`.
        if let Some(built_in) = crate::builtins::call(&callee, &mut args, named, line)? {
            return Ok(built_in);
        }
        match callee.kind {
            ExprKind::Name(name) => {
                let marked = name.ends_with('!');
                let name = name.trim_end_matches('!').to_string();
                Ok(Expr::new(ExprKind::Call { name, marked, args, opens: false, fills: Vec::new() }, callee.line))
            }
            ExprKind::Dot(inner, op) => {
                // `target.name(...)` or `target.name.variant(...)`
                let mut path = vec![op];
                let mut root = *inner;
                // `f64.NAN.nan?()`: a limit is written in capitals and is not part of the method's name.
                while matches!(&root.kind, ExprKind::Dot(_, name) if !capital(name)) {
                    let ExprKind::Dot(next, name) = root.kind else { unreachable!() };
                    path.insert(0, name);
                    root = *next;
                }
                let last = path.last_mut().expect("a name");
                let marked = last.ends_with('!');
                if marked {
                    last.pop();
                }
                Ok(Expr::new(ExprKind::Method { target: Box::new(root), path, marked, args, opens: false }, callee.line))
            }
            // `fs[0](3)` and `adder(1)(2)`: what is in front gives a function.
            _ => Ok(Expr::new(ExprKind::CallField { field: Box::new(callee), marked: false, args }, line)),
        }
    }

    /// `<T>` after `cast`.
    fn cast_type(&mut self) -> Result<TypeName> {
        self.expect("<")?;
        let to = self.type_name()?;
        if !self.accept(">") {
            return Err(self.unexpected("`>`"));
        }
        Ok(to)
    }

    /// Reads `(a, b, name: c)`. The flag says if any argument has a name.
    fn arguments(&mut self) -> Result<(Vec<Arg>, bool)> {
        self.expect("(")?;
        let mut args = Vec::new();
        let mut named = false;
        while !self.accept(")") {
            let is_named = matches!(&self.current().kind, TokenKind::Name(_))
                && matches!(self.peek_kind(1), TokenKind::Symbol(":"));
            let mut name = None;
            if is_named {
                if let TokenKind::Name(word) = self.advance().kind {
                    name = Some(word);
                }
                self.advance();
                named = true;
            } else if named {
                let message = "after the first argument with a name, all the others need names";
                return Err(Error::syntax(self.line(), message));
            }
            // `f(pair...)` spreads (section 3).
            let value = self.list_item()?;
            if name.is_some() && matches!(value.kind, ExprKind::Spread { .. }) {
                return Err(Error::syntax(value.line, "a spread fills arguments by itself, so it has no name"));
            }
            args.push(Arg { name, value });
            if !self.accept(",") && !self.at(")") {
                return Err(self.unexpected("`,` or `)`"));
            }
        }
        Ok((args, named))
    }

    fn number(&self, text: &str, line: usize) -> Result<Expr> {
        // `5u8`: the type at the end. A hex number never has an `f` type, so its first `u` or `i` starts it.
        let hex = text.trim_start_matches('-').starts_with("0x");
        let start = text.char_indices().skip(1).find(|(_, c)| matches!(c, 'u' | 'i') || (!hex && *c == 'f')).map(|(at, _)| at);
        if let Some(at) = start {
            let (body, suffix) = text.split_at(at);
            let mut inner = self.number(body, line)?;
            // `5f64` is the one place a whole number is written as a decimal.
            if suffix.starts_with('f') {
                if let ExprKind::Int(value) = inner.kind {
                    inner.kind = ExprKind::Float(format!("{value}.0"));
                }
            }
            let ty = TypeName { name: suffix.to_string(), borrowed: false, mutable: false, args: Vec::new(), size: None, line };
            return Ok(Expr::new(ExprKind::Suffixed(Box::new(inner), ty), line));
        }
        let digits = text.replace('_', "");
        let (negative, unsigned) = match digits.strip_prefix('-') {
            Some(rest) => (true, rest),
            None => (false, digits.as_str()),
        };
        for (prefix, radix) in [("0x", 16), ("0b", 2), ("0o", 8)] {
            if let Some(rest) = unsigned.strip_prefix(prefix) {
                return match i128::from_str_radix(rest, radix) {
                    Ok(value) => Ok(Expr::new(ExprKind::Int(if negative { -value } else { value }), line)),
                    Err(_) => Err(Error::new(line, "literal-too-big", format!("`{text}` is too big for any type"))),
                };
            }
        }
        if digits.contains(['.', 'e', 'E']) {
            return Ok(Expr::new(ExprKind::Float(digits), line));
        }
        match digits.parse::<i128>() {
            Ok(value) => Ok(Expr::new(ExprKind::Int(value), line)),
            Err(_) => Err(Error::new(line, "literal-too-big", format!("`{text}` is too big for any type"))),
        }
    }

    fn primary(&mut self) -> Result<Expr> {
        let line = self.line();
        match self.current().kind.clone() {
            TokenKind::Number(text) => {
                self.advance();
                self.number(&text, line)
            }
            TokenKind::Text(text) => {
                self.advance();
                Ok(Expr::new(ExprKind::Str(text), line))
            }
            TokenKind::Char(letter) => {
                self.advance();
                Ok(Expr::new(ExprKind::Char(letter), line))
            }
            TokenKind::AText(text) => {
                self.advance();
                Ok(Expr::new(ExprKind::AsciiStr(text), line))
            }
            TokenKind::AChar(letter) => {
                self.advance();
                Ok(Expr::new(ExprKind::AsciiChar(letter), line))
            }
            TokenKind::FText(parts) => {
                self.advance();
                let parts = self.fstring_parts(parts)?;
                Ok(Expr::new(ExprKind::FStr(parts), line))
            }
            TokenKind::AFText(parts) => {
                self.advance();
                let parts = self.fstring_parts(parts)?;
                Ok(Expr::new(ExprKind::AFStr(parts), line))
            }
            // `.hp` and `.add()` at the start of an expression: `self.` (section 5). The `.` is read by the chain.
            TokenKind::Symbol(".") if matches!(self.peek_kind(1), TokenKind::Name(_)) => Ok(Expr::new(ExprKind::Name("self".to_string()), line)),
            TokenKind::Symbol("(") => {
                self.advance();
                if self.empty_tuple() {
                    return Ok(Expr::new(ExprKind::Tuple(Vec::new()), line));
                }
                if self.at(")") {
                    return Err(Error::syntax(line, "`()` alone is not a value, there is nothing in the brackets"));
                }
                // Inside brackets, `Point { x: 1 }` is a `struct` again, also in the head of an `if`.
                let saved = std::mem::replace(&mut self.no_struct_lit, false);
                let inner = self.expr();
                self.no_struct_lit = saved;
                let inner = inner?;
                if self.at(",") {
                    let mut items = vec![inner];
                    while self.accept(",") {
                        if self.at(")") {
                            break;
                        }
                        items.push(self.expr()?);
                    }
                    self.expect(")")?;
                    return Ok(Expr::new(ExprKind::Tuple(items), line));
                }
                self.expect(")")?;
                Ok(inner)
            }
            TokenKind::Symbol("{") => {
                let block = self.block()?;
                Ok(Expr::new(ExprKind::Block(block), line))
            }
            TokenKind::Symbol("[") => {
                // `["a": 1]` and `[:]`: a fixed map.
                if matches!(self.peek_kind(1), TokenKind::Symbol(":")) || self.map_ahead() {
                    return self.map_literal(line);
                }
                let (items, fill) = self.list_items()?;
                Ok(Expr::new(
                    match fill {
                        Some(counts) => {
                            let mut value = items.into_iter().next().expect("a value");
                            for count in counts.into_iter().rev() {
                                value = Expr::new(ExprKind::ArrayFill { value: Box::new(value), len: Box::new(count) }, line);
                            }
                            return Ok(value);
                        }
                        None => ExprKind::ArrayLit(items),
                    },
                    line,
                ))
            }
            TokenKind::Name(word) => self.word(&word, line),
            _ => Err(self.unexpected("an expression")),
        }
    }

    fn word(&mut self, word: &str, line: usize) -> Result<Expr> {
        match word {
            "true" | "false" => {
                self.advance();
                Ok(Expr::new(ExprKind::Bool(word == "true"), line))
            }
            "if" => self.if_expr(),
            "match" => self.match_expr(),
            "fn" | "fn!" => self.lambda(false, line),
            "move" | "mut" if matches!(self.peek_kind(1), TokenKind::Name(next) if next == "move" || next == "mut")
                && matches!(self.peek_kind(2), TokenKind::Name(next) if next == "fn" || next == "fn!") =>
            {
                let message = "`move` is not written on a lambda; list what it takes after a `;`, as in `fn(x; name) => ...`";
                Err(Error::new(line, "move-on-lambda", message))
            }
            "mut" if matches!(self.peek_kind(1), TokenKind::Name(next) if next == "fn" || next == "fn!") => {
                self.advance();
                self.lambda(true, line)
            }
            "move" if matches!(self.peek_kind(1), TokenKind::Name(next) if next == "fn" || next == "fn!") => {
                let message = "`move` is not written on a lambda; list what it takes after a `;`, as in `fn(x; name) => ...`";
                Err(Error::new(line, "move-on-lambda", message))
            }
            "Vec" if matches!(self.peek_kind(1), TokenKind::Symbol("[")) => {
                self.advance();
                let (items, fill) = self.list_items()?;
                Ok(Expr::new(
                    match fill {
                        Some(counts) => {
                            let mut value = items.into_iter().next().expect("a value");
                            for count in counts.into_iter().rev() {
                                value = Expr::new(ExprKind::VecFill { value: Box::new(value), count: Box::new(count) }, line);
                            }
                            return Ok(value);
                        }
                        None => ExprKind::VecLit(items),
                    },
                    line,
                ))
            }
            // `Deck[ace, king]`: a class of the program or of std builds itself (section 5, "Brackets").
            class if self.classes.contains(class) && matches!(self.peek_kind(1), TokenKind::Symbol("[")) => {
                let class = class.to_string();
                self.advance();
                self.class_literal(class, line)
            }
            "trust" if matches!(self.peek_kind(1), TokenKind::Symbol("{")) => {
                self.advance();
                let block = self.block()?;
                Ok(Expr::new(ExprKind::Trust(block), line))
            }
            "None" => {
                self.advance();
                Ok(Expr::new(ExprKind::None, line))
            }
            "while" => self.while_expr(),
            "for" => self.for_expr(),
            "loop" => {
                self.advance();
                let (id, body) = self.loop_body()?;
                Ok(Expr::new(ExprKind::Loop { id, body }, line))
            }
            "break" | "continue" => self.jump(word, line),
            "return" => {
                self.advance();
                let has_value = !(self.at(";") || self.at("}") || self.at(")") || self.at(",")
                    || self.current().kind == TokenKind::End);
                let value = if has_value { Some(Box::new(self.expr()?)) } else { None };
                Ok(Expr::new(ExprKind::Return(value), line))
            }
            // `self`, and `.hp` at the start of an expression, which means `self.hp` (section 5).
            "self" => {
                self.advance();
                Ok(Expr::new(ExprKind::Name("self".to_string()), line))
            }
            // The name of a property inside its own `get` and `set`: the stored value (step Pb).
            stored if self.property_stored.as_deref() == Some(stored) && !matches!(self.peek_kind(1), TokenKind::Symbol("(")) => {
                self.advance();
                self.property_used = true;
                let hidden = self.property.clone().expect("checked");
                let this = Expr::new(ExprKind::Name("self".to_string()), line);
                Ok(Expr::new(ExprKind::Dot(Box::new(this), hidden), line))
            }
            // `super.attack()`: the parent's version (step Ib).
            "super" if matches!(self.peek_kind(1), TokenKind::Symbol(".")) => {
                self.advance();
                Ok(Expr::new(ExprKind::Name("super".to_string()), line))
            }
            // `glob.a.b` starts the search for `a` at the top (section 4, "Finding a name").
            "glob" if matches!(self.peek_kind(1), TokenKind::Symbol(".")) => {
                self.advance();
                Ok(Expr::new(ExprKind::Name("glob".to_string()), line))
            }
            // `Self` as a value inside a class is the class itself: `Self.zero()`, `Self(1, 2)` and `Self { a: 1 }`
            // (programs.md, program 5; spec issue 89). A type argument is found as for the plain class name.
            "Self" if self.class_name.is_some() && !self.in_trait => {
                let class = self.class_name.clone().expect("checked");
                let class = class.rsplit('.').next().unwrap_or(&class).to_string();
                // `Self.zero()` is `glob.Class.zero()`: the class itself, also where the constructor of the same
                // name would be found first (spec section 4, "Finding a name").
                if let (Some(path), TokenKind::Symbol(".")) = (self.self_path.clone(), self.peek_kind(1).clone()) {
                    let mut tokens = vec![Token { kind: TokenKind::Name("glob".to_string()), line }];
                    for part in path.split('.') {
                        tokens.push(Token { kind: TokenKind::Symbol("."), line });
                        tokens.push(Token { kind: TokenKind::Name(part.to_string()), line });
                    }
                    let at = self.position;
                    self.tokens.splice(at..=at, tokens);
                    return self.primary();
                }
                self.advance();
                if self.struct_lit_ahead(&class) {
                    return self.struct_lit(class, line);
                }
                Ok(Expr::new(ExprKind::Name(class), line))
            }
            _ => {
                // `as<T>(x)` is a call: `as` is a name when `<` follows.
                if !(word == "as" && matches!(self.peek_kind(1), TokenKind::Symbol("<"))) {
                    self.reject_keyword()?;
                }
                self.advance();
                if word.ends_with('!') && !self.at("(") && !self.at("<") && !(self.at("#") && matches!(self.peek_kind(1), TokenKind::Symbol("("))) {
                    return Err(Error::syntax(line, format!("`{word}` is only for calls: write `{word}(...)`")));
                }
                // `Point { x: 1, y: 2 }` (section 5).
                if self.struct_lit_ahead(word) {
                    return self.struct_lit(word.to_string(), line);
                }
                Ok(Expr::new(ExprKind::Name(word.to_string()), line))
            }
        }
    }

    /// Reads `[a, b, c]` or `[value; count]`. The count is given back for the second form.
    /// `fn(x) => e`, `fn(x: i32) { ... }`, `fn!(x) => e`. `mut` is already read when `mutable`.
    fn lambda(&mut self, mutable: bool, line: usize) -> Result<Expr> {
        let panics = self.advance().kind == TokenKind::Name("fn!".to_string());
        if self.at("=>") || self.at("{") {
            return self.short_lambda(mutable, panics, line);
        }
        self.expect("(")?;
        let mut params: Vec<LambdaParam> = Vec::new();
        let mut opened = Vec::new();
        let mut changed = Vec::new();
        let mut captures = None;
        while !self.accept(")") {
            if self.accept(";") {
                captures = Some(self.captures()?);
                break;
            }
            let changes = self.mut_argument();
            let pat_line = self.line();
            let (name, param_line) = match self.pattern_argument(params.len() + 1, &mut opened)? {
                Some(name) => (name, pat_line),
                None => self.plain_name("an argument")?,
            };
            if changes {
                changed.push(own_argument(&name, param_line));
            }
            let ty = if self.accept(":") { Some(self.type_name()?) } else { None };
            params.push(LambdaParam { name, ty, line: param_line, inside: None });
            if !self.accept(",") && !self.at(")") && !self.at(";") {
                return Err(self.unexpected("`,`, `;` or `)`"));
            }
        }
        // A loop outside the lambda cannot be left from inside it.
        let outside = std::mem::take(&mut self.loops);
        let body = if self.at("=>") {
            let arrow = self.advance().line;
            self.expr().map(|value| Block { stmts: Vec::new(), tail: Some(Box::new(value)), line: arrow })
        } else if self.at("{") {
            self.block()
        } else {
            Err(self.unexpected("`=>` or `{`"))
        };
        self.loops = outside;
        let mut body = body?;
        Self::argument_names(&opened, params.iter().map(|param| param.name.clone()))?;
        body.stmts.splice(0..0, opened);
        body.stmts.splice(0..0, changed);
        Ok(Expr::new(ExprKind::Lambda { params, captures, panics, mutable, body }, line))
    }

    /// `fn => it * 2` or `fn { ... }`: a lambda with one argument called `it` (section 3, "The short form").
    fn short_lambda(&mut self, mutable: bool, panics: bool, line: usize) -> Result<Expr> {
        if self.in_short_lambda {
            let message = "a short lambda (`fn => it`) inside another one; give the outer one a name, as in `fn(x) => ...`";
            return Err(Error::new(line, "nested-it", message));
        }
        let params = vec![LambdaParam { name: "it".to_string(), ty: None, line, inside: None }];
        let outside = std::mem::take(&mut self.loops);
        self.in_short_lambda = true;
        let body = if self.at("=>") {
            let arrow = self.advance().line;
            self.expr().map(|value| Block { stmts: Vec::new(), tail: Some(Box::new(value)), line: arrow })
        } else {
            self.block()
        };
        self.in_short_lambda = false;
        self.loops = outside;
        Ok(Expr::new(ExprKind::Lambda { params, captures: None, panics, mutable, body: body? }, line))
    }

    /// The list after `;` in a lambda, up to and with the `)`.
    fn captures(&mut self) -> Result<Vec<Capture>> {
        let mut captures = Vec::new();
        while !self.accept(")") {
            let line = self.line();
            let capture = if self.accept_word("var") {
                let (name, _) = self.plain_name("a variable")?;
                self.expect("=")?;
                let value = self.binary(1)?;
                Capture { value, name, mutable: false, named: true, line }
            } else if self.accept_word("mut") {
                let (name, name_line) = self.plain_name("a variable")?;
                if self.accept("=") {
                    let value = self.binary(1)?;
                    Capture { value, name, mutable: true, named: true, line }
                } else {
                    Capture { value: Expr::new(ExprKind::Name(name.clone()), name_line), name, mutable: true, named: false, line }
                }
            } else {
                let value = self.expr()?;
                let root = match &value.kind {
                    ExprKind::Name(name) => Some(name.clone()),
                    ExprKind::Unary(UnOp::Borrow | UnOp::BorrowMut, inner) => match &inner.kind {
                        ExprKind::Name(name) => Some(name.clone()),
                        _ => None,
                    },
                    ExprKind::Method { target, .. } => match &target.kind {
                        ExprKind::Name(name) => Some(name.clone()),
                        _ => None,
                    },
                    _ => None,
                };
                let Some(name) = root else {
                    let message = "an entry of the list is `name`, `&name`, `&mut name`, `mut name`, or a call on the name, such as `name.clone()`";
                    return Err(Error::syntax(line, message));
                };
                Capture { name, value, mutable: false, named: false, line }
            };
            captures.push(capture);
            if !self.accept(",") && !self.at(")") {
                return Err(self.unexpected("`,` or `)`"));
            }
        }
        Ok(captures)
    }

    /// One item of a list: a value, or `value...` that spreads.
    fn list_item(&mut self) -> Result<Expr> {
        let item = self.expr()?;
        if self.at("...") {
            let line = self.advance().line;
            return Ok(Expr::new(ExprKind::Spread { value: Box::new(item), how: SpreadHow::Unknown }, line));
        }
        Ok(item)
    }

    /// The items of `[...]` with `:`: keys and values, or spreads. `[:]` is empty.
    fn map_items(&mut self, first: Option<Expr>) -> Result<(Vec<Expr>, Vec<Option<Expr>>)> {
        let (mut keys, mut values) = (Vec::new(), Vec::new());
        let mut next = first;
        loop {
            let key = match next.take() {
                Some(key) => key,
                None => {
                    if self.accept("]") {
                        return Ok((keys, values));
                    }
                    self.list_item()?
                }
            };
            if matches!(key.kind, ExprKind::Spread { .. }) {
                values.push(None);
            } else {
                if !self.accept(":") {
                    return Err(Error::syntax(key.line, "in a map every item is `key: value`, or a spread `other...`"));
                }
                values.push(Some(self.expr()?));
            }
            keys.push(key);
            if !self.accept(",") {
                self.expect("]")?;
                return Ok((keys, values));
            }
        }
    }

    /// A `Map[...]`, `Set[...]` or plain `[...]` that may hold `key: value` items.
    fn keyed_list(&mut self, line: usize) -> Result<Option<Expr>> {
        // `[:]` and `["a": 1, ...]`
        if self.at("[") && matches!(self.peek_kind(1), TokenKind::Symbol(":")) && matches!(self.peek_kind(2), TokenKind::Symbol("]")) {
            self.advance();
            self.advance();
            self.advance();
            return Ok(Some(Expr::new(ExprKind::MapLit { keys: Vec::new(), values: Vec::new() }, line)));
        }
        Ok(None)
    }

    fn list_items(&mut self) -> Result<(Vec<Expr>, Option<Vec<Expr>>)> {
        let line = self.line();
        self.expect("[")?;
        let mut items = Vec::new();
        if self.accept("]") {
            return Ok((items, None));
        }
        items.push(self.list_item()?);
        if self.at(":") {
            let message = "a map with `key: value` items is written `Map[...]`, or `[...]` where a `Map` is expected";
            return Err(Error::new(line, "map-items", message));
        }
        if self.accept(";") {
            // `[0; rows; cols]` reads as `[row][col]`: the first count is the outer one (spec section 5).
            let mut counts = vec![self.expr()?];
            while self.accept(";") {
                counts.push(self.expr()?);
            }
            self.expect("]")?;
            return Ok((items, Some(counts)));
        }
        while self.accept(",") {
            if self.at("]") {
                break;
            }
            items.push(self.list_item()?);
        }
        self.expect("]")?;
        Ok((items, None))
    }

    /// `["a": 1]` or `[:]`: a fixed map.
    fn map_literal(&mut self, line: usize) -> Result<Expr> {
        if let Some(empty) = self.keyed_list(line)? {
            return Ok(empty);
        }
        self.expect("[")?;
        let (keys, values) = self.map_items(None)?;
        Ok(Expr::new(ExprKind::MapLit { keys, values }, line))
    }

    /// What stands after the name of a class: `[a, b]`, `[k: v]`, `[v; n]`, `[]` or `[:]`. A `:` between the items makes
    /// them pairs.
    fn class_literal(&mut self, class: String, line: usize) -> Result<Expr> {
        let lit = |items, values, counts| Ok(Expr::new(ExprKind::ClassLit { class: class.clone(), items, values, counts }, line));
        if matches!(self.peek_kind(1), TokenKind::Symbol(":")) && matches!(self.peek_kind(2), TokenKind::Symbol("]")) {
            self.advance();
            self.advance();
            self.advance();
            return lit(Vec::new(), Some(Vec::new()), None);
        }
        // Look ahead to the `]` that closes: a `:` that is not inside other brackets is between a key and its value.
        let (mut depth, mut at, mut pairs) = (0usize, 0usize, false);
        loop {
            match self.peek_kind(at) {
                TokenKind::Symbol("[" | "(" | "{") => depth += 1,
                TokenKind::Symbol("]" | ")" | "}") => {
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                }
                TokenKind::Symbol(":") if depth == 1 => pairs = true,
                TokenKind::End => break,
                _ => {}
            }
            at += 1;
        }
        if pairs {
            self.expect("[")?;
            let (keys, values) = self.map_items(None)?;
            return lit(keys, Some(values), None);
        }
        let (items, counts) = self.list_items()?;
        lit(items, None, counts)
    }

    fn fstring_parts(&mut self, parts: Vec<FToken>) -> Result<Vec<FPart>> {
        let mut result = Vec::new();
        for part in parts {
            match part {
                FToken::Text(text) => result.push(FPart::Text(text)),
                FToken::Code(tokens, format) => {
                    let saved_tokens = std::mem::replace(&mut self.tokens, tokens);
                    let saved_position = std::mem::replace(&mut self.position, 0);
                    let parsed = self.expr().and_then(|expr| {
                        if self.current().kind == TokenKind::End {
                            Ok(expr)
                        } else {
                            Err(self.unexpected("`}`"))
                        }
                    });
                    self.tokens = saved_tokens;
                    self.position = saved_position;
                    let code = Box::new(parsed?);
                    result.push(match format {
                        Some(format) => FPart::Format(code, format),
                        None => FPart::Code(code),
                    });
                }
            }
        }
        Ok(result)
    }

    /// The condition of an `if`, a `while` or a match line: `var Some(x) = a && var Some(y) = b && x < y` (section 7).
    /// A row without a pattern is a normal value.
    fn condition(&mut self) -> Result<Expr> {
        let outer = self.condition_at.replace(self.deep + 1);
        let found = self.condition_row();
        self.condition_at = outer;
        found
    }

    fn condition_row(&mut self) -> Result<Expr> {
        let mut row: Option<Expr> = None;
        let mut patterns = false;
        loop {
            let line = self.line();
            let next = if self.accept_word("var") {
                patterns = true;
                let pat = self.pattern_top(Names::Bind { mutable: false })?;
                self.expect("=")?;
                // The `&&` ends the value.
                let value = self.nested(|parser| parser.binary(3))?;
                Expr::new(ExprKind::PatCond { pat, value: Box::new(value) }, line)
            } else if patterns {
                self.nested(|parser| parser.binary(3))?
            } else {
                self.expr()?
            };
            let either = matches!(next.kind, ExprKind::Binary(BinOp::Or, ..)) && self.at("&&");
            if patterns && self.at("||") || either {
                let message = "`||` next to a pattern: afterwards nobody knows if the name is there; put brackets around the part with `||`";
                return Err(Error::new(self.line(), "pattern-with-or", message));
            }
            row = Some(match row {
                Some(before) => Expr::new(ExprKind::Binary(BinOp::And, Box::new(before), Box::new(next)), line),
                None => next,
            });
            if !self.accept("&&") {
                return Ok(row.expect("one part"));
            }
        }
    }

    fn if_expr(&mut self) -> Result<Expr> {
        let line = self.advance().line;
        let saved = std::mem::replace(&mut self.no_struct_lit, true);
        let head = self.condition();
        self.no_struct_lit = saved;
        let head = head?;
        let then = self.block()?;
        let otherwise = if self.accept_word("else") {
            let else_line = self.line();
            if self.at_word("if") {
                Some(Box::new(self.nested(Self::if_expr)?))
            } else {
                let block = self.block()?;
                Some(Box::new(Expr::new(ExprKind::Block(block), else_line)))
            }
        } else {
            None
        };
        Ok(Expr::new(
            match head.kind {
                ExprKind::PatCond { pat, value } => ExprKind::IfVar { pat, value, then, otherwise },
                _ => ExprKind::If { cond: Box::new(head), then, otherwise },
            },
            line,
        ))
    }

    fn loop_body(&mut self) -> Result<(usize, Block)> {
        let id = self.next_loop;
        self.next_loop += 1;
        self.loops.push(id);
        let body = self.block();
        self.loops.pop();
        Ok((id, body?))
    }

    fn while_expr(&mut self) -> Result<Expr> {
        let line = self.advance().line;
        let saved = std::mem::replace(&mut self.no_struct_lit, true);
        let cond = self.condition();
        self.no_struct_lit = saved;
        let cond = cond?;
        let (id, body) = self.loop_body()?;
        if let ExprKind::PatCond { pat, value } = cond.kind {
            return Ok(Expr::new(ExprKind::WhileVar { id, pat, value, body }, line));
        }
        Ok(Expr::new(ExprKind::While { id, cond: Box::new(cond), body }, line))
    }

    fn for_expr(&mut self) -> Result<Expr> {
        let line = self.advance().line;
        if self.at_word("var") {
            let message = "`for` is already the `var` of the loop, write `for x in ...`";
            return Err(Error::new(self.line(), "for-is-var", message));
        }
        let (mutable, pat_line) = (self.accept_word("mut"), self.line());
        // `for Some(x) in items`: any pattern. A name alone is followed by the `in`.
        let named = matches!(&self.current().kind, TokenKind::Name(word) if !matches!(word.as_str(), "None" | "true" | "false")) && matches!(self.tokens.get(self.position + 1).map(|token| &token.kind), Some(TokenKind::Name(word)) if word == "in");
        let pat = if !named && !mutable {
            self.pattern_top(Names::Bind { mutable })?
        } else {
            let (name, _) = self.plain_name("a loop variable")?;
            Pattern { kind: PatKind::Bind { name, mutable }, line: pat_line, ty: Ty::Prim(Prim::Void) }
        };
        if !self.accept_word("in") {
            return Err(self.unexpected("`in`"));
        }
        let saved = std::mem::replace(&mut self.no_struct_lit, true);
        let from = self.binary(1);
        self.no_struct_lit = saved;
        let from = from?;
        let inclusive = if self.accept("..=") {
            true
        } else if self.accept("..") {
            false
        } else {
            let (id, body) = self.loop_body()?;
            // A pattern that can fail skips the items that do not fit: `for $item in items { if var Some(x) = $item { .. } }`.
            fn takes_all(pat: &Pattern) -> bool {
                match &pat.kind {
                    PatKind::Bind { .. } => true,
                    PatKind::Tuple(items) => items.iter().all(takes_all),
                    _ => false,
                }
            }
            if !takes_all(&pat) {
                let item = Expr::new(ExprKind::Name(EACH_ITEM.to_string()), pat_line);
                let test = Expr::new(ExprKind::IfVar { pat, value: Box::new(item), then: body, otherwise: None }, pat_line);
                let body = Block { stmts: vec![Stmt::Expr { expr: test, must_be_void: false }], tail: None, line };
                let pat = Pattern { kind: PatKind::Bind { name: EACH_ITEM.to_string(), mutable: false }, line: pat_line, ty: Ty::Prim(Prim::Void) };
                return Ok(Expr::new(ExprKind::ForEach { id, pat, iter: Box::new(from), body }, line));
            }
            return Ok(Expr::new(ExprKind::ForEach { id, pat, iter: Box::new(from), body }, line));
        };
        let PatKind::Bind { name, mutable } = pat.kind else {
            return Err(Error::not_supported(line, "taking apart the numbers of a range is"));
        };
        let to = self.binary(1)?;
        let (id, body) = self.loop_body()?;
        let kind = ExprKind::For {
            id, name, mutable, from: Box::new(from), to: Box::new(to), inclusive, body,
            var_ty: Ty::Prim(Prim::Void),
        };
        Ok(Expr::new(kind, line))
    }

    // -- match and patterns ----------------------------------------------------------------------

    fn match_expr(&mut self) -> Result<Expr> {
        let line = self.advance().line;
        let saved = std::mem::replace(&mut self.no_struct_lit, true);
        let scrutinee = self.expr();
        self.no_struct_lit = saved;
        let scrutinee = scrutinee?;
        self.expect("{")?;
        let mut arms = Vec::new();
        while !self.accept("}") {
            if self.current().kind == TokenKind::End {
                return Err(Error::syntax(line, "this `match` is never closed with `}`"));
            }
            let arm_line = self.line();
            let pat = self.pattern_top(Names::Same)?;
            let guard = if self.accept_word("if") { Some(self.condition()?) } else { None };
            self.expect("=>")?;
            let is_block = self.at("{");
            let body = if is_block {
                let body_line = self.line();
                let block = self.block()?;
                Expr::new(ExprKind::Block(block), body_line)
            } else {
                self.expr()?
            };
            if !self.accept(",") && !is_block && !self.at("}") {
                return Err(self.unexpected("`,` or `}`"));
            }
            arms.push(Arm { pat, guard, body, line: arm_line });
        }
        Ok(Expr::new(ExprKind::Match { scrutinee: Box::new(scrutinee), arms }, line))
    }

    /// A whole pattern: `else`, or alternatives joined with `|`.
    fn pattern_top(&mut self, names: Names) -> Result<Pattern> {
        let line = self.line();
        if matches!(names, Names::Same) && self.accept_word("else") {
            return Ok(Pattern { kind: PatKind::Else, line, ty: Ty::Prim(Prim::Void) });
        }
        let first = self.pattern(names)?;
        if !self.at("|") {
            return Ok(first);
        }
        let mut alts = vec![first];
        while self.accept("|") {
            alts.push(self.pattern(names)?);
        }
        Ok(Pattern { kind: PatKind::Or(alts), line, ty: Ty::Prim(Prim::Void) })
    }

    fn pattern(&mut self, names: Names) -> Result<Pattern> {
        self.nested(|this| this.pattern_inside(names))
    }

    fn pattern_inside(&mut self, names: Names) -> Result<Pattern> {
        let line = self.line();
        let make = |kind| Pattern { kind, line, ty: Ty::Prim(Prim::Void) };
        if self.at_word("var") {
            if matches!(names, Names::Bind { .. }) {
                let message = "a name here already binds, `var` is not needed inside a pattern after `var`, `if var` or `while var`";
                return Err(Error::new(line, "already-var", message));
            }
            self.advance();
            // `var (a, Some(b))`: `var` covers every name inside the tuple, too (step C17a).
            if self.at("(") {
                return self.pattern(Names::Bind { mutable: false });
            }
            // The same for a list and for a text: `var &[a, r...]`, `var Vec[a]` and `var f"{a}-{b}"`.
            let list = self.at("[") || self.at("&") || self.at_word("Vec") && matches!(self.peek_kind(1), TokenKind::Symbol("["));
            if list || matches!(self.current().kind, TokenKind::FText(_) | TokenKind::AFText(_)) {
                return self.pattern(Names::Bind { mutable: false });
            }
            // `var Some(x)` and `var Hit(target, damage)`: `var` covers every name inside (section 7).
            if ["Some", "Ok", "Err"].iter().any(|word| self.at_word(word)) && matches!(self.peek_kind(1), TokenKind::Symbol("(")) {
                return self.pattern(Names::Bind { mutable: false });
            }
            if matches!(self.current().kind, TokenKind::Name(_)) && (matches!(self.peek_kind(1), TokenKind::Symbol("(")) || self.dotted_case_ahead(true)) {
                return self.case_pattern(Names::Bind { mutable: false });
            }
            let (name, _) = self.plain_name("a variable")?;
            if self.accept("...") {
                return Ok(make(PatKind::Rest(Some(name))));
            }
            if self.accept(":") {
                let ty = self.type_name()?;
                return Ok(make(PatKind::Down { name, mutable: false, ty, class: 0, root: 0, how: DownHow::Ref }));
            }
            return Ok(make(PatKind::Bind { name, mutable: false }));
        }
        if let TokenKind::FText(parts) = self.current().kind.clone() {
            self.advance();
            return self.fstring_pattern(parts, line, names, false);
        }
        if let TokenKind::AFText(parts) = self.current().kind.clone() {
            self.advance();
            return self.fstring_pattern(parts, line, names, true);
        }
        let list = if self.at_word("Vec") && matches!(self.peek_kind(1), TokenKind::Symbol("[")) {
            self.advance();
            Some(ListPat::Vec)
        } else if self.at("&") && matches!(self.peek_kind(1), TokenKind::Symbol("[")) {
            self.advance();
            Some(ListPat::Slice)
        } else if self.at("[") {
            Some(ListPat::Array)
        } else {
            None
        };
        if let Some(kind) = list {
            self.expect("[")?;
            let mut items = Vec::new();
            while !self.accept("]") {
                items.push(self.pattern_top(names)?);
                // `Vec[0; 3]` is short for `Vec[0, 0, 0]` (section 7).
                if items.len() == 1 && self.accept(";") {
                    let count = Box::new(self.expr()?);
                    self.expect("]")?;
                    let item = Box::new(items.remove(0));
                    return Ok(make(PatKind::Repeat { kind, item, count }));
                }
                if !self.accept(",") && !self.at("]") {
                    return Err(self.unexpected("`,` or `]`"));
                }
            }
            return Ok(make(PatKind::List { kind, items }));
        }
        if self.at_word("mut") {
            if matches!(names, Names::Bind { mutable: true }) {
                let message = "a name here can change already, `mut` is not needed inside a pattern after `mut`";
                return Err(Error::new(line, "already-var", message));
            }
            self.advance();
            // `mut` covers every name inside, as `var` does.
            return self.pattern(Names::Bind { mutable: true });
        }
        if self.at("(") {
            self.advance();
            if self.empty_tuple() {
                return Ok(make(PatKind::Tuple(Vec::new())));
            }
            let mut items = Vec::new();
            let mut trailing = false;
            while !self.accept(")") {
                items.push(self.pattern_top(names)?);
                trailing = self.accept(",");
                if !trailing && !self.at(")") {
                    return Err(self.unexpected("`,` or `)`"));
                }
            }
            if items.is_empty() {
                return Err(Error::syntax(line, "`()` is not a pattern"));
            }
            if items.len() == 1 && !trailing {
                return Ok(items.pop().expect("one pattern"));
            }
            return Ok(make(PatKind::Tuple(items)));
        }
        for word in ["Some", "Ok", "Err"] {
            if self.at_word(word) && matches!(self.peek_kind(1), TokenKind::Symbol("(")) {
                self.advance();
                self.advance();
                let inner = if self.at(")") { Box::new(make(PatKind::Nothing)) } else { Box::new(self.pattern_top(names)?) };
                self.expect(")")?;
                return Ok(make(match word {
                    "Some" => PatKind::Some(inner),
                    "Ok" => PatKind::Ok(inner),
                    _ => PatKind::Err(inner),
                }));
            }
        }
        if self.at_word("None") {
            self.advance();
            return Ok(make(PatKind::None));
        }
        let literal_start = matches!(
            self.current().kind,
            TokenKind::Number(_) | TokenKind::Char(_) | TokenKind::Text(_) | TokenKind::AChar(_)
        ) || self.at("-")
            || self.at_word("true")
            || self.at_word("false");
        if literal_start {
            let from = self.pattern_literal()?;
            let inclusive = if self.accept("..=") {
                true
            } else if self.accept("..") {
                false
            } else {
                return Ok(make(PatKind::Lit(Box::new(from))));
            };
            let to = self.pattern_literal()?;
            return Ok(make(PatKind::Range { from: Box::new(from), to: Box::new(to), inclusive }));
        }
        if let TokenKind::Name(name) = self.current().kind.clone() {
            if KEYWORDS.contains(&name.as_str()) {
                return Err(self.unexpected("a pattern"));
            }
            // `_` ignores a value (section 7), and `_...` the rest of a list.
            if name == "_" {
                self.advance();
                if self.accept("...") {
                    return Ok(make(PatKind::Rest(None)));
                }
                return Ok(make(PatKind::Else));
            }
            // `usize.MAX` is a pattern, as in Rust (spec issue 48).
            if Prim::from_name(&name).is_some() && matches!(self.peek_kind(1), TokenKind::Symbol(".")) {
                self.advance();
                self.advance();
                let TokenKind::Name(limit) = self.current().kind.clone() else { return Err(self.unexpected("a limit such as `MAX`")) };
                self.advance();
                let ty = Expr::new(ExprKind::Name(name), line);
                return Ok(make(PatKind::Lit(Box::new(Expr::new(ExprKind::Dot(Box::new(ty), limit), line)))));
            }
            // `Hit(target, var damage)`, `Command.Hit(...)` and `Command.Enrage`: a case of a union (section 7).
            if matches!(self.peek_kind(1), TokenKind::Symbol("(")) || self.dotted_case_ahead(true) {
                return self.case_pattern(names);
            }
            let (name, _) = self.plain_name("a variable")?;
            if self.accept("...") {
                return Ok(make(match names {
                    Names::Bind { .. } => PatKind::Rest(Some(name)),
                    Names::Same if name == "_" => PatKind::Rest(None),
                    Names::Same => return Err(Error::syntax(line, format!("a rest that gets a name needs `var`: `var {name}...`"))),
                }));
            }
            // `var boss: &Boss`: a type on the name goes down (step Ab).
            if let (Names::Bind { mutable }, true) = (names, self.at(":")) {
                self.advance();
                let ty = self.type_name()?;
                return Ok(make(PatKind::Down { name, mutable, ty, class: 0, root: 0, how: DownHow::Ref }));
            }
            return Ok(make(match names {
                Names::Bind { mutable } => PatKind::Bind { name, mutable },
                Names::Same => PatKind::Same(name),
            }));
        }
        Err(self.unexpected("a pattern"))
    }

    /// `a.b.C` before a pattern ends: a case by its full path, as in `Command.Enrage` or `game.Command.Hit(...)`.
    fn dotted_case_ahead(&self, tested: bool) -> bool {
        let mut at = 1;
        let mut dots = 0;
        while matches!(self.peek_kind(at), TokenKind::Symbol(".")) && matches!(self.peek_kind(at + 1), TokenKind::Name(_)) {
            at += 2;
            dots += 1;
        }
        dots > 0 && !matches!(self.peek_kind(at), TokenKind::Symbol(".")) && (tested || !matches!(self.peek_kind(at), TokenKind::Symbol("=")))
    }

    /// A case as a pattern: a path, then its values in brackets, if it holds any.
    fn case_pattern(&mut self, names: Names) -> Result<Pattern> {
        let line = self.line();
        let (first, _) = self.plain_name("a case")?;
        let mut path = vec![first];
        while self.at(".") && matches!(self.peek_kind(1), TokenKind::Name(_)) {
            self.advance();
            let (part, _) = self.plain_name("a case")?;
            path.push(part);
        }
        let mut items = Vec::new();
        if self.accept("(") {
            while !self.accept(")") {
                items.push(self.pattern_top(names)?);
                if !self.accept(",") && !self.at(")") {
                    return Err(self.unexpected("`,` or `)`"));
                }
            }
        }
        Ok(Pattern { kind: PatKind::Case { path: path.join("."), items, union: 0, case: 0 }, line, ty: Ty::Prim(Prim::Void) })
    }

    /// An argument that is a pattern, `(a, b)` or `[a, b, c]`: it gets a hidden name, and `opened` the line
    /// `var (a, b) = name;` that goes first in the body. So an argument takes what `var` takes. `None` for a plain name.
    fn pattern_argument(&mut self, at: usize, opened: &mut Vec<Stmt>) -> Result<Option<String>> {
        let next = |symbols: &[&str]| matches!(self.peek_kind(1), TokenKind::Symbol(symbol) if symbols.contains(symbol));
        let starts = match &self.current().kind {
            TokenKind::Symbol("(" | "[") => true,
            TokenKind::Symbol("&") => next(&["["]),
            // `mut` before one plain name is `mut_argument`; here it covers the names of a pattern.
            TokenKind::Name(word) => word == "mut" || next(&["(", "[", "."]),
            TokenKind::FText(_) | TokenKind::AFText(_) => true,
            _ => false,
        };
        if !starts {
            return Ok(None);
        }
        let line = self.line();
        let pat = self.pattern_top(Names::Bind { mutable: false })?;
        let name = format!("{PATTERN_ARG}{at}");
        opened.push(Stmt::LetPat { pat, init: Expr::new(ExprKind::Name(name.clone()), line), otherwise: None, line });
        Ok(Some(name))
    }

    /// The `mut` of `mut n: i32`: the function may change its own `n` (`own_argument`).
    fn mut_argument(&mut self) -> bool {
        let plain = matches!(self.peek_kind(1), TokenKind::Name(_)) && !matches!(self.peek_kind(2), TokenKind::Symbol("(" | "[" | "."));
        self.at_word("mut") && plain && self.accept_word("mut")
    }

    /// Two arguments cannot have one name, also when one is inside a pattern: the second would hide the first.
    fn argument_names(opened: &[Stmt], plain: impl Iterator<Item = String>) -> Result<()> {
        let mut taken: std::collections::HashSet<String> = plain.collect();
        for stmt in opened {
            let Stmt::LetPat { pat, line, .. } = stmt else { continue };
            let mut names = Vec::new();
            pat.names(&mut names);
            // A name twice in one pattern is found where every pattern is checked.
            names.sort();
            names.dedup();
            if let Some(name) = names.into_iter().find(|name| !taken.insert(name.clone())) {
                return Err(Error::new(*line, "name-taken", format!("two arguments have the name `{name}`")));
            }
        }
        Ok(())
    }

    /// `f"move {var count: i32} from {var spot}"` as a pattern (section 7, "Patterns for text").
    fn fstring_pattern(&mut self, tokens: Vec<FToken>, line: usize, names: Names, ascii: bool) -> Result<Pattern> {
        let mut texts = vec![String::new()];
        let mut parts = Vec::new();
        for token in tokens {
            match token {
                FToken::Text(text) => texts.last_mut().expect("there is always a text").push_str(&text),
                FToken::Code(code, format) => {
                    // Names work as in every pattern (spec issue 33): `var` makes a new one, and a plain name
                    // in a `match` must exist. After `var`, `if var` and `while var` every name is new.
                    let kinds: Vec<&TokenKind> = code.iter().map(|token| &token.kind).collect();
                    let (name, compare) = match (kinds.as_slice(), names) {
                        ([TokenKind::Name(var), TokenKind::Name(_), TokenKind::End], Names::Bind { .. }) if var == "var" => {
                            let message = "a name here already binds, `var` is not needed inside a pattern after `var`, `if var` or `while var`";
                            return Err(Error::new(line, "already-var", message));
                        }
                        ([TokenKind::Name(var), TokenKind::Name(name), TokenKind::End], Names::Same) if var == "var" => (name.clone(), false),
                        ([TokenKind::Name(name), TokenKind::End], Names::Bind { .. }) => (name.clone(), false),
                        ([TokenKind::Name(name), TokenKind::End], Names::Same) => (name.clone(), true),
                        _ => {
                            let message = "a part of a text pattern is `{var name}`, `{var name: type}` or `{name}`";
                            return Err(Error::new(line, "bad-pattern", message));
                        }
                    };
                    if KEYWORDS.contains(&name.as_str()) {
                        return Err(Error::syntax(line, format!("`{name}` is a C* keyword and cannot be a name")));
                    }
                    // In a pattern, `:` gives a type and not a format.
                    let ty = format.map(|text| text.trim().to_string());
                    if compare && ty.is_some() {
                        return Err(Error::new(line, "bad-pattern", "a part that compares with a variable has no type"));
                    }
                    if texts.last().is_some_and(|text| text.is_empty()) && !parts.is_empty() {
                        let message = "two parts with nothing between them: nobody can tell where to cut";
                        return Err(Error::new(line, "bad-pattern", message));
                    }
                    parts.push(FPatPart { name, ty, compare });
                    texts.push(String::new());
                }
            }
        }
        Ok(Pattern { kind: PatKind::FStr { texts, parts, ascii }, line, ty: Ty::Prim(Prim::Void) })
    }

    fn pattern_literal(&mut self) -> Result<Expr> {
        let line = self.line();
        if self.accept("-") {
            let TokenKind::Number(text) = self.current().kind.clone() else {
                return Err(self.unexpected("a number"));
            };
            self.advance();
            return self.number(&format!("-{text}"), line);
        }
        self.primary()
    }

    /// `break`, `break(2)`, `continue` and `continue(2)`.
    fn jump(&mut self, word: &str, line: usize) -> Result<Expr> {
        self.advance();
        let mut depth = 1;
        if self.at("(") {
            let counted = match (self.peek_kind(1), self.peek_kind(2)) {
                (TokenKind::Number(text), TokenKind::Symbol(")")) => text.parse::<usize>().ok(),
                _ => None,
            };
            let Some(count) = counted else {
                return Err(Error::syntax(line, format!("`{word}(n)` needs a whole number, such as `{word}(2)`")));
            };
            depth = count;
            self.advance();
            self.advance();
            self.advance();
        } else if word == "break" && !(self.at(";") || self.at("}") || self.at(")") || self.at(",")) {
            if self.current().kind != TokenKind::End {
                return Err(Error::new(line, "loop-has-no-value", "a loop has no value, so `break` carries nothing"));
            }
        }
        if depth == 0 || depth > self.loops.len() {
            let message = if self.loops.is_empty() {
                format!("`{word}` is outside of a loop")
            } else {
                format!("`{word}({depth})` needs {depth} loops around it, but there are {}", self.loops.len())
            };
            return Err(Error::new(line, "no-such-loop", message));
        }
        let target = self.loops[self.loops.len() - depth];
        let kind = if word == "break" { ExprKind::Break { target } } else { ExprKind::Continue { target } };
        Ok(Expr::new(kind, line))
    }
}
