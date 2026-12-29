//! Which text of `std` a program needs (the files in `src/std` and `src/ds`). It is put after the program, and only what the program
//! names, so no line of the program moves, and a program that never writes `Heap` pays nothing. What the program names is read from
//! its tokens. Std text has a scope of its own (`own.rs`), so a program may have a `Heap` too.

use std::collections::HashSet;

use crate::error::Result;
use crate::lexer::{self, FToken, Token, TokenKind};
use crate::own;

/// The parts that are global names (no `import`): the names that load a part, and its text. A name with a dot in it
/// (`group.by_key`) loads the part only where the program writes those words together.
const PARTS: &[(&[&str], &str)] = &[(&["Heap"], include_str!("std/heap.cst")), (&["HTable", "Set", "Map", "counts", "group.by_key"], include_str!("std/htable.cst")), (&["List", "Pool", "Spot"], include_str!("std/list.cst")), (&["BTree", "SortedBag"], include_str!("std/btree.cst")), (&["SortedBag"], include_str!("std/bag.cst")), (&["SortedMap", "SortedSet"], include_str!("std/sorted.cst")), (&["Deque"], include_str!("std/deque.cst")), (&["Grid"], include_str!("std/grid.cst")), (&["Regex", "RegexMatch", "CRegex"], include_str!("std/regex.cst")), (&["combinations", "permutations", "pairs"], include_str!("std/combos.cst")), (&["scan"], include_str!("std/scan.cst")), (&["pick"], include_str!("std/pick.cst")), (&["memo"], include_str!("std/memo.cst")), (&["or_closest"], include_str!("std/closest.cst"))];

/// The contest structures of `std.ds` (docs/ds_plan.md). Every one is a `pub class` that goes into `cat std.ds`.
const STRUCTURES: &[(&str, &str)] = &[
    ("UnionFind", include_str!("ds/union_find.cst")),
    ("SparseTable", include_str!("ds/sparse_table.cst")),
    ("SegTree", include_str!("ds/seg_tree.cst")),
    ("Fenwick", include_str!("ds/fenwick.cst")),
];

/// The parts with an `import`: `cat std.ds` and the files below, in the order in which they are loaded.
pub const TEXT_PARTS: &[&str] = &["ds", "files", "iter", "math", "process", "random", "thread", "time"];

const IMPORTED: &[(&str, &str)] = &[
    ("time", include_str!("std/time.cst")),
    ("files", include_str!("std/files.cst")),
    ("thread", include_str!("std/thread.cst")),
    ("process", include_str!("std/process.cst")),
    ("iter", include_str!("std/iter.cst")),
    ("math", include_str!("std/math.cst")),
    ("random", include_str!("std/random.cst")),
];

/// The signatures of the methods of the built-in types: every program gets them (docs/core_sig_plan.md, C3b).
const ALWAYS: &[&str] = &[include_str!("std/core_blocks.cst"), include_str!("std/core_text.cst"), CORE];
const CORE: &str = include_str!("std/core.cst");
/// The library traits that Rust supplies, one per line (docs/native_traits_plan.md).
const TRAITS: &str = include_str!("std/core_traits.cst");
/// Files in blocks (`Library::add_blocks`).
const IO: &str = include_str!("std/io.cst");
const READ: &str = include_str!("std/read.cst");
const VALUES: &str = include_str!("std/core_values.cst");
const TEXT_TRAITS: &str = include_str!("std/traits.cst");
const ALGEBRA: &str = include_str!("std/algebra.cst");
/// Only for a program that writes a `#[...]`.
const LABELS: &str = include_str!("std/labels.cst");

/// Parts for std only: a user program does not see them (spec issue 118) unless `--allow-native` is given.
const INTERNAL: &[&str] = &["HTable", "CRegex", "CCombos", "CPerms", "CScan", "CPick", "CMemo"];

pub fn is_text(part: &str) -> bool {
    TEXT_PARTS.contains(&part)
}

/// The part of std, with an `import`, that has a function of this name: `math` for `sqrt`.
pub fn part_with(name: &str) -> Option<&'static str> {
    IMPORTED.iter().find(|(part, text)| {
        let tokens = std_tokens(text);
        // `pub cat std.math {`: the functions of that `cat` itself.
        let mut depth = 0usize;
        let mut inside = false;
        tokens.iter().enumerate().any(|(at, token)| {
            let next = |step: usize| tokens.get(at + step).map(|token| &token.kind);
            match &token.kind {
                TokenKind::Symbol("{") => depth += 1,
                TokenKind::Symbol("}") => {
                    depth = depth.saturating_sub(1);
                    inside &= depth > 0;
                }
                TokenKind::Name(word) if word == "cat" && depth == 0 => inside = matches!(next(3), Some(TokenKind::Name(owner)) if owner == part),
                TokenKind::Name(word) if word == "fn" && depth == 1 && inside => return matches!(next(1), Some(TokenKind::Name(found)) if bare(found) == name),
                _ => {}
            }
            false
        })
    }).map(|(part, _)| *part)
}

/// The names in some tokens.
#[derive(Default)]
struct Words {
    /// Each name, without its `?`, `!` or `~`.
    all: HashSet<String>,
    /// The names that stand alone: not after a dot, and not where a function is declared.
    alone: HashSet<String>,
    /// Two names with a dot between them: `group.by_key`.
    pairs: HashSet<String>,
    /// The operators that are declared: `+` of `fn +`.
    operators: HashSet<&'static str>,
}

fn bare(name: &str) -> &str {
    name.trim_end_matches(['?', '!', '~'])
}

impl Words {
    fn of(tokens: &[Token]) -> Words {
        let mut words = Words::default();
        words.add(tokens);
        words
    }

    fn add(&mut self, tokens: &[Token]) {
        for (at, token) in tokens.iter().enumerate() {
            let before = at.checked_sub(1).map(|before| &tokens[before].kind);
            let after_fn = matches!(before, Some(TokenKind::Name(word)) if word == "fn");
            match &token.kind {
                TokenKind::Name(name) => {
                    let name = bare(name);
                    self.all.insert(name.to_string());
                    if matches!(before, Some(TokenKind::Symbol("."))) {
                        if let Some(TokenKind::Name(owner)) = at.checked_sub(2).map(|owner| &tokens[owner].kind) {
                            self.pairs.insert(format!("{}.{name}", bare(owner)));
                        }
                    } else if !after_fn {
                        self.alone.insert(name.to_string());
                    }
                }
                // `IoError | NotANumber`: the words `|IoError` and `|NotANumber`, for what a joined error asks for.
                TokenKind::Symbol("|") => {
                    let name = |token: &Token| if let TokenKind::Name(name) = &token.kind { Some(bare(name).to_string()) } else { None };
                    // The last name of `std.files.IoError`.
                    let path = tokens[at + 1..].iter().take_while(|token| matches!(token.kind, TokenKind::Name(_) | TokenKind::Symbol("."))).filter_map(name).last();
                    self.all.extend(before.and_then(|_| name(&tokens[at - 1])).into_iter().chain(path).map(|name| format!("|{name}")));
                }
                TokenKind::Symbol(symbol) if after_fn => {
                    self.operators.insert(symbol);
                }
                TokenKind::FText(parts) | TokenKind::AFText(parts) => {
                    for part in parts {
                        if let FToken::Code(tokens, _) = part {
                            self.add(tokens);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn join(&mut self, other: &Words) {
        self.all.extend(other.all.iter().cloned());
        self.alone.extend(other.alone.iter().cloned());
        self.pairs.extend(other.pairs.iter().cloned());
        self.operators.extend(&other.operators);
    }

    fn has(&self, name: &str) -> bool {
        if name.contains('.') { self.pairs.contains(name) } else { self.all.contains(name) }
    }
}

/// The types that a text declares, also inside a `cat`.
fn types_of(tokens: &[Token]) -> impl Iterator<Item = String> + '_ {
    tokens.windows(2).filter_map(|pair| match (&pair[0].kind, &pair[1].kind) {
        (TokenKind::Name(word), TokenKind::Name(name)) if matches!(word.as_str(), "trait" | "class" | "struct" | "union" | "enum" | "syn") => Some(bare(name).to_string()),
        _ => None,
    })
}

/// What a text declares at its top: the names, and is each one a function (or a `cat`)?
fn declared(tokens: &[Token]) -> Vec<(String, bool)> {
    let mut names: Vec<(String, bool)> = Vec::new();
    let mut depth = 0usize;
    for (at, token) in tokens.iter().enumerate() {
        match &token.kind {
            TokenKind::Symbol("{") => depth += 1,
            TokenKind::Symbol("}") => depth = depth.saturating_sub(1),
            TokenKind::Name(word) if depth == 0 => {
                let function = match word.as_str() {
                    "trait" | "class" | "struct" | "union" | "enum" | "syn" => false,
                    "fn" | "label" => true,
                    _ => continue,
                };
                if let Some(TokenKind::Name(name)) = tokens.get(at + 1).map(|next| &next.kind) {
                    let name = (bare(name).to_string(), function);
                    if !names.contains(&name) {
                        names.push(name);
                    }
                }
            }
            _ => {}
        }
    }
    names
}

/// The functions that a text declares at its top, with the `?` that belongs to the name: `prime?`.
fn functions_of(tokens: &[Token]) -> impl Iterator<Item = String> + '_ {
    let names: HashSet<String> = declared(tokens).into_iter().filter(|(_, function)| *function).map(|(name, _)| name).collect();
    tokens.windows(2).filter_map(move |pair| match (&pair[0].kind, &pair[1].kind) {
        (TokenKind::Name(word), TokenKind::Name(name)) if matches!(word.as_str(), "fn" | "label") && names.contains(bare(name)) => Some(name.trim_end_matches('!').to_string()),
        _ => None,
    })
}

/// One block of a file in blocks.
struct Block {
    text: String,
    words: Words,
    names: Vec<(String, bool)>,
    /// The line `// on request`: a word alone does not load it.
    asked: bool,
    /// The line `// also named: a, b`: these words load it too.
    also: Vec<String>,
    /// The line `// with: IoError`: only beside this type of std. A program that does not load it must not get the block.
    with: Option<String>,
}

/// The text of std that is loaded so far, and the words that load more.
struct Library<'a> {
    text: String,
    words: Words,
    program: &'a [Token],
    /// With `--allow-native` the file may declare what std declares, and then the block of std is left out.
    own: HashSet<String>,
    /// The functions of std whose names the program has at its top. It means its own by them.
    shared: HashSet<String>,
}

fn std_tokens(text: &str) -> Vec<Token> {
    lexer::lex_own_at(text, crate::mode::user_lines().saturating_add(1)).expect("std text is right")
}

impl Library<'_> {
    fn add(&mut self, text: &str) {
        self.text.push('\n');
        self.text.push_str(text);
        self.words.join(&Words::of(&std_tokens(text)));
    }

    /// Does the program `import std.part`? The path may go on after it, or in braces.
    fn imports(&self, part: &str) -> bool {
        let tokens = self.program;
        let name = |at: usize, wanted: &str| matches!(tokens.get(at).map(|token| &token.kind), Some(TokenKind::Name(name)) if name == wanted);
        let dot = |at: usize| matches!(tokens.get(at).map(|token| &token.kind), Some(TokenKind::Symbol(".")));
        (0..tokens.len()).filter(|at| name(*at, "import") && name(at + 1, "std") && dot(at + 2)).any(|at| {
            if name(at + 3, part) {
                return true;
            }
            // `import std.{math.sqrt, random.*};`
            matches!(tokens.get(at + 3).map(|token| &token.kind), Some(TokenKind::Symbol("{")))
                && (at + 4..tokens.len()).take_while(|next| !matches!(tokens[*next].kind, TokenKind::Symbol(";") | TokenKind::End)).any(|next| name(next, part) && !dot(next - 1))
        })
    }

    /// A file of std text in blocks, with an empty line between two blocks. A block is loaded when the program, a block that is
    /// loaded already, or `wanted` names something that the block declares.
    fn add_blocks(&mut self, text: &str, wanted: &[&str]) {
        let mut blocks: Vec<Block> = text
            .replace("\r\n", "\n")
            .split("\n\n")
            .map(|block| {
                let asked = block.lines().any(|line| line.trim() == "// on request");
                let also = block.lines().filter_map(|line| line.trim().strip_prefix("// also named:")).flat_map(|names| names.split(',')).map(|name| name.trim().trim_end_matches(':').to_string()).collect();
                let with = block.lines().find_map(|line| line.trim().strip_prefix("// with:")).map(|name| name.trim().to_string());
                let tokens = std_tokens(block);
                let mut words = Words::of(&tokens);
                // `// needs: Mul`: a word that the block does not write.
                words.all.extend(block.lines().filter_map(|line| line.trim().strip_prefix("// needs:")).map(|name| name.trim().to_string()));
                let text = block.lines().filter(|line| !line.trim_start().starts_with("//")).collect::<Vec<_>>().join("\n");
                Block { text, words, names: declared(&tokens), asked, also, with }
            })
            .filter(|block| !block.text.trim().is_empty() && !block.names.iter().any(|(name, _)| self.own.contains(name)))
            .collect();
        // What a `with` line asks for is loaded before this file.
        if blocks.iter().any(|block| block.with.is_some()) {
            let types: HashSet<String> = types_of(&std_tokens(&self.text)).collect();
            blocks.retain(|block| block.with.as_ref().is_none_or(|name| types.contains(name)));
        }
        let mut any = false;
        loop {
            let mut grew = false;
            // The words of this round load the next one, so the order of the text does not depend on what loads what.
            let mut found = Words::default();
            let power = self.power_wanted();
            for at in 0..blocks.len() {
                let block = &mut blocks[at];
                let words = &self.words;
                let named = block.names.iter().any(|(name, function)| wanted.contains(&name.as_str()) || power && name == "power" || !block.asked && if *function { words.alone.contains(name) } else { words.all.contains(name) })
                    || block.also.iter().any(|name| words.all.contains(name));
                if block.text.is_empty() || !named {
                    continue;
                }
                self.text.push('\n');
                self.text.push_str(&std::mem::take(&mut block.text));
                found.join(&block.words);
                grew = true;
            }
            if !grew {
                break;
            }
            self.words.join(&found);
            any = true;
        }
        if any {
            self.text.push('\n');
        }
    }

    fn add_parts(&mut self) {
        let mut added = vec![false; PARTS.len()];
        // A part can name another one, so go on until nothing new is loaded.
        while let Some(at) = (0..PARTS.len()).find(|at| {
            let names = PARTS[*at].0;
            let mut named = names.iter().filter(|name| self.words.has(name)).peekable();
            // Only the names that the program writes count: `Map` loads the part, a bare `HTable` does not.
            !added[*at] && named.peek().is_some() && (crate::mode::dev_native() || !named.all(|name| INTERNAL.contains(name))) && !names.iter().any(|name| self.own.contains(*name))
        }) {
            self.add(PARTS[at].1);
            added[at] = true;
        }
    }

    /// `x.power(n)` on a class that has `*` and `one()`, of the program or of std: `Mod<n>` names `One` only when its block is loaded, so
    /// each round asks again. A number has its own `power`, in the lines that every program gets.
    fn power_wanted(&self) -> bool {
        let words = &self.words.all;
        let mul_group = ["Mul", "One", "MulMonoid", "Semiring", "Ring", "Domain", "Field", "MulGroup"];
        !self.shared.contains("power") && words.contains("power") && mul_group.iter().any(|name| words.contains(*name))
    }

    /// The requests of the algebra part that a word alone cannot make.
    fn algebra_wanted(&self) -> Vec<&'static str> {
        let words = &self.words;
        let mut wanted = Vec::new();
        // `xs.sum()` on a class with `fn +` and `zero()`, `xs.product()` with `fn *` and `one()`: the traits come by themselves.
        if words.all.contains("sum") && words.operators.contains("+") {
            wanted.extend(["Add", "Zero"]);
        }
        if words.all.contains("product") && words.operators.contains("*") {
            wanted.extend(["Mul", "One"]);
        }
        // `xs.sum.prefix()`: the sums of the first 0, 1, 2 ... items.
        if words.pairs.contains("sum.prefix") {
            wanted.push("sum_prefix");
        }
        wanted
    }
}

/// The std text that this program needs, as tokens that go after the ones of the program. The types of the program that std has
/// too are marked in `program` (`own.rs`).
pub fn load(program: &mut [Token]) -> Result<Vec<Token>> {
    let mut names = own::Names::of(program);
    crate::files::set_top(names.top());
    let mut library = Library { text: String::new(), words: Words::default(), program: &[], own: HashSet::new(), shared: HashSet::new() };
    if crate::mode::dev_native() {
        library.own = names.top();
    } else {
        // Every word of std text, and its functions and `cat`s at the top.
        let mut said = HashSet::new();
        let mut functions = HashSet::new();
        let texts = PARTS.iter().map(|(_, text)| *text).chain(IMPORTED.iter().chain(STRUCTURES).map(|(_, text)| *text)).chain(ALWAYS.iter().copied()).chain([TRAITS, IO, READ, VALUES, TEXT_TRAITS, ALGEBRA, LABELS]);
        for text in texts {
            let tokens = std_tokens(text);
            names.std_types.extend(types_of(&tokens));
            said.extend(Words::of(&tokens).all);
            functions.extend(functions_of(&tokens));
        }
        library.shared = names.mark(program, &said, &functions);
    }
    library.words = Words::of(program);
    // A function of the program is meant by its name, so that name loads nothing.
    let shared = library.shared.clone();
    // A library can mean the one of std all the same.
    library.words.alone.retain(|name| !shared.contains(name) || crate::files::libraries());
    library.program = program;
    if library.imports("ds") {
        let texts: Vec<&str> = STRUCTURES.iter().filter(|(name, _)| library.words.all.contains(*name) || library.words.all.contains(&own::key(name))).map(|(_, text)| *text).collect();
        library.add(&format!("pub cat std.ds {{\n{}}}\n", texts.concat()));
    }
    library.add_parts();
    // `std.files` gives a `SystemTime`, and `next.within` of `std.thread` takes a `Duration`, so these two load the time classes too.
    let (files, thread, process) = (library.imports("files"), library.imports("thread"), library.imports("process"));
    for (part, text) in IMPORTED {
        if library.imports(part) || *part == "time" && (files || thread) {
            library.add(text);
        }
    }
    for text in ALWAYS {
        if *text != CORE {
            library.add(text);
        }
    }
    // The numbers have a `power` in every program, so that word there asks for nothing.
    let asked = library.words.all.contains("power");
    library.add(CORE);
    for line in TRAITS.lines().filter(|line| line.starts_with("pub native trait ")) {
        if !declared(&std_tokens(line)).iter().any(|(name, _)| library.own.contains(name)) {
            library.add(line);
        }
    }
    // The error that these two parts share.
    if files || process {
        library.add_blocks(IO, &["IoError"]);
    }
    // Reading. The line for a `File` needs `std.files`.
    let read: String = READ.lines().filter(|line| files || !line.contains("std.files.")).map(|line| format!("{line}\n")).collect();
    library.add_blocks(&read, &[]);
    library.add_blocks(VALUES, &[]);
    library.add_blocks(TEXT_TRAITS, &[]);
    let labels = library.program.windows(2).any(|pair| matches!((&pair[0].kind, &pair[1].kind), (TokenKind::Symbol("#"), TokenKind::Symbol("["))));
    if labels {
        library.add(LABELS);
    }
    if !asked {
        library.words.all.remove("power");
    }
    let wanted = library.algebra_wanted();
    library.add_blocks(ALGEBRA, &wanted);
    let mut tokens = lexer::lex_at(&library.text, crate::mode::user_lines().saturating_add(1))?;
    own::mark_std(&mut tokens, &shared);
    Ok(tokens)
}
