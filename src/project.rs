//! A project: a folder with a `cstar.toml` and all the `.cst` files below it, and the libraries that it lists
//! (docs/libraries_plan.md, L1 to L3).
//!
//! A library writes one outer `cat`. Two libraries can write the same one, so here it gets the number of its library (`files::LIB`), and
//! the table of `files.rs` says what each part of the project calls it.

use std::path::{Component, Path, PathBuf};

use crate::download;
use crate::error::Error;
use crate::files;
use crate::lexer::{self, Token, TokenKind};

pub const MANIFEST: &str = "cstar.toml";

/// A file: its path from the folder of the project, with `/`, and its text.
struct Source {
    name: String,
    folder: PathBuf,
    text: String,
}

/// A line of `[dependencies]`.
struct Dependency {
    name: String,
    from: From,
    line: usize,
}

/// Where the files of a library are.
enum From {
    /// In a folder, seen from this package.
    Path(String),
    Git { address: String, commit: String },
}

/// The download that a package is in: its folder as the system knows it, and how its files are shown, with a `/` at the end.
#[derive(Clone)]
struct Download {
    real: PathBuf,
    front: String,
}

/// The program (the first one), or a library.
struct Package {
    /// The folder as the system knows it, so two ways to write it are one library.
    real: PathBuf,
    /// The first one is `cstar.toml`.
    sources: Vec<Source>,
    /// What it calls its libraries, their numbers, and the lines that say so.
    links: Vec<(String, usize, usize)>,
    /// What tells it from another library with the same name: `json@60f100fb` or `libs/json`.
    label: String,
}

/// An error in a file of a package, at a line of that file.
type Placed = (usize, Error);

/// The folder of the project that `from` is in: the nearest one with a `cstar.toml`, going up.
pub fn around(from: &Path) -> Option<PathBuf> {
    from.ancestors().find(|folder| folder.join(MANIFEST).is_file()).map(Path::to_path_buf)
}

/// The tokens of the project and its libraries, one file after the other, with one `End` at the end of all. `Err` with text: there is no
/// project to read.
pub fn tokens(folder: &str) -> Result<Result<Vec<Token>, Vec<Error>>, String> {
    tokens_with(folder, None)
}

/// The same, with another text for the `cstar.toml` of the program.
fn tokens_with(folder: &str, manifest: Option<String>) -> Result<Result<Vec<Token>, Vec<Error>>, String> {
    let folder = Path::new(folder);
    if !folder.join(MANIFEST).is_file() {
        return Err(format!("{} has no `{MANIFEST}`, so it is not a project", folder.display()));
    }
    let (mut packages, mut placed) = (Vec::new(), Vec::new());
    load(folder, "", None, manifest, &mut packages, &mut Vec::new(), &mut placed)?;
    // Each file gets its lines. One more, so the end of a file is never a line of the next one.
    let mut start = 1;
    let mut starts = Vec::new();
    for package in &packages {
        let mut own = Vec::new();
        for source in &package.sources {
            own.push(start);
            start += source.text.lines().count() + 1;
        }
        starts.push(own);
    }
    crate::mode::set_user_lines(start - 1);
    let table = |(at, package): (usize, &Package)| -> Vec<(String, PathBuf, usize, usize)> { package.sources.iter().zip(&starts[at]).map(|(source, start)| (source.name.clone(), source.folder.clone(), *start, at)).collect() };
    files::set(packages.iter().enumerate().flat_map(table).collect());
    let mut errors: Vec<Error> = placed.into_iter().map(|(package, error)| Error { line: starts[package][0] + error.line - 1, ..error }).collect();
    // The files of each package, as tokens.
    let mut read: Vec<Vec<Vec<Token>>> = Vec::new();
    let mut unread = false;
    for (package, starts) in packages.iter().zip(&starts) {
        let mut own = Vec::new();
        for (source, start) in package.sources.iter().zip(starts).skip(1) {
            match lexer::lex_at(source.text.strip_prefix('\u{feff}').unwrap_or(&source.text), *start) {
                Ok(mut found) => {
                    found.pop();
                    own.push(found);
                }
                Err(error) => {
                    errors.push(error);
                    unread = true;
                }
            }
        }
        read.push(own);
    }
    if unread {
        return Ok(Err(errors));
    }
    // The line of the first one that asks for each library.
    let asked = |library: usize| packages.iter().enumerate().find_map(|(at, package)| package.links.iter().find(|link| link.1 == library).map(|link| (link.0.clone(), starts[at][0] + link.2 - 1))).expect("a library is asked for");
    let mut outer = vec![String::new()];
    for (number, files) in read.iter_mut().enumerate().skip(1) {
        match outer_cat(files, number) {
            Ok(name) => outer.push(name),
            Err(more) => {
                errors.extend(more.into_iter().map(|error| if error.line == 0 { Error { line: asked(number).1, ..error } } else { error }));
                outer.push(String::new());
            }
        }
    }
    for (at, package) in packages.iter().enumerate() {
        for (name, _, line) in &package.links {
            let line = starts[at][0] + line - 1;
            if at > 0 && *name == outer[at] {
                errors.push(Error::new(line, "name-taken", format!("this library writes `cat {name}`, so it needs another name for the library that it uses")));
            }
            for file in read[at].iter().filter(|_| at == 0) {
                if let Some(taken) = declared(file).into_iter().find(|(found, _)| found == name) {
                    errors.push(Error::new(taken.1, "name-taken", format!("`{name}` is a library in the `{MANIFEST}`, so nothing else can have that name at the top")));
                }
            }
        }
    }
    if !errors.is_empty() {
        return Ok(Err(errors));
    }
    let links = packages.iter().map(|package| package.links.iter().map(|(name, library, _)| (name.clone(), *library)).collect()).collect();
    files::set_packages(outer, links, packages.iter().map(|package| package.label.clone()).collect());
    let mut all: Vec<Token> = read.into_iter().flatten().flatten().collect();
    all.push(Token { kind: TokenKind::End, line: start - 1 });
    Ok(Ok(all))
}

/// Reads a package and the libraries that it lists. Gives its number. `open` are the ones that ask for it. `inside` is the download that it is
/// in, and `manifest` is another text for its `cstar.toml`.
fn load(folder: &Path, front: &str, inside: Option<&Download>, manifest: Option<String>, packages: &mut Vec<Package>, open: &mut Vec<usize>, errors: &mut Vec<Placed>) -> Result<usize, String> {
    let number = packages.len();
    let real = std::fs::canonicalize(folder).map_err(|error| format!("cannot read the folder {}: {error}", folder.display()))?;
    let mut sources = read(folder, front)?;
    if let Some(text) = manifest {
        sources[0].text = text;
    }
    let (dependencies, wrong) = check(&sources[0].text, inside.is_some());
    errors.extend(wrong.into_iter().map(|error| (number, error)));
    packages.push(Package { real, sources, links: Vec::new(), label: front.trim_end_matches('/').to_string() });
    open.push(number);
    for dependency in dependencies {
        let mut wrong = |message: String| errors.push((number, Error::new(dependency.line, "project", message)));
        let (below, shown, download) = match &dependency.from {
            From::Path(path) => {
                let shown = joined(front, path);
                let outside = || format!("this library is a download, so a `path` in it cannot leave that download, and `{path}` does");
                if inside.is_some_and(|inside| files::leaves(front.strip_prefix(&inside.front).map_or(0, |below| below.matches('/').count()), path)) {
                    wrong(outside());
                    continue;
                }
                let below = folder.join(path);
                if !below.is_dir() {
                    wrong(format!("there is no folder `{path}` next to this `{MANIFEST}`"));
                    continue;
                }
                if inside.is_some_and(|inside| !std::fs::canonicalize(&below).is_ok_and(|real| real.starts_with(&inside.real))) {
                    wrong(outside());
                    continue;
                }
                if !below.join(MANIFEST).is_file() {
                    wrong(format!("the folder `{path}` has no `{MANIFEST}`, so it is not a library"));
                    continue;
                }
                (below, shown, inside.cloned())
            }
            From::Git { address, commit } => {
                let below = match download::folder(&dependency.name, address, commit) {
                    Ok(below) => below,
                    Err(message) => {
                        wrong(message);
                        continue;
                    }
                };
                if !below.join(MANIFEST).is_file() {
                    wrong(format!("this commit has no `{MANIFEST}` at the top of its repository, so it is not a library"));
                    continue;
                }
                let shown = format!("{}@{}/", dependency.name, download::short(commit));
                let real = std::fs::canonicalize(&below).map_err(|error| format!("cannot read the folder {}: {error}", below.display()))?;
                (below, shown.clone(), Some(Download { real, front: shown }))
            }
        };
        let real = std::fs::canonicalize(&below).map_err(|error| format!("cannot read the folder {}: {error}", below.display()))?;
        let library = match packages.iter().position(|package| package.real == real) {
            Some(known) if open.contains(&known) => {
                wrong(format!("`{}` uses this library, or is this library, so they would need each other in a circle", dependency.name));
                continue;
            }
            Some(known) => known,
            None => load(&below, &shown, download.as_ref(), None, packages, open, errors)?,
        };
        packages[number].links.push((dependency.name, library, dependency.line));
    }
    open.pop();
    Ok(number)
}

/// The path of a library from the folder of the project, with a `/` at its end: `libs/a/` and `../b` give `libs/b/`.
fn joined(front: &str, path: &str) -> String {
    if Path::new(path).is_absolute() {
        return format!("{}/", path.replace('\\', "/").trim_end_matches('/'));
    }
    let mut parts: Vec<String> = front.split('/').filter(|part| !part.is_empty()).map(str::to_string).collect();
    let root = front.starts_with('/');
    for part in Path::new(path).components() {
        match part {
            Component::ParentDir if parts.last().is_some_and(|last| last != "..") => {
                parts.pop();
            }
            Component::CurDir => {}
            part => parts.push(part.as_os_str().to_string_lossy().into_owned()),
        }
    }
    format!("{}{}", if root { "/" } else { "" }, parts.iter().map(|part| format!("{part}/")).collect::<String>())
}

/// The files of a package. The first one is `cstar.toml`, so a mistake in it has a place as any other. The error is one line of text.
fn read(folder: &Path, front: &str) -> Result<Vec<Source>, String> {
    let mut paths = Vec::new();
    find(folder, "", &mut paths)?;
    // The same order on every system.
    paths.sort();
    paths.insert(0, MANIFEST.to_string());
    paths
        .into_iter()
        .map(|name| {
            let path = folder.join(&name);
            let text = std::fs::read_to_string(&path).map_err(|error| format!("cannot read {}: {error}", path.display()))?;
            Ok(Source { folder: path.parent().unwrap_or(folder).to_path_buf(), name: format!("{front}{name}"), text })
        })
        .collect()
}

/// The `.cst` files of a folder and of the folders in it. Not the ones of another project, of `target`, or of a name with a dot in front.
/// A link to a folder is not followed, so no circle is possible.
fn find(folder: &Path, front: &str, paths: &mut Vec<String>) -> Result<(), String> {
    let wrong = |error: std::io::Error| format!("cannot read the folder {}: {error}", folder.display());
    for entry in std::fs::read_dir(folder).map_err(wrong)? {
        let entry = entry.map_err(wrong)?;
        let name = entry.file_name().to_string_lossy().into_owned();
        if name.starts_with('.') {
            continue;
        }
        let path = format!("{front}{name}");
        if entry.file_type().map_err(wrong)?.is_dir() {
            if name != "target" && !entry.path().join(MANIFEST).is_file() {
                find(&entry.path(), &format!("{path}/"), paths)?;
            }
        } else if name.ends_with(".cst") && entry.path().is_file() {
            paths.push(path);
        }
    }
    Ok(())
}

// -- The code of a library -----------------------------------------------------------------------

fn word(token: Option<&Token>) -> Option<&str> {
    match token.map(|token| &token.kind) {
        Some(TokenKind::Name(name)) => Some(name),
        _ => None,
    }
}

fn symbol(token: Option<&Token>, wanted: &str) -> bool {
    matches!(token.map(|token| &token.kind), Some(TokenKind::Symbol(found)) if *found == wanted)
}

/// The place after an item that starts at `at`: after its `;`, or after the `}` of its body.
fn after_item(tokens: &[Token], mut at: usize) -> usize {
    let mut depth = 0i32;
    while at < tokens.len() {
        match tokens[at].kind {
            TokenKind::Symbol("{" | "(" | "[") => depth += 1,
            TokenKind::Symbol("}" | ")" | "]") => depth -= 1,
            _ => {}
        }
        at += 1;
        if depth <= 0 && (symbol(tokens.get(at - 1), ";") || symbol(tokens.get(at - 1), "}")) {
            break;
        }
    }
    at
}

/// The start of each item at the top of a file, without its labels and its `pub`. After `cat game;` nothing is at the top.
fn top_items(tokens: &[Token]) -> Vec<usize> {
    let (mut items, mut at) = (Vec::new(), 0);
    while at < tokens.len() {
        while symbol(tokens.get(at), "#") {
            while at < tokens.len() && !symbol(tokens.get(at), "]") {
                at += 1;
            }
            at += 1;
        }
        if word(tokens.get(at)) == Some("pub") {
            at += 1;
        }
        // `pub;`, `pub { .. }` and `#[slow];` hold no name of their own. What is in the `{ }` is at the top too.
        if symbol(tokens.get(at), ";") || symbol(tokens.get(at), "{") || symbol(tokens.get(at), "}") {
            at += 1;
            continue;
        }
        if at >= tokens.len() {
            break;
        }
        items.push(at);
        let next = after_item(tokens, at);
        if word(tokens.get(at)) == Some("cat") && !tokens[at..next].iter().any(|token| matches!(token.kind, TokenKind::Symbol("{"))) {
            break;
        }
        at = next;
    }
    items
}

/// The names that a file of the program has at the top, with their lines.
fn declared(tokens: &[Token]) -> Vec<(String, usize)> {
    let kinds = ["cat", "fn", "class", "struct", "union", "enum", "trait", "const", "var", "mut", "label"];
    let mut found = Vec::new();
    for start in top_items(tokens) {
        // `import` counts in its file only, and says by itself when a name is taken.
        if word(tokens.get(start)) == Some("import") {
            continue;
        }
        // The words in front of the name: `open class`, `cat fn`, `const fn`.
        let mut at = start;
        while word(tokens.get(at)).is_some() && word(tokens.get(at + 1)).is_some() && !word(tokens.get(at)).is_some_and(|name| kinds.contains(&name)) {
            at += 1;
        }
        let front = at;
        while word(tokens.get(at)).is_some_and(|name| kinds.contains(&name)) {
            at += 1;
        }
        if at > front {
            found.extend(word(tokens.get(at)).map(|name| (name.trim_end_matches('!').to_string(), tokens[at].line)));
        }
        // `syn s = game.sort;`
        if word(tokens.get(start)) == Some("syn") {
            found.extend(word(tokens.get(start + 1)).map(|name| (name.to_string(), tokens[start].line)));
        }
    }
    found
}

/// Checks that all code of a library stands in one outer `cat`, and gives that `cat` the number of the library. An error at line 0 has
/// no code to stand on.
fn outer_cat(files: &mut [Vec<Token>], number: usize) -> Result<String, Vec<Error>> {
    let mut outer: Option<String> = None;
    let mut errors = Vec::new();
    // The tokens with its name: the file and the place.
    let mut heads = Vec::new();
    // Where its own code starts and ends.
    let mut bodies = Vec::new();
    // The code that stands alone waits for the name of the `cat`.
    let mut alone = Vec::new();
    for (index, tokens) in files.iter().enumerate() {
        for at in top_items(tokens) {
            if word(tokens.get(at)) == Some("import") {
                continue;
            }
            if (0..3).any(|more| word(tokens.get(at + more)) == Some("fn") && matches!(word(tokens.get(at + more + 1)), Some("main" | "main!"))) {
                return Err(vec![Error::new(0, "project", "this folder has a `main`, so it is a program, not a library")]);
            }
            let name = word(tokens.get(at + 1)).filter(|name| word(tokens.get(at)) == Some("cat") && !(matches!(*name, "fn" | "var") && word(tokens.get(at + 2)).is_some()));
            match (name, &outer) {
                (Some(name), None) => outer = Some(name.to_string()),
                (Some(name), Some(first)) if name != first => {
                    errors.push(Error::new(tokens[at].line, "project", format!("a library has one outer `cat`, and this one has `cat {first}` already: write `cat {first}.{name}`")));
                    continue;
                }
                (Some(_), Some(_)) => {}
                (None, _) => {
                    // One error is enough for a file.
                    if alone.last().is_none_or(|(before, _)| *before != index) {
                        alone.push((index, tokens[at].line));
                    }
                    continue;
                }
            }
            heads.push((index, at + 1));
            if symbol(tokens.get(at + 2), "{") {
                bodies.push((index, at + 3, after_item(tokens, at)));
            } else if symbol(tokens.get(at + 2), ";") {
                bodies.push((index, at + 3, tokens.len()));
            }
        }
    }
    let Some(outer) = outer else {
        return Err(vec![Error::new(0, "project", "this library has no `cat`: its code starts with a line such as `cat shapes;`")]);
    };
    errors.extend(alone.into_iter().map(|(_, line)| Error::new(line, "project", format!("all code of a library stands in its outer `cat`: write `cat {outer};` at the top of this file"))));
    if !errors.is_empty() {
        return Err(errors);
    }
    // A function with the name of the `cat` is its default member, so it goes with the name. Beside a class of that name it is a constructor.
    let is_type = files.iter().flatten().zip(files.iter().flatten().skip(1)).any(|(kind, name)| matches!(word(Some(kind)), Some("class" | "struct" | "union" | "enum")) && word(Some(name)) == Some(&outer));
    for (index, start, end) in bodies.into_iter().filter(|_| !is_type) {
        let mut depth = 0i32;
        for at in start..end {
            match &files[index][at].kind {
                TokenKind::Symbol("{") => depth += 1,
                TokenKind::Symbol("}") => depth -= 1,
                TokenKind::Name(name) if depth == 0 && name == "fn" && word(files[index].get(at + 1)).is_some_and(|name| name.trim_end_matches('!') == outer) => heads.push((index, at + 1)),
                _ => {}
            }
        }
    }
    for (index, at) in heads {
        if let TokenKind::Name(name) = &mut files[index][at].kind {
            name.insert_str(outer.len(), &format!("{}{number}", files::LIB));
        }
    }
    Ok(outer)
}

// -- cstar.toml ----------------------------------------------------------------------------------

/// `"text"` and what follows it.
fn text_value(value: &str) -> Option<(&str, &str)> {
    value.trim_start().strip_prefix('"')?.split_once('"')
}

/// Is there nothing more on the line than a comment?
fn at_end(rest: &str) -> bool {
    rest.trim().is_empty() || rest.trim().starts_with('#')
}

/// Reads `cstar.toml`. It is a small part of TOML: `key = "text"`, comments, and `key = { path = "text" }` under `[dependencies]`.
/// `far` is true in a library from git.
fn check(text: &str, far: bool) -> (Vec<Dependency>, Vec<Error>) {
    let (mut errors, mut dependencies): (Vec<Error>, Vec<Dependency>) = (Vec::new(), Vec::new());
    let mut named = false;
    let mut below = false;
    for (at, line) in text.strip_prefix('\u{feff}').unwrap_or(text).lines().enumerate() {
        let number = at + 1;
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let mut wrong = |message: String| errors.push(Error::new(number, "project", message));
        if line.starts_with('[') {
            let part = line.split('#').next().unwrap_or("").trim();
            if part != "[dependencies]" {
                wrong(format!("there is no part `{part}` in a `{MANIFEST}`; the only one is `[dependencies]`"));
                // What stands below it belongs to it.
                break;
            }
            if below {
                wrong("`[dependencies]` is written twice".to_string());
            }
            below = true;
            continue;
        }
        let Some((key, value)) = line.split_once('=') else {
            wrong("a line is `key = \"text\"`, such as `name = \"game\"`".to_string());
            continue;
        };
        let key = key.trim();
        if below {
            match dependency(key, value, number, far) {
                Ok(found) if dependencies.iter().any(|other| other.name == found.name) => wrong(format!("`{key}` is written twice")),
                Ok(found) => dependencies.push(found),
                Err(error) => errors.push(error),
            }
            continue;
        }
        if key != "name" {
            wrong(format!("there is no key `{key}` here in a `{MANIFEST}`; the only one is `name`, and libraries stand below `[dependencies]`"));
            continue;
        }
        if std::mem::replace(&mut named, true) {
            wrong("`name` is written twice".to_string());
            continue;
        }
        // A title for people, so any text.
        if !text_value(value).is_some_and(|(name, rest)| !name.trim().is_empty() && at_end(rest)) {
            wrong("the name of a project is a text, such as `name = \"My game\"`".to_string());
        }
    }
    if !named && errors.is_empty() {
        errors.push(Error::new(1, "project", "a project needs a name: `name = \"game\"`"));
    }
    (dependencies, errors)
}

/// `shapes = { path = "../shapes" }` or `json = { git = "https://example.com/json", commit = "60f1..." }`
fn dependency(key: &str, value: &str, line: usize, far: bool) -> Result<Dependency, Error> {
    let wrong = |message: String| Err(Error::new(line, "project", message));
    let form = format!("a library is written as `{key} = {{ path = \"../folder\" }}` or `{key} = {{ git = \"https://...\", commit = \"...\" }}`");
    let is_name = key.starts_with(|c: char| c.is_alphabetic() || c == '_') && key.chars().all(|c| c.is_alphanumeric() || c == '_');
    if !is_name || crate::parser::KEYWORDS.contains(&key) || matches!(key, "std" | "core" | "sys") {
        return wrong(format!("the program uses `{key}` as the name of a `cat`, so it must be a name of C*, and not a word of the language or `std`"));
    }
    let Some(mut rest) = value.trim_start().strip_prefix('{') else { return wrong(form) };
    let (mut path, mut git, mut commit) = (None, None, None);
    loop {
        rest = rest.trim_start();
        if let Some(after) = rest.strip_prefix('}') {
            if !at_end(after) {
                return wrong(form);
            }
            break;
        }
        let Some((part, (text, after))) = rest.split_once('=').and_then(|(part, after)| Some((part.trim(), text_value(after)?))) else { return wrong(form) };
        let place = match part {
            "path" => &mut path,
            "git" => &mut git,
            "commit" => &mut commit,
            _ => return wrong(form),
        };
        if place.replace(text.to_string()).is_some() {
            return wrong(form);
        }
        rest = after.trim_start();
        if let Some(after) = rest.strip_prefix(',') {
            rest = after;
        } else if !rest.starts_with('}') {
            return wrong(form);
        }
    }
    let from = match (path, git, commit) {
        (Some(path), None, None) if !path.trim().is_empty() => From::Path(path),
        (None, Some(address), commit) => {
            if let Some(message) = download::wrong_address(&address, far) {
                return wrong(message);
            }
            match commit {
                Some(commit) if download::is_hash(&commit) => From::Git { address, commit },
                _ => return wrong("a library from git needs `commit = \"...\"` with the whole hash of the commit, 40 digits with small letters: a branch, a tag or a short hash can mean another commit later".to_string()),
            }
        }
        _ => return wrong(form),
    };
    Ok(Dependency { name: key.to_string(), from, line })
}

/// `cstar add NAME ADDRESS`: writes the line for the newest commit of a repository. The new `cstar.toml` is checked with the whole project
/// first, so it stays as it was when anything is wrong. Gives a text for the user.
pub fn add(folder: &str, name: &str, address: &str) -> Result<Result<String, Vec<Error>>, String> {
    let path = Path::new(folder).join(MANIFEST);
    let old = std::fs::read_to_string(&path).map_err(|error| format!("cannot read {}: {error}", path.display()))?;
    let line = |commit: &str| format!("{name} = {{ git = \"{address}\", commit = \"{commit}\" }}");
    // The name and the address first: nothing runs for a wrong one.
    let form = line(&"0".repeat(40));
    let alone = form.split_once('=').map(|(key, value)| dependency(key.trim(), value, 1, false));
    if let Some(Err(error)) = alone {
        return Err(error.message);
    }
    if check(&old, false).0.iter().any(|known| known.name == name) {
        return Err(format!("`{name}` is a library in the `{MANIFEST}` already"));
    }
    let commit = download::newest(address)?;
    let end = if old.contains("\r\n") { "\r\n" } else { "\n" };
    let mut new = old.clone();
    if !new.is_empty() && !new.ends_with('\n') {
        new.push_str(end);
    }
    if !old.lines().any(|line| line.trim_start().starts_with("[dependencies]")) {
        new.push_str(&format!("{end}[dependencies]{end}"));
    }
    new.push_str(&format!("{}{end}", line(&commit)));
    let at = new.lines().count();
    match tokens_with(folder, Some(new.clone()))? {
        // That line is not in the file of the user.
        Err(errors) => match errors.into_iter().partition::<Vec<Error>, _>(|error| error.line == at) {
            (ours, _) if !ours.is_empty() => Err(ours[0].message.clone()),
            (_, errors) => Ok(Err(errors)),
        },
        Ok(_) => {
            std::fs::write(&path, new).map_err(|error| format!("cannot write {}: {error}", path.display()))?;
            Ok(Ok(format!("added {name}, commit {commit}")))
        }
    }
}
