//! The files of a project (docs/libraries_plan.md, L1). Every position in the compiler is one line number. In a project the numbers go on
//! from one file to the next, and this table tells which file a line is in. The std text comes after all of them (`mode::std_line`).
//! A program of one file has no table.
//!
//! An `import` counts only in its own file (spec section 4). So in a project the parser puts it one level deeper than it stands, in a level
//! with the name of the file (`LEVEL` and its number), and `places` looks there for the code of that file.
//!
//! A library (L2) has one outer `cat`, and that `cat` has the number of the library in its name (`shapes$lib2`). `PACKAGES` says what the
//! program, and each library, calls it. No name of the program means anything in a library.

use std::cell::Cell;
use std::collections::HashSet;
use std::path::{Component, Path, PathBuf};
use std::sync::OnceLock;

/// In front of the number of a file, as a level of a path. No program can write a `$`.
pub const LEVEL: &str = "$file";
/// Between the name of the outer `cat` of a library and the number of the library.
pub const LIB: &str = "$lib";

struct File {
    /// The path from the folder of the project, with `/`.
    name: String,
    folder: PathBuf,
    /// The number of its first line.
    start: usize,
    /// 0 for the program, else the number of the library.
    package: usize,
}

/// The program, or a library.
struct Package {
    /// The name of the outer `cat` as the library writes it. Empty for the program.
    outer: String,
    /// The names of its libraries in this package, and their numbers. A library also has its own name here.
    links: Vec<(String, usize)>,
    /// Tells it from another library with the same name: `json@60f100fb`, `libs/json`.
    label: String,
}

static PACKAGES: OnceLock<Vec<Package>> = OnceLock::new();
/// The names at the top of the program. A library does not see them.
static TOP: OnceLock<HashSet<String>> = OnceLock::new();

static FILES: OnceLock<Vec<File>> = OnceLock::new();

thread_local! {
    /// The file of the code that the checker is in.
    static HERE: Cell<Option<usize>> = const { Cell::new(None) };
    /// Is that code std text?
    static IN_STD: Cell<bool> = const { Cell::new(false) };
}

/// Notes the files of a project: the name, the folder, the first line and the package of each.
pub fn set(files: Vec<(String, PathBuf, usize, usize)>) {
    let _ = FILES.set(files.into_iter().map(|(name, folder, start, package)| File { name, folder, start, package }).collect());
}

/// Notes the outer `cat` of each package, and what it calls its libraries.
pub fn set_packages(outer: Vec<String>, links: Vec<Vec<(String, usize)>>, labels: Vec<String>) {
    let own = |at: usize, outer: &String| (at > 0).then(|| (outer.clone(), at));
    let packages = outer.into_iter().zip(links).zip(labels).enumerate().map(|(at, ((outer, links), label))| Package { label, links: links.into_iter().chain(own(at, &outer)).collect(), outer });
    let _ = PACKAGES.set(packages.collect());
}

/// Notes the names at the top of the program.
pub fn set_top(names: HashSet<String>) {
    let _ = TOP.set(names.into_iter().filter(|name| !name.contains(LIB)).collect());
}

/// Is there a library in this program?
pub fn libraries() -> bool {
    PACKAGES.get().is_some_and(|packages| packages.len() > 1)
}

/// The number of the package with this line. Nothing for std text.
fn package(line: usize) -> Option<usize> {
    found(line).map(|(file, _)| file.package)
}

/// Is this the code of a library?
pub fn in_library(line: usize) -> bool {
    package(line).is_some_and(|package| package > 0)
}

/// The number of the library that this scope is in.
fn library_of(scope: &[String]) -> Option<usize> {
    let first = scope.first()?;
    match first.strip_prefix(LEVEL) {
        Some(file) => FILES.get()?.get(file.parse::<usize>().ok()?).map(|file| file.package).filter(|package| *package > 0),
        None => first.split_once(LIB)?.1.parse().ok(),
    }
}

/// The path that starts with the name of a library, with the real name of its outer `cat`.
fn through(package: usize, name: &str) -> Option<String> {
    let packages = PACKAGES.get()?;
    let (first, rest) = name.split_at(name.find('.').unwrap_or(name.len()));
    let (base, mark) = first.split_at(first.trim_end_matches('!').len());
    let library = packages.get(package)?.links.iter().find(|(link, _)| link == base)?.1;
    Some(format!("{}{LIB}{library}{mark}{rest}", packages[library].outer))
}

/// The same for the path of an `import` on this line.
pub fn import_path(line: usize, path: &[String]) -> Option<Vec<String>> {
    let first = through(package(line)?, path.first()?)?;
    Some(std::iter::once(first).chain(path[1..].iter().cloned()).collect())
}

/// What a name means at the top, for the code of a package: a library, or something of the program or of std. `from` is nothing for std.
fn at_top(from: Option<usize>, name: &str) -> Option<String> {
    if let Some(full) = from.and_then(|package| through(package, name)) {
        return Some(full);
    }
    let first = crate::own::plain(name.split('.').next().unwrap_or(name)).trim_end_matches('!');
    if from.is_some_and(|package| package > 0) && TOP.get().is_some_and(|top| top.contains(first)) {
        // The program has this name. The library means the one of std, if there is one. A type of the program has a mark then.
        if !name.starts_with(crate::own::OWN) && crate::own::key(first) != first {
            return Some(name.to_string());
        }
        let std = crate::own::std_fn(name);
        return (std != name).then_some(std);
    }
    Some(name.to_string())
}

/// A name that nothing has here, for a message: in a library, never the thing of the program with that name.
pub fn nothing(scope: &[String], name: &str) -> String {
    at_top(here(scope), name).unwrap_or_else(|| format!("{}{name}", crate::own::OWN))
}

/// The package of the code that the checker is in.
fn here(scope: &[String]) -> Option<usize> {
    HERE.get().and_then(|at| FILES.get()?.get(at)).map(|file| file.package).or_else(|| library_of(scope))
}

/// The folder of the library with this line.
pub fn library_folder(line: usize) -> Option<&'static Path> {
    let package = package(line).filter(|package| *package > 0)?;
    // Its `cstar.toml` is its first file.
    FILES.get()?.iter().find(|file| file.package == package).map(|file| file.folder.as_path())
}

/// Does this path, seen from a folder so many levels deep in a library, leave the library? Only the text is asked. A look at the disk would
/// call a server for `//server/x`, and tell a library what is on the computer.
pub fn leaves(mut depth: usize, path: &str) -> bool {
    Path::new(path).components().any(|part| match part {
        Component::Prefix(_) | Component::RootDir => true,
        Component::ParentDir if depth == 0 => true,
        Component::ParentDir => {
            depth -= 1;
            false
        }
        Component::Normal(_) => {
            depth += 1;
            false
        }
        Component::CurDir => false,
    })
}

/// The number of the file that this line is in. Nothing for std text, and for a program of one file.
pub fn of(line: usize) -> Option<usize> {
    let files = FILES.get()?;
    if crate::mode::std_line(line) {
        return None;
    }
    files.partition_point(|file| file.start <= line).checked_sub(1)
}

/// The file with this line, and the number that the line has in it.
fn found(line: usize) -> Option<(&'static File, usize)> {
    let file = FILES.get()?.get(of(line)?)?;
    Some((file, line - file.start + 1))
}

/// `parts/b.cst:3` for an error. `only` is the file of a program that has no other one.
pub fn place(only: &str, line: usize) -> String {
    match found(line) {
        Some((file, line)) => format!("{}:{line}", file.name),
        None => format!("{only}:{line}"),
    }
}

/// A line that a message names: `3`, and in a project `3 of parts/b.cst`.
pub fn line(line: usize) -> String {
    match found(line) {
        Some((file, line)) => format!("{line} of {}", file.name),
        None => line.to_string(),
    }
}

/// The folder of the file with this line.
pub fn folder(line: usize) -> Option<&'static Path> {
    found(line).map(|(file, _)| file.folder.as_path())
}

/// Goes back to the file before, when the checker leaves a piece of code.
pub struct Back(Option<usize>, bool);

impl Drop for Back {
    fn drop(&mut self) {
        HERE.set(self.0);
        IN_STD.set(self.1);
    }
}

/// The checker is at this line until the result is dropped.
#[must_use]
pub fn at(line: usize) -> Back {
    Back(HERE.replace(of(line)), IN_STD.replace(crate::mode::std_line(line)))
}

/// Is the code that the checker is in std text?
pub fn in_std() -> bool {
    IN_STD.get()
}

/// The scope where an `import` on this line puts its names.
pub fn import_scope(scope: &[String], line: usize) -> Vec<String> {
    scope.iter().cloned().chain(of(line).map(|at| format!("{LEVEL}{at}"))).collect()
}

/// The scope without the level of a file. Nothing when it has none.
pub fn around(scope: &[String]) -> Option<&[String]> {
    scope.split_last().filter(|(last, _)| last.starts_with(LEVEL)).map(|(_, before)| before)
}

/// The full names that `name` can have, from the inside out: what this file imports comes before what the `cat` itself has. An imported
/// function has the versions of the `cat` too (`add_alias`).
pub fn places<'a>(scope: &'a [String], name: &'a str) -> impl Iterator<Item = String> + 'a {
    let (at, from) = (HERE.get(), here(scope));
    (0..=scope.len()).rev().flat_map(move |depth| {
        let scope = &scope[..depth];
        let imported = at.map(|at| {
            let level: Vec<String> = scope.iter().cloned().chain([format!("{LEVEL}{at}")]).collect();
            crate::own::join(&level, name)
        });
        let own = if depth == 0 { at_top(from, name) } else { Some(crate::own::join(scope, name)) };
        imported.into_iter().chain(own)
    })
}

/// The same without the imports: for a trait, and for what stands in the header of a block.
pub fn levels<'a>(scope: &'a [String], name: &'a str) -> impl Iterator<Item = String> + 'a {
    let from = here(scope);
    // The header of a class is read without a file. Then the libraries of the program come last.
    let last = if from.is_none() { through(0, name) } else { None };
    (0..=scope.len()).rev().filter_map(move |depth| if depth == 0 { at_top(from, name) } else { Some(crate::own::join(&scope[..depth], name)) }).chain(last)
}

/// The `cat` of a library in a message about this line: the name that the package of that line has for it, else its own name. When two
/// libraries have one name in it, their labels are shown.
pub fn libraries_shown(text: &str, line: usize) -> String {
    let Some(packages) = PACKAGES.get() else { return text.to_string() };
    let links = package(line).map(|package| packages[package].links.as_slice()).unwrap_or_default();
    let name = |library: usize| links.iter().find(|(_, link)| *link == library).map_or(packages[library].outer.as_str(), |(name, _)| name);
    let (mut parts, mut rest) = (Vec::new(), text);
    while let Some(at) = rest.find(LIB) {
        let after = &rest[at + LIB.len()..];
        let digits = after.len() - after.trim_start_matches(|c: char| c.is_ascii_digit()).len();
        let library = after[..digits].parse::<usize>().ok().filter(|library| *library < packages.len());
        parts.push((&rest[..at], library));
        rest = &after[digits..];
    }
    let seen: HashSet<usize> = parts.iter().filter_map(|(_, library)| *library).collect();
    let mut out = String::with_capacity(text.len());
    for (front, library) in parts {
        out.push_str(front);
        let Some(library) = library else { continue };
        if out.ends_with(&packages[library].outer) {
            out.truncate(out.len() - packages[library].outer.len());
            let twice = seen.iter().any(|other| *other != library && name(*other) == name(library));
            out.push_str(if twice { &packages[library].label } else { name(library) });
        }
    }
    out + rest
}

/// A path as the user knows it, without the level of a file.
pub fn shown(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(at) = rest.find(LEVEL) {
        out.push_str(&rest[..at]);
        let after = rest[at + LEVEL.len()..].trim_start_matches(|c: char| c.is_ascii_digit());
        rest = after.strip_prefix('.').unwrap_or(after);
    }
    out + rest
}
