//! cstar, the Casterisk compiler.
//!
//! text -> lexer -> parser -> checker -> writer -> Rust -> rustc -> program

mod asks;
mod ast;
mod builtins;
mod checker;
mod download;
mod error;
mod files;
mod helper;
mod hints;
mod lexer;
mod matching;
mod memo;
mod native;
mod mode;
mod named;
mod names;
mod own;
mod parser;
mod project;
mod regex_engine;
mod results;
mod runtime;
mod stdc;
mod twins;
mod types;
mod walk;
mod writer;

use std::path::{Path, PathBuf};
use std::process::{exit, Command, Stdio};
use writer::RustCode;

const USAGE: &str = "usage:
  cstar run FILE     compile and run a C* program
  cstar test FILE    run every `test fn` of a C* program
  cstar rust FILE    show the Rust code it turns into
  cstar add NAME ADDRESS    write a library from git into the `cstar.toml`, with its newest commit

In the place of FILE, a folder with a `cstar.toml` is a project: all `.cst` files below it are one program. Without a FILE it is the
project around the folder you are in.

`cstar run --release FILE` makes a release build: `+`, `-` and `*` on whole numbers wrap around. Without it the program stops on an
overflow and shows the line. `test` and `rust` take the flag too.

`cstar test --slow FILE` also runs the tests with the label `#[slow]`. Without it they are left out.

A flag in front of the command, `--core-only`, hides every std name that the compiler builds in (see docs/primitives.md).";

/// The memory for code inside code: the parser, the checker and the writer call themselves for each level.
const STACK: usize = 1 << 30;

fn main() {
    let done = std::thread::Builder::new().stack_size(STACK).spawn(start).map(std::thread::JoinHandle::join);
    match done {
        Ok(Ok(())) => {}
        // Rust has shown where.
        Ok(Err(_)) => stop(2, "this is a bug in cstar, not in your program: the compiler itself stopped"),
        Err(error) => stop(2, &format!("cannot start: {error}")),
    }
}

fn start() {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let mut words: Vec<&str> = arguments.iter().map(String::as_str).collect();
    // Flags in front of the command, in any order.
    while let Some(&flag) = words.first() {
        match flag {
            "--core-only" => mode::set_core_only(),
            "--allow-native" => mode::set_allow_native(),
            _ => break,
        }
        words.remove(0);
    }
    // It may stand on both sides of the command.
    if words.contains(&"--release") {
        mode::set_release();
        words.retain(|word| *word != "--release");
    }
    if words.first() == Some(&"test") && words.contains(&"--slow") {
        mode::set_slow();
        words.retain(|word| *word != "--slow");
    }
    // No FILE: the project around this folder.
    let around = std::env::current_dir().ok().and_then(|folder| project::around(&folder)).map(|folder| folder.to_string_lossy().into_owned());
    if let ([_], Some(folder)) = (&words[..], &around) {
        words.push(folder);
    }
    if let ["run" | "test", _] = words[..] {
        runtime::prepare();
    }
    if let (["add", _, _], Some(folder)) = (&words[..], &around) {
        words.push(folder);
    }
    match words[..] {
        ["add", name, address, folder] => match project::add(folder, name, address) {
            Ok(Ok(done)) => println!("{done}"),
            Ok(Err(errors)) => report(folder, errors),
            Err(message) => stop(1, &format!("error: {message}")),
        },
        ["add", _, _] => stop(1, &format!("error: there is no `{}` in this folder or around it", project::MANIFEST)),
        ["run", file] => exit(run(file, &compile(file, false), false)),
        ["test", file] => exit(run(file, &compile(file, true), true)),
        ["rust", file] => print!("{}", runtime::one_file(compile(file, false).text)),
        _ => stop(2, USAGE),
    }
}

fn stop(code: i32, message: &str) -> ! {
    eprintln!("{message}");
    exit(code)
}

fn compile(file: &str, tests: bool) -> RustCode {
    let mut tokens = if Path::new(file).is_dir() {
        project::tokens(file).unwrap_or_else(|message| stop(2, &message)).unwrap_or_else(|errors| report(file, errors))
    } else {
        let source = std::fs::read_to_string(file)
            .unwrap_or_else(|error| stop(2, &format!("cannot read {file}: {error}")));
        mode::set_user_lines(source.lines().count());
        lexer::lex(&source).unwrap_or_else(|error| report(file, vec![error]))
    };
    // Std text goes after it, as tokens. It has a scope of its own (`own.rs`).
    let library = stdc::load(&mut tokens).unwrap_or_else(|error| report(file, vec![error]));
    tokens.pop();
    tokens.extend(library);
    let folder = std::path::Path::new(file).parent().map(std::path::Path::to_path_buf).unwrap_or_default();
    let results = std::cell::RefCell::new(results::Known::new());
    let parse = || {
        let (mut program, errors) = parser::parse(tokens.clone());
        results::put(&mut program, &results.borrow());
        program.folder = folder.clone();
        (program, errors)
    };
    // The constants that the evaluator cannot run are computed by a helper program, and then the program is read again with their
    // values. The errors of the program itself come before those of the helper.
    let mut known = helper::Known::new();
    let mut failed: Vec<error::Error> = Vec::new();
    let (program, types, errors) = loop {
        let (mut program, mut errors) = parse();
        helper::put(&mut program, &known);
        program.plan.off = !errors.is_empty() || !failed.is_empty();
        let (types, more) = checker::check(&mut program, tests);
        // What a method of a trait gives, when the trait does not say it: now it is known, and the program is read again.
        if !program.plan.results.is_empty() {
            results.borrow_mut().extend(std::mem::take(&mut program.plan.results));
            continue;
        }
        errors.extend(more);
        if program.plan.later.is_empty() || program.plan.off || !errors.is_empty() {
            // A use of a constant without a value has no error that is shown.
            if errors.iter().all(|error| error.code == "poisoned") {
                errors.append(&mut failed);
            }
            break (program, types, errors);
        }
        match helper::compute(file, &|| parse().0, &program.plan.later, &known) {
            Ok(more) => known.extend(more),
            Err(more) => failed = more,
        }
    };
    if !errors.is_empty() {
        report(file, errors);
    }
    let code = writer::write(&program, &types, tests);
    // An operator, a conversion or a clone that Rust calls by itself, for a class whose type arguments are not known there.
    if !code.lost.is_empty() {
        let message = |name: &str| format!("`{name}` calls a function with a more specific version (`over`), and it is used where the type arguments are not known");
        report(file, code.lost.iter().map(|(name, line)| error::Error::bug(*line, &message(name))).collect());
    }
    code
}

/// The most errors shown at once.
const MOST_ERRORS: usize = 100;

/// Prints every error in the order of their lines, and stops (step 3b). An error that only follows from an
/// earlier one is left out, and so is a second error with the same line and code.
fn report(file: &str, mut errors: Vec<error::Error>) -> ! {
    errors.retain(|error| error.code != "poisoned");
    // Each of them follows from a mistake that was shown, so without one the compiler lost an error.
    if errors.is_empty() {
        eprintln!("{file}: this is a bug in cstar, not in your program: it stopped, and it does not know why");
        exit(2)
    }
    // An error in std text has no line in the program. Beside a mistake of the program it only follows from that one.
    if errors.iter().any(|error| !mode::std_line(error.line)) {
        errors.retain(|error| !mode::std_line(error.line));
    }
    if errors.iter().any(|error| error.code != "bug") {
        errors.retain(|error| error.code != "bug");
    }
    errors.sort_by_key(|error| error.line);
    if let Some(error) = errors.first().filter(|error| error.code == "bug") {
        eprintln!("{}: this is a bug in cstar, not in your program: {}", files::place(file, error.line), own::shown(&error.message));
        exit(2)
    }
    errors.dedup_by(|a, b| a.line == b.line && a.code == b.code);
    if let Some(error) = errors.first().filter(|error| mode::std_line(error.line)) {
        eprintln!("{file}: this is a bug in cstar, not in your program: its own library text has an error[{}]: {}", error.code, own::shown(&error.message));
        exit(2)
    }
    for error in errors.iter().take(MOST_ERRORS) {
        let message = own::shown(&files::libraries_shown(&error.message, error.line));
        let place = files::place(file, error.line);
        // The line as it is written: a mistake from another language shows there.
        let written = place.rsplit_once(':').and_then(|(path, line)| Some(std::fs::read_to_string(path).ok()?.lines().nth(line.parse::<usize>().ok()?.checked_sub(1)?)?.to_string())).unwrap_or_default();
        let hint = hints::hint(&message, &written).map_or_else(String::new, |hint| format!("; {hint}"));
        eprintln!("{place}: error[{}]: {message}{hint}", error.code);
    }
    if errors.len() > MOST_ERRORS {
        eprintln!("{file}: {} more errors are not shown", errors.len() - MOST_ERRORS);
    }
    exit(1)
}

/// Builds and runs the program, and gives back its exit code.
/// With `tests`, the program runs the tests, and the Rust lines in its report become C* lines.
fn run(file: &str, code: &RustCode, tests: bool) -> i32 {
    let folder = TempFolder::new();
    let source = folder.0.join("program.rs");
    let program = folder.0.join(format!("program{}", std::env::consts::EXE_SUFFIX));
    if let Err(error) = std::fs::write(&source, &code.text) {
        eprintln!("cannot write {}: {error}", source.display());
        return 2;
    }
    if let Err(exit_code) = build(file, code, &source, &program, mode::overflow_checks()) {
        return exit_code;
    }
    let mut warnings = code.warnings.clone();
    warnings.sort_by_key(|warning| warning.line);
    warnings.dedup_by(|a, b| a.line == b.line && a.code == b.code);
    for warning in &warnings {
        eprintln!("{}: warning[{}]: {}", files::place(file, warning.line), warning.code, own::shown(&files::libraries_shown(&warning.message, warning.line)));
    }
    // The program itself shows a panic, with the C* line (`cstart` in the generated Rust). So its stderr is not held back, and
    // everything comes in the order in which it was written.
    let lines = folder.0.join("lines.txt");
    let text: Vec<String> = std::iter::once(file.to_string()).chain(code.lines.iter().map(|line| if *line == 0 || mode::std_line(*line) { "0".to_string() } else { files::place(file, *line) })).collect();
    if let Err(error) = std::fs::write(&lines, text.join("\n")) {
        eprintln!("cannot write {}: {error}", lines.display());
        return 2;
    }
    let stdout = if tests { Stdio::piped() } else { Stdio::inherit() };
    let started = Command::new(&program).env("CSTAR_LINES", &lines).stdout(stdout).stderr(Stdio::inherit()).spawn();
    match started.and_then(|child| child.wait_with_output()) {
        Ok(output) => {
            if tests {
                print!("{}", test_lines(&String::from_utf8_lossy(&output.stdout), code));
            }
            exit_code(output.status)
        }
        Err(error) => {
            eprintln!("cannot start the program: {error}");
            2
        }
    }
}

/// The exit code of the program. On Unix a program that stops itself has a signal and no code. It is 128 and the signal then, as in a shell.
fn exit_code(status: std::process::ExitStatus) -> i32 {
    #[cfg(unix)]
    if let Some(signal) = std::os::unix::process::ExitStatusExt::signal(&status) {
        return 128 + signal;
    }
    status.code().unwrap_or(1)
}

/// In the report of `cstar test`, a failed test shows the Rust line between `\u{1}` and `\u{2}`.
/// This puts the C* line there.
fn test_lines(report: &str, code: &RustCode) -> String {
    let mut out = String::new();
    let mut rest = report;
    while let Some(start) = rest.find('\u{1}') {
        let after = &rest[start + 1..];
        let Some(end) = after.find('\u{2}') else { break };
        out.push_str(&rest[..start]);
        let rust_line: usize = after[..end].parse().unwrap_or(0);
        let line = rust_line.checked_sub(1).and_then(|n| code.lines.get(n)).copied().unwrap_or(0);
        let place = files::of(line).map_or_else(|| line.to_string(), |_| files::place("", line));
        out.push_str(&place);
        rest = &after[end + 1..];
    }
    out.push_str(rest);
    out
}

/// Builds the program. The error is the exit code: 1 for a mistake in the C* program, 2 for our own bug.
fn build(file: &str, code: &RustCode, source: &Path, program: &Path, overflow_checks: &str) -> Result<(), i32> {
    // The native runtime crate (N2a): built once and kept, then linked.
    let mut command = Command::new("rustc");
    // `rustc` works in threads of its own, which need the memory for deep code too.
    command.env("RUST_MIN_STACK", (STACK / 4).to_string());
    command.args(["--edition", "2024", "-O", "-C", overflow_checks, "--error-format", "short"]);
    match runtime::rlib(program.parent().unwrap_or(Path::new(".")), overflow_checks) {
        Ok(rlib) => {
            let mut extern_arg = std::ffi::OsString::from("cstar_rt=");
            extern_arg.push(rlib);
            command.arg("--extern").arg(extern_arg);
        }
        Err(message) => {
            eprintln!("{file}: {message}");
            return Err(2);
        }
    }
    let result = command.arg("-o").args([program, source]).output();
    let output = match result {
        Ok(output) => output,
        Err(error) => {
            eprintln!("cannot run rustc ({error}). Install Rust from https://rustup.rs");
            return Err(2);
        }
    };
    if output.status.success() {
        return Ok(());
    }
    let full = String::from_utf8_lossy(&output.stderr);
    let message = &full;
    // Only the first error counts. A borrow error after another error may come from a bug in cstar.
    let first = message.lines().find(|line| line.contains(": error[")).unwrap_or("").to_string();
    // This one has no number: a lambda that gives back a borrow of what it holds itself.
    if message.lines().find(|line| line.contains(": error")).is_some_and(|line| line.contains(": captured variable cannot escape")) {
        let line = first_rust_line(message).and_then(|n| code.lines.get(n - 1)).unwrap_or(&0);
        let place = files::place(file, *line);
        eprintln!("{place}: error[borrow]: this lambda gives back a borrow of something that it holds itself; give a copy instead, such as `*x` or `x.clone()`");
        return Err(1);
    }
    let line = first_rust_line(message).and_then(|n| code.lines.get(n - 1)).unwrap_or(&0);
    if mode::std_line(*line) {
        eprintln!("{file}: this is a bug in cstar, not in your program: its own library text is refused. rustc said:\n{full}");
        return Err(2);
    }
    let place = files::place(file, *line);
    // This one has no number either. Where no line of the program made the text, it is a bug of ours.
    let no_number = message.lines().find(|line| line.contains(": error")).filter(|text| *line > 0 && text.contains(": error: lifetime may not live long enough"));
    let message = no_number.unwrap_or(first.as_str());
    // `rustc` does the borrow checking, so a moved value is a mistake in the C* program.
    if let Some(mut text) = moved_message(&message) {
        if let Some(at) = named(message).map(|name| (*line, name)).filter(|at| code.no_clone.contains(at)) {
            let help = if code.put_away.contains(&at) {
                "an object is in one place only; when several places need it, put it in a `Pool` and store a `Spot`, or use `Shared` and `Weak`"
            } else {
                "it has no `clone`, so use it only once, or get a new one"
            };
            text = text.replace("use `.clone()` there to copy it", help);
        }
        eprintln!("{place}: error[moved]: {text}");
        return Err(1);
    }
    if let Some(text) = borrow_message(&message) {
        eprintln!("{place}: error[borrow]: {text}");
        return Err(1);
    }
    // The checker should have caught every other mistake, so this is our fault.
    eprintln!("{place}: this is a bug in cstar, not in your program. rustc said:\n{full}");
    Err(2)
}

/// The C* name of the first variable that a message of `rustc` names: `v_x` is `x`.
fn named(text: &str) -> Option<String> {
    let name = text.split('`').skip(1).step_by(2).map(|part| part.trim_start_matches(['*', '&'])).find(|part| part.starts_with("v_"))?;
    let name = name.split(['.', '[']).next().unwrap_or(name);
    names::var_shown(name)
}

/// The text of a "value moved" error from `rustc`, without its Rust names.
fn moved_message(message: &str) -> Option<String> {
    let line = message.lines().find(|line| line.contains("error[E0382]"))?;
    let text = line.split("]: ").nth(1)?;
    let what = named(text).map_or_else(|| "this value".to_string(), |name| format!("`{name}`"));
    Some(format!("{what} is used here, but its value was moved earlier; use `.clone()` there to copy it"))
}

/// The text of a borrow error from `rustc`, without its Rust names. `rustc` does the borrow checking.
fn borrow_message(message: &str) -> Option<String> {
    let first = message.lines().find(|line| line.contains(": error"))?;
    let text = first.split_once(": error")?.1;
    let text = text.split_once(": ").map_or(text, |(_, text)| text);
    let name = named(text);
    let or = |other: &str| name.as_ref().map_or_else(|| other.to_string(), |name| format!("`{name}`"));
    // `'l0` and `'l1` are the borrows of one class. The program puts one where the other must be.
    if first.contains("lifetime may not live long enough") && text.matches("`'l").count() > 1 {
        return Some("the result has one borrow of the class in the place of another one, and each of them may end at another time; keep each in its own field, or hold a copy".to_string());
    }
    // Something with a borrow in it goes where it may be longer than what it borrows from.
    if first.contains("lifetime may not live long enough") && message.contains("must outlive `'static`") {
        return Some("this value holds a borrow, and what it goes into may live longer than what it borrows from; hold a copy instead, as with `.clone()`".to_string());
    }
    if first.contains("lifetime may not live long enough") && message.contains("argument requires that") {
        return Some(format!("this keeps a borrow of {} in a place that may live longer; if it is a borrow itself, say where it goes, as in `text: &str from .names`, and if not, hold a copy", or("an argument")));
    }
    // These two have no code or speak of lifetimes, which C* does not have.
    if first.contains("lifetime may not live long enough") || first.contains("error[E0621]") {
        return Some(format!("the result may borrow from {}, and the header does not say so; write `from` with every argument that it can come from", or("another argument")));
    }
    if first.contains("error[E0507]") && first.contains("dereference of `CGlobal") {
        return Some("this would take the value of a global away, and everybody uses that; borrow it with `&` (a loop over a list takes `.iter.&()`), or write `.clone()`".to_string());
    }
    if first.contains("error[E0515]") {
        let what = if text.contains("temporary value") { "a value that is made here".to_string() } else { or("a value of this function") };
        return Some(format!("this gives back a borrow of {what}, which ends with the function; give back the value itself, or a copy of it"));
    }
    if first.contains("error[E0521]") {
        return Some(format!("{} is only lent to this function, and here it would be kept for longer; give a copy, such as `x.clone()`", or("this")));
    }
    // E0373: a lambda that borrows a name which ends before the thread of a scope does (LB14b).
    const CODES: &[&str] = &["E0373", "E0499", "E0502", "E0503", "E0505", "E0506", "E0507", "E0508", "E0597", "E0712", "E0713", "E0716"];
    CODES.iter().any(|code| first.contains(&format!("error[{code}]"))).then(|| text.replace("`v_", "`").replace("`*v_", "`*"))
}

/// Finds 12 in "path/program.rs:12:5: error...".
fn first_rust_line(message: &str) -> Option<usize> {
    let after = message.split("program.rs:").nth(1)?;
    after.split(':').next()?.parse().ok().filter(|line| *line > 0)
}

/// A folder that is deleted when we are done with it.
struct TempFolder(PathBuf);

impl TempFolder {
    fn new() -> Self {
        let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH);
        let unique = format!("cstar-{}-{}", std::process::id(), now.map_or(0, |n| n.as_nanos()));
        let path = std::env::temp_dir().join(unique);
        if let Err(error) = std::fs::create_dir(&path) {
            stop(2, &format!("cannot create {}: {error}", path.display()));
        }
        TempFolder(path)
    }
}

impl Drop for TempFolder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}
