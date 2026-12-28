//! The `--core-only` mode (docs/primitives.md). In it the compiler builds in only `core` and `sys`: every std name
//! that it used to build in is unknown, until a C* version is loaded. The switch is set once, in `main`.

use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

static CORE_ONLY: AtomicBool = AtomicBool::new(false);
/// `--release`: an overflow wraps, and nothing checks for it (spec section 1, "Overflow").
static RELEASE: AtomicBool = AtomicBool::new(false);
static ALLOW_NATIVE: AtomicBool = AtomicBool::new(false);
/// How many lines the program has. Everything below them is `std` text that the compiler added (`stdc.rs`).
static USER_LINES: AtomicUsize = AtomicUsize::new(usize::MAX);

/// The names of `std` that the compiler builds in today. They leave the compiler one by one, as C* takes them over.
const STD_NAMES: &[&str] = &["Heap", "HTable", "SortedBag", "List", "Pool", "Spot", "Rng", "Rng64", "Regex", "RegexMatch"];

pub fn set_core_only() {
    CORE_ONLY.store(true, Ordering::Relaxed);
}

/// `--allow-native`: the whole file counts as a `std` file, so a test can write `native fn` (docs/primitives.md, P7).
pub fn set_allow_native() {
    ALLOW_NATIVE.store(true, Ordering::Relaxed);
}

pub fn set_release() {
    RELEASE.store(true, Ordering::Relaxed);
}

pub fn release() -> bool {
    RELEASE.load(Ordering::Relaxed)
}

/// The flag of `rustc` for this build. The program, the helper for the constants and the runtime crate all take it.
pub fn overflow_checks() -> &'static str {
    if release() { "overflow-checks=off" } else { "overflow-checks=on" }
}

/// `--slow`: `cstar test` runs the tests with the label `slow` too.
static SLOW: AtomicBool = AtomicBool::new(false);

pub fn set_slow() {
    SLOW.store(true, Ordering::Relaxed);
}

pub fn slow() -> bool {
    SLOW.load(Ordering::Relaxed)
}

pub fn set_user_lines(lines: usize) {
    // An empty file has a line 1 too, for its error.
    USER_LINES.store(lines.max(1), Ordering::Relaxed);
}

/// How many lines the program has, before the `std` text that the compiler adds.
pub fn user_lines() -> usize {
    USER_LINES.load(Ordering::Relaxed)
}

/// `--allow-native`: the whole file counts as std text. Internal std parts (`HTable`) load only then.
pub fn dev_native() -> bool {
    ALLOW_NATIVE.load(Ordering::Relaxed)
}

/// Is this line in the `std` text that the compiler added after the program?
pub fn std_line(line: usize) -> bool {
    line > USER_LINES.load(Ordering::Relaxed)
}

/// May a `native` declaration stand on this line? Only in the `std` text, or with `--allow-native`.
pub fn native_allowed(line: usize) -> bool {
    ALLOW_NATIVE.load(Ordering::Relaxed) || line > USER_LINES.load(Ordering::Relaxed)
}

pub fn core_only() -> bool {
    CORE_ONLY.load(Ordering::Relaxed)
}

/// Is this a std name that the mode hides?
pub fn hidden(name: &str) -> bool {
    core_only() && STD_NAMES.contains(&name)
}
