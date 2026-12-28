//! The native runtime crate `cstar_rt` (docs/native_plan.md, N2a). It is `rt/src`: the fixed helpers that every
//! program uses (`helpers.rs`), the sorted tree, and what more native code needs. It is compiled **once** to an `.rlib` and kept in a
//! cache folder. Every program is linked with it (`--extern`). The generated file keeps `#![forbid(unsafe_code)]`: only this crate may use `unsafe`.
//!
//! The cache key is a hash of the crate source, the text of `rustc -vV` and the flags, so a new `rustc` or a new source
//! never finds an old file. A file is built under a temporary name and renamed, so two runs at once are safe.
//! The folder is `$CSTAR_CACHE`, else `cstar-cache` in the system temp folder. If it cannot be written, the crate is built
//! in the folder that the run uses anyway.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

const HELPERS: &str = include_str!("../rt/src/helpers.rs");
const NUMBERS: &str = include_str!("../rt/src/numbers.rs");
/// The files of the crate, by name.
const SOURCES: [(&str, &str); 3] = [("lib.rs", include_str!("../rt/src/lib.rs")), ("helpers.rs", HELPERS), ("numbers.rs", NUMBERS)];
/// The same flags as the program, so the two agree about overflow checks. They are in the key, so each kind of build has its own file.
fn flags(overflow_checks: &str) -> [&str; 6] {
    ["--edition", "2024", "-O", "-C", overflow_checks, "--cap-lints=allow"]
}
const NAME: &str = "libcstar_rt.rlib";

/// The program as one file that `rustc` compiles alone (`cstar rust`): the helpers stand below it, in a module with the name of the crate.
/// A program that uses more of the crate, such as the sorted tree, needs the crate itself.
pub fn one_file(program: String) -> String {
    if program.replace("use cstar_rt::helpers::*;", "").contains("cstar_rt::") {
        return program;
    }
    format!("{program}mod cstar_rt {{\npub mod helpers {{\n{}}}\n}}\n", HELPERS.replace("include!(\"numbers.rs\");", NUMBERS))
}

/// What `rustc -vV` says. It takes about 100 ms (rustup starts the real one), so `prepare` asks for it while the checker works.
fn version() -> &'static Result<Vec<u8>, String> {
    static VERSION: OnceLock<Result<Vec<u8>, String>> = OnceLock::new();
    VERSION.get_or_init(|| match Command::new("rustc").arg("-vV").output() {
        Ok(output) => Ok(output.stdout),
        Err(error) => Err(format!("cannot run rustc ({error}). Install Rust from https://rustup.rs")),
    })
}

/// Call it before a program is compiled.
pub fn prepare() {
    std::thread::spawn(version);
}

/// 64-bit FNV-1a. Only a cache key, so it needs no more.
fn hash(parts: &[&[u8]]) -> u64 {
    let mut value: u64 = 0xcbf29ce484222325;
    for part in parts {
        for byte in part.iter().chain(&[0xffu8]) {
            value = (value ^ u64::from(*byte)).wrapping_mul(0x100000001b3);
        }
    }
    value
}

/// A sum of 128 bits, from two hashes.
pub fn sum(parts: &[&[u8]]) -> String {
    let front: Vec<&[u8]> = [&b"1"[..]].into_iter().chain(parts.iter().copied()).collect();
    format!("{:016x}{:016x}", hash(&front), hash(parts))
}

/// The file in the cache folder that belongs to this text and to this source of the crate, which the text uses.
pub fn kept(kind: &str, text: &str) -> PathBuf {
    // Two hashes make one key of 128 bits.
    let [(_, a), (_, b), (_, c)] = SOURCES.map(|(name, source)| (name, source.as_bytes()));
    cache_root().join(kind).join(format!("{:016x}{:016x}", hash(&[b"1", text.as_bytes(), a, b, c]), hash(&[a, b, c, text.as_bytes(), b"2"])))
}

fn cache_root() -> PathBuf {
    match std::env::var_os("CSTAR_CACHE") {
        Some(path) if !path.is_empty() => PathBuf::from(path),
        _ => std::env::temp_dir().join("cstar-cache"),
    }
}

/// The path of the built crate. `fallback` is a folder this run may write to (its own temporary folder).
/// The error is one line of text.
pub fn rlib(fallback: &Path, overflow_checks: &str) -> Result<PathBuf, String> {
    let version = version().as_ref().map_err(String::clone)?;
    let flags = flags(overflow_checks);
    let mut parts = vec![version.as_slice()];
    parts.extend(SOURCES.iter().map(|(_, source)| source.as_bytes()));
    parts.extend(flags.iter().map(|flag| flag.as_bytes()));
    let key = format!("{:016x}", hash(&parts));
    let root = cache_root();
    let folder = root.join(&key);
    let wanted = folder.join(NAME);
    if wanted.is_file() {
        return Ok(wanted);
    }
    // Build under a name of our own, then rename. `rename` replaces a file that another run made first.
    let mut tried = Vec::new();
    for base in [root.clone(), fallback.to_path_buf()] {
        match build_in(&base, &key, &flags) {
            Ok(path) => return Ok(path),
            Err(error) => tried.push(error),
        }
    }
    Err(tried.pop().unwrap_or_else(|| "cannot build the runtime".to_string()))
}

fn build_in(base: &Path, key: &str, flags: &[&str]) -> Result<PathBuf, String> {
    let work = base.join(format!("{key}.tmp{}", std::process::id()));
    std::fs::create_dir_all(&work).map_err(|error| format!("cannot write {}: {error}", work.display()))?;
    let result = build_work(base, key, flags, &work);
    let _ = std::fs::remove_dir_all(&work);
    result
}

fn build_work(base: &Path, key: &str, flags: &[&str], work: &Path) -> Result<PathBuf, String> {
    let source = work.join("lib.rs");
    let built = work.join(NAME);
    for (name, text) in SOURCES {
        std::fs::write(work.join(name), text).map_err(|error| format!("cannot write {}: {error}", work.join(name).display()))?;
    }
    let output = Command::new("rustc")
        .args(flags)
        .args(["--crate-type", "rlib", "--crate-name", "cstar_rt", "--error-format", "short", "-o"])
        .args([&built, &source])
        .output()
        .map_err(|error| format!("cannot run rustc ({error}). Install Rust from https://rustup.rs"))?;
    if !output.status.success() {
        let first = String::from_utf8_lossy(&output.stderr).lines().find(|line| line.contains("error")).unwrap_or("").to_string();
        return Err(format!("this is a bug in cstar: the runtime crate does not build. rustc said: {first}"));
    }
    let folder = base.join(key);
    std::fs::create_dir_all(&folder).map_err(|error| format!("cannot write {}: {error}", folder.display()))?;
    let wanted = folder.join(NAME);
    std::fs::rename(&built, &wanted).map_err(|error| format!("cannot write {}: {error}", wanted.display()))?;
    Ok(wanted)
}
