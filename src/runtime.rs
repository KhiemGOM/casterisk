//! The native runtime crate `cstar_rt` (docs/native_plan.md, N2a). It is `rt/src/lib.rs`: the sorted tree, and later what
//! more native code needs. It is compiled **once** to an `.rlib` and kept in a cache folder. A program that uses it is
//! linked with `--extern`. The generated file keeps `#![forbid(unsafe_code)]`: only this crate may use `unsafe`.
//!
//! The cache key is a hash of the crate source, the text of `rustc -vV` and the flags, so a new `rustc` or a new source
//! never finds an old file. A file is built under a temporary name and renamed, so two runs at once are safe.
//! The folder is `$CSTAR_CACHE`, else `cstar-cache` in the system temp folder. If it cannot be written, the crate is built
//! in the folder that the run uses anyway.

use std::path::{Path, PathBuf};
use std::process::Command;

const SOURCE: &str = include_str!("../rt/src/lib.rs");
/// The same flags as the program, so the two agree about overflow checks. They are in the key, so each kind of build has its own file.
fn flags() -> [&'static str; 6] {
    ["--edition", "2024", "-O", "-C", crate::mode::overflow_checks(), "--cap-lints=allow"]
}
const NAME: &str = "libcstar_rt.rlib";

/// Does the generated Rust use the crate?
pub fn used_by(text: &str) -> bool {
    text.contains("cstar_rt")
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

/// The file in the cache folder that belongs to this text.
pub fn kept(kind: &str, text: &str) -> PathBuf {
    // Two hashes make one key of 128 bits.
    cache_root().join(kind).join(format!("{:016x}{:016x}", hash(&[b"1", text.as_bytes()]), hash(&[text.as_bytes(), b"2"])))
}

fn cache_root() -> PathBuf {
    match std::env::var_os("CSTAR_CACHE") {
        Some(path) if !path.is_empty() => PathBuf::from(path),
        _ => std::env::temp_dir().join("cstar-cache"),
    }
}

/// The path of the built crate. `fallback` is a folder this run may write to (its own temporary folder).
/// The error is one line of text.
pub fn rlib(fallback: &Path) -> Result<PathBuf, String> {
    let version = Command::new("rustc").arg("-vV").output().map_err(|error| format!("cannot run rustc ({error}). Install Rust from https://rustup.rs"))?;
    let key = format!("{:016x}", hash(&[SOURCE.as_bytes(), &version.stdout, flags().join(" ").as_bytes()]));
    let root = cache_root();
    let folder = root.join(&key);
    let wanted = folder.join(NAME);
    if wanted.is_file() {
        return Ok(wanted);
    }
    // Build under a name of our own, then rename. `rename` replaces a file that another run made first.
    let mut tried = Vec::new();
    for base in [root.clone(), fallback.to_path_buf()] {
        match build_in(&base, &key) {
            Ok(path) => return Ok(path),
            Err(error) => tried.push(error),
        }
    }
    Err(tried.pop().unwrap_or_else(|| "cannot build the runtime".to_string()))
}

fn build_in(base: &Path, key: &str) -> Result<PathBuf, String> {
    let work = base.join(format!("{key}.tmp{}", std::process::id()));
    std::fs::create_dir_all(&work).map_err(|error| format!("cannot write {}: {error}", work.display()))?;
    let result = build_work(base, key, &work);
    let _ = std::fs::remove_dir_all(&work);
    result
}

fn build_work(base: &Path, key: &str, work: &Path) -> Result<PathBuf, String> {
    let source = work.join("lib.rs");
    let built = work.join(NAME);
    std::fs::write(&source, SOURCE).map_err(|error| format!("cannot write {}: {error}", source.display()))?;
    let output = Command::new("rustc")
        .args(flags())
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
