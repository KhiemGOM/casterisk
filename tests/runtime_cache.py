"""Checks for the runtime crate cache (docs/native_plan.md, N2a).   python runtime_cache.py path/to/cstar

Every program calls the crate `cstar_rt`: the helpers, and the sorted tree. `cstar` builds it once and keeps the `.rlib` in the folder named by
the environment variable CSTAR_CACHE (default: a folder in the system temp folder).
  1. cold cache:     the run works and one libcstar_rt.rlib is made
  2. warm cache:     the next run works and does not build it again (same file, same time)
  3. plain program:  a program with no sorted collection uses the crate too, and the next run does not build it again
  4. can't write:    CSTAR_CACHE is a file, not a folder. The run still works
  5. two at once:    two runs on a cold cache both work, and one valid .rlib is left
  6. new source:     a cache folder with a stale key does not get used (a different key makes a new .rlib)
  7. two builds:     `run` stops at an overflow in a helper and `run --release` wraps, with one cache folder
  8. one file:       plain `rustc` compiles what `cstar rust` prints
"""
import os, pathlib, subprocess, sys, tempfile, time, concurrent.futures

here = pathlib.Path(__file__).parent
exe = sys.argv[1] if len(sys.argv) > 1 else sys.exit(__doc__)
tree_test = here / "run" / "boxes_1.cst"
plain_test = here / "run" / "162_import_groups.cst"
failures = []

def run(test, cache):
    env = dict(os.environ, CSTAR_CACHE=str(cache))
    done = subprocess.run([exe, "run", str(test)], capture_output=True, text=True, encoding="utf-8", env=env, timeout=300)
    return done, test.with_suffix(".out").read_text(encoding="utf-8")

def check(name, ok, detail=""):
    print("ok  " if ok else "FAIL", name, "" if ok else detail)
    if not ok:
        failures.append(name)

def rlibs(cache):
    return sorted(pathlib.Path(cache).rglob("libcstar_rt.rlib")) if pathlib.Path(cache).is_dir() else []

with tempfile.TemporaryDirectory() as base:
    base = pathlib.Path(base)

    cache = base / "cold"
    done, want = run(tree_test, cache)
    check("1 cold: program works", done.returncode == 0 and done.stdout == want, done.stderr[:300])
    check("1 cold: one rlib made", len(rlibs(cache)) == 1, f"found {rlibs(cache)}")

    before = [(p, p.stat().st_mtime_ns) for p in rlibs(cache)]
    started = time.time()
    done, want = run(tree_test, cache)
    warm = time.time() - started
    check("2 warm: program works", done.returncode == 0 and done.stdout == want, done.stderr[:300])
    check("2 warm: rlib not built again", before and before == [(p, p.stat().st_mtime_ns) for p in rlibs(cache)])
    print(f"     warm run took {warm:.1f}s")

    cache = base / "plain"
    done, want = run(plain_test, cache)
    check("3 plain program works", done.returncode == 0 and done.stdout == want, done.stderr[:300])
    before = [(p, p.stat().st_mtime_ns) for p in rlibs(cache)]
    check("3 plain program uses the crate", len(before) == 1, f"found {before}")
    done, want = run(plain_test, cache)
    check("3 plain program again", done.returncode == 0 and done.stdout == want, done.stderr[:300])
    check("3 plain program: rlib not built again", before == [(p, p.stat().st_mtime_ns) for p in rlibs(cache)])

    blocked = base / "blocked"
    blocked.write_text("not a folder")
    done, want = run(tree_test, blocked)
    check("4 unwritable cache: program works", done.returncode == 0 and done.stdout == want, done.stderr[:300])

    cache = base / "race"
    with concurrent.futures.ThreadPoolExecutor(2) as pool:
        results = list(pool.map(lambda _: run(tree_test, cache), range(2)))
    check("5 two at once: both work", all(d.returncode == 0 and d.stdout == w for d, w in results), "; ".join(d.stderr[:200] for d, _ in results))
    check("5 two at once: one rlib left", len(rlibs(cache)) == 1, f"found {rlibs(cache)}")
    leftovers = [p for p in cache.rglob("*") if ".tmp" in p.name]
    check("5 two at once: no temp files left", not leftovers, f"{leftovers}")

    cache = base / "stale"
    run(tree_test, cache)
    key_dirs = {p.parent for p in rlibs(cache)}
    check("6 stale key: first run made one key folder", len(key_dirs) == 1, f"found {key_dirs}")
    for key_dir in key_dirs:
        key_dir.rename(cache / "0000000000000000")
    done, want = run(tree_test, cache)
    check("6 stale key: program works", done.returncode == 0 and done.stdout == want, done.stderr[:300])
    check("6 stale key: a new rlib for the real key", len(rlibs(cache)) == 2, f"found {rlibs(cache)}")

    cache = base / "builds"
    wraps = base / "wraps.cst"
    wraps.write_text("fn main() {\n    print(Vec[i32.MAX, 1].sum());\n}\n")
    env = dict(os.environ, CSTAR_CACHE=str(cache))
    for turn in ("first", "again"):
        done = subprocess.run([exe, "run", str(wraps)], capture_output=True, text=True, env=env, timeout=300)
        check(f"7 {turn}: run stops at the overflow", done.returncode == 101 and "wraps.cst:2: panic: attempt to add with overflow" in done.stderr, done.stderr[:300])
        done = subprocess.run([exe, "run", "--release", str(wraps)], capture_output=True, text=True, env=env, timeout=300)
        check(f"7 {turn}: --release wraps", done.returncode == 0 and done.stdout == "-2147483648\n", done.stdout + done.stderr[:300])
    check("7 two builds: one rlib each", len(rlibs(cache)) == 2, f"found {rlibs(cache)}")

    text = subprocess.run([exe, "rust", str(plain_test)], capture_output=True, env=env, timeout=300).stdout
    (base / "one.rs").write_bytes(text)
    built = subprocess.run(["rustc", "--edition", "2024", "-o", str(base / "one.exe"), str(base / "one.rs")], capture_output=True, text=True, encoding="utf-8", timeout=300)
    check("8 one file: rustc compiles it", built.returncode == 0, built.stderr[:300])
    if built.returncode == 0:
        done = subprocess.run([str(base / "one.exe")], capture_output=True, text=True, encoding="utf-8", timeout=60)
        check("8 one file: it works", done.stdout == plain_test.with_suffix(".out").read_text(encoding="utf-8"), done.stderr[:300])

print(f"{'FAILED: ' + ', '.join(failures) if failures else 'all ok'}")
sys.exit(bool(failures))
