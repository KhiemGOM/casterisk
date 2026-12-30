"""Run the tests of projects.   python tests/project/run.py path/to/cstar [NAME...]

Each folder here is one project, and `cstar run FOLDER` runs it (docs/libraries_plan.md).
  - out.txt in the folder: the program must print this and exit 0. With err.txt beside it, the warnings must be that text.
  - else a comment `//~ CODE` (`#~ CODE` in cstar.toml) marks a line that must have that error, and there must be no other error.
    `//~ CODE: text` also wants this text in the message. `//~ panic` marks the line of a panic, with exit 101.
A file is shown by its path from the project folder, with `/`: `parts/b.cst:3: error[CODE]: message`.
run_tests.py runs them too.
"""
import pathlib, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

here = pathlib.Path(__file__).parent
if len(sys.argv) < 2:
    sys.exit(__doc__)
compiler, names = str(pathlib.Path(sys.argv[1]).resolve()), sys.argv[2:]
NO_WINDOW = 0x08004000 if sys.platform == "win32" else 0

def marks(folder):
    found = []
    for file in sorted(folder.rglob("*")):
        if file.suffix in (".cst", ".toml"):
            for number, line in enumerate(file.read_text(encoding="utf-8").splitlines(), 1):
                mark = re.search(r"(?://|#)~ ([\w-]+)(?:: (.+))?", line)
                if mark:
                    found.append((f"{file.relative_to(folder).as_posix()}:{number}: ", mark[1], mark[2] or ""))
    return found

def check(folder):
    done = subprocess.run([compiler, "run", str(folder)], capture_output=True, text=True, encoding="utf-8", timeout=120, creationflags=NO_WINDOW)
    out = folder / "out.txt"
    if out.exists():
        want = out.read_text(encoding="utf-8")
        if done.returncode != 0:
            return f"exit {done.returncode}: {done.stderr.strip()[:300]}"
        if done.stdout != want:
            return f"wanted {want!r}, got {done.stdout!r}"
        err = folder / "err.txt"
        said = err.read_text(encoding="utf-8") if err.exists() else done.stderr
        return None if done.stderr == said else f"wanted {said!r} on stderr, got {done.stderr!r}"
    wanted = [place + ("panic:" if code == "panic" else f"error[{code}]:") for place, code, _ in marks(folder)]
    if not wanted:
        return "this test has no out.txt and no mark"
    code = 101 if wanted[0].endswith("panic:") else 1
    if done.returncode != code:
        return f"exit {done.returncode}, wanted {code} with {wanted}: {done.stderr.strip()[:200]}"
    shown = [line for line in done.stderr.splitlines() if "error[" in line or " panic:" in line]
    if len(shown) != len(wanted) or any(not any(line.startswith(want) for line in shown) for want in wanted):
        return f"wanted {wanted}, got {shown}"
    # The text stands in the error of its own line.
    missing = [text for place, _, text in marks(folder) if not any(line.startswith(place) and text in line for line in shown)]
    return f"wanted {missing} in {shown}" if missing else None

folders = [folder for folder in sorted(here.iterdir()) if folder.is_dir() and folder.name != "__pycache__" and (not names or folder.name in names)]
def one(folder):
    try:
        return check(folder)
    except Exception as error:
        return repr(error)

failed = 0
with ThreadPoolExecutor(6) as pool:
    problems = list(pool.map(one, folders))
for folder, problem in zip(folders, problems):
    print("FAIL" if problem else "ok  ", folder.name, problem or "")
    failed += bool(problem)
print(f"{len(folders) - failed} of {len(folders)} passed")
sys.exit(bool(failed))
