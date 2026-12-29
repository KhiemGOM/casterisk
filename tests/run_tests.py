"""Run the C* test programs.   python run_tests.py path/to/cstar [--goals] [--core-only]

tests/native/{run,fail} are run with the flag `--allow-native`: they may write `native fn`, which only std may do.

What cstar must do:
  cstar run FILE   compile and run FILE
  - works:         print the program's output, exit 0
  - won't compile: stderr has  FILE:LINE: error[CODE]: message   exit 1
  - panics:        stderr has  FILE:LINE: panic: message         exit 101
A '//~ CODE' comment marks the line where the error or panic must be reported.
A fail test with several '//~' comments wants exactly those errors, in that order.
The files go by topic. A new test is a new case in the file of its topic, not a new file. `// case: NAME` starts a case.
A fail or panic test may hold several programs, each after a line '//==== NAME'. Each one is run by itself, and an error
still has to name the line of the whole file.
A run test may have a FILE.in, which is given to the program as its input.
A test in tests/test runs `cstar test FILE`. Its output must be FILE.out, and the exit code
1 when a line starts with FAIL, else 0. A name that ends in `--slow` runs with that flag.
A test in tests/ends holds several programs, each after a line '//==== NAME'. FILE.out has the same lines, and below each one
what `cstar run` writes on both outputs, in the order in which it comes, and then `exit CODE` (`exit stopped` when the program
stopped itself, which has another number on each system).
A test in tests/release is a run test for a release build: `cstar run --release FILE`.
tests/project holds projects of several files. They have a runner of their own, `tests/project/run.py`, which runs here too.
`tests/project/git_libs.py` tests the libraries from git, and runs here too. So does `tests/size.py`, for the size of the Rust.
--goals also runs tests/goals, the real programs that each slice works towards, and the game in docs/game.
--core-only runs the compiler with its flag `--core-only` (every std name is unknown), runs tests/core_only too, and
sorts every failure of the other tests: STD when the program names a std word (the failure comes from std, so it
is expected until the C* version is loaded), WRONG when it names none (something of core or sys was cut).
WRONG must be 0, and so must a failure in tests/core_only.
"""
import pathlib, re, subprocess, sys, tempfile

here = pathlib.Path(__file__).parent
arguments = [a for a in sys.argv[1:] if a != "--goals"]
compiler = arguments or sys.exit(__doc__)
kinds = ("run", "panic", "fail", "test", "ends", "release") + (("goals",) if "--goals" in sys.argv else ())
failed = []
core_only = "--core-only" in sys.argv
STD_WORDS = re.compile(r"\b(Heap|SortedBag|List|Pool|Spot|Rng|Rng64|Regex|RegexMatch)\b|std\.random")

def names_std(test):
    """Does the program name a std word, not counting comments?"""
    text = "\n".join(line.split("//")[0] for line in test.read_text(encoding="utf-8").splitlines())
    return bool(STD_WORDS.search(text))

def programs(test):
    """(name, text) of each program of a file. Empty lines stand for the other programs, so no line number changes."""
    lines = test.read_text(encoding="utf-8").splitlines()
    starts = [n for n, line in enumerate(lines) if line.startswith("//====")]
    ends = starts[1:] + [len(lines)]
    return [(lines[a][6:].strip(), "\n" * a + "\n".join(lines[a:b]) + "\n") for a, b in zip(starts, ends)]

def check_ends(test):
    """Both outputs of each program in one pipe, so their order counts too. A name that ends with `--release` makes a release build."""
    want, got = test.with_suffix(".out").read_text(encoding="utf-8"), ""
    with tempfile.TemporaryDirectory() as folder:
        copy = pathlib.Path(folder) / test.name
        for name, text in programs(test):
            copy.write_text(text, encoding="utf-8", newline="\n")
            release = ["--release"] if name.endswith("--release") else []
            done = subprocess.run([*compiler, "run", *release, str(copy)], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
            shown = done.stdout.decode("utf-8", "replace").replace("\r\n", "\n").replace(str(copy), test.name)
            code = "stopped" if done.returncode in (0xC0000409, 134) else done.returncode
            got += f"//==== {name}\n{shown}exit {code}\n"
    if got == want:
        return None
    line = next((n for n, (a, b) in enumerate(zip(want.splitlines(), got.splitlines()), 1) if a != b), 0)
    return f"line {line} of the output: wanted {want.splitlines()[line - 1:line]}, got {got.splitlines()[line - 1:line]}"

def check(test):
    if test.parent.name == "ends":
        return check_ends(test)
    parts = programs(test) if test.parent.name in ("fail", "panic") else []
    if not parts:
        return check_one(test)
    problems = []
    with tempfile.TemporaryDirectory() as folder:
        # The same last two folders, because `check_one` reads the kind of the test from them.
        copy = pathlib.Path(folder) / test.parent.parent.name / test.parent.name / test.name
        copy.parent.mkdir(parents=True)
        for name, text in parts:
            copy.write_text(text, encoding="utf-8", newline="\n")
            problem = check_one(copy)
            if problem:
                problems.append(f"{name}: {problem}")
    return "; ".join(problems) or None

def check_one(test):
    command = "test" if test.parent.name == "test" else "run"
    # tests/native counts as a std file: `native` is allowed in it (docs/primitives.md, P7).
    flags = ["--allow-native"] if test.parent.parent.name == "native" else []
    release = ["--release"] if test.parent.name == "release" else ["--slow"] if test.stem.endswith("--slow") else []
    done = subprocess.run([*compiler, *flags, command, *release, str(test)], capture_output=True, input=(test.with_suffix('.in').read_text(encoding='utf-8') if test.with_suffix('.in').exists() else ''),
                          text=True, encoding="utf-8", timeout=120)
    if test.parent.name == "test":
        want = test.with_suffix(".out").read_text(encoding="utf-8")
        code = 1 if any(line.startswith("FAIL") for line in want.splitlines()) else 0
        if done.stdout != want:
            return f"wanted {want!r}, got {done.stdout!r} {done.stderr.strip()[:300]!r}"
        return None if done.returncode == code else f"exit {done.returncode}, wanted {code}"
    if test.parent.name in ("run", "goals", "game", "release"):
        want = test.with_suffix(".out").read_text(encoding="utf-8")
        if done.returncode != 0:
            return f"exit {done.returncode}: {done.stderr.strip()[:300]}"
        return None if done.stdout == want else f"wanted {want!r}, got {done.stdout!r}"
    lines = test.read_text(encoding="utf-8").splitlines()
    marks = [(n, l.split("//~")[1].strip()) for n, l in enumerate(lines, 1) if "//~" in l]
    line, code = marks[0]
    panics = test.parent.name == "panic"
    # Several marks (step 3b): every error must be there, in this order, and no other error.
    if len(marks) > 1 and not panics:
        if done.returncode != 1:
            return f"exit {done.returncode}, wanted 1"
        found = [l for l in done.stderr.splitlines() if "error[" in l]
        wanted = [f"{test.name}:{n}: error[{c}]:" for n, c in marks]
        if len(found) != len(wanted) or any(w not in f for w, f in zip(wanted, found)):
            return f"wanted {wanted}, got {found!r}"
        return None
    want = f"{test.name}:{line}: " + ("panic:" if panics else f"error[{code}]:")
    if done.returncode != (101 if panics else 1):
        return f"exit {done.returncode}, wanted {want}"
    return None if want in done.stderr else f"wanted {want}, got {done.stderr.strip()[:300]!r}"

own = [t for kind in ("run", "fail") for t in sorted((here / "core_only" / kind).glob("*.cst"))] if core_only else []
own += [t for kind in ("run", "fail", "panic") for t in sorted((here / "native" / kind).glob("*.cst"))]
tests = own + [t for kind in kinds for t in sorted((here / kind).glob("*.cst"))]
if "goals" in kinds:
    tests += sorted((here.parent / "docs" / "game").glob("*.cst"))
std_failed, wrong = [], []
for test in tests:
    try:
        problem = check(test)
    except Exception as error:
        problem = repr(error)
    label = "ok  " if problem is None else "FAIL"
    if problem and core_only and test not in own:
        label = "STD " if names_std(test) else "WRONG"
    print(label, f"{test.parent.name}/{test.stem}", problem or "")
    if problem:
        (std_failed if label == "STD " else wrong if label == "WRONG" else failed).append(test)
print(f"{len(tests) - len(failed) - len(std_failed) - len(wrong)} of {len(tests)} passed")
projects_failed = 0
if not core_only:
    # Projects, libraries from git, and how much Rust a class tree gives.
    for runner in ("project/run.py", "project/git_libs.py", "size.py"):
        done = subprocess.run([sys.executable, str(here / runner), compiler[0]], capture_output=True, text=True, encoding="utf-8")
        print(done.stdout + done.stderr, end="")
        projects_failed |= done.returncode
if core_only:
    print(f"{len(std_failed)} fail with a std word (expected until C* std is loaded), {len(wrong)} WRONG (must be 0)")
sys.exit(bool(failed or wrong or projects_failed))
