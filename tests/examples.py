"""Run each program in `examples/` and compare what it prints.   python tests/examples.py path/to/cstar

The wanted output of `examples/NAME.cst` is `tests/examples/NAME.out`. Two more programs in `tests/examples` check that a
mistake and a panic are reported at the right line. This is the quick check that GitHub runs. The whole suite is `run_tests.py`.
"""
import pathlib, subprocess, sys

if len(sys.argv) != 2:
    sys.exit(__doc__)
compiler = str(pathlib.Path(sys.argv[1]).resolve())
here = pathlib.Path(__file__).resolve().parent
no_window = getattr(subprocess, "CREATE_NO_WINDOW", 0)

def run(file):
    return subprocess.run([compiler, "run", str(file)], stdin=subprocess.DEVNULL, capture_output=True, text=True,
                          encoding="utf-8", timeout=300, creationflags=no_window)

def example(file):
    want = (here / "examples" / file.name).with_suffix(".out").read_text(encoding="utf-8")
    done = run(file)
    return done.returncode == 0 and done.stdout == want, done

def reported(file, code, message):
    done = run(file)
    return done.returncode == code and message in done.stderr, done

checks = [(file.stem, lambda file=file: example(file)) for file in sorted((here.parent / "examples").glob("*.cst"))]
if not checks:
    sys.exit("no programs in examples/")
checks.append(("mistake", lambda: reported(here / "examples" / "mistake.cst", 1, "mistake.cst:4: error[")))
checks.append(("panic", lambda: reported(here / "examples" / "panic.cst", 101, "panic.cst:5: panic:")))

failed = 0
for name, check in checks:
    good, done = check()
    print("ok  " if good else "FAIL", name)
    if not good:
        failed += 1
        print(f"exit {done.returncode}\n--- stdout\n{done.stdout}--- stderr\n{done.stderr}")
print(f"{len(checks) - failed} of {len(checks)} passed")
sys.exit(bool(failed))
