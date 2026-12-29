"""The Rust of a class tree grows in a straight line.   python tests/size.py path/to/cstar

An `open` class with twice as many children may give about twice as much Rust, not four times as much. It was four times until
December 2026: 64 children gave 4290 functions, also in a program that never goes down. run_tests.py runs this too.
"""
import pathlib, subprocess, sys, tempfile

if len(sys.argv) < 2:
    sys.exit(__doc__)
compiler = str(pathlib.Path(sys.argv[1]).resolve())
NO_WINDOW = 0x08004000 if sys.platform == "win32" else 0

# What `main` does with `all`, a `Vec<Box<any Animal>>`.
USES = {
    "no_way_down": "for one in &all { print(one.speak()); }",
    "a_borrow_goes_down": "for one in &all { if var a: &A1 = one { print(a.speak()); } }",
    "a_box_goes_down": "for one in all { if var a: Box<A1> = one { print(a.speak()); } }",
    "a_box_goes_down_to_the_middle": "for one in all { if var a: Box<any Middle> = one { print(a.speak()); } }",
}

def program(children, use):
    lines = ['open class Animal { pub name: str; open fn speak(&self) -> str => "hm"; }', "open class Middle inher Animal { }"]
    lines += [f'class A{n} inher Animal {{ over fn speak(&self) -> str => "a{n}"; }}' for n in range(children)]
    return "\n".join([*lines, 'fn main() {', '    var all: Vec<Box<any Animal>> = Vec[Box(A1("x")), Box(Middle("m"))];', f"    {use}", "}", ""])

def size(children, use):
    with tempfile.TemporaryDirectory() as folder:
        file = pathlib.Path(folder) / "tree.cst"
        file.write_text(program(children, use), encoding="utf-8")
        done = subprocess.run([compiler, "rust", str(file)], capture_output=True, text=True, encoding="utf-8", timeout=60, creationflags=NO_WINDOW)
    if done.returncode != 0:
        raise ValueError(done.stderr.strip()[:300])
    return len(done.stdout)

failed = 0
for name, use in USES.items():
    small, middle, big = (size(children, use) for children in (16, 32, 64))
    # Twice as many new children: twice the new text in a straight line, four times in a square.
    times = (big - middle) / (middle - small)
    problem = f"16, 32 and 64 children give {small}, {middle} and {big} letters of Rust" if times > 2.5 else ""
    print("FAIL" if problem else "ok  ", name, problem)
    failed += bool(problem)
print(f"{len(USES) - failed} of {len(USES)} passed")
sys.exit(bool(failed))
