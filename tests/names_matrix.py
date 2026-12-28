"""Every kind of name against every other, in each use.   python tests/names_matrix.py path/to/cstar [JOBS] [--uses X.y,pat]

Not in the suite: it runs about 2500 small programs. Run it once after a change of how names are found (docs/names_plan.md).
It needs no list of right answers. The rule is: with a nearer thing of that name, a thing further out with the same name changes nothing.
It prints each place where it does change something. Some are right: types and values are looked up apart, and `Q<i32>` means only what takes types.
"""
import collections, concurrent.futures, os, pathlib, subprocess, sys, tempfile

OUTER = {  # the kind: what stands at the top, always with the name Q
    "const": "const Q: i32 = 7;", "constlist": "const Q = [7, 8];", "global": "var Q: i32 = 7;",
    "fn": "fn Q(x: i32) -> i32 => x + 100;", "fngen": "fn Q<T>(x: i32) -> i32 => x + 200;",
    "class": "class Q { pub y: i32; }", "classgen": "class Q<T> { pub y: T; }", "struct": "struct Q { y: i32; }",
    "enum": "enum Q { P, S }", "case": "enum Zz { Q, P }", "casev": "union Zz { Q(i32), P }",
    "cat": "cat Q { pub const y = 5; pub fn Q(x: i32) -> i32 => x + 300; }",
    "syntype": "syn Q = (i32, i32);", "synfn": "fn other(x: i32) -> i32 => x + 400;\nsyn Q = other;", "trait": "trait Q { fn go(&self); }",
}
NEAR = {  # in the function: (a line of its body, its argument)
    "none": ("", ""), "local": ("var Q = 1;", ""), "locallist": ("var Q = [1, 2];", ""), "localfn": ("var Q = fn(x: i32) => x;", ""),
    "localconst": ("const Q: i32 = 3;", ""), "arg": ("", "Q: i32"), "typearg": ("", "<Q>"),
}
NEAR_CAT = {  # in the `cat` around the function
    "cat:const": "const Q: i32 = 9;", "cat:fn": "fn Q(x: i32) -> i32 => x + 500;", "cat:class": "class Q { pub y: i32; }",
    "cat:enum": "enum Q { P, S }", "cat:cat": "cat Q { pub const y = 6; pub fn Q(x: i32) -> i32 => x + 600; }",
}
USES = {
    "X": "var a = Q; print(a);", "X(1)": "var a = Q(1);", "X[0]": "var a = Q[0];", "X[]": "var a: Vec<i32> = Q[];",
    "X<i32>(1)": "var a = Q<i32>(1);", "X<i": "var i = 2; var a = Q < i;", "X{}": "var a = Q { y: 1 };", "X.y": "var a = Q.y; print(a);",
    "X.P": "var a = Q.P;", "type": "var a: Option<Q> = None;", "pat": 'match 7 { Q => print("hit"), _ => print("no") }',
    "patcase": 'var z: Zz = Zz.P; match z { Q => print("hit"), _ => print("no") }', "known": "var z: Zz = Q;", "known(1)": "var z: Zz = Q(1);",
}

def program(outer, near, use):
    top, body = OUTER.get(outer, ""), USES[use]
    union = "union Zz { P, W(i32) }\n" if "Zz" in body and "Zz" not in top else ""
    if near in NEAR_CAT:
        return f'{union}{top}\ncat inn {{\n{NEAR_CAT[near]}\npub fn go!() {{ {body} print("ok"); }}\n}}\nfn main!() {{ inn.go!(); }}\n'
    line, given = NEAR[near]
    types, given = (given, "") if given.startswith("<") else ("", given)
    call = f"go!{'<i32>' if types else ''}({'1' if given else ''});"
    return f'{union}{top}\nfn go!{types}({given}) {{ {line} {body} print("ok"); }}\nfn main!() {{ {call} }}\n'

def main():
    words = sys.argv[1:]
    picked = words.pop(words.index("--uses") + 1).split(",") if "--uses" in words else list(USES)
    words = [word for word in words if word != "--uses"]
    compiler, jobs = words[0], int(words[1]) if len(words) > 1 else 4
    keys = [(outer, near, use) for use in picked for near in [*NEAR, *NEAR_CAT] for outer in ["", *OUTER] if outer or near != "none"]
    hidden = {"creationflags": 0x08000000} if os.name == "nt" else {}

    def run(job):
        number, key = job
        file = pathlib.Path(folder) / f"p{number}.cst"
        file.write_text(program(*key), encoding="utf-8", newline="\n")
        done = subprocess.run([compiler, "run", str(file)], capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=120, **hidden)
        lines = (done.stdout + done.stderr).strip().split("\n")
        return key, " ".join(lines[:3]) if done.returncode == 0 else lines[0].split(": ", 1)[-1]

    with tempfile.TemporaryDirectory() as folder, concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        found = dict(pool.map(run, enumerate(keys)))
    broken = [key for key, text in found.items() if "bug in cstar" in text or "panicked" in text]
    for key in broken:
        print("BUG", *key, found[key][:120])
    same = collections.defaultdict(list)
    for (outer, near, use), text in found.items():
        alone = found.get(("", near, use))
        # A case is there or not, so these cannot be compared.
        if near == "none" or not outer or outer in ("case", "casev") and use in ("patcase", "known", "known(1)"):
            continue
        if text != alone:
            same[near, use, alone, text].append(outer)
    for (near, use, alone, text), outers in sorted(same.items()):
        print(f"{near:10} {use:10} beside {', '.join(outers)}\n      alone: {alone[:120]}\n      now:   {text[:120]}")
    print(f"{len(found)} programs, {len(broken)} bugs, {sum(map(len, same.values()))} differences")
    sys.exit(bool(broken))

main()
