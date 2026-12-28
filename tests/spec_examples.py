"""Every example of the spec, run.   python tests/spec_examples.py path/to/cstar [WORD] [--spec FILE] [--missing]

Not in the suite: run it once at the end of a phase, or after a change of the spec. WORD runs only the frames with that word in their name.
The examples are taken out of docs/language_spec.md, docs/programs.md and docs/library.md word for word. tests/spec_frames.txt holds what goes around each one:

    === NAME | a line that stands in exactly one example         (without `|` the program is all in the frame: a table or a rule in prose)
    -sub OLD ==> NEW     a stand-in, for a body that the spec writes as `...`
    -late OLD ==> NEW    the example has the old form of something that is decided; docs/spec_issues.md has the new text
    -bad PART => code    the line with PART gives this error; the good run leaves the line out
    -differs WHY         known not to be so yet; WHY names the entry in docs/spec_check.md
    -exit N              the exit code, when it is not 0
    -in TEXT             what it reads; `\\n` is a new line
    -skip WHY            not a program
    @@                   the example; `@@3-5` is its lines 3 to 5, and `@@3-5 of LINE` those of the example with that line
    --out                what it prints

--missing lists the examples that have no frame.
"""
import concurrent.futures, pathlib, re, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
QUIET = {"creationflags": 0x08000000 | 0x4000} if sys.platform == "win32" else {}

def blocks(path):
    found, now, start = [], None, 0
    for number, line in enumerate(path.read_text(encoding="utf8").split("\n"), 1):
        if line.strip().startswith("```"):
            if now is None: now, start = [], number + 1
            else: found.append((start, now)); now = None
        elif now is not None: now.append(line.rstrip("\r"))
    return found

def frames(path):
    found = []
    for part in re.split(r"^=== ", path.read_text(encoding="utf8").replace("\r", ""), flags=re.M)[1:]:
        head, _, rest = part.partition("\n")
        name, _, key = head.partition(" | ")
        body, _, out = rest.partition("\n--out\n")
        one = {"name": name.strip(), "key": key.strip(), "sub": [], "late": [], "bad": [], "exit": 0, "in": None, "differs": None, "skip": None, "out": out.rstrip("\n") if "\n--out\n" in rest else None}
        lines = body.split("\n")
        while lines and re.match(r"-(sub|late|bad|exit|in|skip|differs)\b", lines[0]):
            word, _, what = lines.pop(0)[1:].partition(" ")
            if word == "bad": one[word].append(tuple(x.strip() for x in what.rsplit(" => ", 1)))
            elif word in ("sub", "late"): one[word].append(tuple(what.split(" ==> ", 1)))
            else: one[word] = int(what) if word == "exit" else what
        one["body"] = "\n".join(lines).strip("\n")
        found.append(one)
    return found

def program(frame, block, bad, find=None):
    """The text, and the lines that must give an error."""
    text, wanted = [], []
    def put(line, example):
        plain = line
        for old, new in frame["sub"] + frame["late"] if example else []: line = line.replace(old, new)
        code = next((code for part, code in frame["bad"] if part in plain), None)
        if code and not bad: return
        text.append(line)
        if code: wanted.append((len(text), code))
    for line in frame["body"].split("\n"):
        part = re.fullmatch(r"\s*@@(?:(\d+)-(\d+))?(?: of (.+))?", line)
        if part:
            source = find(part[3])[0][1] if part[3] else block
            for inner in source[int(part[1]) - 1:int(part[2])] if part[1] else source: put(inner, True)
        else: put(line, False)
    return "\n".join(text) + "\n", wanted

def run(cstar, frame, block, bad, find):
    text, wanted = program(frame, block, bad, find)
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as folder:
        file = pathlib.Path(folder) / "x.cst"
        file.write_text(text, encoding="utf8", newline="\n")
        word = "test" if re.search(r"^\s*test fn", text, re.M) and "fn main" not in text else "run"
        try: got = subprocess.run([cstar, word, str(file)], capture_output=True, text=True, encoding="utf8", errors="replace", timeout=120, input=(frame["in"] or "").replace("\\n", "\n"), cwd=folder, **QUIET)
        except subprocess.TimeoutExpired: return "no end after 120 s", text
    errors = [(int(a), b) for a, b in re.findall(r"x\.cst:(\d+): error\[([\w-]+)\]", got.stderr + got.stdout)]
    if bad:
        if sorted(set(errors)) == sorted(set(wanted)): return None, text
        return "wanted " + ", ".join(f"{a} {b}" for a, b in wanted) + "\n" + (got.stderr or got.stdout), text
    if got.returncode != frame["exit"]: return f"exit {got.returncode}\n{got.stderr}{got.stdout}", text
    out = got.stdout.replace("\r", "").rstrip("\n")
    if frame["out"] is not None and out != frame["out"]: return f"printed\n{out}\nand not\n{frame['out']}", text
    return None, text

def main():
    args = sys.argv[1:]
    docs = [HERE.parent / "docs" / name for name in ("language_spec.md", "programs.md", "library.md")]
    if "--spec" in args: docs[0] = pathlib.Path(args.pop(args.index("--spec") + 1))
    flags, plain = [a for a in args if a.startswith("--")], [a for a in args if not a.startswith("--")]
    all_blocks, work, used, wrong = [((doc.name, start), lines) for doc in docs for start, lines in blocks(doc)], [], set(), []
    find = lambda key: [(start, lines) for start, lines in all_blocks if any(line.strip() == key for line in lines)]
    for frame in frames(HERE / "spec_frames.txt"):
        block, at = [], ("", 0)
        if frame["key"]:
            fits = find(frame["key"])
            if len(fits) != 1: wrong.append(f"{frame['name']}: its line stands in {len(fits)} examples, not in one"); continue
            at, block = fits[0]; used.add(at)
        if frame["skip"] is None and (len(plain) < 2 or plain[1] in frame["name"]):
            if any(part not in "\n".join(block) + frame["body"] for part, _ in frame["bad"]): wrong.append(f"{frame['name']}: a -bad line is not there")
            work += [(frame, at, block, bad) for bad in ([False, True] if frame["bad"] else [False])]
    if "--missing" in flags:
        for start, lines in all_blocks:
            if start not in used: print(f"{start[0]}:{start[1]}: {next((x for x in lines if x.strip()), '')}")
        return
    cstar = str(pathlib.Path(plain[0]).resolve())
    with concurrent.futures.ThreadPoolExecutor(4) as pool: results = list(pool.map(lambda w: run(cstar, w[0], w[2], w[3], find), work))
    for line in wrong: print("FRAME", line)
    known = set()
    for number, ((frame, at, _, bad), (why, text)) in enumerate(zip(work, results)):
        if frame["differs"]:
            known.add(frame["name"] + ": " + frame["differs"])
            results[number] = (None, text) if why else ("it is as the spec says now: take the `-differs` away", text)
            why = results[number][0]
        if why:
            print(f"DIFFERS {frame['name']}{' (bad lines)' if bad else ''} {at[0]}:{at[1]}\n    " + why.strip().replace("\n", "\n    "))
            if "--show" in flags: print("\n".join(f"{n:4} {line}" for n, line in enumerate(text.split("\n"), 1)))
    old = [frame["name"] for frame in dict((f["name"], f) for f, *_ in work).values() if frame["late"]]
    if old: print(f"{len(old)} have an old form that is decided: " + ", ".join(old))
    if known: print("known to differ: " + "; ".join(sorted(known)))
    print(f"{sum(1 for why, _ in results if not why)} of {len(work)} as the spec says, {len(wrong)} frames without an example")
    sys.exit(1 if wrong or any(why for why, _ in results) else 0)

main()
