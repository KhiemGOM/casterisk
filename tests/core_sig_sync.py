"""The lines of std text and the rows of src/native.rs must agree (docs/core_sig_plan.md).
   python tests/core_sig_sync.py path/to/cstar.exe

Each `native fn` in a block of src/std/*.cst needs a row with its Rust, and each row needs a line. This test fails when:
  - a line has no row, or a row has no line;
  - a method of numbers takes another number of arguments than its line in core.cst says, or the other kind of number.
"""
import concurrent.futures, pathlib, re, subprocess, sys, tempfile

root = pathlib.Path(__file__).parent.parent
compiler = next((a for a in sys.argv[1:] if not a.startswith("--")), None) or sys.exit(__doc__)

native_text = (root / "src/native.rs").read_text(encoding="utf-8")
problems = []

# D5: `syn sorted = sort~;` in a block gives a method a second name. Its row says `syn` and the row of the first name. Each such row
# needs its line, and each line whose first name has a row needs a row. After this, only the first names are looked at.
SYN_ROW = r'\("([^"]+)", "syn ([^"]+)"\),?'
syn_rows = set(re.findall(SYN_ROW, native_text))
native_text = re.sub(SYN_ROW, "", native_text)
syn_lines = set()
for file in sorted((root / "src/std").glob("*.cst")):
    block = None
    for line in file.read_text(encoding="utf-8").splitlines():
        if header := re.match(r"(\$?\w+|\[).*\{\s*$", line):
            block = header.group(1)
        elif line.startswith("}"):
            block = None
        elif (m := re.match(r"\s+syn ([\w.?]+~?) = ([\w.?]+~?);\s*$", line)) and f'("{block}.{m.group(2)}",' in native_text:
            syn_lines.add((f"{block}.{m.group(1)}", f"{block}.{m.group(2)}"))
for new, old in sorted(syn_rows - syn_lines):
    problems.append(f"{new}: a second name of {old} in native.rs, no `syn` line in std text")
for new, old in sorted(syn_lines - syn_rows):
    problems.append(f"{new}: a second name of {old} in std text, no `syn` row in native.rs")

# C1, C23: the methods of numbers are lines of three blocks in src/std/core.cst. `$Num.log<Float>` is a row for decimals only.
KINDS = {"$Num<T> {": "any", "$Num<T impl Integer> {": "whole", "$Num<T impl Float> {": "decimal"}
declared = {}
# The lines with `&mut self`: they need a variable that can change, and give nothing.
changing = set()
kind = None
for line in (root / "src/std/core.cst").read_text(encoding="utf-8").splitlines():
    if line.startswith("$Num"):
        kind = KINDS.get(line) or problems.append(f"core.cst: cannot read the block: {line}")
    elif m := re.match(r"\s*pub (?:const )?native fn ([\w.?]+~?)(?:<[^>]*>)?\((&mut )?self(?:, (.*?))?\)(?: -> .*)?;\s*$", line):
        declared.setdefault(m.group(1), {}).setdefault(kind, set()).add(len(m.group(3).split(", ")) if m.group(3) else 0)
        if m.group(2):
            changing.add(m.group(1))
    elif "native fn" in line:
        problems.append(f"core.cst: cannot read the line: {line}")
number_rows = set(re.findall(r'\("\$Num\.([^"]+)",', native_text))
# A row with `t_U` is for a line that is called with a written type: `x.to.round<i32>()`.
typed = set(re.findall(r'\("\$Num\.([^"]+)", "[^\n]*\bt_U\b', native_text))
for name, kinds in sorted(declared.items()):
    if name not in number_rows:
        problems.append(f"{name}: in core.cst, no row in native.rs")
for name in sorted(number_rows):
    plain = name.removesuffix("<Float>")
    if plain not in declared or name != plain and not {"any", "decimal"} & set(declared[plain]):
        problems.append(f"$Num.{name}: a row in native.rs, no line in core.cst")

def ask(name, ty, count):
    one = "4.0" if ty == "f64" else "4"
    written = "<i32>" if name in typed else ""
    with tempfile.TemporaryDirectory() as folder:
        path = pathlib.Path(folder) / "t.cst"
        start = f"mut x: {ty} = {one};\n    " if name in changing else f"var x: {ty} = {one};\n    var y = "
        path.write_text(f"fn main() {{\n    {start}x.{name}{written}({', '.join([one] * count)});\n}}\n", encoding="utf-8")
        return subprocess.run([compiler, "rust", str(path)], capture_output=True, text=True, encoding="utf-8").stderr.strip()

def check_number(name):
    found = []
    for ty, kind in (("i32", "whole"), ("f64", "decimal")):
        counts = declared[name].get("any", set()) | declared[name].get(kind, set())
        for count in counts:
            if said := ask(name, ty, count):
                found.append(f"{name}: core.cst has it for {ty} with {count} arguments, cstar says: {said[:150]}")
        # One argument too many, and the other kind of number, are errors of cstar.
        if counts and not re.search("wrong-argument-count|expected `\\)`", ask(name, ty, max(counts) + 1)):
            found.append(f"{name}: cstar takes one argument more than its line on {ty}")
        if not counts and not re.search(r"only for (decimals|whole numbers)|catalog is for", ask(name, ty, 0)):
            found.append(f"{name}: no line for {ty}, but cstar does not say so")
    return found

methods = sorted(declared)
with concurrent.futures.ThreadPoolExecutor(12) as pool:
    for found in pool.map(check_number, methods):
        problems += found

# C2, C17: the methods of text and of a letter are C* text: blocks `str { }`, `ascii { }`, `char { }`, `achar { }` in
# src/std/core_text.cst. Each `native fn` needs a row in src/native.rs, and each such row needs a line.
# The blocks of one built-in type, or of every union with a `fn ^` (`BUILT_IN` in src/native.rs).
OWN_BLOCKS = re.findall(r'\("(\$\w+)", "\w+"\)', native_text.split("const BUILT_IN", 1)[1].split("];", 1)[0])
core_text = (root / "src/std/core_text.cst").read_text(encoding="utf-8")
rows = set(re.findall(r'\("((?:(?:str|ascii|char|achar)\.|\$)[^"]+)",', (root / "src/native.rs").read_text(encoding="utf-8")))
rows = {name for name in rows - set(OWN_BLOCKS) if not name.startswith(("$Iter", "$Num", *(f"{block}." for block in OWN_BLOCKS)))}
# `str.push~text` is a second row of the line `push`, as `~back` is for the blocks below.
rows = {re.sub(r"~\w+$", "", name) for name in rows}
# A `native trait` has its entry in the same file, and no Rust of its own.
rows -= set(re.findall(r"native trait (\$\w+)", (root / "src/std/core_traits.cst").read_text(encoding="utf-8")))
text_declared = set()
owner = None
for line in core_text.splitlines():
    header = re.match(r"(str|ascii|char|achar) \{\s*$", line)
    if header:
        owner = header.group(1)
    elif line.startswith("}"):
        owner = None
    elif m := re.match(r"\s*(?:pub )?(?:const )?native fn (\$?[\w.?]+)[<(]", line):
        text_declared.add(f"{owner}.{m.group(1)}" if owner else m.group(1))
    elif "native fn" in line:
        problems.append(f"core_text.cst: cannot read the line: {line}")
# The hidden functions and types of the other files (`$proc_exit`, `$Child`) have a row too.
for file in sorted((root / "src/std").glob("*.cst")):
    if file.name not in ("core.cst", "core_text.cst"):
        text_declared |= set(re.findall(r"native (?:fn|class) (\$[\w.?]+)", file.read_text(encoding="utf-8")))
# A hidden function in a `cat` has the name of the `cat` in its row: `read.$ask`.
in_cats = set(re.findall(r'\("[\w.]+\.(\$\w+)",', native_text))
text_declared -= in_cats
for name in sorted(text_declared - rows):
    problems.append(f"{name}: in std text, no row in native.rs")
for name in sorted(rows - text_declared):
    problems.append(f"{name}: a row in native.rs, no line in a std file")
methods = list(methods) + sorted(text_declared)

# C3b, C4: the methods of Option, Result and lists are `native fn` lines in the blocks of src/std/core_blocks.cst, which every
# program gets. The block `[T]` is for every list; its rows in native.rs start with `[.`. The block `$Iter<T>` is for everything that can be looped over. A second row with `~back` or `~exact` is the same line.
# Each line needs a row in src/native.rs (its Rust), and each such row needs a line. unions.rs has no table of names any more.
blocks = (root / "src/std/core_blocks.cst").read_text(encoding="utf-8")
own = "|".join(map(re.escape, OWN_BLOCKS))
native_rows = set(re.findall(r'\("((?:Option|Result|Vec|\[|\$Iter|' + own + r')\.[^"~]+~?)(?:~\w+)?",', native_text))
# `$Unwrap.unwrap/1` is the row of the `unwrap` that takes one argument.
native_rows = {re.sub(r"/\d+$", "", row) for row in native_rows}
special_rows = {row for row in native_rows if "<" in row}
native_rows -= special_rows
# Blocks for `$Iter<..>` stand in other files of std too, beside the class or the trait that they need.
for file in sorted((root / "src/std").glob("*.cst")):
    if file.name != "core_blocks.cst":
        blocks += "\n" + "\n".join(re.findall(r"^\$Iter<.*?^\}", file.read_text(encoding="utf-8"), re.M | re.S))
special_lines = set()
block_declared = set()
owner = None
for line in blocks.splitlines():
    header = re.match(rf"(Option|Result|Vec|\[|\$Iter|{own})(?:<.*|&?\w[\w ]*\] | )\{{\s*$", line) or re.match(rf"({own})(?:<.*?>)? \{{.*\}}\s*$", line)
    if header:
        owner = header.group(1)
        # A name can have lines in several `$Iter<..>` blocks: `$Iter.max<Integer>` is the row of the line in `$Iter<T impl Integer>`.
        shape = re.sub(r"\s*\{\s*$", "", line)[len(owner):]
        bound = re.match(r"<\w+ impl (Integer|Float)>$", shape)
        if owner == "[":
            # `[.join<&ascii>` is the row of the line in the block `[&ascii]`.
            shape = f"<{shape.split(' impl ')[0].rstrip(']')}>"
            continue
        shape = f"<{bound.group(1)}>" if bound else re.sub(r"(?: impl \w+)+>$", ">", shape)
        # `Option.copy<Option<&T>>`: these rows name the whole type.
        if owner in ("Option", "Result"):
            shape = f"<{owner}{shape}>"
        # `$Range<T> { pub native fn has?(&self, item: T) -> bool; }` on one line.
        block_declared |= {f"{owner}.{name}" for name in re.findall(r"native fn ([\w.?]+)", line)}
        continue
    m = re.match(r"\s*pub (?:const )?native fn ([\w.?]+?(?:&mut|&|~)?)!?[<(]", line)
    if m:
        block_declared.add(f"{owner}.{m.group(1)}")
        special_lines.add(f"{owner}.{m.group(1)}{shape}")
        # A line that takes a range (`get(1..3)`), beside the one of the same name that takes a position.
        if "impl Span<" in line:
            special_lines.add(f"{owner}.{m.group(1)}<Span>")
    elif "native fn" in line and "native fn $" not in line:
        problems.append(f"core_blocks.cst: cannot read the line: {line}")
for name in sorted(block_declared - native_rows):
    problems.append(f"{name}: in core_blocks.cst, no row in native.rs")
for name in sorted(native_rows - block_declared):
    problems.append(f"{name}: a row in native.rs, no line in core_blocks.cst")
for name in sorted(special_rows - special_lines):
    problems.append(f"{name}: a row in native.rs, no line in a block for such items")
if "UNION_METHODS" in (root / "src/checker/unions.rs").read_text(encoding="utf-8"):
    problems.append("unions.rs still has a table of method names")
methods = list(methods) + sorted(block_declared)

for p in problems:
    print("FAIL", p)
print(f"{len(methods)} methods, {len(problems)} problems")
sys.exit(1 if problems else 0)
