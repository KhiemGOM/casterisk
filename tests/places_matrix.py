"""Every feature in every place.   python tests/places_matrix.py path/to/cstar [JOBS] [--import] [--feature A,B] [--place C,D] [--show]

Not in the suite: about 13000 small functions in 150 programs, 2 minutes. Run it after a change of how values are read, called or written.
A feature is one line on one value, with the text that it must print. That text is written here by hand, from the spec. A place says where
the value comes from (a field, a list, a lambda, a generic function), or where the result goes to. The place never changes the text.
The places `c_...` are for lines that change a value. With `--import` the shared part is a library, and each program imports it.
Only "wrong" and "crash" must be 0. About 40 cells are refused with a clear message, because the spec or docs/not_supported.md says so:
a borrowed text for a generic `&T`, `xs.get(0)` as a borrow of a number, a block for an array.
"""
import collections, concurrent.futures, os, pathlib, re, subprocess, sys, tempfile

COMMON = """
import std.thread.*;
fn kind<T>(x: &T) -> str => "any";
over fn kind(x: &i32) -> str => "int";
over fn kind(x: &str) -> str => "text";
over fn kind(x: &Note) -> str => "note";
over fn kind(x: &ascii) -> str => "ascii";
over fn kind<T>(x: &Vec<T>) -> str => "list";
over fn kind(x: &Vec<i32>) -> str => "ints";
over fn kind<T>(x: &Option<T>) -> str => "maybe";
fn area(x: &i32) -> i32 => *x * 10;
fn area(x: &str) -> i32 => 77;
fn area(x: &Note) -> i32 => x.n;
fn pad(@x: &Note, low: i32 = 2, high: i32 = low * 10) -> i32 => x.n + low + high;
fn grow(@x: i32, by: i32 = 3) -> i32 => x + by;
fn row<const n: usize>(x: &[i32; n]) -> i32 => n as i32;
over fn row(x: &[i32; 2]) -> i32 => 222;
fn ways(x: &[i32]) -> i32 => x.len() as i32 * 100;
fn longer(a: &str, b: &str) -> &str from a | b { if a.len() >= b.len() { a } else { b } }
fn tag_of(x: &Note) -> &str => &x.tag;
fn call<T>(x: &T, f: fn(&T) -> str) -> str => f(x);
fn hold(x: &Base) -> str => "base";
fn who(x: &any Base) -> str => x.name();
memo fn fib(n: i32) -> i64 => if n < 2 { n as i64 } else { fib(n - 1) + fib(n - 2) };
trait Named { fn called(&self) -> str => "nobody"; fn twice(&self) -> str => f"{.called()}{.called()}"; }
i32 impl Named { fn called(&self) -> str => f"i{self}"; }
ascii impl Named { fn called(&self) -> str => f"a{self}"; }
str impl Named { fn called(&self) -> str => f"s{self}"; }
Vec<T impl Named> impl Named { fn called(&self) -> str { mut out: str = "v"; for x in self { out.push(x.called()); } out } }
class Note impl Named, Has<i32> {
    pub;
    tag: str; n: i32;
    cat size: i32 = 3 { fn get => size * 2; fn set(value) => size = max(value, 0); }
    cat size.half: i32 { fn get => size; fn set(value) => size = value * 2; }
    cat label: str { fn get => f"<{.tag}>"; }
    fn Note(tag: str, n: i32) => default;
    fn +(&self, other: &Note) -> Note => Note(f"{.tag}{other.tag}", .n + other.n);
    fn *(&self, @by: i32) -> i32 => .n * by;
    fn -(&self) -> Note => Note(.tag.clone(), -.n);
    fn ==(&self, other: &Note) -> bool => .n == other.n;
    fn <(&self, other: &Note) -> bool => .n < other.n;
    fn []!(&self, i: usize) -> &str { if i > 5 { panic!("big"); } &.tag }
    fn has?(&self, item: &i32) -> bool => *item == .n;
    fn as<str>(&self) -> str => f"{.tag}#{.n}";
    fn as<i32>(&self) -> i32 => .n;
    fn clone(&self) -> Note => Note(f"{.tag}'", .n);
    fn called(&self) -> str => .tag.clone();
    fn bump(&mut self) -> i32 { .n += 1; .n }
    fn put(&self, x: &i32) -> str => "put int";
    fn put(&self, x: &str) -> str => "put text";
}
open class Base {
    pub;
    b: i32;
    fn Base(b: i32) => default;
    open fn name(&self) -> str => f"base{.b}";
    fn hello(&self) -> str => f"hi {.name()}";
    fn eat(&self, x: &str) -> str => "text";
}
class Kid inher Base {
    pub;
    k: i32;
    fn Kid(b: i32, k: i32) => Kid { b, k };
    over fn name(&self) -> str => f"kid{.k}+{super.name()}";
    fn eat(&self, x: &i32) -> str => "number";
}
class Pet<T> { pub; v: T; fn Pet(v: T) => default; fn see(&self, x: &T) -> str => "own"; over fn see(&self, x: &i32) -> str => "number"; }
struct Pt { x: i32; y: i32; }
union Cmd { Hit(at: i32, by: i32), Say(str), Stop }
enum Dir { North, East = 5, West }
union Keep<T> { Put(T), Nope }
fn same<T>(x: &T) -> &T => x;
fn give<T>(x: T) -> T => x;
fn raise(x: &mut i32) { *x += 10; }
fn put_in<T>(x: &mut T, y: T) { *x = y; }
fn mem_swap(x: &mut Note, y: Note) -> Note { var old = x.clone(); *x = y; old }
fn touch(x: &mut Note) { x.n += 100; }
fn touch(x: &mut i32) { *x += 1; }
fn clear_all(x: &mut [i32]) { for z in x { *z = 0; } }
fn lift(x: &mut any Base) { x.b += 100; }
"""

TYPES = {  # a value: its type and how to make it
    "c": ("ascii", 'a"abc"'),
    "i": ("i32", "7"), "s": ("str", '"ab"'), "n": ("Note", 'Note("ab", 7)'), "k": ("Kid", "Kid(1, 2)"), "l": ("Vec<i32>", "Vec[4, 5, 6]"),
    "w": ("Vec<str>", 'Vec["p", "qq"]'), "a2": ("[i32; 2]", "[4, 5]"), "a3": ("[i32; 3]", "[4, 5, 6]"), "p": ("Pt", "Pt(1, 2)"),
    "o": ("Option<i32>", "Some(7)"), "u": ("Cmd", "Hit(3, 9)"), "us": ("Cmd", 'Say("yo")'), "d": ("Dir", "West"),
    "e": ("Pet<i32>", "Pet(7)"), "es": ("Pet<str>", 'Pet("ab")'), "t": ("(i32, str)", '(7, "ab")'), "f": ("f64", "2.5"),
    "on": ("Option<Note>", 'Some(Note("ab", 7))'), "m": ("Map<str, i32>", 'Map["a": 1, "b": 2]'),
}
F = {}  # the feature: (its value, the line, its type, what it prints, flags)
def feature(name, value, line, gives, prints, **more): F[name] = (value, line, gives, str(prints), more)
# R is a borrow of the value, V stands before a dot or beside an operator.
for key, word in dict(i="int", s="text", n="note", l="ints", w="list", o="maybe", k="any", p="any").items(): feature("ascii_over", "c", "kind(R)", "str", "ascii")
feature("ascii_trait", "c", "V.twice()", "str", "aabcaabc", bound="impl Named")
feature("ascii_len", "c", "V.len()", "usize", 3)
feature("ascii_equal", "c", 'V == a"abc"', "bool", "true")
feature("ascii_letter", "c", "V[1]", "achar", "b", bang=True)
feature("ascii_text", "c", "V as str", "str", "abc")
feature("ascii_print", "c", 'f"[{V}]"', "str", "[abc]")
feature("ascii_clone", "c", "V.clone().len()", "usize", 3)
feature("ascii_letters", "c", "V.iter.&().count()", "usize", 3)
feature("over_" + key, key, "kind(R)", "str", word, bound="")
for key, word in dict(i=70, s=77, n=7).items(): feature("version_" + key, key, "area(R)", "i32", word)
for key, word in dict(i="i7i7", s="sabsab", n="abab", l="vi4i5i6vi4i5i6", w="vspsqqvspsqq").items(): feature("trait_" + key, key, "V.twice()", "str", word, bound="impl Named")
for key, word in dict(i="i7", s="sab", n="ab").items(): feature("called_" + key, key, "V.called()", "str", word, bound="impl Named")
feature("value_over", "i", "call(R, kind)", "str", "int")
feature("value_over_s", "s", "call(R, fn(z) => kind(z))", "str", "text")
feature("const_n2", "a2", "row(R)", "i32", 222)
feature("const_n3", "a3", "row(R)", "i32", 3)
feature("slice", "l", "ways(R)", "i32", 300)
feature("default", "n", "pad(R)", "i32", 29)
feature("default_dot", "n", "V.pad(3)", "i32", 40)
feature("default_named", "n", "V.pad(high: 1)", "i32", 10)
feature("copy_dot", "i", "V.grow()", "i32", 10)
feature("copy_arg", "i", "grow(V, 1)", "i32", 8)
feature("memo", "i", "fib(V)", "i64", 13)
feature("memo_dot", "i", "fib(V - 1)", "i64", 8)
feature("prop", "n", "V.size", "i32", 6)
feature("prop_get", "n", "V.size.get()", "i32", 6)
feature("prop_view", "n", "V.size.half", "i32", 3)
feature("prop_new", "n", "V.label", "str", "<ab>")
feature("field", "n", "V.n", "i32", 7)
feature("to_text", "n", "V as str", "str", "ab#7")
feature("to_text_i", "i", "V as str", "str", "7")
feature("in_text", "n", 'f"[{V}]"', "str", "[ab#7]")
feature("in_text_i", "i", 'f"[{V:03}]"', "str", "[007]")
feature("to_number", "n", "V as i32", "i32", 7)
feature("to_i64", "i", "V as i64 * 3000000000", "i64", 21000000000)
feature("cast", "i", "cast<u8>(V).unwrap.or(0)", "u8", 7)
feature("cast_text", "s", "V.cast<i32>().unwrap.or(-1)", "i32", -1)
feature("plus", "n", "V + V", "Note", "abab#14")
feature("plus_i", "i", "V + V", "i32", 14)
feature("add_i", "i", "V.add(1).unwrap.or(0)", "i32", 8)
feature("times", "n", "V * 3", "i32", 21)
feature("times_flip", "n", "3 * V", "i32", 21)
feature("minus", "n", "-V", "Note", "ab#-7")
feature("minus_i", "i", "-V", "i32", -7)
feature("equal", "n", 'V == Note("zz", 7)', "bool", "true")
feature("equal_i", "i", "V == 7", "bool", "true")
feature("equal_s", "s", 'V == "ab"', "bool", "true")
feature("equal_p", "p", "V == Pt(1, 2)", "bool", "true")
feature("less", "n", 'V < Note("a", 8)', "bool", "true")
feature("less_i", "i", "3 < V <= 7", "bool", "true")
feature("cmp_i", "i", "V.cmp(3) == Greater", "bool", "true")
feature("in", "n", "7 in V", "bool", "true")
feature("in_l", "l", "5 in V", "bool", "true")
feature("in_s", "s", '"b" in V', "bool", "true")
feature("index", "n", "V[1].len()", "usize", 2, bang=1)
feature("index_l", "l", "V[1]", "i32", 5, bang=1)
feature("index_a", "a3", "V[1]", "i32", 5)
feature("index_w", "w", "V[1].len()", "usize", 2, bang=1)
feature("index_m", "m", 'V["b"]', "i32", 2, bang=1)
feature("clone_n", "n", "V.clone()", "Note", "ab'#7", bound="impl Clone impl As<str>")
feature("clone_s", "s", "V.clone()", "str", "ab", bound="impl Clone impl As<str>")
feature("clone_l", "l", "V.clone().len()", "usize", 3)
feature("clone_p", "p", "V.clone().y", "i32", 2)
feature("clone_o", "o", "V.clone().unwrap.or(1)", "i32", 7)
feature("from", "s", 'longer(R, "a").len()', "usize", 2)
feature("from_n", "n", "tag_of(R).len()", "usize", 2)
feature("method_n", "n", 'V.put("x")', "str", "put text")
feature("method_ni", "n", "V.put(&1)", "str", "put int")
feature("child", "k", "V.name()", "str", "kid2+base1")
feature("child_hello", "k", "V.hello()", "str", "hi kid2+base1")
feature("child_any", "k", "who(R)", "str", "kid2+base1")
feature("child_eat", "k", 'V.eat("x")', "str", "text")
feature("child_eat_i", "k", "V.eat(&1)", "str", "number")
feature("pet_i", "e", "V.see(&1)", "str", "number")
feature("pet_s", "es", 'V.see("a")', "str", "own")
feature("print_p", "p", 'f"{V}"', "str", "Pt(x: 1, y: 2)")
feature("print_u", "u", 'f"{V}"', "str", "Hit(at: 3, by: 9)")
feature("enum_num", "d", "V as i32", "i32", 6)
feature("enum_eq", "d", "V == West", "bool", "true")
feature("open_o", "o", "V.unwrap.or(1)", "i32", 7)
feature("tuple", "t", "V.1.len()", "usize", 2)
feature("lazy", "l", "V.iter.&().map(fn(z) => z * 2).sum()", "i32", 30)
feature("lazy_text", "w", "V.join(\"-\")", "str", "p-qq")
feature("text_len", "s", "V.len()", "usize", 2)
feature("round", "f", "V.to.round<i32>()", "i32", 3)
feature("max", "i", "max(V, 9)", "i32", 9)
feature("m_u", "u", "match R { var Hit(p, q) => p * q, var Say(z) => 0, Stop => 1 }", "i32", 27)
feature("m_us", "us", "match R { var Say(z) => z.len(), else => 0 }", "usize", 2)
feature("m_i", "i", 'match V { 1..=6 => 10, 7 => 70, _ => 0 }', "i32", 70)
feature("m_s", "s", 'match R { f"a{var z}" => z.len(), else => 9 }', "usize", 1)
feature("m_a", "a3", "match R { var &[p, rest...] => rest.len() + 1, }", "usize", 3, skip=1)
feature("m_o", "o", "match R { var Some(z) if z > 5 => z + 1, var Some(z) => 0, None => 1 }", "i32", 8)
feature("m_t", "t", "match R { var (p, q) => p + q.len() as i32 }", "i32", 9)
feature("m_on", "on", "match R { var Some(z) => z.n, None => 0 }", "i32", 7)
feature("m_d", "d", "match V { North | East => 1, West => 2 }", "i32", 2)
feature("lambda_in", "i", "call(R, fn(z) => f\"{z}!\")", "str", "7!")
feature("spread_l", "l", "Vec[1, R..., 9].len()", "usize", 5)

# Lines that change the value: V is the place, M is a `&mut` of it, S shows what is there afterwards.
C = {}
def change(name, value, line, show, prints): C[name] = (value, line, show, prints)
change("add_to", "i", "V += 3;", "V", "10")
change("set_to", "i", "V = 9;", "V", "9")
change("set_list", "l", "V = Vec[1];", "V", "[1]")
change("set_note", "n", 'V = Note("c", 1);', "V", "c#1")
change("field_add", "n", "V.n += 2;", "V.n", "9")
change("field_text", "n", 'V.tag.push("c");', "V.tag", "abc")
change("prop_set", "n", "V.size = 5;", "V.size", "10")
change("prop_add", "n", "V.size += 1;", "V.size", "14")
change("prop_view", "n", "V.size.half = 4;", "V.size", "16")
change("prop_named", "n", "V.size.set(-4);", "V.size", "0")
change("bump", "n", "V.bump(); V.bump();", "V.n", "9")
change("bump_value", "n", "var got = V.bump() + 1; V.n += got;", "V.n", "17")
change("ascii_push", "c", "V.push(a'd');", "V", "abcd")
change("push", "l", "V.push(7);", "V.len()", "4")
change("item_add", "l", "V[0] += 2;", "V", "[6, 5, 6]")
change("item_twice", "l", "V[0] = V[1] + V[2];", "V", "[11, 5, 6]")
change("item_text", "w", 'V[1].push("!");', "V", '["p", "qq!"]')
change("swap", "l", "V.swap(0, 2);", "V", "[6, 5, 4]")
change("sort", "l", "V.sort(desc?: true);", "V", "[6, 5, 4]")
change("loop", "l", "for z in M { *z *= 2; }", "V", "[8, 10, 12]")
change("map_insert", "m", 'V.insert("a", 9);', 'V["a"]', "9")
change("map_item", "m", 'V["b"] += 5;', 'V["b"]', "7")
change("tuple_part", "t", 'V.0 += 1; V.1.push("c");', "V", '(8, "abc")')
change("take", "o", "var old = V.take(); assert!(old == Some(7));", "V", "None")
change("some_mut", "o", "if var Some(z) = M { *z += 1; }", "V", "Some(8)")
change("case_mut", "u", "match M { var Hit(p, q) => { *p += *q; }, else => {} }", "V", "Hit(at: 12, by: 9)")
change("give_mut", "i", "raise(M);", "V", "17")
change("give_mut_gen", "l", "put_in(M, Vec[2]);", "V", "[2]")
change("give_mut_over", "n", "touch(M);", "V.n", "107")
change("give_mut_over_i", "i", "touch(M);", "V", "8")
change("give_mut_slice", "l", "clear_all(M);", "V", "[0, 0, 0]")
change("replace", "n", 'var old = mem_swap(M, Note("z", 1)); V.n += old.n;', "V.n", "8")
change("child_part", "k", "V.b += 1; V.k += 1;", "V.name()", "kid3+base2")
change("child_up", "k", "lift(M);", "V.b", "101")
change("struct_part", "p", "V.x += V.y;", "V", "Pt(x: 3, y: 2)")
change("text_add", "s", 'V.push("c");', "V", "abc")
change("pet", "e", "V.v += 1;", "V.v", "8")

# Where the value comes from. One name `N` for the cell; T is the type, NEW makes it. E(r, v) is the line.
def place(T, NEW, N, E, bang):
    fn, b = ("fn!", "!") if bang else ("fn", "")
    x, own, both = E("x", "x"), E("&x", "x"), lambda text: E("&" + text, text)
    body, KEY = lambda text: ("", text), 'm["a"]'
    return {
        "local": body(f"var x: {T} = {NEW}; print({own});"),
        "mut_local": body(f"mut x: {T} = {NEW}; x = {NEW}; print({own});"),
        "arg": (f"fn {N}f!(x: &{T}) {{ print({x}); }}", f"{N}f!(&give<{T}>({NEW}));"),
        "arg_own": (f"fn {N}f!(x: {T}) {{ print({own}); }}", f"{N}f!({NEW});"),
        "arg_mut": (f"fn {N}f!(x: &mut {T}) {{ print({x}); }}", f"mut y: {T} = {NEW}; {N}f!(&mut y);"),
        "arg_default": (f"fn {N}f!(x: {T} = {NEW}) {{ print({own}); }}", f"{N}f!();"),
        "field": (f"class {N}H {{ pub v: {T}; }}", f"var h = {N}H {{ v: {NEW} }}; print({both('h.v')});"),
        "field_self": (f"class {N}H {{ pub v: {T}; pub fn go!(&self) {{ print({both('.v')}); }} }}", f"{N}H {{ v: {NEW} }}.go!();"),
        "field_self_mut": (f"class {N}H {{ pub v: {T}; pub fn go!(&mut self) {{ .v = {NEW}; print({both('.v')}); }} }}", f"mut h = {N}H {{ v: {NEW} }}; h.go!();"),
        "field_borrow": (f"class {N}H {{ pub v: &{T}; }}", f"var y: {T} = {NEW}; var h = {N}H {{ v: &y }}; print({E('h.v', 'h.v')});"),
        "field_struct": (f"struct {N}H {{ v: {T}; }}", f"var hs = Vec[{N}H({NEW})]; print({both('hs[0].v')});"),
        "field_generic": (f"class {N}H<T> {{ pub v: T; }}", f"var h: {N}H<{T}> = {N}H {{ v: {NEW} }}; print({both('h.v')});"),
        "field_child": (f"open class {N}H {{ pub v: {T}; pub fn {N}H(v: {T}) => default; pub open fn go!(&self) {{ print(0); }} }}\nclass {N}K inher {N}H {{ pub fn {N}K => {N}K {{ v: {NEW} }}; over fn go!(&self) {{ print({both('.v')}); }} }}", f"var h: Box<any {N}H> = Box({N}K()); h.go!();"),
        "field_any": (f"open class {N}H {{ pub v: {T}; pub fn {N}H(v: {T}) => default; }}\nfn {N}f!(h: &any {N}H) {{ print({both('h.v')}); }}", f"{N}f!(&{N}H({NEW}));"),
        "prop": (f"class {N}H {{ pub cat v: {T} {{ fn get => default; }} pub fn {N}H(v: {T}) => {N}H {{ v }}; }}", f"var h = {N}H({NEW}); print({both('h.v')});"),
        "item": body(f"var xs: Vec<{T}> = Vec[{NEW}]; print({both('xs[0]')});"),
        "item_array": body(f"var xs: [{T}; 1] = [{NEW}]; print({both('xs[0]')});"),
        "item_deep": body(f"var xs: Vec<Vec<{T}>> = Vec[Vec[{NEW}]]; print({both('xs[0][0]')});"),
        "item_map": body(f"mut m: Map<str, {T}> = Map(); m.insert(\"a\", {NEW}); print({both(KEY)});"),
        "item_get": body(f"var xs: Vec<{T}> = Vec[{NEW}]; if var Some(x) = xs.get(0) {{ print({x}); }}"),
        "tuple": body(f"var t: (i32, {T}) = (1, {NEW}); print({both('t.1')});"),
        "tuple_apart": body(f"var t: (i32, {T}) = (1, {NEW}); var (_, x) = t; print({own});"),
        "tuple_borrow": body(f"var t: (i32, {T}) = (1, {NEW}); var (_, x) = &t; print({x});"),
        "for_borrow": body(f"var xs: Vec<{T}> = Vec[{NEW}]; for x in &xs {{ print({x}); }}"),
        "for_own": body(f"var xs: Vec<{T}> = Vec[{NEW}]; for x in xs {{ print({own}); }}"),
        "for_mut": body(f"mut xs: Vec<{T}> = Vec[{NEW}]; for x in &mut xs {{ print({x}); }}"),
        "for_pair": body(f"var xs: Vec<(i32, {T})> = Vec[(1, {NEW})]; for (_, x) in &xs {{ print({x}); }}"),
        "if_var": body(f"var o: Option<{T}> = Some({NEW}); if var Some(x) = o {{ print({own}); }}"),
        "if_var_borrow": body(f"var o: Option<{T}> = Some({NEW}); if var Some(x) = &o {{ print({x}); }}"),
        "if_var_mut": body(f"mut o: Option<{T}> = Some({NEW}); if var Some(x) = &mut o {{ print({x}); }}"),
        "match": body(f"var o: Keep<{T}> = Put({NEW}); match o {{ var Put(x) => print({own}), Nope => {{}} }}"),
        "match_borrow": body(f"var o: Keep<{T}> = Put({NEW}); match &o {{ var Put(x) => print({x}), Nope => {{}} }}"),
        "match_all": body(f"var o: {T} = {NEW}; match o {{ var x => print({own}) }}"),
        "result": body(f"var o: Result<{T}, str> = Ok({NEW}); var Ok(x) = &o else {{ return; }}; print({x});"),
        "box": body(f"var x: Box<{T}> = Box({NEW}); print({E('&*x', '(*x)')});"),
        "box_auto": body(f"var x: Box<{T}> = Box({NEW}); print({own});"),
        "shared": body(f"var y: Shared<{T}> = Shared({NEW}); var x = y.look!(); print({E('&*x', 'x')});"),
        "lock": body(f"var y: Lock<{T}> = Lock({NEW}); var x = y.edit(); print({E('&*x', 'x')});"),
        "deref": body(f"var y: {T} = {NEW}; var x = &y; print({E('x', '(*x)')});"),
        "global": (f"var {N.upper()}G: {T} = {NEW};", f"print({both(N.upper() + 'G')});"),
        "global_list": (f"var {N.upper()}G: Vec<{T}> = Vec[{NEW}];", f"for x in &{N.upper()}G {{ print({x}); }}"),
        "const": (f"const {N.upper()}G: {T} = {NEW};", f"print({both(N.upper() + 'G')});"),
        "lambda_arg": body(f"var f = {fn}(x: &{T}) => {x}; var y: {T} = {NEW}; print(f{b}(&y));"),
        "lambda_own": body(f"var f = {fn}(x: {T}) => {own}; print(f{b}({NEW}));"),
        "lambda_out": body(f"var x: {T} = {NEW}; var f = {fn}() => {own}; print(f{b}());"),
        "lambda_took": body(f"var x: {T} = {NEW}; var f = {fn}(; x) => {own}; print(f{b}());"),
        "lambda_took_borrow": body(f"var x: {T} = {NEW}; var f = {fn}(; &x) => {x}; print(f{b}());"),
        "lambda_self": (f"class {N}H {{ pub v: {T}; pub fn go!(&self) {{ var f = {fn}() => {both('.v')}; print(f{b}()); }} }}", f"{N}H {{ v: {NEW} }}.go!();"),
        "lambda_it": body(f"var xs: Vec<{T}> = Vec[{NEW}]; for y in xs.iter.&().map({fn} => {E('it', 'it')}) {{ print(&y); }}"),
        "lambda_map": body(f"var xs: Vec<{T}> = Vec[{NEW}]; for y in xs.iter.&().map({fn}(x) => {x}) {{ print(&y); }}"),
        "lambda_map_own": body(f"var xs: Vec<{T}> = Vec[{NEW}]; for y in xs.map({fn}(x) => {own}) {{ print(&y); }}"),
        "lambda_mut": body(f"mut c = 0; var x: {T} = {NEW}; mut f = mut {fn}() {{ c += 1; {own} }}; print(f{b}());"),
        "thread": body(f"var x: {T} = {NEW}; var j = thread.spawn({fn}(; x) => {own}); print(j.join!());"),
        "trait_body": (f"trait {N}T {{ fn val(&self) -> &{T}; fn go!(&self) {{ var x = .val(); print({x}); }} }}\nclass {N}H impl {N}T! {{ pub v: {T}; fn val(&self) -> &{T} => &.v; }}", f"{N}H {{ v: {NEW} }}.go!();"),
        "trait_any": (f"trait {N}T {{ fn go!(&self, x: &{T}); }}\nclass {N}H impl {N}T! {{ fn go!(&self, x: &{T}) {{ print({x}); }} }}", f"var h: Box<any {N}T!> = Box({N}H()); var y: {T} = {NEW}; h.go!(&y);"),
        "cat": (f"cat {N}c {{ var y: {T} = {NEW}; pub fn go!() {{ print({both('y')}); }} }}", f"{N}c.go!();"),
        "cat_fn": (f"cat fn {N}c {{ pub fn {N}c!(x: &{T}) {{ print({x}); }} pub fn more!(x: {T}) {{ print({own}); }} }}", f"{N}c.more!({NEW});"),
        "call_result": body(f"var y: {T} = {NEW}; print({E('same(&y)', 'same(&y)')});"),
        "temporary": (f"fn {N}f() -> {T} => {NEW};", f"print({both(f'{N}f()')});"),
        "method_result": (f"class {N}H {{ v: {T}; pub fn {N}H(v: {T}) => default; pub fn get_v(&self) -> &{T} => &.v; }}", f"var h = {N}H({NEW}); print({E('h.get_v()', 'h.get_v()')});"),
        "block": body(f"var x: {T} = {{ var y: {T} = {NEW}; y }}; print({own});"),
        "extra": (f"trait {N}T {{ fn {N}go!(&self); }}\n{T} impl {N}T! {{ fn {N}go!(&self) {{ print({E('self', 'self')}); }} }}", f"var x: {T} = {NEW}; x.{N}go!();"),
        "list_pattern": body(f"var xs: Vec<{T}> = Vec[{NEW}]; match &xs[..] {{ var &[x] => print({x}), else => {{}} }}"),
        "while_var": body(f"mut xs: Vec<{T}> = Vec[{NEW}]; while var Some(x) = xs.pop() {{ print({own}); }}"),
    }

def changed(T, NEW, N, line, show):  # L(m, v) is the line for a `&mut` and a place, S(v) shows the value
    fill = lambda text, m, v: re.sub(r"\b[MV]\b", lambda hit: m if hit[0] == "M" else v, text)
    def go(m, v, shown=None):
        if m == "x" and line.startswith("V = "): v = "*x"  # through the borrow, not another borrow in its place
        if m == "x" and line.startswith("for "): m = "&mut *x"  # a loop uses the borrow up
        what = fill(show, shown or v, shown or v)
        return f"{fill(line, m, v)} print(&{what});" if re.fullmatch(r"[\w.\[\]*()\"]+", what) and not what.endswith("()") and not what.startswith("*") else f"{fill(line, m, v)} print({what});"
    body = lambda text: ("", text)
    KEY, big = 'm["a"]', T in ("i32", "f64")
    deref = "*x" if big else "x"
    return {
        "c_local": body(f"mut x: {T} = {NEW}; {go('&mut x', 'x')}"),
        "c_arg": (f"fn {N}f!(x: &mut {T}) {{ {go('x', '(*x)' if big else 'x')} }}", f"mut y: {T} = {NEW}; {N}f!(&mut y);"),
        "c_arg_seen": (f"fn {N}f!(x: &mut {T}) {{ {fill(line, 'x', '*x' if line.startswith(('V =', 'V +=')) else 'x')} }}", f"mut y: {T} = {NEW}; {N}f!(&mut y); print({fill(show, 'y', 'y') if show != 'V' else '&y'});"),
        "c_arg_own": (f"fn {N}f!(mut x: {T}) {{ {go('&mut x', 'x')} }}", f"{N}f!({NEW});"),
        "c_field": (f"class {N}H {{ pub v: {T}; }}", f"mut h = {N}H {{ v: {NEW} }}; {go('&mut h.v', 'h.v')}"),
        "c_field_self": (f"class {N}H {{ pub v: {T}; pub fn go!(&mut self) {{ {go('&mut .v', '.v')} }} }}", f"mut h = {N}H {{ v: {NEW} }}; h.go!();"),
        "c_field_generic": (f"class {N}H<T> {{ pub v: T; }}", f"mut h: {N}H<{T}> = {N}H {{ v: {NEW} }}; {go('&mut h.v', 'h.v')}"),
        "c_field_child": (f"open class {N}H {{ pub v: {T}; }}\nclass {N}K inher {N}H {{ pub fn go!(&mut self) {{ {go('&mut .v', '.v')} }} }}", f"mut h = {N}K {{ v: {NEW} }}; h.go!();"),
        "c_field_any": (f"open class {N}H {{ pub v: {T}; }}\nfn {N}f!(h: &mut any {N}H) {{ {go('&mut h.v', 'h.v')} }}", f"mut h = {N}H {{ v: {NEW} }}; {N}f!(&mut h);"),
        "c_struct": (f"struct {N}H {{ v: {T}; }}", f"mut h = {N}H({NEW}); {go('&mut h.v', 'h.v')}"),
        "c_item": body(f"mut xs: Vec<{T}> = Vec[{NEW}]; {go('&mut xs[0]', 'xs[0]')}"),
        "c_item_array": body(f"mut xs: [{T}; 1] = [{NEW}]; {go('&mut xs[0]', 'xs[0]')}"),
        "c_item_deep": body(f"mut xs: Vec<Vec<{T}>> = Vec[Vec[{NEW}]]; {go('&mut xs[0][0]', 'xs[0][0]')}"),
        "c_item_field": (f"class {N}H {{ pub v: Vec<{T}>; }}", f"mut h = {N}H {{ v: Vec[{NEW}] }}; {go('&mut h.v[0]', 'h.v[0]')}"),
        "c_item_map": body(f"mut m: Map<str, {T}> = Map(); m.insert(\"a\", {NEW}); {go('&mut ' + KEY, KEY)}"),
        "c_tuple": body(f"mut t: (i32, {T}) = (1, {NEW}); {go('&mut t.1', 't.1')}"),
        "c_box": body(f"mut b: Box<{T}> = Box({NEW}); {go('&mut *b', '(*b)' if big or line.startswith('V = ') else 'b')}"),
        "c_for": body(f"mut xs: Vec<{T}> = Vec[{NEW}]; for x in &mut xs {{ {go('x', '(*x)' if big else 'x')} }}"),
        "c_some": body(f"mut o: Option<{T}> = Some({NEW}); if var Some(x) = &mut o {{ {go('x', '(*x)' if big else 'x')} }}"),
        "c_match": body(f"mut o: Keep<{T}> = Put({NEW}); match &mut o {{ var Put(x) => {{ {go('x', '(*x)' if big else 'x')} }}, Nope => {{}} }}"),
        "c_get": body(f"mut xs: Vec<{T}> = Vec[{NEW}]; if var Some(x) = xs.get.&mut(0) {{ {go('x', '(*x)' if big else 'x')} }}"),
        "c_lock": body(f"var l: Lock<{T}> = Lock({NEW}); mut x = l.edit(); {go('&mut *x', '(*x)' if big or line.startswith('V = ') else 'x')}"),
        "c_shared": body(f"var l: Shared<{T}> = Shared({NEW}); mut x = l.edit!(); {go('&mut *x', '(*x)' if big or line.startswith('V = ') else 'x')}"),
        "c_lambda": body(f"mut x: {T} = {NEW}; {{ mut f = mut fn!() {{ {fill(line, '&mut x', 'x')} }}; f!(); }} print({fill(show, 'x', 'x') if show != 'V' else '&x'});"),
        "c_lambda_took": body(f"var x: {T} = {NEW}; mut f = mut fn!(; mut x) {{ {go('&mut x', 'x')} }}; f!();"),
        "c_lambda_arg": body(f"var f = fn!(x: &mut {T}) {{ {go('x', '(*x)' if big else 'x')} }}; mut y: {T} = {NEW}; f!(&mut y);"),
        "c_borrow": body(f"mut y: {T} = {NEW}; var x = &mut y; {go('x', '(*x)' if big else 'x')}"),
        "c_trait": (f"trait {N}T {{ fn val(&mut self) -> &mut {T}; fn go!(&mut self) {{ var x = .val(); {go('x', '(*x)' if big else 'x')} }} }}\nclass {N}H impl {N}T! {{ pub v: {T}; fn val(&mut self) -> &mut {T} => &mut .v; }}", f"mut h = {N}H {{ v: {NEW} }}; h.go!();"),
        "c_method_result": (f"class {N}H {{ pub v: {T}; pub fn val(&mut self) -> &mut {T} => &mut .v; }}", f"mut h = {N}H {{ v: {NEW} }}; {fill(line, 'h.val()', '*h.val()' if big or line.startswith('V =') else 'h.val()')} print({fill(show, 'h.v', 'h.v') if show != 'V' else '&h.v'});"),
        "c_thread": body(f"var x: {T} = {NEW}; var j = thread.spawn(mut fn!(; mut x) {{ {go('&mut x', 'x')} }}); j.join!();"),
    }

def generic(T, NEW, N, E, bang, bound):  # the same, where the type is only a T
    B, x, own, both = f"<T {bound}>".replace(" >", ">"), E("x", "x"), E("&x", "x"), lambda text: E("&" + text, text)
    go = lambda args: f"{N}f!({args});"
    return {
        "g_arg": (f"fn {N}f!{B}(x: &T) {{ print({x}); }}", f"var y: {T} = {NEW}; {go('&y')}"),
        "g_own": (f"fn {N}f!{B}(x: T) {{ print({own}); }}", f"var y: {T} = {NEW}; {go('y')}"),
        "g_mut": (f"fn {N}f!{B}(x: &mut T) {{ print({x}); }}", f"mut y: {T} = {NEW}; {go('&mut y')}"),
        "g_list": (f"fn {N}f!{B}(xs: &[T]) {{ for x in xs {{ print({x}); }} }}", f"var y: Vec<{T}> = Vec[{NEW}]; {go('&y')}"),
        "g_index": (f"fn {N}f!{B}(xs: &Vec<T>) {{ print({both('xs[0]')}); }}", f"var y: Vec<{T}> = Vec[{NEW}]; {go('&y')}"),
        "g_option": (f"fn {N}f!{B}(o: &Option<T>) {{ if var Some(x) = o {{ print({x}); }} }}", f"var y: Option<{T}> = Some({NEW}); {go('&y')}"),
        "g_tuple": (f"fn {N}f!{B}(t: (i32, T)) {{ print({both('t.1')}); }}", f"{go(f'(1, {NEW})')}" if T != "str" else f"var y: str = {NEW}; {go('(1, y)')}"),
        "g_box": (f"fn {N}f!{B}(x: &Box<T>) {{ print({E('&*x', '(*x)')}); }}", f"var y: Box<{T}> = Box({NEW}); {go('&y')}"),
        "g_lambda": (f"fn {N}f!{B}(x: &T) {{ var f = fn(z: &T) => {E('z', 'z')}; print(f(x)); }}", f"var y: {T} = {NEW}; {go('&y')}"),
        "g_lambda_out": (f"fn {N}f!{B}(x: &T) {{ var f = fn() => {x}; print(f()); }}", f"var y: {T} = {NEW}; {go('&y')}"),
        "g_deep": (f"fn {N}g!{B}(x: &T) {{ print({x}); }}\nfn {N}f!{B}(x: &T) {{ {N}g!(x); }}", f"var y: {T} = {NEW}; {go('&y')}"),
        "g_field": (f"class {N}H{B} {{ pub v: T; pub fn go!(&self) {{ print({both('.v')}); }} }}", f"var h: {N}H<{T}> = {N}H {{ v: {NEW} }}; h.go!();"),
        "g_field_list": (f"class {N}H{B} {{ pub v: Vec<T>; pub fn go!(&self) {{ for x in &.v {{ print({x}); }} }} }}", f"var h: {N}H<{T}> = {N}H {{ v: Vec[{NEW}] }}; h.go!();"),
        "g_child": (f"open class {N}H{B} {{ pub v: T; pub fn {N}H(v: T) => default; pub fn go!(&self) {{ print({both('.v')}); }} }}\nclass {N}K inher {N}H<{T}> {{ pub fn {N}K => {N}K {{ v: {NEW} }}; }}", f"{N}K().go!();"),
        "g_child_self": (f"open class {N}H{B} {{ pub v: T; }}\nclass {N}K{B} inher {N}H<T> {{ pub fn go!(&self) {{ print({both('.v')}); }} }}", f"var h: {N}K<{T}> = {N}K {{ v: {NEW} }}; h.go!();"),
        "g_trait": (f"trait {N}T<T> {{ fn go!(&self, x: &T); }}\nclass {N}H{B} impl {N}T!<T> {{ pub v: T; fn go!(&self, x: &T) {{ print({x}); }} }}", f"var y: {T} = {NEW}; var h: {N}H<{T}> = {N}H {{ v: {NEW} }}; h.go!(&y);"),
        "g_block": (f"trait {N}T {{ fn go!(&self); }}\nclass {N}H<T> {{ pub v: T; }}\n{N}H<T {bound or '_'}> impl {N}T! {{ fn go!(&self) {{ print({both('.v')}); }} }}" if bound else f"trait {N}T {{ fn go!(&self); }}\nclass {N}H<T> impl {N}T! {{ pub v: T; fn go!(&self) {{ print({both('.v')}); }} }}", f"var h: {N}H<{T}> = {N}H {{ v: {NEW} }}; h.go!();"),
        "g_impl": (f"fn {N}f!(x: &impl {bound.replace(' impl', ' impl').removeprefix('impl ')}) {{ print({x}); }}" if bound else f"fn {N}f!<T>(x: &T) {{ print({x}); }}", f"var y: {T} = {NEW}; {go('&y')}"),
        "g_result": (f"fn {N}f{B}(x: &T) -> OUT => {x};", f"var y: {T} = {NEW}; print({N}f(&y));"),
        "g_cat": (f"cat {N}c {{ pub fn go!{B}(x: &T) {{ print({x}); }} }}", f"var y: {T} = {NEW}; {N}c.go!(&y);"),
        "g_two": (f"fn {N}f!{B[:-1]}, U>(x: &T, u: &U) {{ print({x}); }}", f"var y: {T} = {NEW}; {go('&y, &1.5')}"),
        "g_for_map": (f"fn {N}f!{B}(xs: &Vec<T>) {{ for y in xs.iter.&().map(fn(x) => {x}) {{ print(&y); }} }}", f"var y: Vec<{T}> = Vec[{NEW}]; {go('&y')}"),
    }

def result(T, NEW, N, E, bang, O):  # where the result goes to. The value is a global, so that a result may borrow from it.
    fn, b = ("fn!", "!") if bang else ("fn", "")
    G = N.upper() + "G"
    e, top = E("&" + G, G), f"var {G}: {T} = {NEW};\n"
    at = lambda text, more="": (top + more, text)
    return {
        "to_var": at(f"var r: {O} = {e}; print(&r);"),
        "to_var_free": at(f"var r = {e}; print(&r);"),
        "to_assign": at(f"mut r = {e}; r = {e}; print(&r);"),
        "to_return": at(f"print({N}f{b}());", f"fn {N}f{b}() -> {O} {{ {e} }}"),
        "to_return_word": at(f"print({N}f{b}());", f"fn {N}f{b}() -> {O} {{ if 1 < 2 {{ return {e}; }} {e} }}"),
        "to_return_free": at(f"print({N}f{b}());", f"fn {N}f{b}() => {e};"),
        "to_field": at(f"var h = {N}H {{ r: {e} }}; print(&h.r);", f"class {N}H {{ pub r: {O}; }}"),
        "to_new": at(f"var h = {N}H({e}); print(&h.r);", f"class {N}H {{ pub r: {O}; pub fn {N}H(r: {O}) => default; }}"),
        "to_field_set": at(f"mut h = {N}H {{ r: {e} }}; h.r = {e}; print(&h.r);", f"class {N}H {{ pub r: {O}; }}"),
        "to_prop": at(f"mut h = {N}H({e}); h.r = {e}; print(h.r);", f"class {N}H {{ pub cat r: {O} {{ fn get => default; fn set => default; }} pub fn {N}H(r: {O}) => {N}H {{ r }}; }}"),
        "to_list": at(f"var r = Vec[{e}]; print(&r[0]);"),
        "to_list_typed": at(f"var r: Vec<{O}> = [{e}]; print(&r[0]);"),
        "to_array": at(f"var r = [{e}, {e}]; print(&r[1]);"),
        "to_push": at(f"mut r: Vec<{O}> = []; r.push({e}); print(&r[0]);"),
        "to_map": at(f"mut r: Map<i32, {O}> = Map(); r.insert(1, {e}); print(&r[&1]);"),
        "to_map_brackets": at(f"var r = Map[1: {e}]; for (_, x) in &r {{ print(x); }}"),
        "to_tuple": at(f"var r = (1, {e}); print(&r.1);"),
        "to_some": at(f"var r = Some({e}); if var Some(x) = &r {{ print(x); }}"),
        "to_ok": at(f"var r: Result<{O}, str> = Ok({e}); match r {{ var Ok(x) => print(&x), var Err(_) => {{}} }}"),
        "to_box": at(f"var r = Box({e}); print(&*r);"),
        "to_if": at(f"var r = if 1 < 2 {{ {e} }} else {{ {e} }}; print(&r);"),
        "to_match": at(f"var r = match 3 {{ 3 => {e}, _ => {e} }}; print(&r);"),
        "to_block": at(f"var r = {{ var q = {e}; q }}; print(&r);"),
        "to_arg": at(f"{N}f!({e});", f"fn {N}f!(r: {O}) {{ print(&r); }}"),
        "to_arg_generic": at(f"print(&give({e}));"),
        "to_arg_borrow": at(f"{N}f!(&({e}));", f"fn {N}f!(r: &{O}) {{ print(r); }}"),
        "to_default": at(f"{N}f!();", f"fn {N}f!(r: {O} = {e}) {{ print(&r); }}" if not bang else f"fn {N}f!(r: {O} = trust {{ {e} }}) {{ print(&r); }}"),
        "to_global": at(f"print(&{G}R);", f"var {G}R: {O} = " + (f"trust {{ {e} }};" if bang else f"{e};")),
        "to_lambda": at(f"var f = {fn}() => {e}; print(f{b}());"),
        "to_lambda_body": at(f"var f = {fn}() {{ var q = {e}; q }}; print(f{b}());"),
        "to_text": at(f'print(f"{{{e}}}");') if '"' not in e and "{" not in e else at(f"var q = {e}; print(f\"{{q}}\");"),
        "to_kind": at(f"print({e} as str);" if not re.search(r" [<=+*-]|^match|^-| as | in ", e) else f"print(({e}) as str);"),
        "to_union": at(f"var r: Keep<{O}> = Put({e}); if var Put(x) = r {{ print(&x); }}"),
        "to_trait": at(f"print({N}H().go{b}());", f"trait {N}T {{ fn go{b}(&self) -> {O}; }}\nclass {N}H impl {N}T{b} {{ fn go{b}(&self) -> {O} => {e}; }}"),
        "to_child": at(f"var h: Box<any {N}H> = Box({N}K()); print(h.go{b}());", f"open class {N}H {{ pub fn {N}H() => default; pub open fn go{b}(&self) -> {O} => {e}; }}\nclass {N}K inher {N}H {{ pub fn {N}K() => default; over fn go{b}(&self) => {e}; }}"),
        "to_option_fn": at(f"if var Some(x) = {N}f{b}() {{ print(&x); }}", f"fn {N}f{b}() -> Option<{O}> => Some({e});"),
        "to_open": at(f"if var Some(x) = {N}f{b}() {{ print(&x); }}", f"fn {N}f{b}() -> Option<{O}> {{ var q = Some({e})^; Some(q) }}"),
        "to_cat": at(f"print({N}c.go{b}());", f"cat {N}c {{ pub fn go{b}() -> {O} => {e}; }}"),
        "to_get": at(f"print({N}H().r);", f"class {N}H {{ pub cat r: {O} {{ fn get{b} => {e}; }} pub fn {N}H() => default; }}"),
    }

def cells(features, places):
    out, number = [], 0
    for name, (value, line, O, prints, more) in F.items():
        if features and not any(re.fullmatch(f, name) for f in features): continue
        T, NEW = TYPES[value]
        # In a word alone: R and V.
        E = lambda r, v, line=line: re.sub(r"\b[RV]\b", lambda hit: r if hit[0] == "R" else v, line)
        for group in (place, generic, result):
            bang = bool(more.get("bang"))
            args = {place: (), generic: (more.get("bound"),), result: (O,)}[group]
            if group is generic and more.get("bound") is None: continue
            for where in group(T, NEW, "zz", E, bang, *args):
                if where == "extra" and T in "Note Kid Pt Cmd Dir Pet<i32> Pet<str>": continue  # its header is the place for that
                # A `Box` is opened by a dot and an operator. Where a value is given away or taken apart, the program writes the `*`.
                if where == "box_auto" and (name.startswith("m_") or name in ("copy_arg", "memo", "memo_dot", "max", "spread_l")): continue
                if where == "const" and T.startswith(("Vec", "Map", "Kid", "ascii")): continue  # no constant can hold these
                # Only an exact match picks a version, so a whole `Box` takes the one for any type.
                want = "any" if where == "box_auto" and name.startswith(("over_", "value_over", "ascii_over")) else prints
                if places and not any(re.fullmatch(p, where) for p in places): continue
                number += 1
                N = f"q{number}"
                top, text = group(T, NEW, N, E, bang, *args)[where]
                out.append((name, where, want, f"{top}\nfn {N}!() {{ {text} }}\n".replace("OUT", "T" if name.startswith("clone_") else O).lstrip("\n"), N))
    for name, (value, line, show, prints) in C.items():
        if features and not any(re.fullmatch(f, name) for f in features): continue
        T, NEW = TYPES[value]
        for where in changed(T, NEW, "zz", line, show):
            if places and not any(re.fullmatch(p, where) for p in places): continue
            number += 1
            top, text = changed(T, NEW, f"q{number}", line, show)[where]
            out.append((name, where, prints, f"{top}\nfn q{number}!() {{ {text} }}\n".lstrip("\n"), f"q{number}"))
    return out

def main():
    words, options = sys.argv[1:], {}
    for word in ("--feature", "--place"):
        if word in words: at = words.index(word); options[word] = words[at + 1].split(","); del words[at:at + 2]
    show = "--show" in words and not words.remove("--show")
    if "--import" in words:  # the common part stands in a file of its own
        words.remove("--import")
        shared = re.sub(r"(?m)^(over |memo |open )?(?=(fn|class|struct|union|enum|trait) )", lambda hit: "pub " + hit[0], COMMON)
    else: shared = None
    compiler, jobs = os.path.abspath(words[0]), int(words[1]) if len(words) > 1 else 4
    every, found, runs = cells(options.get("--feature"), options.get("--place")), {}, [0]
    hidden = {"creationflags": 0x08000000} if os.name == "nt" else {}

    def run(some):  # one program with these cells: the ones that are wrong go to `found`
        while some:
            runs[0] += 1
            start = COMMON if shared is None else "import common.*;\nimport std.thread.*;\n"
            file, at, line, text = pathlib.Path(folder) / f"p{runs[0]}_{some[0][4]}.cst", [], start.count("\n") + 1, start
            for cell in some:
                at.append(line); line += cell[3].count("\n"); text += cell[3]
            text += "fn main!() {\n" + "".join(f'print("@{i}"); {cell[4]}!();\n' for i, cell in enumerate(some)) + "}\n"
            if shared:  # each program is a project with `common` as its library
                home = file.with_suffix("")
                home.mkdir()
                (home / "cstar.toml").write_text('name = "cells"\n[dependencies]\ncommon = { path = "../common" }\n', encoding="utf-8")
                file = home / "main.cst"
            file.write_text(text, encoding="utf-8", newline="\n")
            done = subprocess.run([compiler, "run", str(home if shared else file)], capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=300, stdin=subprocess.DEVNULL, **hidden)
            if done.returncode == 0 or "@0" in done.stdout:
                parts = re.split(r"(?m)^@\d+\n", done.stdout)[1:]
                for cell, got in zip(some, parts + [f"stopped: {done.stderr[:200]}"] * len(some)):
                    if got.strip() != cell[2]: found[cell[:2]] = ("wrong", f"gives {got.strip()!r}, not {cell[2]!r}", cell)
                return
            hits = set()
            for hit in re.finditer(r"(?:p\d+_q\d+|main)\.cst:(\d+): (.*)", done.stderr):
                where = [i for i, first in enumerate(at) if first <= int(hit[1])]
                if where and int(hit[1]) < line and where[-1] not in hits and "warning" not in hit[2][:9]:
                    hits.add(where[-1]); broken = "bug in cstar" in done.stderr or "panicked" in done.stderr
                    found[some[where[-1]][:2]] = ("crash" if broken else "refused", hit[2][:300], some[where[-1]])
            if hits: some = [cell for i, cell in enumerate(some) if i not in hits]
            elif len(some) == 1: found[some[0][:2]] = ("crash", done.stderr[:600], some[0]); return
            else: run(some[:len(some) // 2]); some = some[len(some) // 2:]

    with tempfile.TemporaryDirectory() as folder:  # the common part must be right by itself
        file = pathlib.Path(folder) / "common.cst"
        file.write_text(COMMON + "fn main!() {}\n", encoding="utf-8", newline="\n")
        done = subprocess.run([compiler, "run", str(file)], capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=120, **hidden)
        if done.returncode: sys.exit("the common part is wrong:\n" + done.stderr[:3000])
    with tempfile.TemporaryDirectory() as folder, concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        if shared:
            library = pathlib.Path(folder) / "common"
            library.mkdir()
            (library / "cstar.toml").write_text('name = "common"\n', encoding="utf-8")
            (library / "lib.cst").write_text("cat common;\n" + shared, encoding="utf-8", newline="\n")
        # Cells of one place side by side, so that one place that is wrong everywhere does not stop every program.
        every.sort(key=lambda cell: cell[1])
        list(pool.map(run, [every[i:i + 120] for i in range(0, len(every), 120)]))
    count = collections.Counter(kind for kind, *_ in found.values())
    for kind in ("wrong", "crash", "refused"):
        same = collections.defaultdict(list)
        for (name, where), (is_kind, text, cell) in found.items():
            if is_kind == kind: same[re.sub(r"q\d+|Q\d+", "q", text)].append((name, where, cell))
        for text, hits in sorted(same.items(), key=lambda pair: -len(pair[1])):
            print(f"{kind.upper()} x{len(hits)}: {text}\n    " + ", ".join(f"{name}/{where}" for name, where, _ in hits[:12]) + (f"\n    {hits[0][2][3].strip()}" if show else ""))
    print(f"{len(every)} cells in {runs[0]} programs: {count['wrong']} wrong, {count['crash']} crashes, {count['refused']} refused")

main()
