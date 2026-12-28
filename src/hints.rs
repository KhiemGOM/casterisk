//! Help for a name that another language has and C* has not (docs/library.md, "How the names were chosen"). A hint is one more
//! sentence in a message: it decides nothing.

/// The name of a method in Rust, C++, Java or Python, and what C* writes.
const METHODS: &[(&str, &str)] = &[
    ("contains", "`x in list` asks that, and `.has?(..)` is the same as a method"),
    ("contains_key", "`key in map` asks that"),
    ("includes", "`x in list` asks that, and `.has?(..)` is the same as a method"),
    ("starts_with", "C* writes `.starts?(..)`"),
    ("ends_with", "C* writes `.ends?(..)`"),
    ("startswith", "C* writes `.starts?(..)`"),
    ("endswith", "C* writes `.ends?(..)`"),
    ("size", "C* writes `.len()`"),
    ("length", "C* writes `.len()`"),
    ("empty", "a name that asks something ends with `?`: `.empty?()`"),
    ("push_back", "C* writes `.push(x)`"),
    ("append", "C* writes `.push(x)` for one item and `.push.all(items)` for more"),
    ("extend", "C* writes `.push.all(items)`"),
    ("extend_from_slice", "C* writes `.push.all(items)`"),
    ("push_str", "C* writes `.push(text)`"),
    ("push_front", "C* writes `.push.first(x)`"),
    ("pop_back", "C* writes `.pop()`"),
    ("pop_front", "C* writes `.pop.first()`"),
    ("retain", "C* writes `.remove.where(f)`, with the test for what goes away"),
    ("to_string", "C* writes `x as str` or `f\"{x}\"`"),
    ("to_owned", "C* writes `.clone()`"),
    ("to_vec", "C* writes `.clone()`"),
    ("to_uppercase", "C* writes `.to.upper()`"),
    ("to_lowercase", "C* writes `.to.lower()`"),
    ("upper", "C* writes `.to.upper()`"),
    ("lower", "C* writes `.to.lower()`"),
    ("into_iter", "C* writes `.iter()`"),
    ("iter_mut", "C* writes `.iter.&mut()`"),
    ("chars", "C* writes `.iter()` for the letters"),
];

/// The same for a function.
const FUNCTIONS: &[(&str, &str)] = &[
    ("println", "`print(..)` writes a line"),
    ("printf", "`print(..)` writes a line, and `f\"{x}\"` puts a value into a text"),
    ("eprintln", "C* writes `print.error(..)`"),
    ("format", "C* writes `f\"{x}\"`"),
    ("len", "C* writes `x.len()`"),
    ("str", "C* writes `x as str` or `f\"{x}\"`"),
    ("input", "C* writes `read.line()`"),
];

const NAMES: &[(&str, &str)] = &[
    ("null", "C* writes `None`"),
    ("nullptr", "C* writes `None`"),
    ("nil", "C* writes `None`"),
    ("True", "C* writes `true`"),
    ("False", "C* writes `false`"),
    ("this", "C* writes `self`, and `.x` for a field of it"),
];

const TYPES: &[(&str, &str)] = &[
    ("String", "C* writes `str`"),
    ("string", "C* writes `str`"),
    ("int", "C* writes `i32`, or another size such as `i64`"),
    ("long", "C* writes `i64`"),
    ("unsigned", "C* writes `u32`, or another size such as `u64`"),
    ("float", "C* writes `f32` or `f64`"),
    ("double", "C* writes `f64`"),
    ("boolean", "C* writes `bool`"),
    ("list", "C* writes `Vec<T>`"),
    ("dict", "C* writes `Map<K, V>`"),
    ("HashMap", "C* writes `Map<K, V>`"),
    ("BTreeMap", "C* writes `SortedMap<K, V>`"),
    ("HashSet", "C* writes `Set<T>`"),
    ("BTreeSet", "C* writes `SortedSet<T>`"),
    ("VecDeque", "C* writes `Deque<T>`"),
    ("BinaryHeap", "C* writes `Heap<T>`"),
];

/// The hint for a sign or a word of another language, by the message and the line of the program.
fn other_sign(message: &str, written: &str) -> Option<&'static str> {
    let text = written.trim_start();
    let has = |word: &str| written.split(|letter: char| !letter.is_alphanumeric() && letter != '_').any(|part| part == word);
    let first = text.split_whitespace().next().unwrap_or_default();
    let syntax = message.starts_with("expected ");
    let found = message.rsplit_once("found `").map_or("", |(_, found)| found.trim_end_matches('`'));
    match found {
        _ if message.contains("does not mean anything here") && message.contains("`?`") => Some("`^` hands an error up, as in `read_it()^`, and a choice is `if a { 1 } else { 2 }`"),
        _ if message.starts_with("this letter is never closed") => Some("a text stands between `\"`, and `'` is for one letter"),
        _ if message.starts_with("`impl` is a C* keyword, and") => Some("the methods of a class stand inside it, and its traits in its header: `class P impl Draw { ... }`"),
        _ if message.starts_with("`+` is for numbers") && message.contains("str`") => Some("texts are put together with `f\"{a}{b}\"`, and `a.push(b)` adds to one"),
        _ if (syntax || message.contains("already binds")) && text.contains("for (") && text.contains(';') => Some("there is no `for` with three parts; write `for i in 0..10 { ... }`"),
        ":" if syntax && written.contains("::") => Some("there is no `::`; write a `.`, and `Vec[]` for an empty list"),
        "..." if syntax => Some("a range has two dots, as in `0..n` and `0..self.n`"),
        "and" if syntax => Some("C* writes `&&`"),
        "or" if syntax => Some("C* writes `||`"),
        "|" if syntax => Some("a lambda is `fn(x) => x * 2`"),
        "=>" if syntax && message.contains("`,` or `)`") => Some("a lambda is `fn(x) => x * 2`"),
        "<" if syntax && written.contains("<<") => Some("C* writes `x.bit.left(n)`"),
        ">" if syntax && written.contains(">>") => Some("C* writes `x.bit.right(n)`"),
        _ if syntax && has("not") => Some("C* writes `!x`"),
        _ if syntax && has("elif") => Some("C* writes `else if`"),
        _ if syntax && (first == "auto" || row(TYPES, first).is_some() || crate::ast::Prim::from_name(first).is_some()) => Some("a variable is `var x: i32 = 5;`"),
        _ if message.contains("is not a constant") && written.contains("= [") => Some("a list whose size is found while running is `Vec[value; n]`"),
        _ => None,
    }
}

/// The word after this text and before the next mark: `is_some` in "has no method `is_some`".
fn word<'a>(message: &'a str, before: &str) -> Option<&'a str> {
    message.split_once(before)?.1.split('`').next()
}

fn row(table: &[(&str, &str)], name: &str) -> Option<String> {
    table.iter().find(|(foreign, _)| *foreign == name).map(|(_, hint)| hint.to_string())
}

/// The sentence for this message about the line `written`, if there is one.
pub fn hint(message: &str, written: &str) -> Option<String> {
    if let Some(hint) = other_sign(message, written) {
        return Some(hint.to_string());
    }
    if let Some(name) = word(message, "there is no type called `") {
        return row(TYPES, name);
    }
    if message.starts_with("`f64` does not have `Key`") || message.starts_with("`f32` does not have `Key`") {
        return Some("decimals cannot be keys: use whole numbers, such as `(x * 100.0).to.round<i64>()`".to_string());
    }
    let method = word(message, "has no method `").or_else(|| word(message, "the method `"));
    if let Some(name) = method {
        let text = message.starts_with("`str` ") || message.starts_with("`&str` ");
        if text && matches!(name, "get" | "at" | "nth" | "char_at" | "charAt") {
            return Some("a text has no position by number, because a letter can be more than one byte: `s.at.letter(i)` counts the letters, and `s.find(..)` gives a position".to_string());
        }
        // The mark `~` comes last in a name (section 5).
        if let Some((front, rest)) = name.split_once("~.") {
            return Some(format!("the mark comes last: `.{front}.{rest}~(..)`"));
        }
        return row(METHODS, name).or_else(|| match name {
            _ if name.starts_with("is_") => Some(format!("a name that asks something ends with `?`: `.{}?()`", &name[3..])),
            _ if name.ends_with("_mut") => Some(format!("C* writes `.{}.&mut(..)`", &name[..name.len() - 4])),
            _ if name.ends_with("_by_key") => Some(format!("C* writes `.{}.by_key(..)`", &name[..name.len() - 7])),
            _ if name.ends_with("_by") => Some(format!("C* writes `.{}.by(..)`", &name[..name.len() - 3])),
            _ => None,
        });
    }
    if let Some(name) = word(message, "there is no function called `") {
        return row(FUNCTIONS, name).or_else(|| crate::stdc::part_with(name).map(|part| format!("it comes with `import std.{part}.{name};`")));
    }
    word(message, "there is no variable called `").and_then(|name| row(NAMES, name))
}

#[cfg(test)]
mod tests {
    use super::hint;

    #[test]
    fn names_of_other_languages() {
        for (message, wanted) in [
            ("the method `is_some` on `Option<i32>` is not supported yet", ".some?()"),
            ("`Vec<i32>` has no method `contains`, it is not supported yet", "`x in list`"),
            ("`str` has no method `get`, it is for `FixedMap`", "s.at.letter(i)"),
            ("`Vec<i32>` has no method `get_mut`", ".get.&mut(..)"),
            ("there is no function called `println`", "`print(..)`"),
            ("there is no function called `sqrt`", "import std.math.sqrt;"),
            ("there is no variable called `null`", "`None`"),
        ] {
            assert!(hint(message, "").is_some_and(|hint| hint.contains(wanted)), "{message}");
        }
        for (message, written, wanted) in [
            ("there is no type called `int`", "var x: int = 1;", "`i32`"),
            ("expected `;`, found `x`", "    int x = 5;", "`var x: i32 = 5;`"),
            ("expected `;`, found `:`", "var v = Vec::new();", "no `::`"),
            ("expected `{`, found `and`", "if a and b { }", "`&&`"),
            ("expected `{`, found `true`", "if not true { }", "`!x`"),
            ("expected `,` or `)`, found `=>`", "v.map(x => x * 2)", "`fn(x) => x * 2`"),
            ("`+` is for numbers, but this is `str`", "\"hi \" + name", "f\"{a}{b}\""),
        ] {
            assert!(hint(message, written).is_some_and(|hint| hint.contains(wanted)), "{message}");
        }
        assert_eq!(hint("expected `;`, found `x`", "var y = 5 x"), None);
        for message in ["`Vec<i32>` has no method `get`, it is for `FixedMap`", "there is no function called `spawn_it`", "there is no variable called `x`"] {
            assert_eq!(hint(message, ""), None);
        }
    }
}
