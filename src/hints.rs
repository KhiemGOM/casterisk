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
    ("to_string", "C* writes `x as<str>` or `f\"{x}\"`"),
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
    ("str", "C* writes `x as<str>` or `f\"{x}\"`"),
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

/// The word after this text and before the next mark: `is_some` in "has no method `is_some`".
fn word<'a>(message: &'a str, before: &str) -> Option<&'a str> {
    message.split_once(before)?.1.split('`').next()
}

fn row(table: &[(&str, &str)], name: &str) -> Option<String> {
    table.iter().find(|(foreign, _)| *foreign == name).map(|(_, hint)| hint.to_string())
}

/// The sentence for this message, if there is one.
pub fn hint(message: &str) -> Option<String> {
    let method = word(message, "has no method `").or_else(|| word(message, "the method `"));
    if let Some(name) = method {
        let text = message.starts_with("`str` ") || message.starts_with("`&str` ");
        if text && matches!(name, "get" | "at" | "nth" | "char_at" | "charAt") {
            return Some("a text has no position by number, because a letter can be more than one byte: `s.at.letter(i)` counts the letters, and `s.find(..)` gives a position".to_string());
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
            assert!(hint(message).is_some_and(|hint| hint.contains(wanted)), "{message}");
        }
        for message in ["`Vec<i32>` has no method `get`, it is for `FixedMap`", "there is no function called `spawn_it`", "there is no variable called `x`"] {
            assert_eq!(hint(message), None);
        }
    }
}
