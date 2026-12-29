//! The Rust name of a name of the program. This is the only place that makes one, and two names never give the same.
//!
//! Every sign that a Rust name cannot have is `__` and a letter. A `__` of the program itself is `__u`, so a `__` always starts
//! a sign: `ok?` is `ok__q`, and `ok__q` is `ok__uq`.

/// The signs, and the letters that stand for them.
const SIGNS: [(char, &str); 7] = [(crate::own::GROUP, "__g"), ('?', "__q"), ('~', "__n"), ('&', "__r"), ('$', "__s"), ('.', "__d"), ('#', "__v")];

/// The name as one Rust word, without a front.
pub fn word(name: &str) -> String {
    let mut out = String::with_capacity(name.len() + 4);
    let mut letters = name.chars().peekable();
    while let Some(letter) = letters.next() {
        if letter == '_' && letters.next_if_eq(&'_').is_some() {
            out.push_str("__u");
        } else if let Some((_, sign)) = SIGNS.iter().find(|(sign, _)| *sign == letter) {
            out.push_str(sign);
        } else if letter.is_alphanumeric() || matches!(letter, '_' | crate::own::OWN | crate::own::STD) {
            out.push(letter);
        } else {
            // `Wrong<i32>` as the name of a case of joined errors.
            out.push_str(&format!("__x{:x}_", letter as u32));
        }
    }
    out
}

/// A `struct` or a class, by its full path.
pub fn struct_name(full: &str) -> String {
    format!("S_{}", word(full))
}

pub fn union_name(full: &str) -> String {
    format!("U_{}", word(full))
}

pub fn trait_name(full: &str) -> String {
    format!("Tr_{}", word(full))
}

/// A method of a trait. `=c_as` is a method that the Rust text itself writes (`runtime.rs`), so it has that name.
pub fn method_name(name: &str) -> String {
    match name.strip_prefix('=') {
        Some(rust) => rust.to_string(),
        None => format!("m_{}", word(name)),
    }
}

/// A type argument.
pub fn param_name(name: &str) -> String {
    format!("P_{}", word(name))
}

/// A type argument of a method of a trait. The class that takes the trait may have one with the same name.
pub fn own_param_name(name: &str) -> String {
    format!("M_{}", word(name))
}

/// A case of a union.
pub fn case_name(name: &str) -> String {
    format!("C_{}", word(name))
}

/// `A | B`: a union made of classes of errors. `at` tells it from one with the same names in another `cat`.
pub fn joined_name(names: &[String], at: usize) -> String {
    format!("J{at}_{}", names.iter().map(|name| word(name)).collect::<Vec<_>>().join("_"))
}

pub fn var_name(name: &str) -> String {
    // A global: a `CGlobal`, whose value is behind a `*`.
    if let Some(global) = name.strip_prefix("glob.") {
        return format!("(*{})", global_name(global));
    }
    format!("v_{}", word(name))
}

/// The mark in front of the key of a function that gives the value of a global.
pub const GLOBAL: &str = "var:";

/// The Rust `static` of a global. The function that gives its value has `f_` in front of the same name.
pub fn global_name(name: &str) -> String {
    format!("G_{}", path(name))
}

/// `f_area` for a function, and `f1_area`, `f2_area` for its other versions (`area#1`, `area#2`).
/// A function in a `cat` has the length of each part in front of it: `game.spawn` is `f_4game_5spawn`,
/// so it never meets a global function (section 4).
pub fn fn_name(name: &str) -> String {
    let name = name.strip_prefix("glob.").unwrap_or(name);
    if let Some(global) = name.strip_prefix(GLOBAL) {
        return format!("f_{}", global_name(global));
    }
    match name.split_once('#') {
        Some((base, version)) => format!("f{version}_{}", path(base)),
        None => format!("f_{}", path(name)),
    }
}

pub fn test_name(name: &str) -> String {
    format!("t_{}", path(name))
}

fn path(name: &str) -> String {
    if !name.contains('.') {
        return word(name);
    }
    name.split('.').map(|part| {
        let part = word(part);
        format!("{}{part}", part.len())
    }).collect::<Vec<_>>().join("_")
}

/// The variable of the program that a message of `rustc` names with `v_x`.
pub fn var_shown(rust: &str) -> Option<String> {
    let mut name = rust.strip_prefix("v_")?.replace("__u", "\u{1}");
    for (sign, word) in SIGNS {
        name = name.replace(word, &sign.to_string());
    }
    Some(name.replace('\u{1}', "__"))
}
