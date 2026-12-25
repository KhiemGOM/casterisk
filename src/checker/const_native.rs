//! The Rust of a `const native fn` of std while compiling (docs/const_fn_plan.md, "More of std runs while compiling"). The std text
//! says which functions may run; here is only what they do. Each one works on the real number type. What is more than one method of
//! Rust itself is in `src/numbers_rust.rs`, which the running program has too, so there is one copy. A line that is not here is run by
//! the helper program (`src/helper.rs`).

use super::constfn::Known;
use super::*;

pub(super) enum Answer {
    Is(Known),
    /// The result does not fit: the running program stops here.
    TooBig,
    /// The text would fill the memory of the compiler.
    TooLong,
    /// The line says `const`, and nothing is here for it.
    Missing,
}

enum Out<T> {
    Same(T),
    Unsigned(i128),
    Count(u32),
    Bool(bool),
}

/// The methods whose result does not depend on the size of the type. On literals without a type they leave it open, so
/// `const N: i64 = 2.power(40);` works. For a decimal these are only the ones that do not calculate.
pub(super) fn open(name: &str, decimal: bool) -> bool {
    let Some(word) = name.strip_prefix("$Num.") else { return false };
    let picks = matches!(word, "max" | "min" | "clamp" | "abs");
    picks || !decimal && matches!(word, "sign" | "positive?" | "negative?" | "midpoint" | "equals" | "power" | "multiple_of?" | "power_of_two?" | "bit.and" | "bit.or" | "bit.xor")
}

// The same Rust text that every program gets. `CShow` is printing, which no constant does.
trait CShow {}
include!("../numbers_rust.rs");
// A literal without a type is counted with the widest number.
macro_rules! widest {
    ($($t:ty)*) => {$(
        impl CShow for $t {}
        impl CAtom for $t {
            type Cell = ();
            fn cell(self) -> Self::Cell {}
            fn get(_: &Self::Cell) -> Self { 0 }
            fn set(_: &Self::Cell, _: Self) {}
            fn swap(_: &Self::Cell, value: Self) -> Self { value }
            fn update(_: &Self::Cell, _: &mut dyn FnMut(Self) -> Self) -> Self { 0 }
            fn add(_: &Self::Cell, value: Self) -> Self { value }
            fn sub(_: &Self::Cell, value: Self) -> Self { value }
            fn max(_: &Self::Cell, value: Self) -> Self { value }
            fn min(_: &Self::Cell, value: Self) -> Self { value }
        }
    )*};
}
widest!(i128 u128);
cwhole!(i128 => u128, u128 => u128);
impl CShow for u8 {}
impl CShow for u16 {}
impl CShow for u32 {}
impl CShow for u64 {}
impl CShow for usize {}

macro_rules! whole {
    ($($run:ident: $t:ty;)*) => {$(
        /// `Err(true)`: too big. `Err(false)`: not here.
        fn $run(word: &str, a: $t, args: &[i128]) -> std::result::Result<Out<$t>, bool> {
            let at = |n: usize| args.get(n).copied().unwrap_or(0);
            let (b, c, n) = (at(0) as $t, at(1) as $t, at(0));
            Ok(match word {
                "max" => Out::Same(a.c_max(b)),
                "min" => Out::Same(a.c_min(b)),
                "clamp" => Out::Same(a.c_clamp(b, c)),
                // The running program stops there, and the compiler is built without that check.
                "abs" if a == <$t>::MIN && a.c_negative() => return Err(true),
                "abs" => Out::Same(a.c_abs()),
                // Only the smallest number gets here, and it stays as it is.
                "abs.wrapping" => Out::Same(a),
                "sign" => Out::Same(a.c_sign()),
                "positive?" => Out::Bool(a.c_positive()),
                "negative?" => Out::Bool(a.c_negative()),
                "abs.diff" => Out::Unsigned(a.c_abs_diff(b) as i128),
                "midpoint" => Out::Same(a.c_midpoint(b)),
                "equals" => Out::Bool(a == b),
                "power" => Out::Same(a.c_pow_checked(n as u64).ok_or(true)?),
                "power.capped" => Out::Same(a.c_pow_capped(n as u64)),
                "power.wrapping" => Out::Same(a.c_pow_wrapping(n as u64)),
                "multiple_of?" => Out::Bool(a.c_multiple_of(b)),
                "power_of_two?" => Out::Bool(a.c_power_of_two()),
                "bit.on?" => Out::Bool(a.on(n)),
                "bit.set~" | "bit.with" => Out::Same(CBits::set(a, n)),
                "bit.clear~" | "bit.without" => Out::Same(a.clear(n)),
                "bit.left" => Out::Same(a.left(n)),
                "bit.right" => Out::Same(a.right(n)),
                "bit.and" => Out::Same(a.and(b)),
                "bit.or" => Out::Same(a.or(b)),
                "bit.xor" => Out::Same(a.xor(b)),
                "bit.not" => Out::Same(!a),
                "bit.count" => Out::Count(a.count() as u32),
                "bit.leading_zeros" => Out::Count(a.leading_zeros()),
                "bit.trailing_zeros" => Out::Count(a.trailing_zeros()),
                "bit.leading_ones" => Out::Count(a.leading_ones()),
                "bit.trailing_ones" => Out::Count(a.trailing_ones()),
                "bit.width" => Out::Count(a.c_width() as u32),
                "bit.reverse" => Out::Same(a.reverse_bits()),
                "bit.left.wrapping" => Out::Same(a.rotate_left(n as u32)),
                "bit.right.wrapping" => Out::Same(a.rotate_right(n as u32)),
                "add.capped" => Out::Same(a.saturating_add(b)),
                "add.wrapping" => Out::Same(a.wrapping_add(b)),
                "sub.capped" => Out::Same(a.saturating_sub(b)),
                "sub.wrapping" => Out::Same(a.wrapping_sub(b)),
                "mul.capped" => Out::Same(a.saturating_mul(b)),
                "mul.wrapping" => Out::Same(a.wrapping_mul(b)),
                "neg.capped" => Out::Same(a.c_neg_capped()),
                "neg.wrapping" => Out::Same(a.wrapping_neg()),
                _ => return Err(false),
            })
        }
    )*};
}
whole!(on_i8: i8; on_i16: i16; on_i32: i32; on_i64: i64; on_u8: u8; on_u16: u16; on_u32: u32; on_u64: u64; on_open: i128;);

macro_rules! decimal {
    ($($run:ident: $t:ty;)*) => {$(
        fn $run(word: &str, a: $t, args: &[f64], whole: Option<i32>) -> Option<Out<$t>> {
            let at = |n: usize| args.get(n).copied().unwrap_or(0.0) as $t;
            let (b, c) = (at(0), at(1));
            Some(match word {
                "max" => Out::Same(a.c_max(b)),
                "min" => Out::Same(a.c_min(b)),
                "clamp" => Out::Same(a.c_clamp(b, c)),
                "abs" => Out::Same(a.c_abs()),
                "sign" => Out::Same(a.c_sign()),
                "positive?" => Out::Bool(a.c_positive()),
                "negative?" => Out::Bool(a.c_negative()),
                "abs.diff" => Out::Same((a - b).c_abs()),
                "midpoint" => Out::Same(a.c_midpoint(b)),
                "equals" => Out::Bool(a == b),
                "power" => Out::Same(match whole { Some(n) => a.powi(n), None => a.powf(b) }),
                "sqrt" => Out::Same(a.sqrt()),
                "cbrt" => Out::Same(a.cbrt()),
                "hypot" => Out::Same(a.hypot(b)),
                "exp" => Out::Same(a.exp()),
                "ln" => Out::Same(a.ln()),
                "log2" => Out::Same(a.log2()),
                "log10" => Out::Same(a.log10()),
                "log" => Out::Same(a.log(b)),
                "sin" => Out::Same(a.sin()),
                "cos" => Out::Same(a.cos()),
                "tan" => Out::Same(a.tan()),
                "asin" => Out::Same(a.asin()),
                "acos" => Out::Same(a.acos()),
                "atan" => Out::Same(a.atan()),
                "atan2" => Out::Same(a.atan2(b)),
                "sinh" => Out::Same(a.sinh()),
                "cosh" => Out::Same(a.cosh()),
                "tanh" => Out::Same(a.tanh()),
                "round" => Out::Same(a.round()),
                "floor" => Out::Same(a.floor()),
                "ceil" => Out::Same(a.ceil()),
                "trunc" => Out::Same(a.trunc()),
                "fract" => Out::Same(a.fract()),
                "to.degrees" => Out::Same(a.to_degrees()),
                "to.radians" => Out::Same(a.to_radians()),
                "nan?" => Out::Bool(a.is_nan()),
                "infinite?" => Out::Bool(a.is_infinite()),
                "finite?" => Out::Bool(a.is_finite()),
                "mul_add" => Out::Same(a.mul_add(b, c)),
                "copysign" => Out::Same(a.copysign(b)),
                "add" => Out::Same(a + b),
                "sub" => Out::Same(a - b),
                "mul" => Out::Same(a * b),
                "div" => Out::Same(a / b),
                "rem" => Out::Same(a % b),
                "neg" => Out::Same(-a),
                _ => return None,
            })
        }
    )*};
}
decimal!(on_f32: f32; on_f64: f64;);

fn known(value: Value, prim: Option<Prim>) -> Answer {
    Answer::Is(Known { value, prim, lent: false })
}

/// `name` is the full name of the line, such as `$Num.abs`. `prim` is the number type of `self`, and `None` leaves it open.
pub(super) fn call(name: &str, prim: Option<Prim>, args: &[Known]) -> Answer {
    let values: Vec<&Value> = args.iter().map(|arg| &arg.value).collect();
    match (name.strip_prefix("$Num."), values.as_slice()) {
        (Some(word), [Value::Int(a), rest @ ..]) => {
            let rest: Option<Vec<i128>> = rest.iter().map(|value| if let Value::Int(v) = value { Some(*v) } else { None }).collect();
            let Some(rest) = rest else { return Answer::Missing };
            macro_rules! on {
                ($run:ident, $t:ty) => {
                    match $run(word, *a as $t, &rest) {
                        Ok(Out::Same(v)) => known(Value::Int(v as i128), prim),
                        Ok(Out::Unsigned(v)) => known(Value::Int(v), prim.map(super::numbers::unsigned_of)),
                        Ok(Out::Count(v)) => known(Value::Int(v as i128), Some(Prim::I32)),
                        Ok(Out::Bool(v)) => known(Value::Bool(v), None),
                        // In a release build it wraps. A number without a type has no size to wrap at.
                        Err(true) if prim.is_some() && crate::mode::release() => match $run(&format!("{word}.wrapping"), *a as $t, &rest) {
                            Ok(Out::Same(v)) => known(Value::Int(v as i128), prim),
                            _ => Answer::TooBig,
                        },
                        Err(true) => Answer::TooBig,
                        Err(false) => Answer::Missing,
                    }
                };
            }
            match prim {
                None => on!(on_open, i128),
                Some(Prim::I8) => on!(on_i8, i8),
                Some(Prim::I16) => on!(on_i16, i16),
                Some(Prim::I32) => on!(on_i32, i32),
                Some(Prim::I64 | Prim::Isize) => on!(on_i64, i64),
                Some(Prim::U8) => on!(on_u8, u8),
                Some(Prim::U16) => on!(on_u16, u16),
                Some(Prim::U32) => on!(on_u32, u32),
                Some(Prim::U64 | Prim::Usize) => on!(on_u64, u64),
                Some(_) => Answer::Missing,
            }
        }
        (Some(word), [Value::Float(a), rest @ ..]) => {
            let whole = if let [Value::Int(n)] = rest { i32::try_from(*n).ok() } else { None };
            let rest: Vec<f64> = rest.iter().filter_map(|value| if let Value::Float(v) = value { Some(*v) } else { None }).collect();
            macro_rules! on {
                ($run:ident, $t:ty) => {
                    match $run(word, *a as $t, &rest, whole) {
                        Some(Out::Same(v)) => known(Value::Float(v as f64), prim),
                        Some(Out::Bool(v)) => known(Value::Bool(v), None),
                        _ => Answer::Missing,
                    }
                };
            }
            if prim == Some(Prim::F32) { on!(on_f32, f32) } else { on!(on_f64, f64) }
        }
        (None, _) => text(name, &values),
        _ => Answer::Missing,
    }
}

fn text(name: &str, values: &[&Value]) -> Answer {
    let size = |n: usize| known(Value::Int(n as i128), Some(Prim::Usize));
    let yes = |test: bool| known(Value::Bool(test), None);
    let new = |text: &str| known(Value::Str(text.to_string()), None);
    match (name, values) {
        ("str.len", [Value::Str(t)]) => size(t.chars().count()),
        ("str.len.bytes", [Value::Str(t)]) => size(t.len()),
        ("str.empty?", [Value::Str(t)]) => yes(t.is_empty()),
        ("str.has?", [Value::Str(t), Value::Str(part)]) => yes(t.contains(part.as_str())),
        ("str.starts?", [Value::Str(t), Value::Str(part)]) => yes(t.starts_with(part.as_str())),
        ("str.ends?", [Value::Str(t), Value::Str(part)]) => yes(t.ends_with(part.as_str())),
        ("str.trim", [Value::Str(t)]) => new(t.trim()),
        ("str.trim.start", [Value::Str(t)]) => new(t.trim_start()),
        ("str.trim.end", [Value::Str(t)]) => new(t.trim_end()),
        ("$text_trim_start", [Value::Str(t), Value::Char(c)]) => new(t.trim_start_matches(*c)),
        ("$text_trim_end", [Value::Str(t), Value::Char(c)]) => new(t.trim_end_matches(*c)),
        ("str.replace", [Value::Str(t), Value::Str(old), Value::Str(with)]) => new(&t.replace(old.as_str(), with)),
        ("str.replace.first", [Value::Str(t), Value::Str(old), Value::Str(with)]) => new(&t.replacen(old.as_str(), with, 1)),
        ("str.repeat", [Value::Str(t), Value::Int(n)]) => {
            if (t.len() as i128).saturating_mul(*n) > 1 << 20 {
                return Answer::TooLong;
            }
            new(&t.repeat(*n as usize))
        }
        ("str.escape", [Value::Str(t)]) => new(&t.escape_debug().to_string()),
        ("str.to.upper", [Value::Str(t)]) => new(&t.to_uppercase()),
        ("str.to.lower", [Value::Str(t)]) => new(&t.to_lowercase()),
        ("str.to.alphanumeric", [Value::Str(t)]) => new(&t.chars().filter(|c| c.is_alphanumeric()).collect::<String>()),
        ("char.letter?", [Value::Char(c)]) => yes(c.is_alphabetic()),
        ("char.digit?", [Value::Char(c)]) => yes(c.is_ascii_digit()),
        ("char.alphanumeric?", [Value::Char(c)]) => yes(c.is_alphanumeric()),
        ("char.upper?", [Value::Char(c)]) => yes(c.is_uppercase()),
        ("char.lower?", [Value::Char(c)]) => yes(c.is_lowercase()),
        ("char.space?", [Value::Char(c)]) => yes(c.is_whitespace()),
        ("char.ascii?", [Value::Char(c)]) => yes(c.is_ascii()),
        ("char.control?", [Value::Char(c)]) => yes(c.is_control()),
        ("char.punctuation?", [Value::Char(c)]) => yes(c.is_ascii_punctuation()),
        ("char.hex?", [Value::Char(c)]) => yes(c.is_ascii_hexdigit()),
        _ => Answer::Missing,
    }
}
