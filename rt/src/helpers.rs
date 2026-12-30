//! The fixed Rust that every generated program uses: printing, reading, the number methods, ranges, sorting, threads, globals and
//! tests. It is compiled once, with the crate (docs/helpers_crate_plan.md). `cstar rust FILE` pastes it into the program as
//! `mod cstar_rt { pub mod helpers { .. } }`, so it may not use the rest of the crate. A small function has `#[inline]`, because
//! Rust does not always look into another crate for it.
#![forbid(unsafe_code)]
#![allow(warnings)]
#![allow(arithmetic_overflow, unconditional_panic)]
pub trait CArith: Sized {
    fn cdiv(self, other: Self) -> Self;
    fn crem(self, other: Self) -> Self;
}
macro_rules! carith {
    ($($t:ty),*) => {$(
        impl CArith for $t {
            #[track_caller]
            #[inline] fn cdiv(self, other: Self) -> Self {
                if other == 0 { panic!("attempt to divide by zero"); }
                self.wrapping_div(other)
            }
            #[track_caller]
            #[inline] fn crem(self, other: Self) -> Self {
                if other == 0 { panic!("attempt to calculate the remainder with a divisor of zero"); }
                self.wrapping_rem(other)
            }
        }
    )*};
}
carith!(i8, i16, i32, i64, isize, u8, u16, u32, u64, usize);
/// The functions of one object that Rust calls by itself (printing, `clone`, `==`, `drop`, `next`), for a class with type
/// arguments where they are not the same for all types. Two objects are not different because of it.
#[derive(Clone, Copy)]
pub struct CLate<F>(pub F);
impl<F> PartialEq for CLate<F> { fn eq(&self, _: &Self) -> bool { true } }
impl<F> Eq for CLate<F> {}
impl<F> PartialOrd for CLate<F> { fn partial_cmp(&self, _: &Self) -> Option<std::cmp::Ordering> { Some(std::cmp::Ordering::Equal) } }
impl<F> Ord for CLate<F> { fn cmp(&self, _: &Self) -> std::cmp::Ordering { std::cmp::Ordering::Equal } }
impl<F> std::hash::Hash for CLate<F> { fn hash<H: std::hash::Hasher>(&self, _: &mut H) {} }
pub trait CShow {
    fn show(&self, out: &mut String, top: bool);
}
macro_rules! cshow_plain {
    ($($t:ty),*) => {$(
        impl CShow for $t {
            #[inline] fn show(&self, out: &mut String, _top: bool) { out.push_str(&format!("{}", self)); }
        }
    )*};
}
cshow_plain!(i8, i16, i32, i64, isize, u8, u16, u32, u64, usize, bool);
macro_rules! cshow_float {
    ($($t:ty),*) => {$(
        impl CShow for $t {
            #[inline] fn show(&self, out: &mut String, top: bool) {
                if top { out.push_str(&format!("{}", self)); } else { out.push_str(&format!("{:?}", self)); }
            }
        }
    )*};
}
cshow_float!(f32, f64);
/// The error of `cast<T>(x)`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct COutOfRange;
impl std::fmt::Display for COutOfRange {
    #[inline] fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { write!(f, "OutOfRange") }
}
impl CShow for std::cmp::Ordering {
    #[inline] fn show(&self, out: &mut String, _top: bool) { out.push_str(&format!("{:?}", self)); }
}
/// The error of `cast<T>(text)` when the text is not a number that fits.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct CNotANumber;
impl std::fmt::Display for CNotANumber {
    #[inline] fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { write!(f, "NotANumber") }
}
impl CShow for CNotANumber {
    #[inline] fn show(&self, out: &mut String, _top: bool) { out.push_str("NotANumber"); }
}
/// The error of `cast<str>(bytes)`: the position of the first bad byte, Rust's `valid_up_to`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct CUtf8Error(pub usize);
impl std::fmt::Display for CUtf8Error {
    #[inline] fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { write!(f, "Utf8Error({})", self.0) }
}
impl CShow for CUtf8Error {
    #[inline] fn show(&self, out: &mut String, _top: bool) { out.push_str(&format!("Utf8Error({})", self.0)); }
}
/// What a text can be read as. `1e999` is too big for a decimal, and Rust reads it as `inf`.
pub trait CParse: std::str::FromStr {
    fn c_fits(&self) -> bool { true }
}
impl CParse for f32 { fn c_fits(&self) -> bool { self.is_finite() } }
impl CParse for f64 { fn c_fits(&self) -> bool { self.is_finite() } }
macro_rules! cparse_plain { ($($t:ty),*) => {$( impl CParse for $t {} )*}; }
cparse_plain!(i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, u128, usize, bool, char, String);
/// Text to number (section 5): Rust's reading of numbers.
#[inline] pub fn cparse<T: CParse>(text: &str) -> Result<T, CNotANumber> {
    // `inf` and `NaN` are not numbers that a person types (spec issue 32).
    // Only `inf`, `infinity` and `nan` have these letters, so there is no need to look further.
    if text.bytes().any(|b| matches!(b, b'i' | b'I' | b'n' | b'N')) { return Err(CNotANumber); }
    text.parse::<T>().ok().filter(T::c_fits).ok_or(CNotANumber)
}
impl CShow for COutOfRange {
    #[inline] fn show(&self, out: &mut String, _top: bool) { out.push_str("OutOfRange"); }
}
/// `cast<T>(x)` between numbers: the value, when `T` can hold exactly this number.
pub trait CNum: Copy {
    fn cwhole(self) -> Option<i128>;
    fn cdec(self) -> f64;
}
macro_rules! cnum_int {
    ($($t:ty),*) => {$(
        impl CNum for $t {
            #[inline] fn cwhole(self) -> Option<i128> { Some(self as i128) }
            #[inline] fn cdec(self) -> f64 { self as f64 }
        }
        impl CTarget for $t {
            #[inline] fn cmake<F: CNum>(x: F) -> Option<Self> { x.cwhole().and_then(|i| <$t>::try_from(i).ok()) }
        }
    )*};
}
macro_rules! cnum_float {
    ($($t:ty),*) => {$(
        impl CNum for $t {
            #[inline] fn cwhole(self) -> Option<i128> {
                if self.is_finite() && self.fract() == 0.0 && self.abs() < 1e38 { Some(self as i128) } else { None }
            }
            #[inline] fn cdec(self) -> f64 { self as f64 }
        }
        impl CTarget for $t {
            #[inline] fn cmake<F: CNum>(x: F) -> Option<Self> {
                match x.cwhole() {
                    Some(i) => { let f = i as $t; if f as i128 == i { Some(f) } else { None } }
                    None => { let d = x.cdec(); let f = d as $t; if f as f64 == d { Some(f) } else { None } }
                }
            }
        }
    )*};
}
pub trait CTarget: Sized {
    fn cmake<F: CNum>(x: F) -> Option<Self>;
}
cnum_int!(i8, i16, i32, i64, isize, u8, u16, u32, u64, usize);
cnum_float!(f32, f64);
#[inline] pub fn ccast<F: CNum, T: CTarget>(x: F) -> Result<T, COutOfRange> {
    T::cmake(x).ok_or(COutOfRange)
}
impl CShow for char {
    #[inline] fn show(&self, out: &mut String, top: bool) {
        if top { out.push(*self); } else { out.push_str(&format!("{:?}", self)); }
    }
}
impl CShow for str {
    #[inline] fn show(&self, out: &mut String, top: bool) {
        if top { out.push_str(self); } else { out.push_str(&format!("{:?}", self)); }
    }
}
impl CShow for String {
    #[inline] fn show(&self, out: &mut String, top: bool) { self.as_str().show(out, top); }
}
impl<T: CShow + ?Sized> CShow for &T {
    #[inline] fn show(&self, out: &mut String, top: bool) { (**self).show(out, top); }
}
impl<T: CShow + ?Sized> CShow for &mut T {
    #[inline] fn show(&self, out: &mut String, top: bool) { (**self).show(out, top); }
}
impl<T: CShow + ?Sized> CShow for Box<T> {
    #[inline] fn show(&self, out: &mut String, top: bool) { (**self).show(out, top) }
}
/// `Shared` and `Weak`: several names for one object, checked while running.
pub struct CShared<T: ?Sized>(pub std::rc::Rc<std::cell::RefCell<T>>);
pub struct CWeak<T: ?Sized>(pub std::rc::Weak<std::cell::RefCell<T>>);
impl<T: ?Sized> CShared<T> {
    #[inline] #[track_caller]
    pub fn c_look(&self) -> std::cell::Ref<'_, T> {
        match self.0.try_borrow() {
            Ok(object) => object,
            Err(_) => panic!("this object is being edited, maybe through another name, so nobody can look at it now; what `edit!()` gives lasts to the end of its block, so end that first, or use `look()`, which gives `None`"),
        }
    }
    #[inline] #[track_caller]
    pub fn c_edit(&self) -> std::cell::RefMut<'_, T> {
        match self.0.try_borrow_mut() {
            Ok(object) => object,
            Err(_) => panic!("this object is already in use, maybe through another name, so it cannot be edited now; what `look!()` or `edit!()` gives lasts to the end of its block, so end that first, or use `edit()`, which gives `None`"),
        }
    }
}
/// `Hasher`. A written `hash` runs inside the hasher of Rust too, which may be any type. Then the bytes are kept, and handed on.
#[derive(Clone)]
pub enum CHasher { Own(std::collections::hash_map::DefaultHasher), Kept(CKept) }
/// The bytes of one key. A short key stays in `near`, so no memory is asked for it.
#[derive(Clone)]
pub struct CKept { near: [u8; 64], used: usize, far: Vec<u8> }
impl CKept {
    #[inline] fn add(&mut self, bytes: &[u8]) {
        let end = self.used + bytes.len();
        if let (true, Some(place)) = (self.far.is_empty(), self.near.get_mut(self.used..end)) {
            place.copy_from_slice(bytes);
            self.used = end;
        } else {
            if self.far.is_empty() { self.far.extend_from_slice(&self.near[..self.used]); }
            self.far.extend_from_slice(bytes);
        }
    }
    #[inline] fn all(&self) -> &[u8] { if self.far.is_empty() { &self.near[..self.used] } else { &self.far } }
}
impl std::hash::Hasher for CHasher {
    #[inline] fn write(&mut self, bytes: &[u8]) {
        match self {
            CHasher::Own(own) => own.write(bytes),
            CHasher::Kept(kept) => kept.add(bytes),
        }
    }
    #[inline] fn finish(&self) -> u64 {
        match self {
            CHasher::Own(own) => own.finish(),
            CHasher::Kept(kept) => {
                let mut own = std::collections::hash_map::DefaultHasher::new();
                own.write(kept.all());
                own.finish()
            }
        }
    }
}
/// The `Hash` of Rust for a class with a written `hash`.
#[inline] pub fn chash<H: std::hash::Hasher>(state: &mut H, hash: impl FnOnce(&mut CHasher)) {
    let mut into = CHasher::Kept(CKept { near: [0; 64], used: 0, far: Vec::new() });
    hash(&mut into);
    if let CHasher::Kept(kept) = &into { state.write(kept.all()); }
}
impl<T: CShow> CShow for Option<T> {
    #[inline] fn show(&self, out: &mut String, _top: bool) {
        match self {
            Some(value) => { out.push_str("Some("); value.show(out, false); out.push(')'); }
            None => out.push_str("None"),
        }
    }
}
impl<T: CShow, E: CShow> CShow for Result<T, E> {
    #[inline] fn show(&self, out: &mut String, _top: bool) {
        match self {
            Ok(value) => { out.push_str("Ok("); value.show(out, false); out.push(')'); }
            Err(error) => { out.push_str("Err("); error.show(out, false); out.push(')'); }
        }
    }
}
/// A borrowed item of a list of texts, as `&str`: the list may hold `str` (a `String`) or `&str`.
pub trait CText {
    fn ctext(&self) -> &str;
}
impl CText for String {
    #[inline] fn ctext(&self) -> &str { self.as_str() }
}
impl CText for str {
    #[inline] fn ctext(&self) -> &str { self }
}
impl CText for &str {
    #[inline] fn ctext(&self) -> &str { self }
}
include!("numbers.rs");
/// `x!` on an `Option` or a `Result`: the good value, or a panic at the C* line.
/// The part of a list that a range names, when it is inside the list (library.md section 2).
#[inline] pub fn cbounds(range: impl CEnds<usize>, len: usize) -> Option<(usize, usize)> {
    let part = cspan(range, len);
    if part.start <= part.end && part.end <= len { Some((part.start, part.end)) } else { None }
}
#[inline] pub fn cswap<T>(items: &mut [T], a: usize, b: usize) -> Result<(), COutOfRange> {
    if a < items.len() && b < items.len() { items.swap(a, b); Ok(()) } else { Err(COutOfRange) }
}
#[inline] pub fn cinsert<T>(items: &mut Vec<T>, at: usize, item: T) -> Result<(), COutOfRange> {
    if at <= items.len() { items.insert(at, item); Ok(()) } else { Err(COutOfRange) }
}
#[inline] pub fn cfill_from<T: Clone>(items: &mut [T], from: &[T]) -> Result<(), COutOfRange> {
    if items.len() == from.len() { items.clone_from_slice(from); Ok(()) } else { Err(COutOfRange) }
}
/// `remove.where(f)`: Rust's `retain_mut` keeps the items that fit, so the answer of `f` is turned around.
#[inline] pub fn cnot<T, F: FnMut(&mut T) -> bool>(mut f: F) -> impl FnMut(&mut T) -> bool { move |x| !f(x) }
#[inline] pub fn cdrain<T>(items: &mut Vec<T>, range: impl CEnds<usize>) -> Option<Vec<T>> {
    let (start, end) = cbounds(range, items.len())?;
    Some(items.drain(start..end).collect())
}
#[inline] pub fn csplice<T: Clone>(items: &mut Vec<T>, range: impl CEnds<usize>, new: &[T]) -> Option<Vec<T>> {
    let (start, end) = cbounds(range, items.len())?;
    Some(items.splice(start..end, new.iter().cloned()).collect())
}
// A position in a `str` (section 10): the byte offset, and the place of its text in memory. A position of
// another text, or of a text that has moved since, finds nothing.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct CStrPos { pub byte: usize, pub text: usize }
impl CShow for CStrPos { fn show(&self, out: &mut String, _top: bool) { out.push_str(&self.byte.to_string()); } }
impl std::fmt::Display for CStrPos { fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { write!(f, "{}", self.byte) } }
// Grapheme clusters (`len.graphemes()` and `split.graphemes()`, spec section 9): the rules of Unicode UAX 29 with small
// tables. The marks, the emoji and the Hangul parts are the common ones; a new Unicode mark may be missing.
#[inline] pub fn cg_in(c: u32, table: &[(u32, u32)]) -> bool { table.iter().any(|&(a, b)| c >= a && c <= b) }
pub const CG_EXTEND: &[(u32, u32)] = &[(0x300, 0x36F), (0x483, 0x489), (0x591, 0x5BD), (0x5BF, 0x5BF), (0x5C1, 0x5C2), (0x5C4, 0x5C5), (0x5C7, 0x5C7), (0x610, 0x61A), (0x64B, 0x65F), (0x670, 0x670), (0x6D6, 0x6DC), (0x6DF, 0x6E4), (0x6E7, 0x6E8), (0x6EA, 0x6ED), (0x900, 0x903), (0x93A, 0x93C), (0x93E, 0x94F), (0x951, 0x957), (0x962, 0x963), (0xE31, 0xE31), (0xE34, 0xE3A), (0xE47, 0xE4E), (0x1AB0, 0x1AFF), (0x1DC0, 0x1DFF), (0x200C, 0x200C), (0x20D0, 0x20FF), (0x302A, 0x302F), (0x3099, 0x309A), (0xFE00, 0xFE0F), (0xFE20, 0xFE2F), (0x1F3FB, 0x1F3FF), (0xE0020, 0xE007F), (0xE0100, 0xE01EF)];
pub const CG_PICT: &[(u32, u32)] = &[(0xA9, 0xA9), (0xAE, 0xAE), (0x203C, 0x203C), (0x2049, 0x2049), (0x2122, 0x2122), (0x2139, 0x2139), (0x2194, 0x21AA), (0x231A, 0x23FF), (0x24C2, 0x24C2), (0x25AA, 0x25FE), (0x2600, 0x27BF), (0x2934, 0x2935), (0x2B05, 0x2B55), (0x3030, 0x3030), (0x303D, 0x303D), (0x3297, 0x3299), (0x1F000, 0x1FAFF)];
// 1 leading, 2 vowel, 3 trailing, 4 syllable LV, 5 syllable LVT, 0 not Hangul.
pub fn cg_hangul(c: u32) -> u8 {
    match c {
        0x1100..=0x115F | 0xA960..=0xA97C => 1,
        0x1160..=0x11A7 | 0xD7B0..=0xD7C6 => 2,
        0x11A8..=0x11FF | 0xD7CB..=0xD7FB => 3,
        0xAC00..=0xD7A3 => if (c - 0xAC00) % 28 == 0 { 4 } else { 5 },
        _ => 0,
    }
}
pub fn cgraphemes(text: &str) -> std::vec::IntoIter<&str> {
    let mut pieces: Vec<&str> = Vec::new();
    let mut start = 0usize;
    let mut prev: Option<char> = None;
    let mut regional = 0usize;
    let mut in_pict = false;
    let mut pict_joined = false;
    let control = |x: char| x == '\r' || x == '\n' || (x.is_control());
    for (at, c) in text.char_indices() {
        let cu = c as u32;
        if let Some(p) = prev {
            let pu = p as u32;
            let (a, b) = (cg_hangul(pu), cg_hangul(cu));
            let joined = if p == '\r' && c == '\n' {
                true
            } else if control(p) || control(c) {
                false
            } else if (a == 1 && matches!(b, 1 | 2 | 4 | 5)) || (matches!(a, 2 | 4) && matches!(b, 2 | 3)) || (matches!(a, 3 | 5) && b == 3) {
                true
            } else if cu == 0x200D || cg_in(cu, CG_EXTEND) {
                true
            } else if pict_joined && cg_in(cu, CG_PICT) {
                true
            } else if (0x1F1E6..=0x1F1FF).contains(&pu) && (0x1F1E6..=0x1F1FF).contains(&cu) {
                regional % 2 == 1
            } else {
                false
            };
            if !joined {
                pieces.push(&text[start..at]);
                start = at;
            }
        }
        regional = if (0x1F1E6..=0x1F1FF).contains(&cu) { regional + 1 } else { 0 };
        if cg_in(cu, CG_PICT) {
            in_pict = true;
            pict_joined = false;
        } else if cg_in(cu, CG_EXTEND) {
            pict_joined = false;
        } else if cu == 0x200D {
            pict_joined = in_pict;
        } else {
            in_pict = false;
            pict_joined = false;
        }
        prev = Some(c);
    }
    if prev.is_some() {
        pieces.push(&text[start..]);
    }
    pieces.into_iter()
}
#[inline] pub fn cpos(text: &str, byte: usize) -> CStrPos { CStrPos { byte, text: text.as_ptr() as usize } }
#[inline] pub fn cpos_at(text: &str, pos: CStrPos) -> Option<usize> {
    if pos.text == text.as_ptr() as usize && text.is_char_boundary(pos.byte) { Some(pos.byte) } else { None }
}
#[inline] pub fn cpos_letter(text: &str, n: usize) -> Option<CStrPos> {
    text.char_indices().map(|(at, _)| at).chain(std::iter::once(text.len())).nth(n).map(|at| cpos(text, at))
}
// The methods that change a text (library.md section 5): a position of another text is OutOfRange.
#[inline] pub fn cstr_insert(s: &mut String, at: CStrPos, part: &str) -> Result<(), COutOfRange> {
    let at = cpos_at(s, at).ok_or(COutOfRange)?;
    s.insert_str(at, part);
    Ok(())
}
#[inline] pub fn cstr_remove(s: &mut String, at: CStrPos) -> Result<char, COutOfRange> {
    let at = cpos_at(s, at).ok_or(COutOfRange)?;
    if at >= s.len() { return Err(COutOfRange); }
    Ok(s.remove(at))
}
#[inline] pub fn cstr_truncate(s: &mut String, at: CStrPos) -> Result<(), COutOfRange> {
    let at = cpos_at(s, at).ok_or(COutOfRange)?;
    s.truncate(at);
    Ok(())
}
#[inline] pub fn cstr_bounds(s: &str, range: impl CEnds<CStrPos>) -> Result<(usize, usize), COutOfRange> {
    use std::ops::Bound;
    let (low, high) = range.c_ends();
    let at = |pos: CStrPos| cpos_at(s, pos).ok_or(COutOfRange);
    // The place behind the letter at `pos`.
    let behind = |pos: CStrPos| { let at = at(pos)?; Ok(at + s[at..].chars().next().ok_or(COutOfRange)?.len_utf8()) };
    let end = match high { Bound::Included(pos) => behind(pos)?, Bound::Excluded(pos) => at(pos)?, Bound::Unbounded => s.len() };
    let start = match low {
        Bound::Included(pos) => at(pos)?,
        // Nothing stands between a place and itself.
        Bound::Excluded(pos) if matches!(high, Bound::Excluded(end) if end == pos) => at(pos)?,
        Bound::Excluded(pos) => behind(pos)?,
        Bound::Unbounded => 0,
    };
    if start > end { return Err(COutOfRange); }
    Ok((start, end))
}
/// `&text[a..b]`, where the ends are positions in the text.
#[track_caller]
#[inline] pub fn cstr_part(s: &str, r: impl CEnds<CStrPos>) -> &str {
    match cstr_bounds(s, r) {
        Ok((start, end)) => &s[start..end],
        Err(_) => panic!("this part is not in the text: a position is of another text, or the end stands before the start"),
    }
}
#[inline] pub fn cstr_drain(s: &mut String, range: impl CEnds<CStrPos>) -> Result<String, COutOfRange> {
    let (start, end) = cstr_bounds(s, range)?;
    Ok(s.drain(start..end).collect())
}
#[inline] pub fn cstr_splice(s: &mut String, range: impl CEnds<CStrPos>, new: &str) -> Result<(), COutOfRange> {
    let (start, end) = cstr_bounds(s, range)?;
    s.replace_range(start..end, new);
    Ok(())
}
#[inline] pub fn crepeat<T: Clone>(items: &[T], times: usize) -> Vec<T> {
    let mut out = Vec::with_capacity(items.len().saturating_mul(times));
    for _ in 0..times { out.extend_from_slice(items); }
    out
}
/// `combinations(k)`, `pairs()` and `permutations()` (spec section 9) are C* classes (src/std/combos.cst): this gives the lazy list of their `next`.
#[inline] pub fn clazy<S, T>(mut state: S, next: fn(&mut S) -> Option<T>) -> impl Iterator<Item = T> {
    std::iter::from_fn(move || next(&mut state))
}
/// `unwrap!("why")`: the good value, or a panic with that message at the C* line.
pub trait CExpect<T> {
    fn cexpect(self, why: &str) -> T;
}
impl<T> CExpect<T> for Option<T> {
    #[track_caller]
    #[inline] fn cexpect(self, why: &str) -> T {
        match self { Some(value) => value, None => panic!("{why}") }
    }
}
impl<T, E: CShow> CExpect<T> for Result<T, E> {
    #[track_caller]
    #[inline] fn cexpect(self, why: &str) -> T {
        match self { Ok(value) => value, Err(error) => panic!("{why}: {}", cshow(&error)) }
    }
}
pub trait COpen<T> {
    fn copen(self) -> T;
}
impl<T> COpen<T> for Option<T> {
    #[track_caller]
    #[inline] fn copen(self) -> T {
        match self { Some(value) => value, None => panic!("there is no value, it is None") }
    }
}
impl<T, E: CShow> COpen<T> for Result<T, E> {
    #[track_caller]
    #[inline] fn copen(self) -> T {
        match self { Ok(value) => value, Err(error) => panic!("the result is an error: {}", cshow(&error)) }
    }
}
/// `Unwrap<T>` as a bound: the good value, or nothing. A union of the program with `fn ^` gets an `impl` too.
pub trait CUnwrap<T> {
    fn c_opt(self) -> Option<T>;
}
impl<T> CUnwrap<T> for Option<T> {
    #[inline] fn c_opt(self) -> Option<T> { self }
}
impl<T, E> CUnwrap<T> for Result<T, E> {
    #[inline] fn c_opt(self) -> Option<T> { self.ok() }
}
/// The nothing inside `Ok()` shows as nothing.
impl CShow for () {
    #[inline] fn show(&self, _out: &mut String, _top: bool) {}
}
/// `(,)`: the tuple with no items. Rust's `()` is what a function without a result gives, and that one shows as nothing.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct CEmpty;
impl CShow for CEmpty {
    #[inline] fn show(&self, out: &mut String, _top: bool) { out.push_str("(,)"); }
}
/// Calls a macro once for each length that a tuple may have (`types::TUPLE_MAX`).
macro_rules! ctuples {
    ($m:ident) => {
        $m!(A: 0);
        $m!(A: 0, B: 1);
        $m!(A: 0, B: 1, C: 2);
        $m!(A: 0, B: 1, C: 2, D: 3);
        $m!(A: 0, B: 1, C: 2, D: 3, E: 4);
        $m!(A: 0, B: 1, C: 2, D: 3, E: 4, F: 5);
        $m!(A: 0, B: 1, C: 2, D: 3, E: 4, F: 5, G: 6);
        $m!(A: 0, B: 1, C: 2, D: 3, E: 4, F: 5, G: 6, H: 7);
        $m!(A: 0, B: 1, C: 2, D: 3, E: 4, F: 5, G: 6, H: 7, I: 8);
        $m!(A: 0, B: 1, C: 2, D: 3, E: 4, F: 5, G: 6, H: 7, I: 8, J: 9);
        $m!(A: 0, B: 1, C: 2, D: 3, E: 4, F: 5, G: 6, H: 7, I: 8, J: 9, K: 10);
        $m!(A: 0, B: 1, C: 2, D: 3, E: 4, F: 5, G: 6, H: 7, I: 8, J: 9, K: 10, L: 11);
    };
}
macro_rules! cshow_tuple {
    ($($n:ident : $i:tt),+) => {
        impl<$($n: CShow),+> CShow for ($($n,)+) {
            #[inline] fn show(&self, out: &mut String, _top: bool) {
                out.push('(');
                let mut count = 0;
                $( if count > 0 { out.push_str(", "); } count += 1; self.$i.show(out, false); )+
                if count == 1 { out.push(','); }
                out.push(')');
            }
        }
    };
}
ctuples!(cshow_tuple);
impl<T: CShow> CShow for [T] {
    #[inline] fn show(&self, out: &mut String, _top: bool) {
        out.push('[');
        for (index, item) in self.iter().enumerate() {
            if index > 0 { out.push_str(", "); }
            item.show(out, false);
        }
        out.push(']');
    }
}
impl<T: CShow, const N: usize> CShow for [T; N] {
    #[inline] fn show(&self, out: &mut String, top: bool) { self[..].show(out, top); }
}
impl<T: CShow> CShow for Vec<T> {
    #[inline] fn show(&self, out: &mut String, top: bool) { self[..].show(out, top); }
}
pub trait CList<T> {
    fn cget_wrapping(&self, i: i128) -> Option<&T>;
    fn cget_capped(&self, i: i128) -> Option<&T>;
    fn cget<I: TryInto<usize>>(&self, i: I) -> Option<&T>;
    fn cget_mut<I: TryInto<usize>>(&mut self, i: I) -> Option<&mut T>;
}
impl<T> CList<T> for [T] {
    #[inline] fn cget_wrapping(&self, i: i128) -> Option<&T> {
        if self.is_empty() { None } else { self.get(i.rem_euclid(self.len() as i128) as usize) }
    }
    #[inline] fn cget_capped(&self, i: i128) -> Option<&T> {
        if self.is_empty() { None } else { self.get(i.clamp(0, self.len() as i128 - 1) as usize) }
    }
    #[inline] fn cget<I: TryInto<usize>>(&self, i: I) -> Option<&T> {
        match i.try_into() { Ok(i) => self.get(i), Err(_) => None }
    }
    #[inline] fn cget_mut<I: TryInto<usize>>(&mut self, i: I) -> Option<&mut T> {
        match i.try_into() { Ok(i) => self.get_mut(i), Err(_) => None }
    }
}
pub trait CVec<T> {
    fn cremove<I: TryInto<usize>>(&mut self, i: I) -> Option<T>;
}
impl<T> CVec<T> for Vec<T> {
    #[inline] fn cremove<I: TryInto<usize>>(&mut self, i: I) -> Option<T> {
        match i.try_into() { Ok(i) if i < self.len() => Some(self.remove(i)), _ => None }
    }
}
impl<K: CShow, V: CShow> CShow for std::collections::HashMap<K, V> {
    #[inline] fn show(&self, out: &mut String, _top: bool) {
        out.push('{');
        for (index, (key, value)) in self.iter().enumerate() {
            if index > 0 { out.push_str(", "); }
            key.show(out, false);
            out.push_str(": ");
            value.show(out, false);
        }
        out.push('}');
    }
}
/// A fixed map (section 9): exactly the keys that are written, in that order, with no heap.
#[derive(Clone, Debug)]
pub struct CFixed<K, V, const N: usize>(pub [(K, V); N]);
/// What every fixed map can do. `&FixedMap<K, V>` is an `&dyn CFixedMap<K, V>`, so it takes any size.
pub trait CFixedMap<K, V> {
    fn cpairs(&self) -> &[(K, V)];
    fn cpairs_mut(&mut self) -> &mut [(K, V)];
    fn len(&self) -> usize { self.cpairs().len() }
    fn is_empty(&self) -> bool { self.cpairs().is_empty() }
    // `is` says which key it is, so a key that ends sooner than the ones of the map can be looked for.
    fn cfget<'a>(&'a self, is: &dyn Fn(&K) -> bool) -> Option<&'a V> where K: 'a {
        self.cpairs().iter().find(|(k, _)| is(k)).map(|(_, v)| v)
    }
    fn cfget_mut<'a>(&'a mut self, is: &dyn Fn(&K) -> bool) -> Option<&'a mut V> where K: 'a {
        self.cpairs_mut().iter_mut().find(|(k, _)| is(k)).map(|(_, v)| v)
    }
    fn cfhas(&self, is: &dyn Fn(&K) -> bool) -> bool { self.cfget(is).is_some() }
    #[track_caller]
    fn cfat<'a>(&'a self, key: &K) -> &'a V where K: PartialEq + 'a, V: 'a {
        match self.cfget(&|k| k == key) { Some(value) => value, None => panic!("the key is not in the FixedMap") }
    }
    #[track_caller]
    fn cfat_mut<'a>(&'a mut self, key: &K) -> &'a mut V where K: PartialEq + 'a, V: 'a {
        match self.cfget_mut(&|k| k == key) { Some(value) => value, None => panic!("the key is not in the FixedMap") }
    }
}
impl<K, V, const N: usize> CFixedMap<K, V> for CFixed<K, V, N> {
    #[inline] fn cpairs(&self) -> &[(K, V)] { &self.0 }
    #[inline] fn cpairs_mut(&mut self) -> &mut [(K, V)] { &mut self.0 }
}
#[inline] pub fn cshow_pairs<K: CShow, V: CShow>(pairs: &[(K, V)], out: &mut String) {
    out.push('{');
    for (index, (key, value)) in pairs.iter().enumerate() {
        if index > 0 { out.push_str(", "); }
        key.show(out, false);
        out.push_str(": ");
        value.show(out, false);
    }
    out.push('}');
}
impl<K: CShow, V: CShow, const N: usize> CShow for CFixed<K, V, N> {
    #[inline] fn show(&self, out: &mut String, _top: bool) { cshow_pairs(&self.0, out); }
}
impl<K: CShow, V: CShow> CShow for dyn CFixedMap<K, V> + '_ {
    #[inline] fn show(&self, out: &mut String, _top: bool) { cshow_pairs(self.cpairs(), out); }
}
impl<T: CShow> CShow for std::collections::HashSet<T> {
    #[inline] fn show(&self, out: &mut String, _top: bool) {
        out.push('{');
        for (index, item) in self.iter().enumerate() {
            if index > 0 { out.push_str(", "); }
            item.show(out, false);
        }
        out.push('}');
    }
}
impl<K: CShow, V: CShow> CShow for std::collections::BTreeMap<K, V> {
    #[inline] fn show(&self, out: &mut String, _top: bool) {
        out.push('{');
        for (index, (key, value)) in self.iter().enumerate() {
            if index > 0 { out.push_str(", "); }
            key.show(out, false);
            out.push_str(": ");
            value.show(out, false);
        }
        out.push('}');
    }
}
impl<T: CShow> CShow for std::collections::BTreeSet<T> {
    #[inline] fn show(&self, out: &mut String, _top: bool) {
        out.push('{');
        for (index, item) in self.iter().enumerate() {
            if index > 0 { out.push_str(", "); }
            item.show(out, false);
        }
        out.push('}');
    }
}
// `Range<T>` (spec issue 95): `a..b` or `a..=b` kept as a value. It runs as a lazy list of its numbers. `after`: `a<..b`, where the
// start is out.
#[derive(Clone, Copy)]
pub struct CRange<T> { pub start: T, pub end: T, pub inclusive: bool, pub after: bool }
macro_rules! crange_impl {
    ($($t:ty),*) => {$(
        impl CRange<$t> {
            /// The same numbers, as a range that has its start. It may be empty.
            #[inline] fn from_start(self) -> Self {
                if !self.after { return self; }
                match self.start.c_next() {
                    Some(start) if self.start < self.end => CRange { start, after: false, ..self },
                    _ => CRange { inclusive: false, after: false, ..self },
                }
            }
            #[inline] pub fn c_iter(self) -> impl DoubleEndedIterator<Item = $t> + Clone {
                let this = self.from_start();
                (this.start..this.end).chain((this.inclusive && this.start <= this.end).then_some(this.end))
            }
            #[inline] pub fn places(self) -> CAt<impl FnMut(i128) -> $t> { let this = self.from_start(); cat_range(this.start as i128, this.end as i128 + this.inclusive as i128, |i| i as $t) }
        }
        /// A range that is kept in a `mut` place: what is taken moves its ends.
        impl Iterator for CRange<$t> {
            type Item = $t;
            #[inline] fn next(&mut self) -> Option<$t> {
                *self = self.from_start();
                let mut open = self.start..self.end;
                let item = open.next();
                self.start = open.start;
                if item.is_none() && self.inclusive && self.start == self.end { self.inclusive = false; return Some(self.end); }
                item
            }
            #[inline] fn nth(&mut self, n: usize) -> Option<$t> {
                *self = self.from_start();
                let mut open = self.start..self.end;
                let before = open.size_hint().0;
                let item = open.nth(n);
                self.start = open.start;
                if item.is_some() { return item; }
                let last = self.inclusive && self.start == self.end;
                self.inclusive = false;
                if last && n == before { Some(self.end) } else { None }
            }
            #[inline] fn size_hint(&self) -> (usize, Option<usize>) { self.c_iter().size_hint() }
        }
        impl DoubleEndedIterator for CRange<$t> {
            #[inline] fn next_back(&mut self) -> Option<$t> {
                *self = self.from_start();
                if self.inclusive && self.start <= self.end { self.inclusive = false; return Some(self.end); }
                let mut open = self.start..self.end;
                let item = open.next_back();
                self.end = open.end;
                item
            }
        }
    )*}
}
crange_impl!(i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, u128, usize);
impl<T: CShow> CShow for CRange<T> {
    #[inline] fn show(&self, out: &mut String, _top: bool) {
        self.start.show(out, false);
        if self.after { out.push('<'); }
        out.push_str(if self.inclusive { "..=" } else { ".." });
        self.end.show(out, false);
    }
}
// `RangeFrom<T>`, `RangeTo<T>` and `RangeFull` (spec issue 95), and a kept range as a part of a list.
#[derive(Clone, Copy)]
pub struct CRangeFrom<T> { pub start: T, pub over: bool, pub after: bool }
#[derive(Clone, Copy)]
pub struct CRangeTo<T> { pub end: T, pub inclusive: bool }
#[derive(Clone, Copy)]
pub struct CRangeFull;
/// The numbers from this one up. They end at the biggest number of the type, as there is no next one.
#[inline] pub fn cup<T: CTop>(start: T) -> std::ops::RangeInclusive<T> { start..=T::TOP }
/// `c_next`: the next one up, and `None` for the biggest.
pub trait CTop: Sized { const TOP: Self; fn c_next(self) -> Option<Self>; }
impl CTop for char { const TOP: char = char::MAX; #[inline] fn c_next(self) -> Option<char> { (self..=char::MAX).nth(1) } }
/// `a<..b`, `a<..=b` and `a<..`: Rust has no sign for a range that leaves out its start.
#[inline] pub fn cafter<T: CTop + Copy + PartialOrd>(start: T, end: T) -> std::ops::Range<T> {
    match start.c_next() { Some(next) if start < end => next..end, _ => end..end }
}
#[inline] pub fn cafter_to<T: CTop + Copy>(start: T, end: T) -> std::ops::RangeInclusive<T> where std::ops::RangeInclusive<T>: Iterator {
    match start.c_next() {
        Some(next) => next..=end,
        // Nothing comes after the biggest one: a range of one item that is taken already.
        None => { let mut used = start..=start; used.next(); used }
    }
}
#[inline] pub fn cafter_up<T: CTop + Copy>(start: T) -> std::ops::RangeInclusive<T> where std::ops::RangeInclusive<T>: Iterator { cafter_to(start, T::TOP) }
/// The same as places in a list. `v[2<..2]` is empty, as `v[2..2]` is. A place that is too big stays too big.
#[inline] pub fn cafter_part(start: usize, end: usize, inclusive: bool) -> std::ops::Range<usize> {
    let from = if start == end && !inclusive { start } else { start.saturating_add(1) };
    from..(if inclusive { end.saturating_add(1) } else { end })
}
#[inline] pub fn cafter_rest(start: usize) -> std::ops::RangeFrom<usize> { start.saturating_add(1).. }
macro_rules! crange_from_impl {
    ($($t:ty),*) => {$(
        impl CTop for $t { const TOP: $t = <$t>::MAX; #[inline] fn c_next(self) -> Option<$t> { self.checked_add(1) } }
        impl CRangeFrom<$t> {
            /// The same numbers, as a range that has its start. It may be over.
            #[inline] fn from_start(self) -> Self {
                if !self.after { return self; }
                match self.start.c_next() {
                    Some(start) => CRangeFrom { start, after: false, ..self },
                    None => CRangeFrom { over: true, after: false, ..self },
                }
            }
            #[inline] pub fn c_iter(self) -> impl Iterator<Item = $t> + Clone { let this = self.from_start(); cup(this.start).take(if this.over { 0 } else { usize::MAX }) }
        }
        impl Iterator for CRangeFrom<$t> {
            type Item = $t;
            #[inline] fn next(&mut self) -> Option<$t> { self.nth(0) }
            #[inline] fn nth(&mut self, n: usize) -> Option<$t> {
                *self = self.from_start();
                if self.over { return None; }
                let item = cup(self.start).nth(n);
                match item.and_then(|at| at.checked_add(1)) { Some(at) => self.start = at, None => self.over = true }
                item
            }
            #[inline] fn size_hint(&self) -> (usize, Option<usize>) { self.c_iter().size_hint() }
        }
    )*}
}
crange_from_impl!(i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, u128, usize);
impl<T: CShow> CShow for CRangeFrom<T> {
    #[inline] fn show(&self, out: &mut String, _top: bool) { self.start.show(out, false); out.push_str(if self.after { "<.." } else { ".." }); }
}
impl<T: CShow> CShow for CRangeTo<T> {
    #[inline] fn show(&self, out: &mut String, _top: bool) { out.push_str(if self.inclusive { "..=" } else { ".." }); self.end.show(out, false); }
}
impl CShow for CRangeFull {
    #[inline] fn show(&self, out: &mut String, _top: bool) { out.push_str(".."); }
}
/// `Span<T>`: the two ends of a range, each in it, out of it, or not there.
pub trait CEnds<T> { fn c_ends(self) -> (std::ops::Bound<T>, std::ops::Bound<T>); }
#[inline] fn clow_end<T>(start: T, after: bool) -> std::ops::Bound<T> { if after { std::ops::Bound::Excluded(start) } else { std::ops::Bound::Included(start) } }
#[inline] fn chigh_end<T>(end: T, inclusive: bool) -> std::ops::Bound<T> { if inclusive { std::ops::Bound::Included(end) } else { std::ops::Bound::Excluded(end) } }
impl<T> CEnds<T> for CRange<T> { #[inline] fn c_ends(self) -> (std::ops::Bound<T>, std::ops::Bound<T>) { (clow_end(self.start, self.after), chigh_end(self.end, self.inclusive)) } }
impl<T> CEnds<T> for CRangeFrom<T> { #[inline] fn c_ends(self) -> (std::ops::Bound<T>, std::ops::Bound<T>) { (clow_end(self.start, self.after), std::ops::Bound::Unbounded) } }
impl<T> CEnds<T> for CRangeTo<T> { #[inline] fn c_ends(self) -> (std::ops::Bound<T>, std::ops::Bound<T>) { (std::ops::Bound::Unbounded, chigh_end(self.end, self.inclusive)) } }
impl<T> CEnds<T> for CRangeFull { #[inline] fn c_ends(self) -> (std::ops::Bound<T>, std::ops::Bound<T>) { (std::ops::Bound::Unbounded, std::ops::Bound::Unbounded) } }
/// The places that a range names in a list with `len` items. They may be outside it.
#[inline] pub fn cspan(range: impl CEnds<usize>, len: usize) -> std::ops::Range<usize> {
    use std::ops::Bound;
    let (low, high) = range.c_ends();
    let (end, inclusive) = match high { Bound::Included(end) => (end, true), Bound::Excluded(end) => (end, false), Bound::Unbounded => (len, false) };
    let after = |start| if matches!(high, Bound::Unbounded) { cafter_rest(start).start..len } else { cafter_part(start, end, inclusive) };
    match low {
        Bound::Excluded(start) => after(start),
        Bound::Included(start) => start..(if inclusive { end.saturating_add(1) } else { end }),
        Bound::Unbounded => 0..(if inclusive { end.saturating_add(1) } else { end }),
    }
}
/// `&arr[r]` for a range that is kept: the list is worked out once.
#[track_caller]
#[inline] pub fn cpart<T>(items: &[T], r: impl CEnds<usize>) -> &[T] { &items[cspan(r, items.len())] }
/// `&mut arr[r]` for a range that is kept: the length is read before the list is borrowed to change it.
#[track_caller]
#[inline] pub fn cpart_mut<T>(items: &mut [T], r: impl CEnds<usize>) -> &mut [T] { let len = items.len(); &mut items[cspan(r, len)] }
/// `&ascii`: text of one byte per letter. A letter is a `char`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CARef<'a>(pub &'a [u8]);
impl<'a> CARef<'a> {
    /// Itself, so that `x.r()` lends an ascii text, whether `x` is a `CARef` or a `&CAscii`.
    #[inline] pub fn r(self) -> CARef<'a> { self }
    #[inline] pub fn len(self) -> usize { self.0.len() }
    #[inline] pub fn is_empty(self) -> bool { self.0.is_empty() }
    #[track_caller]
    #[inline] pub fn at(self, i: i128) -> char {
        match usize::try_from(i).ok().and_then(|i| self.0.get(i)) {
            Some(byte) => *byte as char,
            None => panic!("index out of bounds: the len is {} but the index is {}", self.0.len(), i),
        }
    }
    #[inline] pub fn letters(self) -> impl DoubleEndedIterator<Item = char> + ExactSizeIterator + 'a { self.0.iter().map(|byte| *byte as char) }
    /// The same text as `&str`. Ascii text is always valid UTF-8, so this never fails.
    #[inline] pub fn s(self) -> &'a str { std::str::from_utf8(self.0).unwrap_or("") }
}
/// Text that is known to be ascii, as `&ascii`.
#[inline] pub fn ca(text: &str) -> CARef<'_> { CARef(text.as_bytes()) }
/// New text that is known to be ascii, as `ascii`.
#[inline] pub fn cown(text: String) -> CAscii { CAscii(text.into_bytes()) }
/// `to.ascii()`: `None` when a letter is not ascii.
#[inline] pub fn cto_ascii(text: &str) -> Option<CAscii> {
    if text.is_ascii() { Some(CAscii(text.as_bytes().to_vec())) } else { None }
}
/// `to.ascii.or_replace(r)`: each letter that is not ascii becomes the ascii letters of `r`.
#[inline] pub fn cto_ascii_replace(text: &str, r: &str) -> CAscii {
    let mut out = String::new();
    for c in text.chars() {
        if c.is_ascii() { out.push(c); } else { out.extend(r.chars().filter(|c| c.is_ascii())); }
    }
    CAscii(out.into_bytes())
}
impl std::fmt::Display for CARef<'_> {
    #[inline] fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.pad(self.s()) }
}
impl CShow for CARef<'_> {
    #[inline] fn show(&self, out: &mut String, top: bool) { self.to_string().show(out, top); }
}
/// `ascii`: owned text of one byte per letter.
#[derive(Clone, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CAscii(pub Vec<u8>);
/// The text of a `str`, an `&str` or an `&&str`, for text patterns.
#[inline] pub fn cs<T: AsRef<str> + ?Sized>(text: &T) -> &str { text.as_ref() }
/// An f-string pattern (section 7): the fixed texts are `texts`, with a part between each two.
/// A part takes as little as possible up to the next fixed text, and the last one takes the rest.
#[inline] pub fn cfmatch<'a>(text: &'a str, texts: &[&str]) -> Option<Vec<&'a str>> {
    let mut rest = text.strip_prefix(texts[0])?;
    let mut parts = Vec::new();
    let last = texts.len() - 1;
    for (index, fixed) in texts.iter().enumerate().skip(1) {
        if index == last {
            let part = rest.strip_suffix(*fixed)?;
            parts.push(part);
            return Some(parts);
        }
        let at = rest.find(*fixed)?;
        parts.push(&rest[..at]);
        rest = &rest[at + fixed.len()..];
    }
    if rest.is_empty() { Some(parts) } else { None }
}
impl CAscii {
    #[inline] pub fn r(&self) -> CARef<'_> { CARef(&self.0) }
    #[inline] pub fn len(&self) -> usize { self.0.len() }
    #[inline] pub fn is_empty(&self) -> bool { self.0.is_empty() }
    #[track_caller]
    #[inline] pub fn at(&self, i: i128) -> char { self.r().at(i) }
    #[track_caller]
    #[inline] pub fn put(&mut self, i: i128, letter: char) {
        let len = self.0.len();
        match usize::try_from(i).ok().and_then(|i| self.0.get_mut(i)) {
            Some(byte) => *byte = letter as u8,
            None => panic!("index out of bounds: the len is {len} but the index is {i}"),
        }
    }
    #[inline] pub fn letters(&self) -> impl DoubleEndedIterator<Item = char> + ExactSizeIterator + '_ { self.r().letters() }
    #[inline] pub fn s(&self) -> &str { self.r().s() }
}
impl std::fmt::Display for CAscii {
    #[inline] fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { self.r().fmt(f) }
}
impl CShow for CAscii {
    #[inline] fn show(&self, out: &mut String, top: bool) { self.r().show(out, top); }
}
/// `Comparable`: the order of `cmp` and `sort()`. It is what `<` says, and `NaN` is the biggest and equal to itself, also in a part of
/// a tuple, a list or a class.
pub trait COrd: PartialOrd {
    /// Is this surely an order? A `<` that the program writes may make no sense, and Rust's sort may panic then.
    const SURE: bool;
    fn c_ord(&self, other: &Self) -> std::cmp::Ordering;
}
macro_rules! cord_whole { ($($t:ty),*) => {$( impl COrd for $t { const SURE: bool = true; #[inline] fn c_ord(&self, other: &Self) -> std::cmp::Ordering { self.cmp(other) } } )*}; }
cord_whole!(i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, u128, usize, bool, char, str, String, (), std::cmp::Ordering, CStrPos, CAscii, CARef<'_>);
macro_rules! cord_float { ($($t:ty),*) => {$( impl COrd for $t {
    const SURE: bool = true;
    #[inline]
    fn c_ord(&self, other: &Self) -> std::cmp::Ordering { self.partial_cmp(other).unwrap_or_else(|| self.is_nan().cmp(&other.is_nan())) }
} )*}; }
cord_float!(f32, f64);
macro_rules! cord_inner { ($($t:ty),*) => {$( impl<T: COrd + ?Sized> COrd for $t { const SURE: bool = T::SURE; #[inline] fn c_ord(&self, other: &Self) -> std::cmp::Ordering { T::c_ord(self, other) } } )*}; }
cord_inner!(&T, &mut T, Box<T>);
impl<T: COrd> COrd for [T] {
    const SURE: bool = T::SURE;
    #[inline] fn c_ord(&self, other: &Self) -> std::cmp::Ordering {
        for (a, b) in self.iter().zip(other) {
            let order = a.c_ord(b);
            if order.is_ne() { return order; }
        }
        self.len().cmp(&other.len())
    }
}
impl<T: COrd> COrd for Vec<T> { const SURE: bool = T::SURE; fn c_ord(&self, other: &Self) -> std::cmp::Ordering { self[..].c_ord(&other[..]) } }
impl<T: COrd, const N: usize> COrd for [T; N] { const SURE: bool = T::SURE; fn c_ord(&self, other: &Self) -> std::cmp::Ordering { self[..].c_ord(&other[..]) } }
impl<T: COrd> COrd for Option<T> {
    const SURE: bool = T::SURE;
    #[inline] fn c_ord(&self, other: &Self) -> std::cmp::Ordering {
        match (self, other) { (Some(a), Some(b)) => a.c_ord(b), _ => self.is_some().cmp(&other.is_some()) }
    }
}
impl<T: COrd, E: COrd> COrd for Result<T, E> {
    const SURE: bool = T::SURE && E::SURE;
    #[inline] fn c_ord(&self, other: &Self) -> std::cmp::Ordering {
        match (self, other) { (Ok(a), Ok(b)) => a.c_ord(b), (Err(a), Err(b)) => a.c_ord(b), _ => self.is_err().cmp(&other.is_err()) }
    }
}
macro_rules! cord_tuple { ($($t:ident $n:tt),*) => {
    impl<$($t: COrd),*> COrd for ($($t,)*) {
        const SURE: bool = $( $t::SURE && )* true;
        #[inline] fn c_ord(&self, other: &Self) -> std::cmp::Ordering {
            $( let order = self.$n.c_ord(&other.$n); if order.is_ne() { return order; } )*
            std::cmp::Ordering::Equal
        }
    }
}; }
cord_tuple!(A 0);
cord_tuple!(A 0, B 1);
cord_tuple!(A 0, B 1, C 2);
cord_tuple!(A 0, B 1, C 2, D 3);
cord_tuple!(A 0, B 1, C 2, D 3, E 4);
cord_tuple!(A 0, B 1, C 2, D 3, E 4, F 5);
cord_tuple!(A 0, B 1, C 2, D 3, E 4, F 5, G 6);
cord_tuple!(A 0, B 1, C 2, D 3, E 4, F 5, G 6, H 7);
cord_tuple!(A 0, B 1, C 2, D 3, E 4, F 5, G 6, H 7, I 8);
cord_tuple!(A 0, B 1, C 2, D 3, E 4, F 5, G 6, H 7, I 8, J 9);
cord_tuple!(A 0, B 1, C 2, D 3, E 4, F 5, G 6, H 7, I 8, J 9, K 10);
cord_tuple!(A 0, B 1, C 2, D 3, E 4, F 5, G 6, H 7, I 8, J 9, K 10, L 11);
#[inline] pub fn c_order<T: COrd + ?Sized>(a: &T, b: &T) -> std::cmp::Ordering { a.c_ord(b) }
#[inline] pub fn c_before<T: COrd>(a: &T, b: &T) -> bool { c_order(a, b).is_lt() }
/// `sort()`: Rust's sort, with the order of `c_order`. With an item that is not equal to itself (a `NaN` inside), that
/// order may make no sense for Rust's sort, so our own sort does it. The same goes for a `<` of the program: a sort never panics.
#[inline] pub fn c_sort<T: COrd>(items: &mut [T]) {
    #[allow(clippy::eq_op)]
    if !T::SURE || items.iter().any(|item| item != item) { items.csort_by(c_before) } else { items.sort_by(c_order) }
}
/// `sort.nth(k)`: item `k` in its place, with the smaller ones before it.
#[inline] pub fn c_nth<T: COrd>(items: &mut [T], k: usize) {
    if k >= items.len() { return; }
    #[allow(clippy::eq_op)]
    if !T::SURE || items.iter().any(|item| item != item) { items.csort_by(c_before) } else { items.select_nth_unstable_by(k, c_order); }
}
/// The sort for lists with an item that has no place in the order (`c_sort`): a stable merge sort. It never panics and never loses an item,
/// even when `first` gives an order that makes no sense.
pub trait CSortBy<T> {
    fn csort_by<F: FnMut(&T, &T) -> bool>(&mut self, first: F);
}
impl<T> CSortBy<T> for [T] {
    #[inline] fn csort_by<F: FnMut(&T, &T) -> bool>(&mut self, mut first: F) {
        let n = self.len();
        let mut order: Vec<usize> = (0..n).collect();
        let mut next = order.clone();
        let mut width = 1;
        while width < n {
            let mut start = 0;
            while start < n {
                let middle = (start + width).min(n);
                let end = (start + 2 * width).min(n);
                let (mut i, mut j) = (start, middle);
                for k in start..end {
                    let right = i >= middle
                        || (j < end && first(&self[order[j]], &self[order[i]]) && !first(&self[order[i]], &self[order[j]]));
                    if right { next[k] = order[j]; j += 1; } else { next[k] = order[i]; i += 1; }
                }
                start = end;
            }
            std::mem::swap(&mut order, &mut next);
            width *= 2;
        }
        // Put the items where `order` says, by following each cycle of the order.
        let mut done = vec![false; n];
        for start in 0..n {
            if done[start] { continue; }
            let mut k = start;
            loop {
                done[k] = true;
                let from = order[k];
                if from == start { break; }
                self.swap(k, from);
                k = from;
            }
        }
    }
}
/// `sum()`: `+` for every item. An overflow does what it does there, and shows the C* line.
pub trait CAdd: Copy {
    fn czero() -> Self;
    fn cadd(self, other: Self) -> Self;
    fn cone() -> Self;
    fn cmul(self, other: Self) -> Self;
}
macro_rules! cadd_int {
    ($($t:ty),*) => {$(
        impl CAdd for $t {
            #[inline] fn czero() -> Self { 0 }
            #[track_caller]
            #[inline] fn cadd(self, other: Self) -> Self {
                self + other
            }
            #[inline] fn cone() -> Self { 1 }
            #[track_caller]
            #[inline] fn cmul(self, other: Self) -> Self {
                self * other
            }
        }
    )*};
}
cadd_int!(i8, i16, i32, i64, isize, u8, u16, u32, u64, usize);
impl CAdd for f32 { fn czero() -> Self { 0.0 } fn cadd(self, other: Self) -> Self { self + other } fn cone() -> Self { 1.0 } fn cmul(self, other: Self) -> Self { self * other } }
impl CAdd for f64 { fn czero() -> Self { 0.0 } fn cadd(self, other: Self) -> Self { self + other } fn cone() -> Self { 1.0 } fn cmul(self, other: Self) -> Self { self * other } }
/// `product()`: `*` for every item, as `sum()`.
#[track_caller]
#[inline] pub fn cproduct<T: CAdd, I: Iterator<Item = T>>(items: I) -> T {
    let mut total = T::cone();
    for item in items { total = total.cmul(item); }
    total
}
#[track_caller]
#[inline] pub fn csum<T: CAdd, I: Iterator<Item = T>>(items: I) -> T {
    let mut total = T::czero();
    for item in items { total = total.cadd(item); }
    total
}
/// Binary search (section 9). `partition_point` never panics, also when the answers are in the wrong order.
#[inline] pub fn cside<T>(before: &mut impl FnMut(&T, &T) -> bool, a: &T, b: &T) -> std::cmp::Ordering {
    if before(a, b) { std::cmp::Ordering::Less } else if before(b, a) { std::cmp::Ordering::Greater } else { std::cmp::Ordering::Equal }
}
#[inline] pub fn cmin_by<T>(items: impl Iterator<Item = T>, mut before: impl FnMut(&T, &T) -> bool) -> Option<T> { items.min_by(|a, b| cside(&mut before, a, b)) }
#[inline] pub fn cmax_by<T>(items: impl Iterator<Item = T>, mut before: impl FnMut(&T, &T) -> bool) -> Option<T> { items.max_by(|a, b| cside(&mut before, a, b)) }
/// The key of each item is worked out once, as in Rust.
#[inline] pub fn cmin_key<T, K: COrd>(items: impl Iterator<Item = T>, mut key: impl FnMut(&T) -> K) -> Option<T> {
    items.map(|item| (key(&item), item)).min_by(|a, b| c_order(&a.0, &b.0)).map(|pair| pair.1)
}
#[inline] pub fn cmax_key<T, K: COrd>(items: impl Iterator<Item = T>, mut key: impl FnMut(&T) -> K) -> Option<T> {
    items.map(|item| (key(&item), item)).max_by(|a, b| c_order(&a.0, &b.0)).map(|pair| pair.1)
}
/// `group.by_key`: the key looks at the item, which then goes into its group.
#[inline] pub fn cgroup<T, K: std::hash::Hash + Eq, V>(items: impl Iterator<Item = T>, mut key: impl FnMut(&T) -> K, own: impl Fn(T) -> V) -> std::collections::HashMap<K, Vec<V>> {
    let mut groups = std::collections::HashMap::new();
    for item in items { groups.entry(key(&item)).or_insert_with(Vec::new).push(own(item)); }
    groups
}
#[inline] pub fn csorted_by<T>(items: impl Iterator<Item = T>, mut before: impl FnMut(&T, &T) -> bool) -> bool { items.is_sorted_by(|a, b| !(before(b, a) && !before(a, b))) }
#[inline] pub fn corder_of<T: COrd>(a: impl Iterator<Item = T>, b: impl Iterator<Item = T>) -> std::cmp::Ordering {
    let (mut a, mut b) = (a, b);
    loop {
        match (a.next(), b.next()) {
            (None, None) => return std::cmp::Ordering::Equal,
            (None, _) => return std::cmp::Ordering::Less,
            (_, None) => return std::cmp::Ordering::Greater,
            (Some(x), Some(y)) => { let order = c_order(&x, &y); if order.is_ne() { return order; } }
        }
    }
}
/// The last item that fits, of a loop that cannot be walked from the back: it is collected first, and the search stops at
/// the first match from the end.
#[inline] pub fn clast<T>(items: impl Iterator<Item = T>, mut fits: impl FnMut(&T) -> bool) -> Option<T> { items.collect::<Vec<T>>().into_iter().rfind(|item| fits(item)) }
#[inline] pub fn clast_index<T>(items: impl Iterator<Item = T>, fits: impl FnMut(T) -> bool) -> Option<usize> { items.collect::<Vec<T>>().into_iter().rposition(fits) }
#[inline] pub fn csplit<T>(items: impl Iterator<Item = T>, fits: impl FnMut(&T) -> bool) -> (Vec<T>, Vec<T>) { items.partition::<Vec<T>, _>(fits) }
/// `v.has?(x)` and `v.has?(&x)`: an item, a borrow of one, or a text for a `str`.
pub trait CSought<T> { fn within(&self, items: &[T]) -> bool; }
impl<T: PartialEq> CSought<T> for T { fn within(&self, items: &[T]) -> bool { items.contains(self) } }
impl<T: PartialEq> CSought<T> for &T { fn within(&self, items: &[T]) -> bool { items.contains(self) } }
impl CSought<CAscii> for CARef<'_> { fn within(&self, items: &[CAscii]) -> bool { items.iter().any(|item| item.r() == *self) } }
impl CSought<String> for &str { fn within(&self, items: &[String]) -> bool { items.iter().any(|item| item == self) } }
#[inline] pub fn cbin_first<T>(items: &[T], mut yes: impl FnMut(&T) -> bool) -> Option<&T> {
    let at = items.partition_point(|item| !yes(item));
    items.get(at)
}
#[inline] pub fn cbin_last<T>(items: &[T], mut yes: impl FnMut(&T) -> bool) -> Option<&T> {
    let at = items.partition_point(|item| yes(item));
    if at == 0 { None } else { items.get(at - 1) }
}
#[inline] pub fn cbin_split<T>(items: &[T], mut yes: impl FnMut(&T) -> bool) -> usize {
    items.partition_point(|item| !yes(item))
}
/// How many items a loop has. More than a `usize` can hold is counted as the biggest `usize`.
#[inline] pub fn ccount_all(items: impl Iterator) -> usize { if items.size_hint() == (usize::MAX, None) { usize::MAX } else { items.count() } }
/// How many numbers that is. More than a `usize` holds is an overflow, as in a sum.
#[track_caller]
#[inline] pub fn ccount(count: i128) -> usize { if count > 0 { (count - 1) as usize + 1 } else { 0 } }
/// The items at the positions `0..size`, worked out when they are asked for: `find.binary` on a range, a list, and what `map`,
/// `step`, `take` and `skip` make of them.
pub struct CAt<F> { pub size: i128, pub at: F }
#[inline] pub fn cat_range<T>(low: i128, high: i128, make: impl Fn(i128) -> T) -> CAt<impl FnMut(i128) -> T> { CAt { size: high - low, at: move |i| make(low + i) } }
#[inline] pub fn cat_list<'a, T>(items: &'a [T]) -> CAt<impl FnMut(i128) -> &'a T> { CAt { size: items.len() as i128, at: move |i| &items[i as usize] } }
/// Items that can be given away only once. Nothing asks twice for one position.
#[inline] pub fn cat_own<T>(items: impl Iterator<Item = T>) -> CAt<impl FnMut(i128) -> T> {
    let mut items: Vec<Option<T>> = items.map(Some).collect();
    CAt { size: items.len() as i128, at: move |i| items[i as usize].take().expect("an item is taken once") }
}
impl<T, F: FnMut(i128) -> T> CAt<F> {
    #[inline] pub fn turned(self) -> CAt<impl FnMut(i128) -> T> { let (last, mut at) = (self.size - 1, self.at); CAt { size: self.size, at: move |i| at(last - i) } }
    #[inline] pub fn map<U>(self, mut f: impl FnMut(T) -> U) -> CAt<impl FnMut(i128) -> U> { let mut at = self.at; CAt { size: self.size, at: move |i| f(at(i)) } }
    #[inline] pub fn step(self, n: usize) -> CAt<impl FnMut(i128) -> T> {
        let (n, mut at) = (n as i128, self.at);
        CAt { size: if n == 0 { 0 } else { (self.size.max(0) + n - 1) / n }, at: move |i| at(i * n) }
    }
    #[inline] pub fn take(self, n: usize) -> CAt<F> { CAt { size: self.size.min(n as i128), at: self.at } }
    #[inline] pub fn skip(self, n: usize) -> CAt<impl FnMut(i128) -> T> { let mut at = self.at; CAt { size: self.size - n as i128, at: move |i| at(i + n as i128) } }
    /// The place where no turns into yes, and the last item that was asked with this answer.
    #[inline] pub fn turn(mut self, keep: bool, mut yes: impl FnMut(&T) -> bool) -> (i128, Option<T>) {
        let (mut low, mut high, mut kept) = (0, self.size.max(0), None);
        while low < high {
            let middle = low + (high - low) / 2;
            let item = (self.at)(middle);
            let answer = yes(&item);
            if answer { high = middle; } else { low = middle + 1; }
            if answer == keep { kept = Some(item); }
        }
        (low, kept)
    }
    #[inline] pub fn first(self, yes: impl FnMut(&T) -> bool) -> Option<T> { self.turn(true, yes).1 }
    #[inline] pub fn last(self, mut yes: impl FnMut(&T) -> bool) -> Option<T> { self.turn(false, |item| !yes(item)).1 }
    #[track_caller]
    #[inline] pub fn split(self, yes: impl FnMut(&T) -> bool) -> usize { ccount(self.turn(true, yes).0) }
    #[inline] pub fn walk(self) -> CWalk<F> { CWalk { low: 0, high: self.size.max(0), at: self.at } }
    #[inline] pub fn back(self) -> std::iter::Rev<CWalk<F>> { self.walk().rev() }
}
/// The items at the positions `low..high`, one after the other: `rev` after `take`, `skip` and `step`, and a lazy list in a
/// variable that is asked for its positions.
pub struct CWalk<F> { pub low: i128, pub high: i128, pub at: F }
impl<T, F: FnMut(i128) -> T> CWalk<F> {
    /// The items that are left, by position.
    #[inline] pub fn places(self) -> CAt<impl FnMut(i128) -> T> { let (low, mut at) = (self.low, self.at); CAt { size: self.high - low, at: move |i| at(low + i) } }
}
impl<T, F: FnMut(i128) -> T> Iterator for CWalk<F> {
    type Item = T;
    #[inline] fn next(&mut self) -> Option<T> { if self.low < self.high { self.low += 1; Some((self.at)(self.low - 1)) } else { None } }
    #[inline] fn size_hint(&self) -> (usize, Option<usize>) { let left = usize::try_from(self.high - self.low).ok(); (left.unwrap_or(usize::MAX), left) }
}
impl<T, F: FnMut(i128) -> T> DoubleEndedIterator for CWalk<F> {
    #[inline] fn next_back(&mut self) -> Option<T> { if self.low < self.high { self.high -= 1; Some((self.at)(self.high)) } else { None } }
}
/// `windows(n)` and the like. A size of 0 gives nothing, where Rust panics.
pub mod cparts {
    #[inline] fn most(n: usize) -> usize { if n == 0 { 0 } else { usize::MAX } }
    #[inline] pub fn windows<T>(items: &[T], n: usize) -> std::iter::Take<std::slice::Windows<'_, T>> { items.windows(n.max(1)).take(most(n)) }
    #[inline] pub fn chunks<T>(items: &[T], n: usize) -> std::iter::Take<std::slice::Chunks<'_, T>> { items.chunks(n.max(1)).take(most(n)) }
    #[inline] pub fn chunks_exact<T>(items: &[T], n: usize) -> std::iter::Take<std::slice::ChunksExact<'_, T>> { items.chunks_exact(n.max(1)).take(most(n)) }
    #[inline] pub fn rchunks<T>(items: &[T], n: usize) -> std::iter::Take<std::slice::RChunks<'_, T>> { items.rchunks(n.max(1)).take(most(n)) }
}
/// `unique()` for items that can be a key: the first of each, in the old order.
#[inline] pub fn cunique<T: Clone + Eq + std::hash::Hash>(items: &[T]) -> Vec<T> {
    let mut seen = std::collections::HashSet::new();
    items.iter().filter(|item| seen.insert(*item)).cloned().collect()
}
/// A lazy list that Rust cannot copy, as one that it can: the copies share the list of the items that came out so far.
pub struct CAgain<I: Iterator> { pub from: std::rc::Rc<std::cell::RefCell<(std::iter::Fuse<I>, Vec<I::Item>)>>, pub at: usize }
#[inline] pub fn cagain<I: Iterator>(items: I) -> CAgain<I> { CAgain { from: std::rc::Rc::new(std::cell::RefCell::new((items.fuse(), Vec::new()))), at: 0 } }
impl<I: Iterator> Clone for CAgain<I> { fn clone(&self) -> Self { CAgain { from: self.from.clone(), at: self.at } } }
impl<I: Iterator> Iterator for CAgain<I> where I::Item: Clone {
    type Item = I::Item;
    #[inline] fn next(&mut self) -> Option<I::Item> {
        let mut from = self.from.borrow_mut();
        if self.at == from.1.len() {
            let item = from.0.next()?;
            from.1.push(item);
        }
        self.at += 1;
        from.1.get(self.at - 1).cloned()
    }
}
/// `step(n)`: every n-th item. `step(0)` gives nothing, where Rust's `step_by(0)` panics.
#[inline] pub fn cstep<I: Iterator>(items: I, n: usize) -> std::iter::Take<std::iter::StepBy<I>> {
    items.step_by(n.max(1)).take(if n == 0 { 0 } else { usize::MAX })
}
/// Running out of memory stops the program, as in Rust. It is not a panic, so it needs no `!` (section 8).
/// Output is buffered (section 10). It is written out at the end, before a panic message, before reading, and
/// after every `print` when the output is a terminal.
pub struct COut { pub buffer: std::io::BufWriter<std::io::Stdout>, pub terminal: bool }
thread_local! { pub static C_OUT: std::cell::RefCell<Option<COut>> = const { std::cell::RefCell::new(None) }; }
pub fn cout(args: std::fmt::Arguments) {
    use std::io::{IsTerminal, Write};
    C_OUT.with(|out| {
        let Ok(mut out) = out.try_borrow_mut() else { return };
        let out = out.get_or_insert_with(|| COut {
            buffer: std::io::BufWriter::with_capacity(1 << 16, std::io::stdout()),
            terminal: std::io::stdout().is_terminal(),
        });
        let _ = out.buffer.write_fmt(args);
        if out.terminal { let _ = out.buffer.flush(); }
    });
}
pub fn cflush() {
    use std::io::Write;
    C_OUT.with(|out| {
        if let Ok(mut out) = out.try_borrow_mut() {
            if let Some(out) = out.as_mut() { let _ = out.buffer.flush(); }
        }
    });
}
/// Why nothing was read: the input ended (`None`), or this text does not fit. `src/std/read.cst` makes a `ReadError` of it.
pub type CReadError = Option<String>;
/// The input, read line by line. A value that does not fit is not taken. A `Reader` is one too (LB13b): over a
/// text, which is all there from the start, or over a file (`src`). A line with a byte that is no text stands in `text` with `U+FFFD`
/// for that byte, and in `bad` with its place, so that whoever reads it gets an error and not the end of the input.
pub struct CIn { pub text: String, pub at: usize, pub done: bool, pub src: Option<Box<dyn std::io::BufRead>>, pub bad: Vec<(usize, usize)> }
thread_local! { pub static C_IN: std::cell::RefCell<CIn> = const { std::cell::RefCell::new(CIn { text: String::new(), at: 0, done: false, src: None, bad: Vec::new() }) }; }
/// What `print(..., to: &mut x)` writes to (LB13b).
impl CIn {
    #[inline] pub fn text(text: &str) -> CIn { CIn { text: text.to_string(), at: 0, done: true, src: None, bad: Vec::new() } }
    /// Reads the lines that are there already, at least one. The output is written out first, so a question shows before the wait.
    #[inline] pub fn fill(&mut self) -> bool {
        if self.done { return false; }
        let CIn { text, src, bad, .. } = self;
        let more = match src {
            Some(src) => CIn::take(&mut **src, text, bad),
            None => { cflush(); CIn::take(&mut std::io::stdin().lock(), text, bad) }
        };
        self.done = !more;
        more
    }
    /// Moves whole lines from the buffer of `src` to `text`, or reads the rest of one line that the buffer does not hold.
    #[inline] pub fn take(src: &mut dyn std::io::BufRead, text: &mut String, bad: &mut Vec<(usize, usize)>) -> bool {
        if let Ok(there) = src.fill_buf() && let Some(last) = there.iter().rposition(|byte| *byte == b'\n') {
            match std::str::from_utf8(&there[..=last]) {
                Ok(lines) => text.push_str(lines),
                Err(_) => for line in there[..=last].split_inclusive(|byte| *byte == b'\n') { CIn::add(line, text, bad); }
            }
            src.consume(last + 1);
            return true;
        }
        let mut line = Vec::new();
        if src.read_until(b'\n', &mut line).is_err() || line.is_empty() { return false; }
        CIn::add(&line, text, bad);
        true
    }
    #[inline] pub fn add(line: &[u8], text: &mut String, bad: &mut Vec<(usize, usize)>) {
        let start = text.len();
        let shown = String::from_utf8_lossy(line);
        text.push_str(&shown);
        if let std::borrow::Cow::Owned(_) = shown { bad.push((start, text.len())); }
    }
    /// Is this piece of the text from a line with a bad byte, and is that byte in it?
    #[inline] pub fn broken(&self, start: usize, end: usize) -> bool {
        self.bad.iter().any(|(from, to)| start < *to && end > *from) && self.text[start..end].contains('\u{FFFD}')
    }
    /// Drops what was read, but only when it is most of the text, so that reading a long line stays fast.
    #[inline] pub fn compact(&mut self) {
        if self.at > 4096 && self.at * 2 > self.text.len() {
            self.text.drain(..self.at);
            self.bad.retain(|(_, to)| *to > self.at);
            for (from, to) in &mut self.bad { *from = from.saturating_sub(self.at); *to -= self.at; }
            self.at = 0;
        }
    }
    /// The next word, after spaces and new lines.
    #[inline] pub fn word(&mut self) -> Option<(usize, usize)> {
        loop {
            self.at = self.step(self.at, true);
            if self.at < self.text.len() { break; }
            if !self.fill() { return None; }
        }
        Some((self.at, self.step(self.at, false)))
    }
    /// The first place from `at` on where the spaces (`true`) or the other letters (`false`) end.
    #[inline] pub fn step(&self, mut at: usize, spaces: bool) -> usize {
        let bytes = self.text.as_bytes();
        while at < bytes.len() && bytes[at].is_ascii() {
            if (bytes[at] == b' ' || matches!(bytes[at], 9..=13)) != spaces { return at; }
            at += 1;
        }
        let rest = &self.text[at..];
        at + rest.find(|letter: char| letter.is_whitespace() != spaces).unwrap_or(rest.len())
    }
    /// A value takes the spaces after it, up to the end of its line.
    #[inline] pub fn after_value(&mut self) {
        let rest = &self.text[self.at..];
        let spaces = rest.len() - rest.trim_start_matches([' ', '\t', '\r']).len();
        self.at += spaces;
        if self.text[self.at..].starts_with('\n') { self.at += 1; }
    }
    #[inline] pub fn line(&mut self) -> Result<String, CReadError> {
        let mut looked = self.at;
        let end = loop {
            if let Some(more) = self.text[looked..].find('\n') { break looked + more - self.at; }
            looked = self.text.len();
            if !self.fill() { break looked - self.at; }
        };
        if self.at == self.text.len() { return Err(None); }
        let rest = &self.text[self.at..];
        let line = rest[..end].trim_end_matches('\r').to_string();
        let broken = self.broken(self.at, self.at + end);
        self.at += (end + 1).min(rest.len());
        if broken { Err(Some(line)) } else { Ok(line) }
    }
}
pub trait CRead: Sized {
    fn cread(input: &mut CIn) -> Result<Self, CReadError>;
}
#[inline] pub fn cread_word<T>(input: &mut CIn, make: impl Fn(&str) -> Option<T>) -> Result<T, CReadError> {
    let Some((start, end)) = input.word() else { return Err(None) };
    match make(&input.text[start..end]) {
        Some(value) if !input.broken(start, end) => { input.at = end; input.after_value(); Ok(value) }
        _ => Err(Some(input.text[start..end].to_string())),
    }
}
macro_rules! cread_parse {
    ($($t:ty),*) => {$(
        impl CRead for $t {
            #[inline] fn cread(input: &mut CIn) -> Result<Self, CReadError> { cread_word(input, |word| cparse::<$t>(word).ok()) }
        }
    )*};
}
cread_parse!(bool);
/// A number takes as much of the word as is a number, and leaves the rest, as in C++ (spec issue 49). When the
/// word does not start with a number, or the number does not fit, nothing is taken.
#[inline] pub fn cread_number<T: CParse>(input: &mut CIn, whole: bool) -> Result<T, CReadError> {
    let Some((start, end)) = input.word() else { return Err(None) };
    let word = &input.text[start..end];
    let b = word.as_bytes();
    let digits = |from: usize| from + b[from.min(b.len())..].iter().take_while(|c| c.is_ascii_digit()).count();
    let mut i = if matches!(b.first(), Some(b'+' | b'-')) { 1 } else { 0 };
    let first = i;
    i = digits(i);
    let mut any = i > first;
    if !whole {
        if b.get(i) == Some(&b'.') && (any || digits(i + 1) > i + 1) {
            i = digits(i + 1);
            any = true;
        }
        if any && matches!(b.get(i), Some(b'e' | b'E')) {
            let sign = if matches!(b.get(i + 1), Some(b'+' | b'-')) { i + 2 } else { i + 1 };
            if digits(sign) > sign { i = digits(sign); }
        }
    }
    let wrong = || Some(word.to_string());
    if !any { return Err(wrong()); }
    let value = word[..i].parse::<T>().ok().filter(T::c_fits).ok_or_else(wrong)?;
    input.at = start + i;
    input.after_value();
    Ok(value)
}
macro_rules! cread_number {
    ($whole:expr; $($t:ty),*) => {$(
        impl CRead for $t {
            #[inline] fn cread(input: &mut CIn) -> Result<Self, CReadError> { cread_number(input, $whole) }
        }
    )*};
}
cread_number!(true; i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, u128, usize);
cread_number!(false; f32, f64);
impl CRead for String {
    #[inline] fn cread(input: &mut CIn) -> Result<Self, CReadError> { cread_word(input, |word| Some(word.to_string())) }
}
/// `read<ascii>()`: a word, but only when every letter is ascii; otherwise nothing is taken (step C11).
impl CRead for CAscii {
    #[inline] fn cread(input: &mut CIn) -> Result<Self, CReadError> {
        cread_word(input, |word| if word.is_ascii() { Some(CAscii(word.as_bytes().to_vec())) } else { None })
    }
}
/// The next letter that is not a space; the rest of the word stays (spec issue 41).
impl CRead for char {
    #[inline] fn cread(input: &mut CIn) -> Result<Self, CReadError> {
        let Some((start, end)) = input.word() else { return Err(None) };
        let letter = input.text[start..].chars().next().ok_or(None)?;
        if input.broken(start, start + letter.len_utf8()) { return Err(Some(input.text[start..end].to_string())); }
        input.at = start + letter.len_utf8();
        input.after_value();
        Ok(letter)
    }
}
macro_rules! cread_tuple {
    ($($n:ident : $i:tt),+) => {
        impl<$($n: CRead),+> CRead for ($($n,)+) {
            #[inline] fn cread(input: &mut CIn) -> Result<Self, CReadError> { Ok(($($n::cread(input)?,)+)) }
        }
    };
}
ctuples!(cread_tuple);
/// `read<T>()`: the position is kept when the value does not fit.
#[inline] pub fn cread_in<T: CRead>(input: &mut CIn) -> Result<T, CReadError> {
    input.compact();
    let start = input.at;
    let result = T::cread(input);
    if result.is_err() { input.at = start; }
    result
}
#[inline] pub fn cread_many_in<T: CRead>(input: &mut CIn, count: usize) -> Result<Vec<T>, CReadError> {
    input.compact();
    let start = input.at;
    let mut values = Vec::new();
    for _ in 0..count {
        match T::cread(input) {
            Ok(value) => values.push(value),
            Err(error) => { input.at = start; return Err(error); }
        }
    }
    Ok(values)
}
#[inline] pub fn cread_line_in(input: &mut CIn) -> Result<String, CReadError> { input.compact(); input.line() }
#[inline] pub fn cread_line() -> Result<String, CReadError> { C_IN.with(|input| cread_line_in(&mut input.borrow_mut())) }
#[inline] pub fn cread_lines_in(input: &mut CIn) -> impl Iterator<Item = String> + '_ { std::iter::from_fn(move || cread_line_in(input).ok()) }
pub fn cread_all_in(input: &mut CIn) -> Result<String, CReadError> {
    while input.fill() {}
    let broken = input.bad.iter().map(|(from, to)| (input.at.max(*from), *to)).find(|(from, to)| from < to && input.broken(*from, *to));
    if let Some((from, to)) = broken { return Err(Some(input.text[from..to].trim_end_matches(['\r', '\n']).to_string())); }
    let rest = input.text[input.at..].to_string();
    input.at = input.text.len();
    Ok(rest)
}
pub fn cread_line_ask(question: &str) -> Result<String, CReadError> {
    cout(format_args!("{}", question));
    cflush();
    cread_line()
}
#[inline] pub fn cread_lines() -> impl Iterator<Item = String> { std::iter::from_fn(|| cread_line().ok()) }
/// Writes the output out when `main` ends, also by `return`.
pub struct CFlush;
impl Drop for CFlush {
    #[inline] fn drop(&mut self) { cflush(); }
}
/// A panic writes the output out first, so it comes before the message.
pub fn cstart() {
    let default = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        cflush();
        // `cstar run` gives a file with the name of the program, and the C* line of each Rust line below it.
        let Some(map) = std::env::var_os("CSTAR_LINES").and_then(|path| std::fs::read_to_string(path).ok()) else { return default(info) };
        let mut lines = map.lines();
        let file = lines.next().unwrap_or("");
        let at = info.location().filter(|at| at.file().ends_with("program.rs")).and_then(|at| lines.nth(at.line() as usize - 1)).filter(|line| *line != "0");
        let message = match info.payload().downcast_ref::<&str>() {
            Some(text) => text.to_string(),
            None => info.payload().downcast_ref::<String>().cloned().unwrap_or_default(),
        };
        let message = cbelow_zero(message);
        // Rust panics when a list would be bigger than any memory. That is out of memory (spec section 8).
        if at.is_none() && message == "capacity overflow" { cout_of_memory() }
        match at {
            Some(place) => eprintln!("{place}: panic: {message}"),
            None => eprintln!("{file}: panic: {message}"),
        }
    }));
}
/// A position below zero became a huge `usize` on its way to Rust. The message shows the number of the program.
fn cbelow_zero(message: String) -> String {
    if !message.starts_with("index out of bounds") { return message; }
    let Some((front, index)) = message.rsplit_once(' ') else { return message };
    match index.parse::<u64>() {
        Ok(number) if number > i64::MAX as u64 => format!("{front} {}", number as i64),
        _ => message,
    }
}
pub fn cout_of_memory() -> ! {
    cflush();
    eprintln!("the program ran out of memory");
    std::process::abort()
}
/// `[x; n]` for a value that is not copied: a clone for each place, and the value itself for the last one, as in `Vec[x; n]`.
#[inline] pub fn carray<T: Clone, const N: usize>(value: T) -> [T; N] {
    let mut last = Some(value);
    std::array::from_fn(|at| if at + 1 < N { last.clone() } else { last.take() }.expect("the last place takes it"))
}
/// `[None; n]` and `[Vec[]; n]`: a new value for each place, so the type needs no `Clone`.
#[inline] pub fn carray_with<T, const N: usize>(make: impl Fn() -> T) -> [T; N] {
    std::array::from_fn(|_| make())
}
/// `Vec[value; count]`. A count that no memory can hold stops the program, where Rust would panic.
#[inline] pub fn cvec<T: Clone>(value: T, count: usize) -> Vec<T> {
    match count.checked_mul(std::mem::size_of::<T>().max(1)) {
        Some(bytes) if bytes <= isize::MAX as usize => vec![value; count],
        _ => cout_of_memory(),
    }
}
/// `Vec[None; count]`: a new empty value for each place, so the type needs no `Clone`.
#[inline] pub fn cvec_with<T>(make: impl Fn() -> T, count: usize) -> Vec<T> {
    match count.checked_mul(std::mem::size_of::<T>().max(1)) {
        Some(bytes) if bytes <= isize::MAX as usize => (0..count).map(|_| make()).collect(),
        _ => cout_of_memory(),
    }
}
#[inline] pub fn cshow<T: CShow + ?Sized>(value: &T) -> String {
    let mut out = String::new();
    value.show(&mut out, true);
    out
}

/// `import std.thread.*;` (LB14a). One sender type for both kinds of channel; a value sent to nobody is dropped.
pub enum CSend<T> { Free(std::sync::mpsc::Sender<T>), Sized(std::sync::mpsc::SyncSender<T>) }
impl<T> Clone for CSend<T> {
    #[inline] fn clone(&self) -> Self { match self { CSend::Free(s) => CSend::Free(s.clone()), CSend::Sized(s) => CSend::Sized(s.clone()) } }
}
impl<T> CSend<T> {
    #[inline] pub fn send(&self, x: T) { let _ = match self { CSend::Free(s) => s.send(x), CSend::Sized(s) => s.send(x) }; }
}
/// The end that receives. Rust lets one thread at a time use it, so it stands in its own lock.
pub struct CReceive<T>(pub std::sync::Mutex<std::sync::mpsc::Receiver<T>>);
impl<T> CReceive<T> {
    #[inline] pub fn open(&self) -> std::sync::MutexGuard<'_, std::sync::mpsc::Receiver<T>> { self.0.lock().unwrap_or_else(|e| e.into_inner()) }
}
/// The error of a thread that panicked is its message.
pub fn cpanic_text(e: Box<dyn std::any::Any + Send>) -> String {
    e.downcast_ref::<&str>().map(|s| s.to_string()).or_else(|| e.downcast_ref::<String>().cloned()).unwrap_or_else(|| "the thread panicked".to_string())
}
pub struct CAtomic<T: CAtom>(pub T::Cell);

/// `var PRIMES = sieve(100);` outside every function: its value is made at the first use. A value that needs itself stops with
/// a message (`std::sync::LazyLock` would wait for ever), also when two threads each wait for the global of the other.
pub struct CGlobal<T: 'static> { pub name: &'static str, pub value: std::sync::OnceLock<T>, pub make: fn() -> T }
impl<T> CGlobal<T> {
    #[inline] pub const fn new(name: &'static str, make: fn() -> T) -> Self { CGlobal { name, value: std::sync::OnceLock::new(), make } }
    #[cold]
    #[track_caller]
    pub fn first(&self) -> &T {
        let me = std::thread::current().id();
        let mut all = C_MAKING.lock().unwrap_or_else(|e| e.into_inner());
        loop {
            if let Some(value) = self.value.get() { return value; }
            let Some(mut at) = all.owner(self.name) else { break };
            loop {
                if at == me {
                    drop(all);
                    panic!("`{}` needs itself to get its value", self.name);
                }
                match all.waits.iter().find(|wait| wait.0 == at).and_then(|wait| all.owner(wait.1)) { Some(next) => at = next, None => break }
            }
            all.waits.push((me, self.name));
            all = C_MADE.wait(all).unwrap_or_else(|e| e.into_inner());
            all.waits.retain(|wait| wait.0 != me);
        }
        all.owners.push((self.name, me));
        drop(all);
        let done = CMade(self.name);
        let _ = self.value.set((self.make)());
        drop(done);
        self.value.get().expect("the value was just made")
    }
}
impl<T> std::ops::Deref for CGlobal<T> {
    type Target = T;
    #[inline]
    #[track_caller]
    fn deref(&self) -> &T { match self.value.get() { Some(value) => value, None => self.first() } }
}
/// The globals that are being made, each with its thread, and the threads that wait for one.
pub struct CMaking { pub owners: Vec<(&'static str, std::thread::ThreadId)>, pub waits: Vec<(std::thread::ThreadId, &'static str)> }
impl CMaking {
    #[inline] pub fn owner(&self, name: &str) -> Option<std::thread::ThreadId> { self.owners.iter().find(|owner| owner.0 == name).map(|owner| owner.1) }
}
pub static C_MAKING: std::sync::Mutex<CMaking> = std::sync::Mutex::new(CMaking { owners: Vec::new(), waits: Vec::new() });
pub static C_MADE: std::sync::Condvar = std::sync::Condvar::new();
/// The end of the making, also by a panic: then the next use tries again.
pub struct CMade(pub &'static str);
impl Drop for CMade {
    #[inline] fn drop(&mut self) {
        C_MAKING.lock().unwrap_or_else(|e| e.into_inner()).owners.retain(|owner| owner.0 != self.0);
        C_MADE.notify_all();
    }
}

/// `arbitrary<T>()` (std.random): made-up values. In `cstar test` the seed is the test name and the values are kept.
thread_local! {
    pub static C_SEED: std::cell::Cell<u64> = std::cell::Cell::new(std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(1, |d| d.as_nanos() as u64) | 1);
    pub static C_REC: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    pub static C_DRAWN: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
}
#[inline] pub fn cnext(s: &mut u64) -> u64 { *s ^= *s << 13; *s ^= *s >> 7; *s ^= *s << 17; *s }
pub const CGEN_CHARS: &[char] = &['a', 'b', 'c', 'x', 'z', 'A', '0', '9', ' ', '_', 'é', 'あ'];
pub trait CGen: Sized + Clone + CShow {
    fn awkward() -> Vec<Self>;
    fn random(s: &mut u64) -> Self;
    fn shown(&self) -> String { let mut out = String::new(); self.show(&mut out, false); out }
}
macro_rules! cgen_int {
    ($($t:ty),*) => {$(
        impl CGen for $t {
            #[inline] fn awkward() -> Vec<$t> {
                let mut v: Vec<$t> = vec![0, 1];
                if <$t>::MIN != 0 { v.push((0 as $t).wrapping_sub(1)); }
                v.push(<$t>::MAX);
                if <$t>::MIN != 0 { v.push(<$t>::MIN); }
                v
            }
            #[inline] fn random(s: &mut u64) -> $t { let shift = (cnext(s) % (<$t>::BITS as u64)) as u32; (cnext(s) as $t) >> shift }
        }
    )*};
}
cgen_int!(i8, i16, i32, i64, isize, u8, u16, u32, u64, usize);
macro_rules! cgen_float {
    ($($t:ty),*) => {$(
        impl CGen for $t {
            #[inline] fn awkward() -> Vec<$t> { vec![0.0, 1.0, -1.0, <$t>::MAX, <$t>::MIN] }
            #[inline] fn random(s: &mut u64) -> $t { (cnext(s) as i32 as $t) / ((1u64 << (cnext(s) % 20)) as $t) }
        }
    )*};
}
cgen_float!(f32, f64);
impl CGen for bool {
    #[inline] fn awkward() -> Vec<bool> { vec![false, true] }
    #[inline] fn random(s: &mut u64) -> bool { cnext(s) & 1 == 1 }
}
impl CGen for char {
    #[inline] fn awkward() -> Vec<char> { vec!['a', '0', ' ', 'é', 'あ'] }
    #[inline] fn random(s: &mut u64) -> char { CGEN_CHARS[(cnext(s) % CGEN_CHARS.len() as u64) as usize] }
}
impl CGen for String {
    #[inline] fn awkward() -> Vec<String> { vec![String::new(), "a".to_string(), "aa".to_string(), "é".to_string()] }
    #[inline] fn random(s: &mut u64) -> String { let n = cnext(s) % 9; (0..n).map(|_| char::random(s)).collect() }
}
impl<T: CGen> CGen for Vec<T> {
    #[inline] fn awkward() -> Vec<Vec<T>> {
        let a = T::awkward();
        let mut out = vec![Vec::new()];
        for x in &a { out.push(vec![x.clone()]); }
        if a.len() > 1 { out.push(vec![a[0].clone(), a[1].clone()]); }
        out
    }
    #[inline] fn random(s: &mut u64) -> Vec<T> { let n = cnext(s) % 9; (0..n).map(|_| T::random(s)).collect() }
}
impl<T: CGen> CGen for Option<T> {
    #[inline] fn awkward() -> Vec<Option<T>> { let mut out = vec![None]; out.extend(T::awkward().into_iter().map(Some)); out }
    #[inline] fn random(s: &mut u64) -> Option<T> { if cnext(s) % 4 == 0 { None } else { Some(T::random(s)) } }
}
/// Every mix of the awkward values, 400 at most.
macro_rules! cgen_mix {
    ($out:ident ($($done:ident)*)) => { $out.push(($($done.clone(),)*)); };
    ($out:ident ($($done:ident)*) $n:ident $($rest:ident)*) => { for $n in $n::awkward() { if $out.len() >= 400 { break; } cgen_mix!($out ($($done)* $n) $($rest)*); } };
}
macro_rules! cgen_tuple {
    ($($n:ident : $i:tt),+) => {
        impl<$($n: CGen),+> CGen for ($($n,)+) {
            #[inline] fn awkward() -> Vec<Self> { let mut out = Vec::new(); cgen_mix!(out () $($n)+); out }
            #[inline] fn random(s: &mut u64) -> Self { ($($n::random(s),)+) }
        }
    };
}
ctuples!(cgen_tuple);
#[inline] pub fn carbitrary<T: CGen>() -> T {
    let mut seed = C_SEED.with(|cell| cell.get());
    let value = if cnext(&mut seed) % 4 == 0 {
        let all = T::awkward();
        all[(cnext(&mut seed) % all.len() as u64) as usize].clone()
    } else { T::random(&mut seed) };
    C_SEED.with(|cell| cell.set(seed));
    if C_REC.with(|cell| cell.get()) { C_DRAWN.with(|made| made.borrow_mut().push(value.shown())); }
    value
}

/// For `cstar test`: a panic inside a test is kept, not shown, and the next test runs.
/// The line is the Rust line, which `cstar` turns into the C* line (see `TEST_LINE`).
thread_local! {
    pub static C_PANIC: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}
pub fn ctest_start() {
    std::panic::set_hook(Box::new(|info| {
        let message = match info.payload().downcast_ref::<&str>() {
            Some(text) => text.to_string(),
            None => info.payload().downcast_ref::<String>().cloned().unwrap_or_default(),
        };
        let message = cbelow_zero(message);
        // Only a line of the program can become a C* line.
        let line = info.location().filter(|at| at.file().ends_with("program.rs")).map_or(0, |at| at.line());
        C_PANIC.with(|kept| *kept.borrow_mut() = Some(format!("\u{1}{line}\u{2}: {message}")));
    }));
}

pub fn ctry(test: &dyn Fn() -> Result<(), String>) -> Option<String> {
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(test));
    match result {
        Ok(Ok(())) => None,
        Ok(Err(error)) => Some(format!("error: {error}")),
        Err(_) => Some(C_PANIC.with(|kept| kept.borrow_mut().take()).unwrap_or_default()),
    }
}
pub fn ctest(name: &str, test: &dyn Fn() -> Result<(), String>, failed: &mut usize) {
    let mut seed: u64 = 0x9E37_79B9_7F4A_7C15;
    for byte in name.bytes() { seed = seed.wrapping_mul(31).wrapping_add(byte as u64) ^ 0x5555; }
    C_SEED.with(|cell| cell.set(if seed == 0 { 1 } else { seed }));
    C_REC.with(|cell| cell.set(true));
    C_DRAWN.with(|made| made.borrow_mut().clear());
    match ctry(test) {
        None => cout(format_args!("ok   {name}\n")),
        Some(problem) => {
            *failed += 1;
            let made = C_DRAWN.with(|made| made.borrow().join(", "));
            if made.is_empty() { cout(format_args!("FAIL {name}: {problem}\n")); } else { cout(format_args!("FAIL {name}(made {made}): {problem}\n")); }
        }
    }
}
/// What `print` shows of a `native class`. Rust lets only this crate write it for a type that the program does not make, so a new row of
/// `CLASSES` in `src/native.rs` needs one here, or in `lib.rs` for a type from there.
macro_rules! cshow_native {
    ($($name:literal: [$($front:tt)*] $whole:ty;)*) => {$( impl<$($front)*> CShow for $whole { fn show(&self, out: &mut String, _top: bool) { out.push_str(concat!($name, "(..)")); } } )*};
}
cshow_native! {
    "Shared": [T: ?Sized] CShared<T>;
    "Weak": [T: ?Sized] CWeak<T>;
    "Reader": [] CIn;
    "Hasher": [] CHasher;
    "Child": [] std::process::Child;
    "Job": [T] std::thread::JoinHandle<T>;
    "ScopedJob": [T] std::thread::ScopedJoinHandle<'_, T>;
    "Sender": [T] CSend<T>;
    "Receiver": [T] CReceive<T>;
    "Lock": [T: ?Sized] std::sync::RwLock<T>;
    "Atomic": [T: CAtom] CAtomic<T>;
}
