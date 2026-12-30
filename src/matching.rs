//! Does a `match` cover everything, and can every arm run? This is the usual "is this row useful" check.
//!
//! A pattern becomes a small tree of constructors. Numbers and letters are ranges. They never cover a whole
//! type by themselves, so a match on them needs `else` or a name. That is the safe side: no wrong error.

use crate::ast::*;
use crate::types::{Head, Types};

#[derive(Debug, Clone, PartialEq)]
enum Ctor {
    Bool(bool),
    /// `Less`, `Equal` or `Greater`.
    Order(&'static str),
    Some,
    None,
    Ok,
    Err,
    Tuple(usize),
    /// An array: its length is known, so it is like a tuple.
    Array(usize),
    /// A whole number or a letter (as its number), from and to, both included.
    Range(i128, i128),
    /// A fixed text. There are too many texts to ever name them all.
    Text(String),
    /// A list of exactly this length.
    Slice(usize),
    /// A list with this many items before the rest and this many after it: every length from their sum up.
    Rest(usize, usize),
    /// A case of a union (section 7): the union, the case, and how many values each case of it holds.
    Case(usize, usize, Vec<usize>),
}

impl Ctor {
    fn arity(&self) -> usize {
        match self {
            Ctor::Some | Ctor::Ok | Ctor::Err => 1,
            Ctor::Tuple(n) | Ctor::Array(n) | Ctor::Slice(n) => *n,
            Ctor::Rest(a, b) => a + b,
            Ctor::Case(_, case, arities) => arities[*case],
            _ => 0,
        }
    }

    /// Does a row that starts with `self` still apply when we look at `wanted`?
    fn takes(&self, wanted: &Ctor) -> bool {
        match (self, wanted) {
            (Ctor::Range(a, b), Ctor::Range(c, d)) => a <= c && d <= b,
            (Ctor::Rest(a, b), Ctor::Slice(k)) => a + b <= *k,
            _ => self == wanted,
        }
    }
}

#[derive(Debug, Clone)]
enum Sp {
    Any,
    Ctor(Ctor, Vec<Sp>),
    Or(Vec<Sp>),
}

const ORDERS: [&str; 3] = ["Less", "Equal", "Greater"];

fn literal(expr: &Expr) -> Ctor {
    match &expr.kind {
        ExprKind::Int(v) => Ctor::Range(*v, *v),
        ExprKind::Char(c) | ExprKind::AsciiChar(c) => Ctor::Range(*c as i128, *c as i128),
        ExprKind::Bool(b) => Ctor::Bool(*b),
        ExprKind::Order(name) => Ctor::Order(ORDERS.into_iter().find(|order| order == name).expect("one of the three")),
        ExprKind::Str(text) | ExprKind::AsciiStr(text) => Ctor::Text(text.clone()),
        _ => Ctor::Range(0, -1),
    }
}

/// The number of an end of a range pattern, when it is written out.
pub fn whole(expr: &Expr) -> Option<i128> {
    match (&expr.kind, literal(expr)) {
        (ExprKind::Unary(crate::ast::UnOp::Neg, inner), _) => whole(inner).map(|value| -value),
        (_, Ctor::Range(low, high)) if low == high => Some(low),
        _ => None,
    }
}

fn point(expr: &Expr) -> i128 {
    match literal(expr) {
        Ctor::Range(v, _) => v,
        _ => 0,
    }
}

fn convert(pat: &Pattern, types: &Types) -> Sp {
    match &pat.kind {
        PatKind::Else | PatKind::Bind { .. } => Sp::Any,
        // `Ok()`: the only value of `void` is always there.
        PatKind::Nothing => Sp::Any,
        // The compare name is checked at run time, so it is not a case we can count on.
        PatKind::Same(_) | PatKind::Equal(..) => Sp::Any,
        // The real class is checked at run time (step Ab).
        PatKind::Down { .. } => Sp::Any,
        PatKind::Lit(value) => Sp::Ctor(literal(value), Vec::new()),
        // The checker made a range that leaves out its start into one that has it.
        PatKind::Range { from, to, inclusive, .. } => {
            let (low, high) = (point(from), point(to));
            Sp::Ctor(Ctor::Range(low, if *inclusive { high } else { high - 1 }), Vec::new())
        }
        PatKind::Some(inner) => Sp::Ctor(Ctor::Some, vec![convert(inner, types)]),
        PatKind::None => Sp::Ctor(Ctor::None, Vec::new()),
        PatKind::Ok(inner) => Sp::Ctor(Ctor::Ok, vec![convert(inner, types)]),
        PatKind::Err(inner) => Sp::Ctor(Ctor::Err, vec![convert(inner, types)]),
        PatKind::Tuple(items) => Sp::Ctor(Ctor::Tuple(items.len()), items.iter().map(|item| convert(item, types)).collect()),
        PatKind::Or(alts) => Sp::Or(alts.iter().map(|alt| convert(alt, types)).collect()),
        // Checked at run time, so it never counts as covering anything.
        PatKind::FStr { .. } => Sp::Any,
        PatKind::List { items, .. } => {
            let rest = items.iter().position(|item| matches!(item.kind, PatKind::Rest(_)));
            let mut subs: Vec<Sp> = items.iter().filter(|item| !matches!(item.kind, PatKind::Rest(_))).map(|item| convert(item, types)).collect();
            let mut ty = pat.ty;
            while let Some((Head::Ref | Head::RefMut, parts)) = types.parts(ty) {
                ty = parts[0];
            }
            if let Some((Head::Array(length), _)) = types.parts(ty).filter(|(head, _)| matches!(head, Head::Array(length) if *length <= 1000 && subs.len() <= *length)) {
                let at = rest.unwrap_or(0);
                let missing = length - subs.len();
                subs.splice(at..at, anys(missing));
                return Sp::Ctor(Ctor::Array(length), subs);
            }
            match rest {
                Some(at) => Sp::Ctor(Ctor::Rest(at, items.len() - at - 1), subs),
                None => Sp::Ctor(Ctor::Slice(items.len()), subs),
            }
        }
        // The checker made a `List` of it.
        PatKind::Rest(_) | PatKind::Repeat { .. } => Sp::Any,
        PatKind::Case { items, union, case, .. } => {
            let arities = types.unions[*union].cases.iter().map(|case| case.fields.len()).collect();
            Sp::Ctor(Ctor::Case(*union, *case, arities), items.iter().map(|item| convert(item, types)).collect())
        }
    }
}

/// True when the pattern has a plain name that is compared at run time.
fn compares(pat: &Pattern) -> bool {
    match &pat.kind {
        PatKind::Down { how: crate::ast::DownHow::Joined, .. } => false,
        PatKind::Same(_) | PatKind::Equal(..) | PatKind::FStr { .. } | PatKind::Down { .. } => true,
        PatKind::Some(inner) | PatKind::Ok(inner) | PatKind::Err(inner) => compares(inner),
        PatKind::Tuple(items) | PatKind::Or(items) | PatKind::List { items, .. } | PatKind::Case { items, .. } => items.iter().any(compares),
        _ => false,
    }
}

fn anys(count: usize) -> Vec<Sp> {
    vec![Sp::Any; count]
}

/// The rows of the arms that count, in order.
#[derive(Default)]
pub struct Rows {
    rows: Vec<Vec<Sp>>,
}

impl Rows {
    /// Adds an arm. It gives false when the arm can never run. An arm with a guard or a compare name
    /// is checked, but it does not count as covering anything.
    pub fn add(&mut self, pat: &Pattern, covers: bool, _types: &Types) -> bool {
        let sp = convert(pat, _types);
        let runs = useful(&self.rows, &[sp.clone()]);
        if covers && !compares(pat) {
            self.rows.push(vec![sp]);
        }
        runs
    }

    /// Some patterns for values that no arm takes. None when the arms so far take every value.
    pub fn missing(&self, types: &Types) -> Option<Vec<String>> {
        useful(&self.rows, &[Sp::Any]).then(|| gaps(&self.rows, 1, types).into_iter().map(|row| row.concat()).collect())
    }
}

/// True when this one pattern takes every value.
pub fn irrefutable(pat: &Pattern, types: &Types) -> bool {
    // A text pattern or a compare is checked at run time.
    if compares(pat) {
        return false;
    }
    // On an array the length is known: `var [first, rest...] = arr` always fits when the length does.
    if let PatKind::List { items, .. } = &pat.kind {
        let mut ty = pat.ty;
        while let Some((Head::Ref | Head::RefMut, parts)) = types.parts(ty) {
            ty = parts[0];
        }
        if let Some((Head::Array(length), _)) = types.parts(ty) {
            let fixed = items.iter().filter(|item| !matches!(item.kind, PatKind::Rest(_))).count();
            let rest = fixed < items.len();
            let fits = if rest { fixed <= length } else { fixed == length };
            let plain = items.iter().all(|item| irrefutable(item, types) || matches!(item.kind, PatKind::Rest(_)));
            return fits && plain;
        }
    }
    !useful(&[vec![convert(pat, types)]], &[Sp::Any])
}

/// The most gaps that are looked for.
const MOST_GAPS: usize = 4;

/// Rows of patterns, as text, that none of the `rows` takes. `_` is every value, or every value that has no name here.
fn gaps(rows: &[Vec<Sp>], width: usize, types: &Types) -> Vec<Vec<String>> {
    if width == 0 {
        return if rows.is_empty() { vec![Vec::new()] } else { Vec::new() };
    }
    let mut flat: Vec<Vec<Sp>> = Vec::new();
    rows.iter().for_each(|row| expand(row, &mut flat));
    let heads: Vec<&Ctor> = flat.iter().filter_map(|row| if let Sp::Ctor(ctor, _) = &row[0] { Some(ctor) } else { None }).collect();
    let mut found = Vec::new();
    let Some(all) = complete_signature(&heads) else {
        let rest: Vec<Vec<Sp>> = flat.iter().filter(|row| matches!(row[0], Sp::Any)).map(|row| row[1..].to_vec()).collect();
        return gaps(&rest, width - 1, types).into_iter().map(|row| std::iter::once("_".to_string()).chain(row).collect()).collect();
    };
    let longest = all.iter().filter_map(|ctor| if let Ctor::Slice(length) = ctor { Some(*length) } else { None }).max();
    for ctor in &all {
        for mut row in gaps(&specialize(&flat, ctor), ctor.arity() + width - 1, types) {
            let rest = row.split_off(ctor.arity());
            let inside = row.join(", ");
            let text = match ctor {
                Ctor::Bool(value) => value.to_string(),
                Ctor::Order(name) => name.to_string(),
                Ctor::Some => format!("Some({inside})"),
                Ctor::None => "None".to_string(),
                Ctor::Ok => format!("Ok({inside})"),
                Ctor::Err => format!("Err({inside})"),
                Ctor::Tuple(_) => format!("({inside})"),
                Ctor::Array(_) => format!("[{inside}]"),
                // The longest one stands for all the longer ones.
                Ctor::Slice(length) if Some(*length) == longest => format!("[{inside}, _...]"),
                Ctor::Slice(_) => format!("[{inside}]"),
                Ctor::Case(union, case, _) => {
                    let name = &types.unions[*union].cases[*case].name;
                    if row.is_empty() { name.clone() } else { format!("{name}({inside})") }
                }
                Ctor::Range(..) | Ctor::Text(_) | Ctor::Rest(..) => "_".to_string(),
            };
            found.push(std::iter::once(text).chain(rest).collect());
            if found.len() == MOST_GAPS {
                return found;
            }
        }
    }
    found
}

/// Can a value match `v` and match none of the `rows`?
fn useful(rows: &[Vec<Sp>], v: &[Sp]) -> bool {
    if v.is_empty() {
        return rows.is_empty();
    }
    // Open up `a | b` in the rows.
    let mut flat: Vec<Vec<Sp>> = Vec::new();
    for row in rows {
        expand(row, &mut flat);
    }
    match &v[0] {
        Sp::Or(alts) => alts.iter().any(|alt| {
            let mut next = vec![alt.clone()];
            next.extend_from_slice(&v[1..]);
            useful(&flat, &next)
        }),
        // A rest takes every length from its fixed items up: try each length that the rows tell apart.
        Sp::Ctor(Ctor::Rest(a, b), subs) => {
            let longest = longest_list(&flat).max(a + b) + 1;
            (a + b..=longest).any(|length| {
                let mut next = subs[..*a].to_vec();
                next.extend(anys(length - a - b));
                next.extend_from_slice(&subs[*a..]);
                next.extend_from_slice(&v[1..]);
                useful(&specialize(&flat, &Ctor::Slice(length)), &next)
            })
        }
        Sp::Ctor(ctor, subs) => {
            let mut next = subs.clone();
            next.extend_from_slice(&v[1..]);
            useful(&specialize(&flat, ctor), &next)
        }
        Sp::Any => {
            let heads: Vec<&Ctor> = flat
                .iter()
                .filter_map(|row| match &row[0] {
                    Sp::Ctor(ctor, _) => Some(ctor),
                    _ => None,
                })
                .collect();
            let signature = complete_signature(&heads);
            match signature {
                Some(all) => all.iter().any(|ctor| {
                    let mut next = anys(ctor.arity());
                    next.extend_from_slice(&v[1..]);
                    useful(&specialize(&flat, ctor), &next)
                }),
                None => {
                    let rest: Vec<Vec<Sp>> =
                        flat.iter().filter(|row| matches!(row[0], Sp::Any)).map(|row| row[1..].to_vec()).collect();
                    useful(&rest, &v[1..])
                }
            }
        }
    }
}

fn expand(row: &[Sp], out: &mut Vec<Vec<Sp>>) {
    if let Sp::Or(alts) = &row[0] {
        for alt in alts {
            let mut next = vec![alt.clone()];
            next.extend_from_slice(&row[1..]);
            expand(&next, out);
        }
    } else {
        out.push(row.to_vec());
    }
}

/// The rows that apply when the first value starts with `ctor`, with that part opened up.
fn specialize(rows: &[Vec<Sp>], ctor: &Ctor) -> Vec<Vec<Sp>> {
    let mut result = Vec::new();
    for row in rows {
        match &row[0] {
            Sp::Any => {
                let mut next = anys(ctor.arity());
                next.extend_from_slice(&row[1..]);
                result.push(next);
            }
            Sp::Ctor(Ctor::Rest(a, b), subs) if Ctor::Rest(*a, *b).takes(ctor) => {
                let Ctor::Slice(length) = ctor else { continue };
                let mut next = subs[..*a].to_vec();
                next.extend(anys(length - a - b));
                next.extend_from_slice(&subs[*a..]);
                next.extend_from_slice(&row[1..]);
                result.push(next);
            }
            Sp::Ctor(head, subs) if head.takes(ctor) => {
                let mut next = subs.clone();
                next.extend_from_slice(&row[1..]);
                result.push(next);
            }
            _ => {}
        }
    }
    result
}

/// All the constructors of the type, when the rows have named enough of them to know the type.
/// Numbers and letters never give one: there are too many.
fn complete_signature(heads: &[&Ctor]) -> Option<Vec<Ctor>> {
    let has = |wanted: &Ctor| heads.iter().any(|head| *head == wanted);
    if has(&Ctor::Bool(true)) || has(&Ctor::Bool(false)) {
        return Some(vec![Ctor::Bool(true), Ctor::Bool(false)]);
    }
    if heads.iter().any(|head| matches!(head, Ctor::Order(_))) {
        return Some(ORDERS.map(Ctor::Order).to_vec());
    }
    if has(&Ctor::Some) || has(&Ctor::None) {
        return Some(vec![Ctor::Some, Ctor::None]);
    }
    if has(&Ctor::Ok) || has(&Ctor::Err) {
        return Some(vec![Ctor::Ok, Ctor::Err]);
    }
    // A union: all its cases.
    if let Some(Ctor::Case(union, _, arities)) = heads.iter().find(|head| matches!(head, Ctor::Case(..))) {
        return Some((0..arities.len()).map(|case| Ctor::Case(*union, case, arities.clone())).collect());
    }
    // Lists: every length up to one more than the longest pattern, which stands for all the longer ones.
    if heads.iter().any(|head| matches!(head, Ctor::Slice(_) | Ctor::Rest(..))) {
        let longest = heads
            .iter()
            .map(|head| match head {
                Ctor::Slice(n) => *n,
                Ctor::Rest(a, b) => a + b,
                _ => 0,
            })
            .max()
            .unwrap_or(0);
        return Some((0..=longest + 1).map(Ctor::Slice).collect());
    }
    heads.iter().find_map(|head| match head {
        Ctor::Tuple(n) => Some(vec![Ctor::Tuple(*n)]),
        Ctor::Array(n) => Some(vec![Ctor::Array(*n)]),
        _ => None,
    })
}

/// The most fixed items that any list pattern in the rows has.
fn longest_list(rows: &[Vec<Sp>]) -> usize {
    rows.iter()
        .map(|row| match &row[0] {
            Sp::Ctor(Ctor::Slice(n), _) => *n,
            Sp::Ctor(Ctor::Rest(a, b), _) => a + b,
            _ => 0,
        })
        .max()
        .unwrap_or(0)
}
