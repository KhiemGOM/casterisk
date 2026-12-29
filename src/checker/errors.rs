//! Error classes (slice 4, step E): errors joined with `|`, as in `Result<Config, IoError | ParseError>` (spec section 8).
//!
//! A joined type is a union with one case for each error (`UnionInfo::joined`): a class, a `struct`, a union, an `enum` or a type of
//! std, whatever has the trait `JOINS`. A value of one of them is put in its case by itself where the error goes:
//! `Err(Missing(..))`, and `^` through `From` in the Rust.

use super::*;
use crate::types::{CaseInfo, UnionInfo};

/// What `|` joins: the types with this trait of std (section 8).
const JOINS: &str = "Error";

impl Checker {
    /// `A | B`: the union of these errors, the same one wherever the same errors are joined.
    pub(super) fn joined_union(&mut self, alts: &[TypeName], line: usize) -> Result<Ty> {
        let mut classes: Vec<(String, Ty)> = Vec::new();
        for alt in alts {
            let ty = self.resolve_type(alt)?;
            if self.peel(ty).1.is_some() {
                return Err(Error::not_supported(alt.line, "a borrow of an error in a `|` is"));
            }
            if self.names_a_param(ty) {
                return Err(Error::not_supported(alt.line, "a type argument inside errors joined with `|`, as in `T | Missing` or `Wrong<T> | Missing`, is"));
            }
            // The traits of a type come after the types themselves, so `joins_answers` looks at this one later.
            self.joins_asked.push((ty, alt.line));
            if !classes.iter().any(|(_, other)| self.types.describe(*other) == self.types.describe(ty)) {
                // The name of the type itself, so that a `syn` of it gives the same union.
                let full = self.types.type_text(ty);
                let short = full.split('<').next().unwrap_or(&full);
                classes.push((crate::own::plain(short.rsplit('.').next().unwrap_or(short)).to_string(), ty));
            }
        }
        if classes.len() < 2 {
            return Err(Error::new(line, "wrong-kind", "`|` joins two errors or more"));
        }
        classes.sort_by_key(|(name, ty)| (name.clone(), self.types.describe(*ty)));
        // Two classes with one name, in two `cat`s or with other type arguments: their cases get the full name.
        let short: Vec<String> = classes.iter().map(|(name, _)| name.clone()).collect();
        for (name, ty) in &mut classes {
            if short.iter().filter(|other| *other == name).count() > 1 {
                *name = self.types.describe(*ty).trim_matches('`').to_string();
            }
        }
        let same = |union: &UnionInfo| union.joined && union.cases.len() == classes.len() && union.cases.iter().zip(&classes).all(|(case, (_, ty))| self.types.describe(case.fields[0].1) == self.types.describe(*ty));
        if let Some(id) = self.types.unions.iter().position(same) {
            return Ok(self.types.con(Head::Union(id), Vec::new()));
        }
        let names: Vec<String> = classes.iter().map(|(name, _)| name.clone()).collect();
        let rust = crate::names::joined_name(&names, self.types.unions.len());
        let cases = classes.iter().enumerate().map(|(at, (name, ty))| CaseInfo { name: name.clone(), fields: vec![(None, *ty)], value: at as i128 }).collect();
        self.types.unions.push(UnionInfo { name: names.join(" | "), rust, cases, is_enum: false, params: Vec::new(), good: None, joined: true });
        Ok(self.types.con(Head::Union(self.types.unions.len() - 1), Vec::new()))
    }

    /// Each type in a `|` has the trait that `|` asks for. Asked when every type has its traits, and once for each line.
    pub(super) fn joins_answers(&mut self) {
        let mut told: Vec<(String, usize)> = Vec::new();
        for (ty, line) in std::mem::take(&mut self.joins_asked) {
            let shown = self.types.describe(ty);
            if matches!(self.types.parts(ty), Some((Head::Broken, _))) || told.contains(&(shown.clone(), line)) || self.traits_of(ty).iter().any(|(name, _)| name == JOINS) {
                continue;
            }
            self.errors.push(Error::new(line, "missing-trait", format!("{shown} does not have `{JOINS}`, and `|` joins only errors; for other types write a `union` with a case for each")));
            told.push((shown, line));
        }
    }

    /// The joined union and the case of it that holds this class, if `union_ty` is one.
    pub(super) fn joined_case(&self, union_ty: Ty, class: Ty) -> Option<(usize, usize)> {
        let id = match self.types.parts(self.peel(union_ty).0) {
            Some((Head::Union(id), _)) => id,
            _ => return None,
        };
        if !self.types.unions[id].joined {
            return None;
        }
        let wanted = self.types.describe(class);
        let case = self.types.unions[id].cases.iter().position(|case| case.fields.first().is_some_and(|(_, ty)| self.types.describe(*ty) == wanted))?;
        Some((id, case))
    }

    /// `A | B` handed up into `A | B | C`: every case of the small joined error is a case of the big one (the Rust has a `From`).
    pub(super) fn joined_subset(&self, small: Ty, big: Ty) -> bool {
        let ids = (self.types.parts(self.peel(small).0), self.types.parts(self.peel(big).0));
        let (Some((Head::Union(small), _)), Some((Head::Union(big), _))) = ids else { return false };
        let (small, big) = (&self.types.unions[small], &self.types.unions[big]);
        self.types.joined_place(small, big).is_some()
    }

    /// `A | B` handed up into a `Box<any Error>`: every case goes in a `Box` that goes up (the Rust has a `From`).
    pub(super) fn joined_boxed(&mut self, joined: Ty, boxed: Ty, line: usize) -> bool {
        let Some((Head::Union(id), _)) = self.types.parts(joined) else { return false };
        if !self.types.unions[id].joined || self.types.hidden_lifetimes(&Head::Union(id)) > 0 {
            return false;
        }
        let wanted = self.types.describe(boxed);
        if self.types.joined_ups.iter().any(|(other, ty, _)| *other == id && self.types.describe(*ty) == wanted) {
            return true;
        }
        let mut ups = Vec::new();
        for class in self.types.unions[id].cases.iter().map(|case| case.fields[0].1).collect::<Vec<_>>() {
            let value = Expr::typed(ExprKind::Name("\u{1}v".to_string()), line, class);
            let call = ExprKind::Call { name: "Box".to_string(), marked: false, args: vec![Arg { name: None, value }], opens: false, fills: Vec::new() };
            let ty = self.types.con(Head::Box, vec![class]);
            let mut up = Expr::typed(call, line, ty);
            if !self.any_up(&mut up, boxed) {
                return false;
            }
            ups.push(up);
        }
        self.types.joined_ups.push((id, boxed, ups));
        true
    }

    /// `Err(Missing(..))` where the error type is a joined union: the value goes into its case. True when it did.
    pub(super) fn into_joined(&mut self, inner: &mut Expr, target: Ty) -> bool {
        let Some((union, case)) = self.joined_case(target, inner.ty) else { return false };
        let line = inner.line;
        let value = std::mem::replace(inner, Expr::new(ExprKind::Unit, line));
        *inner = Expr::typed(ExprKind::CaseLit { union, case, args: vec![value] }, line, target);
        true
    }

    /// A type on a name goes down from `any` of a class. On any other value it only says the type (section 7).
    pub(super) fn typed_name(&mut self, pat: &mut Pattern, expected: Ty) {
        let PatKind::Down { name, mutable, ty, how, .. } = &pat.kind else { return };
        if *how == DownHow::Joined {
            return;
        }
        let mut held = self.peel(expected).0;
        if let Some((Head::Box, parts)) = self.types.parts(held) {
            held = parts[0];
        }
        let goes_down = match self.types.parts(held) {
            Some((Head::AnyClass(_), _)) => true,
            // `e: Box<any Fault>` on a `Box<any Fault>` only says the type.
            Some((Head::AnyTrait(..), _)) => {
                let inner = if ty.name == "Box" && ty.args.len() == 1 { &ty.args[0] } else { ty };
                !(inner.name == "any" && inner.args.first().is_some_and(|named| self.struct_named(&named.name).is_none()))
            }
            _ => false,
        };
        if !goes_down {
            pat.kind = PatKind::Bind { name: name.clone(), mutable: *mutable, ty: Some(Box::new(ty.clone())) };
        }
    }

    /// `Err(e: Missing)` on a joined error: the pattern is the case `Missing(var e)`.
    pub(super) fn joined_pattern(&mut self, pat: &mut Pattern, expected: Ty) -> Result<()> {
        let PatKind::Down { name, mutable, ty, how, .. } = &pat.kind else { return Ok(()) };
        if *how == DownHow::Joined {
            return Ok(());
        }
        // `Err(e: Missing | BadNumber)` is one name (section 7).
        if ty.name == "|" {
            let small = self.resolve_type(ty)?;
            let (held, borrows) = self.peel(expected);
            if self.types.describe(small) == self.types.describe(held) {
                pat.kind = PatKind::Bind { name: name.clone(), mutable: *mutable, ty: None };
                return Ok(());
            }
            let (Some((Head::Union(id), _)), true) = (self.types.parts(small), self.joined_subset(small, held)) else {
                let message = format!("this name is for {}, but the value is {}", self.types.describe(small), self.types.describe(expected));
                return Err(Error::new(pat.line, "type-mismatch", message));
            };
            if borrows.is_some() {
                return Err(Error::not_supported(pat.line, "one name for some of the joined errors behind a borrow is"));
            }
            let sides = self.types.unions[id].cases.iter().map(|case| case.fields[0].1).collect::<Vec<_>>();
            let sides = sides.into_iter().filter_map(|class| self.joined_case(held, class)).map(|(union, case)| {
                let down = PatKind::Down { name: name.clone(), mutable: *mutable, ty: ty.clone(), class: id, root: id, how: DownHow::Joined };
                let item = Pattern { kind: down, line: pat.line, ty: pat.ty };
                Pattern { kind: PatKind::Case { path: String::new(), items: vec![item], union, case }, line: pat.line, ty: pat.ty }
            });
            pat.kind = PatKind::Or(sides.collect());
            return Ok(());
        }
        let Ok(class) = self.resolve_type(&TypeName { borrowed: false, mutable: false, ..ty.clone() }) else { return Ok(()) };
        let Some((union, case)) = self.joined_case(expected, class) else { return Ok(()) };
        let item = Pattern { kind: PatKind::Bind { name: name.clone(), mutable: *mutable, ty: None }, line: pat.line, ty: pat.ty };
        pat.kind = PatKind::Case { path: String::new(), items: vec![item], union, case };
        Ok(())
    }
}
