//! What a name means here. This is the one place that is asked, so no caller can take a first fit and miss a nearer meaning
//! (docs/names_plan.md).
//!
//! There are two groups, types and values, and they are looked up apart. As a type and in `X { }` only types count (`nearest_type`).
//! Everywhere else everything but a trait counts, also a class, because `Pos(1)` and `Kind.P` are values (`value_named`).
//! Inside a group the nearest name wins, also when it does not fit the use. An answer is never an error: `no_value` makes that.

use super::*;

/// A value, or the front of one: `X`, `X(..)`, `X.y`.
#[derive(Clone, Copy, PartialEq, Debug)]
pub(super) enum Meaning {
    /// A variable or an argument.
    Local,
    /// A constant of the program or of the function around.
    Const,
    /// A variable outside of functions.
    Global,
    /// A type argument, or a `const` one.
    Param,
    /// The number of a class or a `struct`.
    Struct(usize),
    Union(usize),
    /// A second name for a type that is written with more than a name: `syn Pair = (i32, i32);`.
    TypeAlias,
    Cat,
    Function,
}

impl Checker {
    /// The nearest thing with this name, from the inside out: a variable or a `const` of the function, a type argument, then each `cat` up to
    /// the top (section 4, "Finding a name"). Nothing when only the language or a case has the name.
    pub(super) fn value_named(&self, name: &str) -> Option<Meaning> {
        if let Some(full) = name.strip_prefix("glob.") {
            return self.value_at(full);
        }
        if let Some(local) = self.nearest_local(name) {
            return Some(if local.constant.is_some() { Meaning::Const } else { Meaning::Local });
        }
        if self.param_named(name) {
            return Some(Meaning::Param);
        }
        crate::files::places(&self.scope, name).find_map(|full| self.value_at(&full))
    }

    /// What stands at this full path. A function with an `@` can share it with a constant: then this is the constant.
    fn value_at(&self, full: &str) -> Option<Meaning> {
        let real = self.type_imports.get(full).filter(|_| !self.declared_type(full)).map_or(full, String::as_str);
        if let Some(id) = self.struct_ids.get(real) {
            return Some(Meaning::Struct(*id));
        }
        if let Some(id) = self.union_ids.get(real) {
            return Some(Meaning::Union(*id));
        }
        if self.const_index.contains_key(full) {
            Some(Meaning::Const)
        } else if self.globals.contains_key(full) {
            Some(Meaning::Global)
        } else if self.cats.contains_key(full) {
            Some(Meaning::Cat)
        } else if self.versions.contains_key(full) || self.fns.contains_key(full) {
            Some(Meaning::Function)
        } else {
            self.type_aliases.contains_key(full).then_some(Meaning::TypeAlias)
        }
    }

    /// The class that this full path builds: `W`, or its constructor `W.W`, which is what `W` finds inside the class.
    pub(super) fn class_built_by(&self, full: &str) -> Option<usize> {
        let class = full.rsplit_once('.').filter(|(front, last)| front.rsplit('.').next() == Some(last)).map(|(front, _)| front);
        self.struct_ids.get(full).or_else(|| self.struct_ids.get(class?)).copied()
    }

    /// The same for `X(..)`, where a function wins over a constant at the same place.
    pub(super) fn called(&self, name: &str) -> Option<Meaning> {
        let found = self.value_named(name)?;
        // `cat shapes { class shapes { .. } }`: `shapes(2)` builds the default member (section 4, "One `cat`, many kinds").
        if found == Meaning::Cat {
            let cat = self.full_of(name);
            let member = format!("{cat}.{}", cat.rsplit('.').next().unwrap_or(&cat));
            return Some(self.struct_ids.get(&member).map_or(found, |id| Meaning::Struct(*id)));
        }
        let shared = found == Meaning::Const && self.nearest_local(name).is_none() && self.versions.contains_key(&self.full_of(name));
        Some(if shared { Meaning::Function } else { found })
    }

    /// Is the `a` of `a.b.c` a value? Then no type and no `cat` further out is meant.
    pub(super) fn front_is_value(&self, path: &str) -> bool {
        let first = path.split('.').next().unwrap_or(path);
        matches!(self.value_named(first), Some(Meaning::Local | Meaning::Const | Meaning::Global))
    }

    /// The error for a name that means nothing as a value here. It knows what else has the name.
    pub(super) fn no_value(&self, name: &str, call: bool, line: usize) -> Error {
        let shown = name.strip_prefix("glob.").unwrap_or(name);
        let kind = match self.value_named(name) {
            Some(Meaning::Struct(_)) => Some("a type"),
            Some(Meaning::Union(_) | Meaning::TypeAlias | Meaning::Param) => Some("a type"),
            _ => None,
        };
        if let Some(kind) = kind {
            let hint = match self.value_named(name) {
                Some(Meaning::Union(id)) => self.types.unions[id].cases.first().map(|case| format!("; name a case, as in `{shown}.{}`", case.name)),
                Some(Meaning::Struct(_)) if !call => Some(format!("; build one with `{shown}(...)`")),
                _ => None,
            };
            return Error::new(line, "not-a-value", format!("`{shown}` is {kind}, not a {}{}", if call { "function" } else { "value" }, hint.unwrap_or_default()));
        }
        if let Err(error) = self.bare_case_unknown(name, line) {
            return error;
        }
        let what = if call { "function" } else { "variable" };
        let shown = if call { self.full_of(name) } else { shown.to_string() };
        Error::new(line, "unknown-name", format!("there is no {what} called `{shown}`"))
    }
}
