//! `union` and `enum` (section 7): the declarations, building a case, and cases as patterns. The writer
//! (`writer.rs`, `union_def`) has the Rust for each one.

use super::*;
use crate::types::{CaseInfo, UnionInfo};

impl Checker {
    /// The nearest `union` or `enum` with this name, from the inside out.
    pub(super) fn union_named(&self, name: &str) -> Option<usize> {
        if self.param_named(name) {
            return None;
        }
        // `glob.` and the whole path, as the compiler writes it.
        if let Some(found) = name.strip_prefix("glob.").and_then(|full| self.union_ids.get(full)) {
            return Some(*found);
        }
        let name = name.strip_prefix("glob.").unwrap_or(name);
        self.nearest_type(name).and_then(|full| self.union_ids.get(&full).copied())
    }

    /// Takes in the name of every `union`, so that types can use it.
    pub(super) fn union_names(&mut self) {
        for decl in self.union_decls.clone() {
            let taken = self.union_ids.contains_key(&decl.name) || self.struct_ids.contains_key(&decl.name) || self.const_index.contains_key(&decl.name);
            if taken {
                let message = format!("there is already something called `{}`", decl.name);
                self.errors.push(Error::new(decl.line, "name-taken", message));
                continue;
            }
            let id = self.types.unions.len();
            let rust = crate::names::union_name(&decl.name);
            let params = self.type_params_of(&decl.generics);
            self.types.unions.push(UnionInfo { name: decl.name.clone(), rust, cases: Vec::new(), is_enum: decl.is_enum, params, good: None, joined: false });
            self.union_ids.insert(decl.name.clone(), id);
            self.item_pub.insert(decl.name.clone(), decl.public);
        }
    }

    /// The cases with the types of their values, and the numbers of an `enum`.
    pub(super) fn union_cases(&mut self) {
        for decl in self.union_decls.clone() {
            let Some(&id) = self.union_ids.get(&decl.name) else { continue };
            if !self.types.unions[id].cases.is_empty() {
                continue;
            }
            self.scope = decl.scope.clone();
            self.plan.by = crate::helper::By::Type(decl.name.clone());
            let _file = crate::files::at(decl.line);
            let map = self.params_map(&self.types.unions[id].params.clone());
            self.type_params.push(map);
            let mut cases: Vec<CaseInfo> = Vec::new();
            let mut next = 0;
            for case in &decl.cases {
                if cases.iter().any(|other| other.name == case.name) {
                    let message = format!("`{}` has two cases called `{}`", decl.name, case.name);
                    self.errors.push(Error::new(case.line, "name-taken", message));
                    continue;
                }
                let mut fields = Vec::new();
                for (name, ty) in &case.fields {
                    if let Some(name) = name {
                        if fields.iter().any(|(other, _): &(Option<String>, Ty)| other.as_deref() == Some(name.as_str())) {
                            let message = format!("the case `{}` has two values called `{name}`", case.name);
                            self.errors.push(Error::new(case.line, "name-taken", message));
                        }
                    }
                    let ty = match self.resolve_type(ty).map(|ty| self.owned_fn(ty, true)) {
                        // A union may hold a borrow and keep a function, as a class may (B1).
                        Ok(ty) => ty,
                        Err(error) => {
                            self.errors.push(error);
                            self.poisoned_items.insert(decl.name.clone());
                            self.types.con(Head::Broken, Vec::new())
                        }
                    };
                    fields.push((name.clone(), ty));
                }
                // The number of an `enum` case: the one written, else one more than the case before.
                let value = match &case.value {
                    Some(expr) => match self.eval(expr) {
                        Ok(Value::Int(value)) => value,
                        Ok(_) => {
                            self.errors.push(Error::new(case.line, "type-mismatch", "the number of a case is a whole number"));
                            next
                        }
                        Err(error) => {
                            self.errors.push(error);
                            next
                        }
                    },
                    None => next,
                };
                if let Some(other) = cases.iter().find(|other| other.value == value && decl.is_enum) {
                    let message = format!("`{}` and `{}` both have the number {value}", other.name, case.name);
                    self.errors.push(Error::new(case.line, "overlap", message));
                }
                next = value + 1;
                cases.push(CaseInfo { name: case.name.clone(), fields, value });
            }
            // `fn ^ => Done;`: the good case holds exactly one value, and no other case holds its type (step C18).
            let mut good_at: Option<usize> = None;
            for (name, good_line) in &decl.good {
                if good_at.is_some() {
                    let message = format!("`{}` has two `fn ^`; a union has one good case", decl.name);
                    self.errors.push(Error::new(*good_line, "bad-good-case", message));
                    continue;
                }
                let Some(at) = cases.iter().position(|case| &case.name == name) else {
                    let message = format!("`{}` has no case called `{name}`", decl.name);
                    self.errors.push(Error::new(*good_line, "unknown-name", message));
                    continue;
                };
                if cases[at].fields.len() != 1 {
                    let message = format!("the good case `{name}` must hold exactly one value, but it holds {}", cases[at].fields.len());
                    self.errors.push(Error::new(*good_line, "bad-good-case", message));
                    continue;
                }
                let held = cases[at].fields[0].1;
                if let Some((Head::Param(param), _)) = self.types.parts(held) {
                    let other = cases.iter().enumerate().find(|(case_at, case)| *case_at != at && case.fields.iter().any(|(_, ty)| self.holds_param(*ty, param)));
                    if let Some((_, other)) = other {
                        let message = format!("the case `{}` holds the same type as the good case `{name}`, so `^` could not tell them apart", other.name);
                        self.errors.push(Error::new(*good_line, "bad-good-case", message));
                        continue;
                    }
                }
                good_at = Some(at);
            }
            self.types.unions[id].cases = cases;
            self.types.unions[id].good = good_at;
            self.type_params.pop();
        }
    }

    /// Does this type hold the type argument `param` anywhere inside?
    fn holds_param(&self, ty: Ty, param: usize) -> bool {
        match self.types.parts(ty) {
            Some((Head::Param(other), _)) if other == param => true,
            Some((_, parts)) => parts.iter().any(|part| self.holds_param(*part, param)),
            None => false,
        }
    }

    /// The union of a type, behind any borrows.
    pub(super) fn union_of(&self, ty: Ty) -> Option<usize> {
        match self.types.parts(self.peel(ty).0) {
            Some((Head::Union(id), _)) => Some(id),
            _ => None,
        }
    }

    pub(super) fn case_index(&self, union: usize, name: &str) -> Option<usize> {
        self.types.unions[union].cases.iter().position(|case| case.name == crate::own::case(name))
    }

    /// The unions that have a case with this name, for the message when a bare case has no known type.
    fn unions_with_case(&self, name: &str) -> Vec<String> {
        self.types.unions.iter().filter(|info| info.cases.iter().any(|case| case.name == crate::own::case(name))).map(|info| info.name.clone()).collect()
    }

    /// `Command.Hit` or `game.Command.Enrage`: the union and the last name, when the path before it names a union.
    fn union_path(&self, parts: &[String]) -> Option<(usize, String)> {
        let (last, before) = parts.split_last()?;
        if before.is_empty() || self.front_is_value(&before[0]) {
            return None;
        }
        // The nearest name counts: a `cat` of the same name hides the union.
        if before.len() == 1 && matches!(self.value_named(&before[0]), Some(Meaning::Cat | Meaning::Struct(_) | Meaning::Function)) {
            return None;
        }
        let id = self.union_named(&before.join("."))?;
        Some((id, last.clone()))
    }

    /// Makes cases out of calls and names (section 7): `Command.Hit(0, 25)`, `Command.Enrage`, `Direction.all()`,
    /// and `Hit(0, 25)` or `Enrage` where a union is expected.
    /// `Option.None`, `Option.Some(3)` and `Result.Ok(1)`: `Option` and `Result` are unions as any other (section 7), and
    /// the compiler has their cases under the short names. `None` when the front is not one of the two.
    fn library_case(&self, union: &str, case: &str) -> Option<bool> {
        let cases: &[&str] = match union {
            "Option" => &["Some", "None"],
            "Result" => &["Ok", "Err"],
            _ => return None,
        };
        (self.union_named(union).is_none() && self.struct_named(union).is_none() && self.lookup(union).is_none()).then(|| cases.contains(&case))
    }

    /// Is it the name of a case of this union?
    pub(super) fn is_case_of(&self, ty: Ty, name: Option<&String>) -> bool {
        matches!((self.types.parts(ty), name), (Some((Head::Union(id), _)), Some(name)) if self.case_index(id, name).is_some())
    }

    /// Takes the name of the union off such a case.
    pub(super) fn library_cases(&mut self, expr: &mut Expr) -> Result<()> {
        let line = expr.line;
        let no_case = |union: &str, case: &str| Err(Error::new(line, "unknown-name", format!("`{union}` has no case called `{case}`")));
        match &mut expr.kind {
            ExprKind::Dot(inner, case) => {
                let ExprKind::Name(union) = &inner.kind else { return Ok(()) };
                match self.library_case(union, case) {
                    Some(true) => expr.kind = if case == "None" { ExprKind::None } else { ExprKind::Name(case.clone()) },
                    Some(false) => return no_case(union, case),
                    None => {}
                }
            }
            ExprKind::Method { target, path, marked, args, .. } => {
                let ExprKind::Name(union) = &target.kind else { return Ok(()) };
                match self.library_case(union, &path[0]) {
                    // `Option.None.is_none?()`
                    Some(true) if path.len() > 1 => {
                        let case = path.remove(0);
                        target.kind = if case == "None" { ExprKind::None } else { ExprKind::Name(case) };
                    }
                    Some(true) if *marked => return Err(Error::new(line, "wrong-mark", "building a case cannot panic")),
                    Some(true) if path[0] == "None" => return Err(Error::new(line, "wrong-argument-count", "`None` holds nothing, so write it without brackets")),
                    Some(true) => {
                        let named = args.iter().any(|arg| arg.name.is_some());
                        let case = Expr::new(ExprKind::Name(path.remove(0)), line);
                        if let Some(built) = crate::builtins::call(&case, args, named, line)? {
                            *expr = built;
                        }
                    }
                    // `Option.default()` is a function of the type.
                    Some(false) if path[0].starts_with(char::is_uppercase) => return no_case(union, &path[0]),
                    _ => {}
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// The same in a pattern: `Option.None` and `var Option.Some(x)`.
    pub(super) fn library_case_pattern(&self, pat: &mut Pattern) -> Result<()> {
        let PatKind::Case { path, items, .. } = &mut pat.kind else { return Ok(()) };
        let Some((union, case)) = path.split_once('.') else { return Ok(()) };
        let wrong = |message: String| Err(Error::new(pat.line, "bad-pattern", message));
        match self.library_case(union, case) {
            None => return Ok(()),
            Some(false) => return Err(Error::new(pat.line, "unknown-name", format!("`{union}` has no case called `{case}`"))),
            Some(true) if case == "None" && !items.is_empty() => return wrong("`None` holds nothing, so write it without brackets".to_string()),
            // `Result.Ok()` is the one that holds a `void`.
            Some(true) if case != "Some" && case != "None" && items.is_empty() => {
                items.push(Pattern { kind: PatKind::Nothing, line: pat.line, ty: Ty::Prim(Prim::Void) });
            }
            Some(true) if case != "None" && items.len() != 1 => return wrong(format!("the case `{case}` holds 1 value, so write `{path}(_)`, or `var {path}(x)` to name it")),
            Some(true) => {}
        }
        let kind = match (case, items.pop()) {
            ("Some", Some(item)) => PatKind::Some(Box::new(item)),
            ("Ok", Some(item)) => PatKind::Ok(Box::new(item)),
            ("Err", Some(item)) => PatKind::Err(Box::new(item)),
            _ => PatKind::None,
        };
        pat.kind = kind;
        Ok(())
    }

    pub(super) fn union_rewrite(&mut self, expr: &mut Expr, expect: Option<Ty>) -> Result<()> {
        let line = expr.line;
        let expected = expect.and_then(|ty| self.union_of(ty));
        match &mut expr.kind {
            ExprKind::Method { target, path, marked, args, .. } => {
                let mut parts = Vec::new();
                let mut root = &**target;
                while let ExprKind::Dot(inner, name) = &root.kind {
                    parts.insert(0, name.clone());
                    root = inner;
                }
                let ExprKind::Name(first) = &root.kind else { return Ok(()) };
                parts.insert(0, first.clone());
                parts.extend(path.iter().cloned());
                let Some((id, last)) = self.union_path(&parts) else { return Ok(()) };
                let info = self.types.unions[id].clone();
                if last == "all" && self.case_index(id, "all").is_none() {
                    if !info.is_enum {
                        let message = format!("`{}` is a `union`; only an `enum` has `all()`", info.name);
                        return Err(Error::new(line, "no-method", message));
                    }
                    if !args.is_empty() || *marked {
                        return Err(Error::new(line, "wrong-argument-count", "`all()` takes nothing"));
                    }
                    expr.kind = ExprKind::EnumAll(id);
                    return Ok(());
                }
                let Some(case) = self.case_index(id, &last) else {
                    let message = format!("`{}` has no case called `{last}`", info.name);
                    return Err(Error::new(line, "unknown-name", message));
                };
                if *marked {
                    return Err(Error::new(line, "wrong-mark", "building a case cannot panic"));
                }
                let args = std::mem::take(args);
                expr.kind = self.case_lit(id, case, args, line)?;
            }
            ExprKind::Dot(..) => {
                let mut parts = Vec::new();
                let mut root = &*expr;
                while let ExprKind::Dot(inner, name) = &root.kind {
                    parts.insert(0, name.clone());
                    root = inner;
                }
                let ExprKind::Name(first) = &root.kind else { return Ok(()) };
                parts.insert(0, first.clone());
                let Some((id, last)) = self.union_path(&parts) else { return Ok(()) };
                let Some(case) = self.case_index(id, &last) else {
                    let message = format!("`{}` has no case called `{last}`", self.types.unions[id].name);
                    return Err(Error::new(line, "unknown-name", message));
                };
                expr.kind = self.case_lit(id, case, Vec::new(), line)?;
            }
            ExprKind::Call { name, marked, args, .. } if !name.contains('.') => {
                if matches!(self.called(name), Some(Meaning::Local | Meaning::Global | Meaning::Function | Meaning::Struct(_))) {
                    return Ok(());
                }
                let name = name.clone();
                if let Some(id) = expected {
                    if let Some(case) = self.case_index(id, &name) {
                        if *marked {
                            return Err(Error::new(line, "wrong-mark", "building a case cannot panic"));
                        }
                        let args = std::mem::take(args);
                        expr.kind = self.case_lit(id, case, args, line)?;
                        return Ok(());
                    }
                }
            }
            ExprKind::Name(name) => {
                let name = name.clone();
                if self.lookup(&name).is_some() || self.const_at(&name).is_some() {
                    return Ok(());
                }
                if let Some(id) = expected {
                    if let Some(case) = self.case_index(id, &name) {
                        expr.kind = self.case_lit(id, case, Vec::new(), line)?;
                        return Ok(());
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// Is an argument of this call a case without the name of its union?
    pub(super) fn bare_case_in(&self, call: &Expr) -> bool {
        let (ExprKind::Call { args, .. } | ExprKind::Method { args, .. }) = &call.kind else { return false };
        args.iter().any(|arg| {
            let (ExprKind::Name(name) | ExprKind::Call { name, .. }) = &arg.value.kind else { return false };
            self.value_named(name).is_none() && !self.unions_with_case(name).is_empty()
        })
    }

    /// `Hit(0, 1)` where no union is expected, and the name means nothing else: an error when some union has that case (section 7).
    pub(super) fn bare_case_unknown(&self, name: &str, line: usize) -> Result<()> {
        let unions = self.unions_with_case(name);
        if let Some(first) = unions.first() {
            let message = format!("`{name}` is a case, but here the type is not known; write `{first}.{name}`");
            return Err(Error::new(line, "type-unknown", message));
        }
        Ok(())
    }

    /// The values of a case in the order of the declaration. Names work as for a function (section 3).
    fn case_lit(&mut self, union: usize, case: usize, args: Vec<Arg>, line: usize) -> Result<ExprKind> {
        let info = self.types.unions[union].cases[case].clone();
        let full = format!("{}.{}", self.types.unions[union].name, info.name);
        if args.iter().all(|arg| arg.name.is_none()) && args.len() != info.fields.len() {
            let message = if info.fields.is_empty() {
                format!("`{full}` holds nothing, so it takes no values")
            } else {
                format!("`{full}` takes {}, but got {}", info.fields.len(), args.len())
            };
            return Err(Error::new(line, "wrong-argument-count", message));
        }
        let sig = Sig {
            key: String::new(),
            line,
            id: DeclId::default(),
            params: info.fields.iter().map(|(_, ty)| *ty).collect(),
            names: info.fields.iter().enumerate().map(|(at, (name, _))| name.clone().unwrap_or_else(|| at.to_string())).collect(),
            defaults: vec![false; info.fields.len()],
            dots: vec![false; info.fields.len()],
            many: None,
            threads: Vec::new(),
            asks: Vec::new(),
            ret: VOID,
            panics: false,
            generics: Vec::new(),
        };
        let slots = Self::fill_arguments(&full, &sig, &args, line)?;
        let mut ordered: Vec<Option<Expr>> = vec![None; info.fields.len()];
        for (arg, at) in args.into_iter().zip(slots) {
            ordered[at] = Some(arg.value);
        }
        Ok(ExprKind::CaseLit { union, case, args: ordered.into_iter().map(|arg| arg.expect("every value is filled")).collect() })
    }

    /// The type of a built case. The values are checked in the order they are written.
    pub(super) fn case_lit_type(&mut self, union: usize, case: usize, args: &mut [Expr], line: usize, expect: Option<Ty>) -> Result<Ty> {
        // `Maybe.Yes(3)`: each type argument of the union is filled from the values and the use (step Gb).
        let filled = self.fresh_args(&self.types.unions[union].params.clone(), line);
        let own = self.types.con(Head::Union(union), filled);
        // The type that is expected fills them first, so a wrong value is a plain `type-mismatch`.
        if let Some(wanted) = expect.filter(|wanted| self.types.parts(*wanted).is_some_and(|(head, _)| head == Head::Union(union))) {
            self.unify(wanted, own, line, "the case")?;
        }
        let fields = self.types.case_fields(own, case);
        for (arg, (name, ty)) in args.iter_mut().zip(fields) {
            let ty = self.types.resolved(ty);
            let mut found = self.expr(arg, Some(ty))?;
            // A borrowed `Spot` or number stands for the value (spec issue 57).
            if self.copy_borrow(arg, ty) {
                found = arg.ty;
            }
            let what = match name {
                Some(name) => format!("the value `{name}`"),
                None => "this value".to_string(),
            };
            self.unify(ty, found, arg.line, &what)?;
            self.passed_on(arg);
        }
        Ok(own)
    }

    /// A bare name in a pattern that is a case of the union being matched becomes that case (section 7).
    pub(super) fn same_as_case(&self, name: &str, expected: Ty) -> Option<PatKind> {
        let union = self.union_of(expected)?;
        let case = self.case_index(union, name)?;
        Some(PatKind::Case { path: name.to_string(), items: Vec::new(), union, case })
    }

    /// `Hit(target, var damage)` as a pattern: the union comes from the value, the values go by position.
    pub(super) fn case_pattern(&mut self, pat: &mut Pattern, expected: Ty, binds: &mut Vec<(String, Local)>) -> Result<()> {
        let line = pat.line;
        let PatKind::Case { path, items, union, case } = &mut pat.kind else { unreachable!("only cases come here") };
        // A class of a joined error (`Err(var e: Missing)`): the case is known, and its name can have a `.`.
        let known = path.is_empty().then_some(*case);
        let parts: Vec<String> = match known {
            Some(case) => {
                *path = self.types.unions[*union].cases[case].name.clone();
                vec![path.clone()]
            }
            None => path.split('.').map(str::to_string).collect(),
        };
        let Some(id) = self.union_of(expected) else {
            let shown = self.types.describe(expected);
            let whole = matches!(self.types.parts(self.peel(expected).0), Some((Head::Struct(_), _)));
            let message = if whole { format!("a pattern cannot take {shown} apart; give it a name, and read its fields") } else { format!("`{path}` is a case, but this value is {shown}") };
            return Err(Error::new(line, "type-mismatch", message));
        };
        let info = self.types.unions[id].clone();
        // `Command.Hit(...)` must name the union of the value.
        if parts.len() > 1 {
            match self.union_named(&parts[..parts.len() - 1].join(".")) {
                Some(named) if named == id => {}
                _ => {
                    let message = format!("`{path}` is not a case of `{}`", info.name);
                    return Err(Error::new(line, "type-mismatch", message));
                }
            }
        }
        let name = parts.last().expect("a case name");
        let Some(found) = known.or_else(|| self.case_index(id, name)) else {
            let close = info.cases.iter().find(|case| close_names(&case.name, name)).map(|case| format!(", did you mean `{}`?", case.name)).unwrap_or_default();
            let message = format!("`{}` has no case called `{name}`{close}", info.name);
            return Err(Error::new(line, "unknown-name", message));
        };
        *union = id;
        *case = found;
        let fields = self.types.case_fields(self.peel(expected).0, found);
        if items.len() != fields.len() {
            let message = format!("the case `{name}` holds {}, but this pattern has {}", fields.len(), items.len());
            return Err(Error::new(line, "bad-pattern", message));
        }
        // Matching on a borrow gives borrows of the values that cannot be copied: `&mut` ones on an `&mut`.
        let how = match self.types.parts(expected) {
            Some((Head::Ref, _)) => Some(false),
            Some((Head::RefMut, _)) => Some(true),
            _ => None,
        };
        for (at, (item, (_, ty))) in items.iter_mut().zip(&fields).enumerate() {
            if let PatKind::Bind { name: new, .. } = &item.kind {
                let other = fields.iter().enumerate().find(|(other_at, (other, _))| *other_at != at && other.as_deref() == Some(new.as_str()));
                if let Some((other_at, _)) = other {
                    let message = format!("`{new}` is the name of value {} of `{}`, but here it is in place {}", other_at + 1, info.cases[found].name, at + 1);
                    return Err(Error::new(item.line, "bad-pattern", message));
                }
            }
            // On `&mut` every value is an `&mut`, so it can be changed in place (section 7, "Borrowing works as in
            // Rust"). On `&` a value that can be copied is copied, which reads the same.
            let item_ty = match how {
                Some(true) => self.types.con(Head::RefMut, vec![*ty]),
                Some(false) => self.through_borrow(Some(false), *ty),
                None => *ty,
            };
            self.pattern(item, item_ty, binds)?;
        }
        Ok(())
    }
}

/// Two names that differ by one swap, one letter more or less, or one letter changed.
pub(super) fn close_names(a: &str, b: &str) -> bool {
    let (a, b): (Vec<char>, Vec<char>) = (a.chars().collect(), b.chars().collect());
    if a.len() == b.len() {
        let diffs: Vec<usize> = (0..a.len()).filter(|&i| a[i] != b[i]).collect();
        return diffs.len() == 1 || (diffs.len() == 2 && diffs[1] == diffs[0] + 1 && a[diffs[0]] == b[diffs[1]] && a[diffs[1]] == b[diffs[0]]);
    }
    let (short, long) = if a.len() < b.len() { (&a, &b) } else { (&b, &a) };
    long.len() == short.len() + 1 && (0..long.len()).any(|skip| long.iter().enumerate().filter(|(i, _)| *i != skip).map(|(_, c)| c).eq(short.iter()))
}
