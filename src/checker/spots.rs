//! Chains and literals that are written as one call of what the class wrote: `list.at(spot).insert_after(x)`,
//! `map.entry(key).or_insert(x)`, `set.range(a..b)`, `Deck[a, b]`. No class is asked for by its name: the class wrote the
//! member that is called, or the chain stays as it is.

use super::*;

impl Checker {
    /// `list.at(spot).insert_after(x)` is one call, `list.at.insert_after(spot, x)`, of a class that wrote `cat fn at` with that
    /// member and no function `at` by itself. So no borrow is kept between the two parts. A chain may be longer:
    /// `map.entry(key).and_modify(f).or_insert(x)` is `map.entry.and_modify.or_insert(key, f, x)`. On a field, `.order.at(spot)` has
    /// the path `["order", "at"]`.
    pub(super) fn desugar_chain(&mut self, expr: &mut Expr) -> Result<()> {
        // The parts from the last to the first, as far as they could be one.
        let ExprKind::Method { target, path, .. } = &expr.kind else { return Ok(()) };
        if path.len() != 1 || !matches!(target.kind, ExprKind::Method { .. }) {
            return Ok(());
        }
        let chains = self.chains();
        let mut names: Vec<String> = Vec::new();
        let mut inner = &*expr;
        while let ExprKind::Method { target, path, .. } = &inner.kind {
            let Some(name) = path.last() else { break };
            names.insert(0, name.clone());
            inner = target;
            if names.len() > 1 && chains.contains(&names.join(".")) {
                break;
            }
            if path.len() != 1 {
                return Ok(());
            }
        }
        if names.len() < 2 || !chains.contains(&names.join(".")) {
            return Ok(());
        }
        let mut first = &mut *expr;
        for _ in 1..names.len() {
            let ExprKind::Method { target, .. } = &mut first.kind else { return Ok(()) };
            first = target;
        }
        let ExprKind::Method { target, path, .. } = &mut first.kind else { return Ok(()) };
        self.settle_value(target, false)?;
        let mut chain = (**target).clone();
        for field in &path[..path.len() - 1] {
            let at_line = chain.line;
            chain = Expr::new(ExprKind::Dot(Box::new(chain), field.clone()), at_line);
        }
        // The class wrote the whole chain, and not its first part by itself.
        let Some(ty) = self.peek_type(&chain) else { return Ok(()) };
        if self.class_wrote(ty, &names.join(".")).is_none() || self.class_wrote(ty, &names[0]).is_some() {
            return Ok(());
        }
        // `range(a..b).all(f)` is no call of `range.all`, which takes nothing.
        let mut count = 0;
        let mut part = &*expr;
        for _ in 0..names.len() {
            let ExprKind::Method { target, args, .. } = &part.kind else { return Ok(()) };
            count += args.len();
            part = target;
        }
        if !self.class_takes(ty, &names.join("."), count) {
            return Ok(());
        }
        let mut all = Vec::new();
        let mut part = &mut *expr;
        for _ in 0..names.len() {
            let ExprKind::Method { target, args, .. } = &mut part.kind else { return Ok(()) };
            all.splice(0..0, std::mem::take(args));
            part = target;
        }
        let ExprKind::Method { marked, opens, .. } = &expr.kind else { return Ok(()) };
        expr.kind = ExprKind::Method { target: Box::new(chain), path: names, marked: *marked, args: all, opens: *opens };
        Ok(())
    }

    /// The functions of a class inside a `cat fn`, without the class: `at.insert_after`, `entry.and_modify.or_insert`.
    fn chains(&self) -> std::rc::Rc<HashSet<String>> {
        // The value of a field is checked before all functions are declared.
        let known = self.chain_names.borrow().clone();
        if known.0 == self.versions.len() {
            return known.1;
        }
        let of_class = |name: &String| {
            let (at, _) = name.match_indices('.').find(|(at, _)| self.struct_ids.contains_key(&name[..*at]))?;
            Some(name[at + 1..].to_string()).filter(|rest| rest.contains('.'))
        };
        let found: std::rc::Rc<HashSet<String>> = std::rc::Rc::new(self.versions.keys().filter_map(of_class).collect());
        *self.chain_names.borrow_mut() = (self.versions.len(), found.clone());
        found
    }

    /// A member of the `cat fn` with this name, when the class wrote one without a function for the name itself. The second part
    /// is true when a chain of the class goes on after a member too.
    pub(super) fn chain_after(&self, ty: Ty, name: &str) -> Option<String> {
        let front = format!("{name}.");
        let chains = self.chains();
        let mut rest: Vec<&str> = chains.iter().filter(|chain| self.class_wrote(ty, chain).is_some()).filter_map(|chain| chain.strip_prefix(&front)).collect();
        rest.sort_by_key(|rest| (rest.contains('.'), *rest));
        rest.first().map(|first| first.to_string())
    }

    /// Does one version of this function of the class take so many values?
    fn class_takes(&self, ty: Ty, member: &str, count: usize) -> bool {
        let Some((Head::Struct(id), _)) = self.types.parts(self.peel(ty).0) else { return false };
        let keys = self.versions.get(&format!("{}.{member}", self.types.structs[id].name));
        keys.into_iter().flatten().any(|key| self.fns[key].params.len() == count + 1)
    }

    /// The type arguments of a class that wrote the member `member` (`at.insert_after`), when `ty` is such a class.
    pub(super) fn class_wrote(&self, ty: Ty, member: &str) -> Option<Vec<Ty>> {
        let Some((Head::Struct(id), parts)) = self.types.parts(self.peel(ty).0) else { return None };
        let key = format!("{}.{member}", self.types.structs[id].name);
        (self.fns.contains_key(&key) || self.versions.contains_key(&key)).then_some(parts)
    }

    /// A class of std gives copies where its items can be copied, as a `Vec` does (spec section 9): `map.get(k)` is an
    /// `Option<V>` for numbers. C* has no way to write one method twice under two bounds, so std writes the copy version
    /// under a name of its own, `$get_copy`, and this calls it where its bounds hold. `get!(k)` opens the answer after that.
    pub(super) fn desugar_copy(&mut self, expr: &mut Expr) {
        let ExprKind::Method { target, path, marked, args, opens } = &mut expr.kind else { return };
        if self.copy_version {
            return;
        }
        let member = format!("${}_copy", path.join("_"));
        let Some(ty) = self.peek_type(target) else { return };
        let Some(parts) = self.class_wrote(ty, &member) else { return };
        let Some((Head::Struct(id), _)) = self.types.parts(self.peel(ty).0) else { return };
        let key = format!("{}.{member}", self.types.structs[id].name);
        let Some(sig) = self.fns.get(&key).or_else(|| self.versions.get(&key).and_then(|keys| keys.first()).and_then(|key| self.fns.get(key))) else { return };
        // The copy version asks `Copy` of some type arguments of the class: each of those can be copied here.
        let Some(own) = sig.params.first().map(|own| self.peel(*own).0) else { return };
        let Some((Head::Struct(_), asked)) = self.types.parts(own) else { return };
        let fits = asked.iter().zip(&parts).all(|(asked, given)| match self.types.parts(*asked) {
            Some((Head::Param(param), _)) if self.types.params[param].copy => self.types.copyable(self.types.resolved(*given)),
            _ => true,
        });
        if !fits {
            return;
        }
        let line = expr.line;
        let opened = *marked || *opens;
        let target = std::mem::replace(target, Box::new(Expr::new(ExprKind::Unit, line)));
        let mut result = ExprKind::Method { target, path: vec![member], marked: false, args: std::mem::take(args), opens: false };
        if opened {
            result = ExprKind::Method { target: Box::new(Expr::new(result, line)), path: vec!["unwrap".to_string()], marked: true, args: Vec::new(), opens: false };
        }
        expr.kind = result;
    }

    /// `Deck[a, b]` is a call of the `fn [,]` that the class wrote, `Reg["k": 1]` of its `fn [:]`, and `Row[0; n]` of its
    /// `fn [;]` (section 5, "Brackets"). A `[k: v]` with no name in front is the same call on the class that is expected.
    /// The items go in as one list, so a spread inside works as in a `Vec[...]`.
    pub(super) fn desugar_literal(&mut self, expr: &mut Expr, expect: Option<Ty>) -> Result<()> {
        let line = expr.line;
        if let ExprKind::MapLit { keys, values } = &mut expr.kind {
            let Some((Head::Struct(id), _)) = expect.and_then(|want| self.types.parts(self.types.resolved(want))) else { return Ok(()) };
            let class = self.types.structs[id].name.clone();
            if !self.fns.contains_key(&format!("{class}.op_pairs")) {
                return Ok(());
            }
            expr.kind = ExprKind::ClassLit { class: format!("glob.{class}"), items: std::mem::take(keys), values: Some(std::mem::take(values)), counts: None };
        }
        let ExprKind::ClassLit { class, items, values, counts } = &mut expr.kind else { return Ok(()) };
        // The nearest name counts, also when it is no class.
        let other = match self.value_named(class) {
            Some(Meaning::Function) => Some("a function"),
            Some(Meaning::Cat) => Some("a `cat`"),
            Some(Meaning::Union(_)) => Some("a union or an enum"),
            _ => None,
        };
        if let Some(kind) = other {
            return Err(Error::new(line, "not-a-value", format!("`{class}` is {kind} here, so it has no items; a class further out needs its path, as in `glob.{class}[...]`")));
        }
        let Some(id) = self.struct_named(class) else {
            return Err(Error::new(line, "unknown-name", format!("there is no class `{class}` here")));
        };
        let full = self.types.structs[id].name.clone();
        let has = |this: &Self, op: &str| this.fns.contains_key(&format!("{full}.{op}")) || this.versions.contains_key(&format!("{full}.{op}"));
        let only_spreads = items.iter().all(|item| matches!(item.kind, ExprKind::Spread { .. }));
        let (op, sign) = match (&values, &counts) {
            (_, Some(_)) => ("op_fill", "[;]"),
            (Some(_), _) => ("op_pairs", "[:]"),
            // Nothing, or spreads only: a class that is built from pairs takes these too.
            _ if only_spreads && !has(self, "op_list") && has(self, "op_pairs") => ("op_pairs", "[:]"),
            _ => ("op_list", "[,]"),
        };
        if !has(self, op) {
            let short = full.rsplit('.').next().unwrap_or(&full);
            return Err(Error::new(line, "no-method", format!("`{short}` did not write `fn {sign}`, so it cannot be built this way")));
        }
        if let Some(counts) = counts {
            if let Some(nested) = self.sizes_in_brackets(&full, class, &items[0], counts, line)? {
                *expr = nested;
                // One size is left in each pair of brackets, or a block with those.
                return self.desugar_literal(expr, expect);
            }
        }
        // `&name` where `name` is a text: the class keeps its own copy (the literal of a `Vec` takes `&str` items, a class does not).
        let owned = |this: &Self, item: &mut Expr| {
            let borrowed_text = matches!(&item.kind, ExprKind::Unary(UnOp::Borrow, inner) if this.peek_type(inner).is_some_and(|ty| this.kind(ty) == K::Str));
            if borrowed_text {
                let ExprKind::Unary(_, inner) = std::mem::replace(&mut item.kind, ExprKind::Unit) else { unreachable!() };
                item.kind = ExprKind::Method { target: inner, path: vec!["clone".to_string()], marked: false, args: Vec::new(), opens: false };
            }
        };
        let mut items = std::mem::take(items);
        let args: Vec<Expr> = match (values.take(), counts.take()) {
            // `Tensor[0; 2; 3]`: the value and then each size, as plain arguments.
            (_, Some(counts)) => items.into_iter().chain(counts).collect(),
            // A spread (`&defaults...`) has no value: it stands in the list of pairs as it is.
            (Some(values), _) => {
                let pairs = items
                    .into_iter()
                    .zip(values)
                    .map(|(mut key, value)| match value {
                        Some(mut value) => {
                            owned(self, &mut key);
                            owned(self, &mut value);
                            Expr::new(ExprKind::Tuple(vec![key, value]), line)
                        }
                        None => key,
                    })
                    .collect();
                vec![Expr::new(ExprKind::VecLit(pairs), line)]
            }
            _ => {
                items.iter_mut().for_each(|item| owned(self, item));
                vec![Expr::new(ExprKind::VecLit(items), line)]
            }
        };
        let args = args.into_iter().map(|value| crate::ast::Arg { name: None, value }).collect();
        expr.kind = ExprKind::Call { name: format!("glob.{full}.{op}"), marked: false, args, opens: false, fills: Vec::new() };
        Ok(())
    }

    /// `X[v; a; b]` of a class whose only `fn [;]` takes one size and a value of any type is `X[X[v; b]; a]`, which this gives. A class
    /// that takes several sizes itself gets them all, and any other number of sizes is an error.
    fn sizes_in_brackets(&self, full: &str, class: &str, value: &Expr, counts: &[Expr], line: usize) -> Result<Option<Expr>> {
        let key = format!("{full}.op_fill");
        let sigs: Vec<&Sig> = match self.versions.get(&key) {
            Some(keys) => keys.iter().filter_map(|key| self.fns.get(key)).collect(),
            None => self.fns.get(&key).into_iter().collect(),
        };
        // Sizes that are collected are counted by the call.
        if sigs.is_empty() || sigs.iter().any(|sig| sig.many.is_some()) {
            return Ok(None);
        }
        let short = full.rsplit('.').next().unwrap_or(full);
        if let Some(spread) = counts.iter().find(|count| matches!(count.kind, ExprKind::Spread { .. })) {
            let message = format!("`{short}[x; n]` takes each size by itself, so nothing can be spread into it; a `fn [;]` with `sizes: usize...` takes a spread");
            return Err(Error::new(spread.line, "bad-spread", message));
        }
        if sigs.iter().any(|sig| sig.params.len() > counts.len() && sig.defaults.iter().skip(counts.len() + 1).all(|has| *has)) {
            return Ok(None);
        }
        if let [sig] = &sigs[..] {
            let any_value = matches!(sig.params.first().and_then(|ty| self.types.parts(*ty)), Some((Head::Param(_), _)));
            if any_value && sig.params.len() == 2 && self.types.resolved(sig.params[1]) == Ty::Prim(Prim::Usize) && counts.len() > 1 {
                let one = |value, count| ExprKind::ClassLit { class: class.to_string(), items: vec![value], values: None, counts: Some(vec![count]) };
                return Ok(Some(crate::ast::nested_fill(value.clone(), counts.to_vec(), line, one)));
            }
        }
        let mut takes: Vec<usize> = sigs.iter().map(|sig| sig.params.len().saturating_sub(1)).collect();
        takes.sort_unstable();
        let last = *takes.last().expect("not empty");
        let takes = takes.iter().map(usize::to_string).collect::<Vec<_>>().join(" or ");
        let message = format!("`{short}[x; ...]` takes {takes} size{}, but got {}", if last == 1 { "" } else { "s" }, counts.len());
        Err(Error::new(line, "wrong-argument-count", message))
    }

    /// `bag.range(a..b)` on a class that wrote `cat fn range`: a range written in place is turned into the call of a catalog,
    /// `bag.range.between(a, b)`, `range.between_incl`, `range.from`, `range.to`, `range.to_incl` or `range.all`. With a range that
    /// leaves out its start they are `range.after_to(a, b)`, `range.after_to_incl` and `range.after`.
    pub(super) fn desugar_range(&mut self, expr: &mut Expr) -> Result<()> {
        let ExprKind::Method { target, path, args, .. } = &mut expr.kind else { return Ok(()) };
        // `range(a..b)`, and `range.&mut(a..b)` of a `SortedMap` (written `range_mut`).
        let mutable = path.len() >= 2 && path[path.len() - 2] == "range" && path[path.len() - 1] == "&mut";
        if (path.last().map(String::as_str) != Some("range") && !mutable) || args.len() != 1 {
            return Ok(());
        }
        self.settle_value(target, false)?;
        let owner = if mutable { path.len() - 2 } else { path.len() - 1 };
        let mut chain = (**target).clone();
        for field in &path[..owner] {
            let at_line = chain.line;
            chain = Expr::new(ExprKind::Dot(Box::new(chain), field.clone()), at_line);
        }
        let (name, values): (&str, Vec<Expr>) = match &args[0].value.kind {
            ExprKind::Range { from, to, inclusive, after } => {
                let name = match (after, inclusive) {
                    (false, false) => "between",
                    (false, true) => "between_incl",
                    (true, false) => "after_to",
                    (true, true) => "after_to_incl",
                };
                (name, vec![(**from).clone(), (**to).clone()])
            }
            ExprKind::OpenRange { from: Some(from), to: None, after, .. } => (if *after { "after" } else { "from" }, vec![(**from).clone()]),
            ExprKind::OpenRange { from: None, to: Some(to), inclusive, .. } => (if *inclusive { "to_incl" } else { "to" }, vec![(**to).clone()]),
            ExprKind::OpenRange { from: None, to: None, .. } => ("all", Vec::new()),
            _ => return Ok(()),
        };
        // The class wrote `cat fn range` with this member.
        let family = if mutable { "range_mut" } else { "range" };
        if !self.peek_type(&chain).is_some_and(|ty| self.class_wrote(ty, &format!("{family}.{name}")).is_some()) {
            return Ok(());
        }
        let line = expr.line;
        let ExprKind::Method { marked, opens, .. } = &expr.kind else { return Ok(()) };
        let (marked, opens) = (*marked, *opens);
        // `range(a..b)` is the short way of `range.between(&a, &b)`, so the bounds are borrowed by the rewrite (spec section 2, "Copying").
        let values = values.into_iter().map(|value| {
            let value = if matches!(value.kind, crate::ast::ExprKind::Unary(crate::ast::UnOp::Borrow | crate::ast::UnOp::BorrowMut, _)) { value } else { Expr::new(crate::ast::ExprKind::Unary(crate::ast::UnOp::Borrow, Box::new(value)), line) };
            crate::ast::Arg { name: None, value }
        }).collect();
        expr.kind = ExprKind::Method { target: Box::new(chain), path: vec![family.to_string(), name.to_string()], marked, args: values, opens };
        Ok(())
    }
}
