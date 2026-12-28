//! Overloading by bound (spec issue 107, decided (b)). Two versions of a free function may share their
//! argument shapes when one is more specific. The more specific one says so with `over fn`, and a call takes it
//! when it fits. Only exact types decide: a conversion never makes a version more specific (section 3).

use super::*;

/// How two places for an argument meet (`Checker::any_place`).
#[derive(Clone, Copy, PartialEq)]
enum Meets {
    /// No value fits both.
    Never,
    Same,
    FirstWider,
    SecondWider,
    /// Some values fit both, and each place takes values that the other one does not.
    Sometimes,
}

impl Checker {
    /// Could `general` be called with the argument types of `specific`, whatever its own type arguments are?
    /// The type arguments of `specific` stay as they are, with the bounds that are written. Without
    /// `with_bounds` only the shape of the arguments counts.
    pub(super) fn takes(&mut self, general: &Sig, specific: &Sig, with_bounds: bool) -> bool {
        if general.params.len() != specific.params.len() {
            return false;
        }
        let skip = self.same_owner(general, specific);
        let snapshot = self.snapshot();
        let before = self.checks.len();
        let general = self.instantiate(general.clone(), 0);
        let mut fits = general.params.iter().zip(&specific.params).skip(skip).all(|(wanted, given)| self.place_takes(*wanted, *given));
        if fits && with_bounds {
            // `V impl VecSpace<F>`: what came in for `V` says what `F` is.
            self.settle_bounds();
            let pending: Vec<Check> = self.checks[before..].to_vec();
            for check in pending {
                if let Check::Bound { ty, param, line } = check {
                    if self.check_bound(ty, param, line).is_err() {
                        fits = false;
                        break;
                    }
                }
            }
        }
        self.restore(snapshot);
        fits
    }

    /// Two methods of one type have the same `self`, so only the arguments after it count (1), else every one does (0). The
    /// type arguments of the type count as those of the version then: `eat(&i32)` is more specific than `eat(&T)`.
    fn same_owner(&self, a: &Sig, b: &Sig) -> usize {
        let own = |sig: &Sig| sig.names.first().is_some_and(|name| name == "self");
        usize::from(own(a) && own(b) && self.same_type(self.peel(a.params[0]).0, self.peel(b.params[0]).0))
    }

    /// Is there a set of types that both versions take? A type argument of the type around them is one type for both:
    /// `put(&T)` and `put(&Vec<T>)` never meet.
    fn meet(&mut self, a: &Sig, b: &Sig) -> bool {
        if a.params.len() != b.params.len() || self.apart(a, b) {
            return false;
        }
        let snapshot = self.snapshot();
        let before = self.checks.len();
        let (mut a, mut b) = (a.clone(), b.clone());
        let shared: Vec<usize> = a.generics.iter().copied().filter(|id| b.generics.contains(id)).collect();
        let mut map: HashMap<usize, Ty> = HashMap::new();
        for id in &shared {
            if self.types.params[*id].const_ty.is_none() {
                map.insert(*id, self.types.new_var(Kind::Any));
            }
        }
        for sig in [&mut a, &mut b] {
            sig.generics.retain(|id| !shared.contains(id));
            sig.params = sig.params.iter().map(|param| self.subst(*param, &map)).collect();
        }
        let (a, b) = (self.instantiate(a, 0), self.instantiate(b, 0));
        let mut fits = a.params.iter().zip(&b.params).all(|(x, y)| match self.types.parts(*y) {
            Some((Head::Iter, _)) => self.place_takes(*y, *x),
            _ => self.place_takes(*x, *y),
        });
        if fits {
            self.settle_bounds();
            for check in self.checks[before..].to_vec() {
                if let Check::Bound { ty, param, line } = check {
                    fits = fits && (self.types.is_unbound_any(ty) || self.check_bound(ty, param, line).is_ok());
                }
            }
        }
        self.restore(snapshot);
        fits
    }

    /// Compares the versions of each function, in the order of the text.
    pub(super) fn chain_checks(&mut self) {
        self.find_marks();
        for (name, key, over, earlier) in std::mem::take(&mut self.chain_later) {
            match self.chain_check(&name, over, &earlier, &key) {
                Ok(wins) => {
                    for (winner, loser) in wins {
                        self.over_beats.entry(winner).or_default().push(loser);
                    }
                }
                Err(error) => {
                    self.errors.push(error);
                    self.poisoned_items.insert(name);
                    self.chain_failed.insert(key.clone());
                    self.over_free.retain(|(other, _)| *other != key);
                }
            }
        }
    }

    /// A function against the versions before it. Gives the pairs `(winner, loser)` to remember.
    fn chain_check(&mut self, name: &str, over: bool, earlier: &[String], new_key: &str) -> Result<Vec<(String, String)>> {
        let sig = &self.fns[new_key].clone();
        let line = sig.line;
        let mut wins = Vec::new();
        for key in earlier {
            let other = self.fns[key].clone();
            if other.panics != sig.panics {
                continue;
            }
            if other.generics.is_empty() && sig.generics.is_empty() {
                if let Some(new_wins) = self.any_check(name, &other, sig, over, self.over_keys.contains(key))? {
                    wins.push(if new_wins { (new_key.to_string(), key.clone()) } else { (key.clone(), new_key.to_string()) });
                }
                continue;
            }
            // Versions in one class share its `T`, so they can differ in shape and still never meet.
            if sig.generics.iter().any(|id| other.generics.contains(id)) && !self.meet(&other, sig) {
                continue;
            }
            let new_fits_old = self.takes(&other, sig, true);
            let old_fits_new = self.takes(sig, &other, true);
            let old_over = self.over_keys.contains(key);
            match (new_fits_old, old_fits_new) {
                (true, true) => {
                    let message = format!(
                        "this version of `{}` takes the same arguments as the one on line {}; versions must differ in the number or the types of their arguments",
                        name, crate::files::line(other.line)
                    );
                    return Err(Error::new(line, "overlap", message));
                }
                (true, false) => {
                    if !over {
                        let message = format!(
                            "this version of `{}` takes fewer types than the one on line {}, so a call could fit both; write `over fn` to say that it is the more specific one",
                            name, crate::files::line(other.line)
                        );
                        return Err(Error::new(line, "overlap", message));
                    }
                    wins.push((new_key.to_string(), key.clone()));
                }
                (false, true) => {
                    if !old_over {
                        let message = format!(
                            "the version of `{}` on line {} takes fewer types than this one, so a call could fit both; write `over fn` on that one",
                            name, crate::files::line(other.line)
                        );
                        return Err(Error::new(line, "overlap", message));
                    }
                    wins.push((key.clone(), new_key.to_string()));
                }
                (false, false) => {
                    // The same shape with bounds that neither one contains: one type could have both (for now an error).
                    if !self.apart(&other, sig) && self.takes(&other, sig, false) && self.takes(sig, &other, false) {
                        let message = format!(
                            "this version of `{}` and the one on line {} have bounds that neither one contains, so one type could fit both; give a version for both bounds with `over fn`",
                            name, crate::files::line(other.line)
                        );
                        return Err(Error::new(line, "overlap", message));
                    }
                    if self.meet(&other, sig) {
                        let message = format!(
                            "this version of `{}` and the one on line {} could take the same arguments, and neither one takes fewer types in every place, so `over` cannot say which one is meant",
                            name, crate::files::line(other.line)
                        );
                        return Err(Error::new(line, "overlap", message));
                    }
                }
            }
        }
        Ok(wins)
    }

    /// Two versions where an argument is behind `any`: `&any Entity` takes every class below it, so it meets `&Boss` and
    /// `&any Boss` (section 3, rule 4). Gives whether the new one is the more specific, or nothing when no call fits both.
    fn any_check(&mut self, name: &str, old: &Sig, new: &Sig, over: bool, old_over: bool) -> Result<Option<bool>> {
        let lazy = |this: &Self, ty: Ty| matches!(this.types.parts(ty), Some((Head::Iter, _)));
        if !old.params.iter().chain(&new.params).any(|ty| self.behind_any(*ty) || lazy(self, *ty)) {
            return Ok(None);
        }
        let needed = |sig: &Sig| sig.defaults.iter().zip(0..).filter(|(default, at)| !**default && sig.many != Some(*at)).count();
        let shared = old.params.len().min(new.params.len());
        if needed(old).max(needed(new)) > shared {
            return Ok(None);
        }
        let mut places = Vec::new();
        for (a, b) in old.params.clone().into_iter().zip(new.params.clone()) {
            match self.any_place(a, b, new.line) {
                Meets::Never => return Ok(None),
                place => places.push(place),
            }
        }
        let (old_wider, new_wider) = (places.contains(&Meets::FirstWider), places.contains(&Meets::SecondWider));
        let message = match (old_wider, new_wider) {
            _ if places.contains(&Meets::Sometimes) || old_wider == new_wider || old.params.len() != new.params.len() => format!(
                "this version of `{name}` and the one on line {} could take the same arguments, and neither one takes fewer types in every place, so `over` cannot say which one is meant",
                crate::files::line(old.line)
            ),
            (true, _) if over => return Ok(Some(true)),
            (_, true) if old_over => return Ok(Some(false)),
            (true, _) => format!(
                "this version of `{name}` takes fewer types than the one on line {}, so a call could fit both; write `over fn` to say that it is the more specific one",
                crate::files::line(old.line)
            ),
            _ => format!("the version of `{name}` on line {} takes fewer types than this one, so a call could fit both; write `over fn` on that one", crate::files::line(old.line)),
        };
        Err(Error::new(new.line, "overlap", message))
    }

    /// `&any Entity`, `Box<any Named>`.
    fn behind_any(&self, ty: Ty) -> bool {
        let held = match self.types.parts(ty) {
            Some((Head::Ref | Head::RefMut | Head::Box, parts)) => self.types.parts(parts[0]),
            _ => None,
        };
        matches!(held, Some((Head::AnyClass(_) | Head::AnyTrait(..), _)))
    }

    /// Does a value of the one type fit where the other one is asked for? The type arguments of both are filled.
    fn place_takes(&mut self, wanted: Ty, given: Ty) -> bool {
        let lazy = |this: &Self, ty: Ty| match this.types.parts(ty) {
            Some((Head::Iter, item)) => Some(item[0]),
            _ => None,
        };
        // An `impl Iterator<T>` takes every list of these items (section 6).
        if let (Some(wanted), None) = (lazy(self, wanted), lazy(self, given)) {
            let Some(item) = self.loop_item(given) else { return false };
            if self.unify(wanted, item, 0, "an item").is_ok() {
                return true;
            }
            // A copy and its borrow stand in for each other (section 3, rule 6).
            let copy = |this: &Self, ty: Ty| this.types.copyable(ty) || this.types.is_unbound_any(ty);
            return match (self.types.parts(wanted), self.types.parts(item)) {
                (_, Some((Head::Ref, inner))) if copy(self, inner[0]) => self.unify(wanted, inner[0], 0, "an item").is_ok(),
                (Some((Head::Ref, inner)), _) if copy(self, item) => self.unify(inner[0], item, 0, "an item").is_ok(),
                _ => false,
            };
        }
        self.unify(wanted, given, 0, "an argument").is_ok()
    }

    /// Does a value of this type, given to an `impl Iterator<T>`, give these items?
    fn loops_over(&mut self, ty: Ty, wanted: Ty) -> bool {
        // A copy and its borrow stand in for each other (section 3, rule 6).
        self.loop_item(ty).is_some_and(|given| self.place_overlaps(given, wanted))
    }

    /// What a loop over a value of this type gives. Nothing when it cannot be looped over.
    fn loop_item(&mut self, ty: Ty) -> Option<Ty> {
        let (inner, borrowed) = self.peel(ty);
        Some(match self.types.parts(inner) {
            Some((Head::Vec | Head::Array(_) | Head::Slice, parts)) if borrowed.is_some() && !self.types.copyable(parts[0]) => self.ref_to(parts[0]),
            Some((Head::Vec | Head::Array(_) | Head::Slice, parts)) => parts[0],
            // `Set`, `Map` and `Deque` of std, and a class of the program that says how it is spread: the list that it gives.
            Some((Head::Struct(id), args)) => {
                let spread = self.fns.get(&format!("{}.to_spread", self.types.structs[id].name)).map(|sig| (sig.params[0], sig.ret));
                let spread = spread.and_then(|(taker, gives)| Some((self.types.parts(self.peel(taker).0)?.1, self.types.parts(gives)?)));
                match spread {
                    Some((own, (Head::Vec | Head::Array(_) | Head::Slice, parts))) => {
                        // The block of the method has type arguments of its own.
                        let own = own.into_iter().filter_map(|ty| match self.types.parts(ty) { Some((Head::Param(param), _)) => Some(param), _ => None });
                        let map = own.zip(args).collect();
                        self.types.subst(parts[0], &map)
                    }
                    _ => self.class_items(ty)?,
                }
            }
            _ => match self.kind(inner) {
                K::Str | K::RefStr => CHAR,
                K::Ascii | K::RefAscii => ACHAR,
                _ => self.kept_items(ty)?,
            },
        })
    }

    /// Can one value stand in both places, and which place takes more?
    fn any_place(&mut self, a: Ty, b: Ty, line: usize) -> Meets {
        if self.place_overlaps(a, b) {
            return Meets::Same;
        }
        // An `impl Iterator<T>` takes every list of these items (section 6).
        match (self.types.parts(a), self.types.parts(b)) {
            (Some((Head::Iter, item)), _) if self.loops_over(b, item[0]) => return Meets::FirstWider,
            (_, Some((Head::Iter, item))) if self.loops_over(a, item[0]) => return Meets::SecondWider,
            _ => {}
        }
        let (x, y) = match (self.types.parts(a), self.types.parts(b)) {
            (Some((Head::Ref | Head::RefMut, x)), Some((Head::Ref | Head::RefMut, y))) | (Some((Head::Box, x)), Some((Head::Box, y))) => (x[0], y[0]),
            _ => return Meets::Never,
        };
        let snapshot = self.snapshot();
        let below = |this: &mut Self, have: Ty, want: Ty| match this.types.parts(want) {
            Some((Head::AnyClass(_), _)) => this.is_below(have, want, line),
            Some((Head::AnyTrait(..), _)) => {
                let have = this.class_part(have).unwrap_or(have);
                this.has_for_any(have, want, line)
            }
            _ => false,
        };
        let (second_fits, first_fits) = (below(self, y, x), below(self, x, y));
        self.restore(snapshot);
        let open = |this: &Self, ty: Ty| match this.types.parts(ty) { Some((Head::AnyTrait(..), _)) => 2, Some((Head::AnyClass(_), _)) => 1, _ => 0 };
        match (second_fits, first_fits) {
            (true, _) => Meets::FirstWider,
            (_, true) => Meets::SecondWider,
            // A class can have both traits, and a class below `any Entity` can have the trait.
            _ if open(self, x) + open(self, y) > 2 => Meets::Sometimes,
            _ => Meets::Never,
        }
    }

    /// The methods with an `@` on an argument. The mark is one more method of that type, so it may not meet one that is there
    /// (section 3, "Calling with a dot").
    fn find_marks(&mut self) {
        let mut names: Vec<String> = self.versions.keys().cloned().collect();
        names.sort();
        for full in names {
            // The name after the class: `sort.by` of `shapes.Circle.sort.by`.
            let Some((at, _)) = full.match_indices('.').filter(|(at, _)| self.struct_ids.contains_key(&full[..*at]) || self.union_ids.contains_key(&full[..*at])).last() else { continue };
            let method = full[at + 1..].to_string();
            if method.starts_with("op_") {
                continue;
            }
            for key in self.versions[&full].clone() {
                let sig = self.fns[&key].clone();
                if crate::mode::std_line(sig.line) || sig.names.first().is_none_or(|name| name != "self") {
                    continue;
                }
                for at in (1..sig.dots.len()).filter(|at| sig.dots[*at]) {
                    let list = self.marks.entry(method.clone()).or_default();
                    if !list.contains(&full) {
                        list.push(full.clone());
                    }
                    let Some((Head::Struct(id) | Head::Union(id), _)) = self.types.parts(self.peel(sig.params[at]).0) else { continue };
                    let is_union = matches!(self.types.parts(self.peel(sig.params[at]).0), Some((Head::Union(_), _)));
                    let owner = if is_union { self.types.unions[id].name.clone() } else { self.types.structs[id].name.clone() };
                    // The version as the other type has it: the marked argument first.
                    let mut moved = sig.clone();
                    let ty = moved.params.remove(at);
                    let name = moved.names.remove(at);
                    let default = moved.defaults.remove(at);
                    moved.params.insert(0, ty);
                    moved.names.insert(0, name);
                    moved.defaults.insert(0, default);
                    moved.many = moved.many.map(|many| if many < at { many + 1 } else { many });
                    for other in self.versions.get(&format!("{owner}.{method}")).cloned().unwrap_or_default() {
                        let theirs = self.fns[&other].clone();
                        if other != key && theirs.panics == sig.panics && self.overlaps(&theirs, &moved) {
                            let message = format!(
                                "`@{}` gives `{owner}` a `{method}` that takes the same arguments as the one on line {}; rename one of them",
                                sig.names[at], crate::files::line(theirs.line)
                            );
                            self.errors.push(Error::new(sig.line.max(theirs.line), "overlap", message));
                        }
                    }
                }
            }
        }
    }

    /// `screen.draw(&circle)` where `Circle` has `fn draw(&self, @screen: &mut Screen)`: becomes the call of that method. A
    /// method that the type has itself is asked first; the two never both fit (`find_marks`).
    pub(super) fn marked_method(&mut self, expr: &mut Expr, expect: Option<Ty>) -> Result<()> {
        let ExprKind::Method { target, path, .. } = &expr.kind else { return Ok(()) };
        let (name, line) = (path.join("."), expr.line);
        let Some(all) = self.marks.get(&name).cloned().filter(|_| !crate::mode::std_line(line)) else { return Ok(()) };
        let mut target = (**target).clone();
        let mut typed = Vec::new();
        for full in all {
            let places: Vec<Ty> = self.versions[&full].iter().map(|key| &self.fns[key]).flat_map(|sig| sig.params.iter().zip(&sig.dots).skip(1).filter(|(_, dot)| **dot).map(|(ty, _)| self.peel(*ty).0)).collect();
            // The value is only looked at, as a place. A plain number is still open, so it fits any number type.
            let snapshot = self.snapshot();
            self.place_ok = true;
            if let Ok(ty) = self.expr(&mut target.clone(), None) {
                let ty = self.peel(self.types.resolved(ty)).0;
                if places.into_iter().any(|place| self.is_open_place(place) || self.unify(place, ty, line, "an argument").is_ok()) {
                    typed.push(full);
                }
            }
            self.restore(snapshot);
        }
        if typed.is_empty() {
            return Ok(());
        }
        let fits = |this: &mut Self, full: &str, levels: usize| {
            let snapshot = this.snapshot();
            let mut trial = expr.clone();
            let ok = this.dot_call(&mut trial, expect, full.to_string(), levels).is_ok() && matches!(trial.kind, ExprKind::Call { .. }) && this.expr(&mut trial, expect).is_ok();
            this.restore(snapshot);
            ok
        };
        let own = self.method_class(&mut target).and_then(|class| {
            let full = format!("{class}.{name}");
            if self.versions.contains_key(&full) { Some((full, 0)) } else { self.inherited_method(&class, &name) }
        });
        if own.as_ref().is_some_and(|(full, levels)| fits(self, full, *levels)) {
            return Ok(());
        }
        let (seen, hidden): (Vec<String>, Vec<String>) = typed.into_iter().partition(|full| self.visible(full, self.item_pub.get(full).copied().unwrap_or(false)));
        let mut fit: Vec<String> = seen.iter().filter(|full| fits(self, full, 0)).cloned().collect();
        // An `over fn` of a child repeats the mark and is no second version: the one nearest to the object is meant.
        let owner = |this: &Self, full: &str| this.struct_ids.get(&full[..full.len() - name.len() - 1]).copied();
        let all = fit.clone();
        fit.retain(|full| !all.iter().any(|other| other != full && matches!((owner(self, full), owner(self, other)), (Some(up), Some(down)) if self.is_ancestor(up, down))));
        if fit.len() == 1 {
            return self.dot_call(expr, expect, fit.remove(0), 0);
        }
        if fit.len() > 1 {
            let message = format!("more than one method fits this call: {}; write the call with the other value before the dot", fit.iter().map(|full| format!("`{full}`")).collect::<Vec<_>>().join(", "));
            return Err(Error::new(line, "ambiguous", message));
        }
        // Another way to read the call says better what is wrong.
        if own.is_some() || self.dot_target(&name.split('.').map(str::to_string).collect::<Vec<_>>(), line)?.is_some() {
            return Ok(());
        }
        match (seen.first(), hidden.first()) {
            (Some(full), _) if seen.len() == 1 => self.dot_call(expr, expect, full.clone(), 0),
            (Some(_), _) => {
                let message = format!("no method takes this value before the dot together with these arguments; there are {}", seen.iter().map(|full| format!("`{full}`")).collect::<Vec<_>>().join(", "));
                Err(Error::new(line, "no-match", message))
            }
            (_, Some(full)) => Err(Error::new(line, "not-visible", format!("`{full}` is private, so only the code in the class's `cat` can use it"))),
            _ => Ok(()),
        }
    }

    /// Does this place take more than one type: a type argument or `any`?
    fn is_open_place(&self, ty: Ty) -> bool {
        matches!(self.types.parts(ty), Some((Head::Param(_) | Head::AnyClass(_) | Head::AnyTrait(..), _)))
    }

    /// Is there an argument that no type fits in both versions? `Integer`, `Float` and `Span<T>` are traits that only
    /// built-in types have, and no type has two of them.
    fn apart(&self, a: &Sig, b: &Sig) -> bool {
        let closed = |ty: Ty| match self.types.parts(ty) {
            Some((Head::Param(id), _)) => {
                let info = &self.types.params[id];
                let key = info.bound_args.iter().map(|(name, _)| name.as_str()).find(|name| crate::native::built_in_only(name));
                key.or(info.int.then_some("int")).or(info.float.then_some("float"))
            }
            _ => None,
        };
        a.params.iter().zip(&b.params).any(|(x, y)| matches!((closed(*x), closed(*y)), (Some(p), Some(q)) if p != q))
    }

    /// An `over fn` with no less specific version to go with it replaces nothing.
    pub(super) fn over_partners(&mut self) {
        let free = self.over_free.clone();
        for (key, line) in free {
            if !self.over_beats.contains_key(&key) {
                let name = key.split('#').next().unwrap_or(&key).to_string();
                let message = format!("`over fn {name}` goes with a less specific version of `{name}`, and there is none");
                self.errors.push(Error::new(line, "nothing-to-override", message));
            }
        }
    }

    /// Among the versions that fit a call, the one that is more specific than all the others, if there is one.
    pub(super) fn chain_winner(&self, fit: &[String]) -> Option<String> {
        fit.iter()
            .find(|key| {
                let beaten = self.over_beats.get(*key);
                fit.iter().all(|other| other == *key || beaten.is_some_and(|list| list.contains(other)))
            })
            .cloned()
    }
}
