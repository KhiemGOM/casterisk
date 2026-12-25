//! Overloading by bound (spec issue 107, decided (b)). Two versions of a free function may share their
//! argument shapes when one is more specific. The more specific one says so with `over fn`, and a call takes it
//! when it fits. Only exact types decide: a conversion never makes a version more specific (section 3).

use super::*;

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
        let mut fits = general.params.iter().zip(&specific.params).skip(skip).all(|(wanted, given)| self.unify(*wanted, *given, 0, "an argument").is_ok());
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
        let mut fits = a.params.iter().zip(&b.params).all(|(x, y)| self.unify(*x, *y, 0, "an argument").is_ok());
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
            if other.panics != sig.panics || (other.generics.is_empty() && sig.generics.is_empty()) {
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
                        name, other.line
                    );
                    return Err(Error::new(line, "overlap", message));
                }
                (true, false) => {
                    if !over {
                        let message = format!(
                            "this version of `{}` takes fewer types than the one on line {}, so a call could fit both; write `over fn` to say that it is the more specific one",
                            name, other.line
                        );
                        return Err(Error::new(line, "overlap", message));
                    }
                    wins.push((new_key.to_string(), key.clone()));
                }
                (false, true) => {
                    if !old_over {
                        let message = format!(
                            "the version of `{}` on line {} takes fewer types than this one, so a call could fit both; write `over fn` on that one",
                            name, other.line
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
                            name, other.line
                        );
                        return Err(Error::new(line, "overlap", message));
                    }
                    if self.meet(&other, sig) {
                        let message = format!(
                            "this version of `{}` and the one on line {} could take the same arguments, and neither one takes fewer types in every place, so `over` cannot say which one is meant",
                            name, other.line
                        );
                        return Err(Error::new(line, "overlap", message));
                    }
                }
            }
        }
        Ok(wins)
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
