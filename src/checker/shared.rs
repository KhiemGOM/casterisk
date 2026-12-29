//! A union has what all its cases have (spec section 7): it has a trait, or counts as a child of a class, when what each of its
//! cases holds does so itself. The same for a named union, for errors joined with `|`, and for `Result`.

use super::*;
use crate::types::{CaseImpl, ParamInfo};

/// A type with its type arguments filled in, for a question that makes no new types.
type Filled = (Ty, Vec<Ty>);

impl Checker {
    /// What each case holds. Nothing when a case holds no value or several: a pair of `T` is no `T`.
    fn held(&self, ty: Ty, args: &[Ty]) -> Option<Vec<Filled>> {
        let (head, _) = self.types.parts(ty)?;
        let (params, fields): (&[usize], Vec<Ty>) = match head {
            Head::Result => return Some(args.iter().map(|arg| (*arg, self.args_in(*arg))).collect()),
            Head::Union(id) => {
                let info = &self.types.unions[id];
                if info.cases.is_empty() || info.cases.iter().any(|case| case.fields.len() != 1) {
                    return None;
                }
                (&info.params, info.cases.iter().map(|case| case.fields[0].1).collect())
            }
            _ => return None,
        };
        Some(fields.into_iter().map(|field| {
            let ty = self.types.arg_for(field, params, args);
            let own = self.args_in(ty);
            // A type argument that was filled in has its own arguments already.
            let filled = if self.types.parts(field).is_some_and(|(head, _)| matches!(head, Head::Param(_))) { own } else { own.iter().map(|arg| self.types.arg_for(*arg, params, args)).collect() };
            (ty, filled)
        }).collect())
    }

    fn args_in(&self, ty: Ty) -> Vec<Ty> {
        self.types.parts(ty).map(|(_, args)| args).unwrap_or_default()
    }

    /// Does the type itself say something about this trait, in its header or in a block? Then that counts, and not its cases.
    fn says_trait(&self, owner: &str, name: &str) -> bool {
        self.owner_traits.get(owner).is_some_and(|all| all.iter().any(|(have, _)| have == name)) || self.cond_traits.iter().any(|cond| cond.class == owner && cond.name == name)
    }

    /// Does every method of the trait work when the real type is only known at run time, as behind `any`?
    fn works_through_any(&self, name: &str) -> bool {
        let Ok(family) = self.trait_family(name, 0) else { return false };
        self.trait_goes_down(name) && family.iter().all(|member| match self.trait_sigs.get(member) {
            Some(sig) => sig.methods.iter().all(|method| {
                matches!(method.self_kind, Some((true, _))) && method.generics.is_empty() && !method.params.iter().any(|ty| matches!(self.types.parts(*ty), Some((Head::Iter, _))))
            }),
            // Of what Rust supplies, every union has only its text.
            None => self.trait_shows(member, &mut Vec::new()) || family.iter().any(|other| self.only_text(other, member)),
        })
    }

    /// Does the trait `name` build on the trait `under`, which Rust supplies, only for the text of a value: `As<str>`?
    fn only_text(&self, name: &str, under: &str) -> bool {
        let decl = &self.trait_decls[name];
        let mut asked = decl.parents.iter().filter(|parent| self.parent_named(&decl.scope, parent).as_deref() == Some(under)).peekable();
        asked.peek().is_some() && asked.all(|parent| self.bound_shows(&decl.scope, parent, &mut Vec::new()))
    }

    /// The traits that a union has from its cases.
    pub(super) fn traits_of_cases(&self, ty: Ty, args: &[Ty]) -> Vec<(String, bool)> {
        let Some(held) = self.held(ty, args) else { return Vec::new() };
        let asked = (self.types.describe(ty), args.iter().map(|arg| self.types.describe(*arg)).collect::<Vec<_>>());
        // `union Tree { Leaf(One), Many(Vec<Tree>) }`: the answer for `Tree` is the one that the other cases give.
        if self.asking_cases.borrow().contains(&asked) {
            return self.trait_decls.keys().filter(|name| self.works_through_any(name)).map(|name| (name.clone(), false)).collect();
        }
        self.asking_cases.borrow_mut().push(asked);
        let mut all: Option<Vec<(String, bool)>> = None;
        for (ty, args) in held {
            // A borrow of a value is not the value.
            let has = if self.peel(ty).1.is_some() { Vec::new() } else { self.traits_with(ty, &args) };
            all = Some(match all {
                None => has,
                Some(all) => all.into_iter().filter_map(|(name, marked)| has.iter().find(|(have, _)| *have == name).map(|(_, bang)| (name, marked || *bang))).collect(),
            });
            if all.as_ref().is_some_and(Vec::is_empty) {
                break;
            }
        }
        self.asking_cases.borrow_mut().pop();
        let owner = self.trait_owner(ty).map(|(name, _, _)| name).unwrap_or_default();
        let mut all = all.unwrap_or_default();
        all.retain(|(name, _)| self.works_through_any(name) && !self.says_trait(&owner, name));
        let head = self.types.parts(ty).map(|(head, _)| head);
        self.case_traits.borrow_mut().extend(all.iter().map(|(name, _)| (match head { Some(Head::Union(id)) => Some(id), _ => None }, name.clone())));
        all
    }

    /// Does what each case holds give these type arguments to the trait?
    pub(super) fn cases_give_set(&self, ty: Ty, args: &[Ty], asks: &dyn Fn(Ty, &[Ty]) -> bool) -> bool {
        let asked = (format!("set {}", self.types.describe(ty)), args.iter().map(|arg| self.types.describe(*arg)).collect::<Vec<_>>());
        if self.asking_cases.borrow().contains(&asked) {
            return true;
        }
        let Some(held) = self.held(ty, args) else { return false };
        self.asking_cases.borrow_mut().push(asked);
        let all = held.into_iter().all(|(ty, args)| asks(ty, &args));
        self.asking_cases.borrow_mut().pop();
        all
    }

    /// The type arguments that every case gives to the trait, when the union has the trait from its cases.
    pub(super) fn sets_of_cases(&mut self, ty: Ty, trait_name: &str) -> Vec<(Vec<Ty>, bool)> {
        if !self.has_from_cases(ty, trait_name) {
            return Vec::new();
        }
        let held: Vec<Ty> = match self.types.parts(ty) {
            Some((Head::Result, parts)) => parts,
            Some((Head::Union(id), _)) => (0..self.types.unions[id].cases.len()).filter_map(|case| self.types.case_fields(ty, case).first().map(|(_, ty)| *ty)).collect(),
            _ => return Vec::new(),
        };
        let asked = (format!("sets {}", self.types.describe(ty)), Vec::new());
        self.asking_cases.borrow_mut().push(asked.clone());
        let mut all: Option<Vec<(Vec<Ty>, bool)>> = None;
        for one in held {
            if self.asking_cases.borrow().contains(&(format!("sets {}", self.types.describe(one)), Vec::new())) {
                continue;
            }
            let has = self.trait_args_all(one, trait_name);
            all = Some(match all {
                None => has,
                Some(all) => all.into_iter().filter_map(|(set, marked)| has.iter().find(|(other, _)| other.len() == set.len() && other.iter().zip(&set).all(|(a, b)| self.same_type(*a, *b))).map(|(_, bang)| (set, marked || *bang))).collect(),
            });
        }
        self.asking_cases.borrow_mut().retain(|have| *have != asked);
        all.unwrap_or_default()
    }

    /// Has this union the trait only because its cases have it?
    fn has_from_cases(&self, ty: Ty, trait_name: &str) -> bool {
        self.traits_of_cases(ty, &self.args_in(ty)).iter().any(|(name, _)| name == trait_name)
    }

    /// Has a union a method of this name that is its own: one it wrote, or one of the library?
    fn own_case_method(&mut self, ty: Ty, name: &str) -> bool {
        let owner = self.trait_owner(ty).map(|(name, _, _)| name).unwrap_or_default();
        let full = format!("{owner}.{name}");
        self.versions.contains_key(&full) || self.trait_only.contains_key(&full) || self.has_built_in(ty, name)
    }

    /// `pet.speak()` on a union that has the trait from its cases: the traits that have a method of this name, as bounds.
    pub(super) fn case_bounds(&mut self, ty: Ty, method: &str) -> Option<ParamInfo> {
        if !matches!(self.types.parts(ty), Some((Head::Union(_) | Head::Result, _))) || self.own_case_method(ty, method) {
            return None;
        }
        let mut bounds = self.traits_of_cases(ty, &self.args_in(ty));
        bounds.retain(|(name, _)| self.trait_sigs.get(name).is_some_and(|sig| sig.methods.iter().any(|have| have.name == method)));
        (!bounds.is_empty()).then(|| ParamInfo { name: self.types.describe(ty).trim_matches('`').to_string(), bounds, ..Default::default() })
    }

    // -- A child of a class -------------------------------------------------------------------------

    /// Is what each case holds the class behind `want`, or one below it?
    pub(super) fn cases_below(&mut self, have: Ty, want: Ty, line: usize) -> bool {
        let Some((Head::Union(id), _)) = self.types.parts(have) else { return false };
        if self.held(have, &self.args_in(have)).is_none() {
            return false;
        }
        let held: Vec<Ty> = (0..self.types.unions[id].cases.len()).map(|case| self.types.case_fields(have, case)[0].1).collect();
        if !held.into_iter().all(|ty| self.is_below(ty, want, line)) {
            return false;
        }
        if !self.case_children.iter().any(|(other, _)| self.same_type(*other, have)) {
            self.case_children.push((have, line));
        }
        true
    }

    /// The nearest class that the union counts as a child of, as `any Animal`.
    pub(super) fn parent_of_cases(&mut self, ty: Ty) -> Option<Ty> {
        let Some((Head::Union(_), _)) = self.types.parts(ty) else { return None };
        self.held(ty, &self.args_in(ty))?;
        let mut first = self.types.case_fields(ty, 0)[0].1;
        while let Some((Head::Union(_), _)) = self.types.parts(first) {
            self.held(first, &self.args_in(first))?;
            first = self.types.case_fields(first, 0)[0].1;
        }
        while let Some((Head::Struct(id), args)) = self.types.parts(first) {
            if self.struct_decls.get(id).is_some_and(|decl| decl.open) {
                let any = self.types.con(Head::AnyClass(id), args);
                if self.cases_below(ty, any, 0) {
                    return Some(any);
                }
            }
            first = self.parent_of_ty(first)?;
        }
        None
    }

    /// `farm.food` and `farm.eat(1)`: the union is opened to the object in it, as a `Box<any Animal>` is, when the class has the member.
    pub(super) fn open_cases(&mut self, target: &mut Box<Expr>, member: &str, method: bool) {
        let ty = match self.peek_type(target) {
            Some(ty) => ty,
            // `make().eat(1)`: what a call gives is known when the call is checked.
            None if matches!(target.kind, ExprKind::Call { .. } | ExprKind::Method { .. } | ExprKind::HandUp(_) | ExprKind::Index(..)) && self.types.unions.iter().any(|info| info.cases.iter().all(|case| case.fields.len() == 1)) => {
                let snapshot = self.snapshot();
                self.place_ok = true;
                let found = self.expr(&mut target.clone(), None).ok().map(|ty| self.types.resolved(ty));
                let Some(found) = found.filter(|ty| matches!(self.types.parts(self.peel(*ty).0), Some((Head::Union(_), _)))) else {
                    self.restore(snapshot);
                    return;
                };
                self.restore(snapshot);
                found
            }
            None => return,
        };
        let ty = self.peel(ty).0;
        if method && matches!(self.types.parts(ty), Some((Head::Union(_), _))) && self.own_case_method(ty, member) {
            return;
        }
        let Some(any) = self.parent_of_cases(ty) else { return };
        let Some((Head::AnyClass(id), _)) = self.types.parts(any) else { return };
        let class = self.types.structs[id].name.clone();
        let has = if method { self.catalog_method(&class, member).is_some() || self.inherited_method(&class, member).is_some() } else { self.find_field(id, member).is_some() };
        if has {
            let line = target.line;
            let inner = std::mem::replace(target, Box::new(Expr::new(ExprKind::Unit, line)));
            **target = Expr::typed(ExprKind::Unbox(inner), line, any);
        }
    }

    // -- For the writer -----------------------------------------------------------------------------

    /// What the program uses of all this, for the Rust: an `impl` for each trait that a union has from its cases, and one for each
    /// `open` class that it counts as a child of.
    pub(super) fn case_impls(&mut self) {
        let mut parents: Vec<(Ty, Vec<(usize, Vec<Ty>)>)> = Vec::new();
        for (ty, line) in std::mem::take(&mut self.case_children) {
            let lent = |this: &Self, ty: Ty| this.types.parts(ty).is_some_and(|(head, _)| this.types.hidden_lifetimes(&head) > 0);
            if lent(self, ty) || self.names_a_param(ty) || !self.args_in(ty).is_empty() {
                self.errors.push(Error::not_supported(line.max(1), &format!("{} as a child of a class, with a borrow or a type argument in it, is", self.types.describe(ty))));
                continue;
            }
            // `any Animal` may go up to `any` of each of its traits.
            self.traits_of(ty);
            let mut above = Vec::new();
            let mut at = self.parent_of_cases(ty);
            while let Some((Head::AnyClass(id), args)) = at.and_then(|ty| self.types.parts(ty)) {
                let class = self.types.con(Head::Struct(id), args.clone());
                above.push((id, args));
                at = self.parent_of_ty(class).and_then(|ty| self.types.parts(ty)).map(|(head, args)| match head {
                    Head::Struct(id) => self.types.con(Head::AnyClass(id), args),
                    head => self.types.con(head, args),
                });
            }
            parents.push((ty, above));
        }
        self.case_children.clear();
        self.types.case_parents = parents;
        let used = std::mem::take(&mut *self.case_traits.borrow_mut());
        for (of, name) in used {
            let Some(trait_at) = self.types.traits.iter().position(|def| def.name == name) else { continue };
            // A union that was made for a trial, and was put away, is not there any more.
            if let Some(id) = of {
                let Some(info) = self.types.unions.get(id) else { continue };
                let (params, name_of) = (info.params.clone(), info.name.clone());
                let own: Vec<Ty> = params.into_iter().map(|param| self.types.con(Head::Param(param), Vec::new())).collect();
                let ty = self.types.con(Head::Union(id), own.clone());
                let Some(held) = self.held(ty, &own) else { continue };
                if self.says_trait(&name_of, &name) || !held.iter().all(|(ty, args)| self.names_a_param(*ty) || self.traits_with(*ty, args).iter().any(|(have, _)| *have == name)) {
                    continue;
                }
            }
            self.types.case_impls.push(CaseImpl { of, trait_at });
        }
    }
}
