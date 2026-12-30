//! Inheritance (slice 4, step I): the class tree, the fields and methods that come from a parent, and `prot`
//! (section 5, "Inheritance" and "Privacy").
//!
//! A child holds its parent as a hidden first field, called `BASE`. So the places of its own fields are right
//! by themselves, and `boss.name` is the field `name` of the field `0` of `boss`.

use super::*;

/// The name of the hidden field that holds the parent. It cannot be written in C\*.
pub(crate) const BASE: &str = "#base";

/// One field of a class, its parents' included: the name, the type, the class that declares it and its place
/// there.
pub(super) struct FlatField {
    pub name: String,
    pub ty: Ty,
    pub owner: usize,
    pub index: usize,
}

/// The twin of a free constructor, for a call that leaves out the start value of a property.
pub(super) const LEFT_OUT: &str = "$left_out";

/// The argument of the twin that says that the property has a value from the caller.
pub(super) fn given_name(property: &str) -> String {
    format!("__given_{property}")
}

/// The operators that take another object of the class itself.
const COMPARING: &[&str] = &["op_eq", "op_lt", "op_gt", "op_le", "op_ge"];

impl Checker {
    /// `class Boss inher Entity`: finds the parent of each class, once every class has its place.
    pub(super) fn class_parents(&mut self, program: &Program) {
        self.parents = vec![None; self.types.structs.len()];
        self.parent_tys = vec![None; self.types.structs.len()];
        self.types.tree.ops = vec![Default::default(); self.types.structs.len()];
        for decl in self.struct_decls.clone() {
            let Some((parent, line)) = &decl.parent else { continue };
            let Some(&id) = self.struct_ids.get(&decl.name) else { continue };
            self.scope = decl.scope.clone();
            let _file = crate::files::at(*line);
            match self.struct_named(parent) {
                Some(found) if !self.types.structs[found].class || self.types.structs[found].data => {
                    let message = format!("`{parent}` is a `struct`, which has no children; only a class can be a parent");
                    self.errors.push(Error::new(*line, "wrong-kind", message));
                }
                Some(found) if !self.struct_decls[found].open => {
                    let message = format!("`{parent}` is not `open`, so it cannot have children; write `open class {}`", self.types.structs[found].name);
                    self.errors.push(Error::new(*line, "closed-class", message));
                }
                Some(found) => {
                    self.parents[id] = Some(found);
                    // The type of the parent, with the type arguments that the child wrote (step C6).
                    let named = TypeName { name: parent.clone(), borrowed: false, mutable: false, args: decl.parent_args.clone(), size: None, line: *line };
                    // The type arguments of the child itself may be used: `class Sub<U> inher Box2<U>` (step C6b).
                    let map = self.params_map(&self.types.structs[id].params.clone());
                    self.type_params.push(map);
                    let resolved = self.resolve_type(&named);
                    self.type_params.pop();
                    match resolved {
                        Ok(ty) => self.parent_tys[id] = Some(ty),
                        Err(error) => {
                            self.parents[id] = None;
                            self.errors.push(error);
                        }
                    }
                }
                // The traits are not read yet here, so their names come from the program.
                None if crate::files::levels(&decl.scope, parent).any(|full| program.traits.iter().any(|item| item.name == full)) => {
                    let short = decl.name.rsplit('.').next().unwrap_or(&decl.name);
                    let message = format!("`{parent}` is a trait, not a class, so it cannot be a parent; write `class {short} impl {parent}`");
                    self.errors.push(Error::new(*line, "wrong-kind", message));
                }
                None if self.union_named(parent).is_some() => {
                    let message = format!("`{parent}` is not a class, so it cannot be a parent; a trait is taken with `impl`");
                    self.errors.push(Error::new(*line, "wrong-kind", message));
                }
                None => {
                    let message = format!("there is no class called `{parent}`");
                    self.errors.push(Error::new(*line, "unknown-name", message));
                }
            }
        }
        // A class cannot be its own parent, near or far.
        for id in 0..self.parents.len() {
            let mut at = id;
            let mut steps = 0;
            while let Some(next) = self.parents[at] {
                steps += 1;
                if next == id {
                    let message = format!("`{}` would be its own parent: the parents go round in a circle", self.types.structs[id].name);
                    self.errors.push(Error::new(self.struct_decls[id].line, "cycle", message));
                    self.parents[id] = None;
                    break;
                }
                if steps > self.parents.len() {
                    break;
                }
                at = next;
            }
        }
        self.scope.clear();
    }

    /// The type of the parent of a type with its arguments put in: `Box2<i32>` for `IntBox` (step C6).
    pub(super) fn parent_of_ty(&mut self, ty: Ty) -> Option<Ty> {
        let (Head::Struct(id), args) = self.types.parts(ty)? else { return None };
        let parent = self.parent_tys.get(id).copied().flatten()?;
        let map: HashMap<usize, Ty> = self.types.structs[id].params.iter().copied().zip(args).collect();
        Some(if map.is_empty() { parent } else { self.types.subst(parent, &map) })
    }

    /// The parent `levels` steps up, as a type (step C6).
    pub(super) fn up_ty(&mut self, mut ty: Ty, levels: usize) -> Ty {
        for _ in 0..levels {
            match self.parent_of_ty(ty) {
                Some(parent) => ty = parent,
                None => break,
            }
        }
        ty
    }

    /// Is this `over fn` the more specific version of another one in its class, or was it already said that it is not?
    fn over_known(&self, key: &str) -> bool {
        self.over_beats.contains_key(key) || self.chain_failed.contains(key)
    }

    /// How many steps up `ancestor` is from `id`.
    pub(super) fn levels_between(&self, mut id: usize, ancestor: usize) -> usize {
        let mut levels = 0;
        while id != ancestor {
            let Some(parent) = self.parent_of(id) else { break };
            id = parent;
            levels += 1;
        }
        levels
    }

    pub(super) fn parent_of(&self, id: usize) -> Option<usize> {
        self.parents.get(id).copied().flatten()
    }

    /// Is `ancestor` the class itself, its parent, or a parent further up?
    pub(super) fn is_ancestor(&self, ancestor: usize, mut id: usize) -> bool {
        loop {
            if id == ancestor {
                return true;
            }
            match self.parent_of(id) {
                Some(parent) => id = parent,
                None => return false,
            }
        }
    }

    /// `fn Circle => default;` takes every field in order, the inherited ones first, as the free constructor does (section 5). A
    /// field with a written value may be left out. The parents are known by now, wherever they are and however they are named.
    pub(super) fn free_constructors(&self, program: &mut Program) {
        let mut twins = Vec::new();
        for function in program.functions.iter_mut().filter(|function| function.all_fields) {
            let mut at = self.struct_ids.get(&function.scope.join(".")).copied();
            let mut chain = Vec::new();
            while let Some(id) = at.filter(|_| chain.len() < self.struct_decls.len()) {
                chain.push(id);
                at = self.parents[id];
            }
            let fields = chain.iter().rev().flat_map(|id| &self.struct_decls[*id].fields);
            function.params = fields.map(|field| Param { name: field.name.trim_start_matches('#').to_string(), ty: field.ty.clone(), line: function.line, default: field.default.clone(), dot: false, resolved: Ty::Never, many: false }).collect();
            // A start value of a property that is left out is stored directly, and `set` runs only for a value that is given. So a
            // call that leaves one out goes to this twin, which has a `bool` for each such property (`leaves_out`).
            let fields = chain.iter().rev().flat_map(|id| &self.struct_decls[*id].fields);
            let starts: Vec<&str> = fields.filter(|field| field.default.is_some()).filter_map(|field| field.name.strip_prefix('#')).collect();
            if !starts.is_empty() {
                let mut twin = function.clone();
                twin.name = format!("{}.{LEFT_OUT}", function.scope.join("."));
                twin.key = twin.name.clone();
                let bool_ty = |line| TypeName { name: "bool".to_string(), borrowed: false, mutable: false, args: Vec::new(), size: None, line };
                twin.params.extend(starts.iter().map(|name| Param { name: given_name(name), ty: bool_ty(function.line), line: function.line, default: Some(Expr::new(ExprKind::Bool(false), function.line)), dot: false, resolved: Ty::Never, many: false }));
                twins.push(twin);
            }
        }
        program.functions.extend(twins);
    }

    /// Every field of a class, the parents' first, without the hidden one.
    pub(super) fn flat_fields(&mut self, id: usize) -> Vec<FlatField> {
        let mut fields = match self.parent_of(id) {
            Some(parent) => {
                let mut above = self.flat_fields(parent);
                // The type arguments that the child gave to the parent stand in its fields (step C6).
                if let Some((Head::Struct(_), args)) = self.parent_tys.get(id).copied().flatten().and_then(|ty| self.types.parts(ty)) {
                    let map: HashMap<usize, Ty> = self.types.structs[parent].params.iter().copied().zip(args).collect();
                    if !map.is_empty() {
                        for field in above.iter_mut() {
                            field.ty = self.types.subst(field.ty, &map);
                        }
                    }
                }
                above
            }
            None => Vec::new(),
        };
        for (index, (name, ty)) in self.types.structs[id].fields.iter().enumerate() {
            if name != BASE {
                fields.push(FlatField { name: name.clone(), ty: *ty, owner: id, index });
            }
        }
        fields
    }

    /// The value a field gets when it is left out, wherever in the tree it is declared.
    pub(super) fn flat_default(&self, field: &FlatField) -> Option<Expr> {
        self.struct_defaults.get(field.owner).and_then(|values| values.get(field.index)).cloned().flatten()
    }

    /// The field has a value of its own, and there was an error in it. That error is shown already.
    pub(super) fn default_failed(&self, field: &FlatField) -> bool {
        self.flat_default(field).is_none() && self.has_start(field)
    }

    /// Why the value of the field is not there. Each one is checked after those that it needs (`order.rs`), so one that is not
    /// checked yet needs itself. Else its error is shown already.
    pub(super) fn no_start(&self, field: &FlatField, line: usize) -> Error {
        if self.starts_known.contains(&field.owner) {
            return Error::poisoned(line);
        }
        let decl = &self.struct_decls[field.owner];
        let own = decl.fields.iter().find(|own| own.name == field.name).and_then(|own| own.default.as_ref()).map_or(line, |value| value.line);
        globals::circle(&format!("{}.{}", decl.name, field.name.trim_start_matches('#')), own)
    }

    /// The field has a value of its own, so it can be left out.
    pub(super) fn has_start(&self, field: &FlatField) -> bool {
        self.struct_decls[field.owner].fields.iter().any(|decl| decl.name == field.name && decl.default.is_some())
    }

    /// `boss.name`: the class that declares the field, how many steps up it is, and its place there.
    pub(super) fn find_field(&self, id: usize, name: &str) -> Option<(usize, usize, usize)> {
        let mut at = id;
        let mut levels = 0;
        loop {
            if let Some(index) = self.types.structs[at].fields.iter().position(|(field, _)| field == name && field != BASE) {
                return Some((at, levels, index));
            }
            at = self.parent_of(at)?;
            levels += 1;
        }
    }

    /// `inner` made into its parent part, `levels` steps up: `boss.0.0`.
    pub(super) fn base_part(&mut self, mut inner: Box<Expr>, mut id: usize, levels: usize) -> Box<Expr> {
        for _ in 0..levels {
            let parent = self.parent_of(id).expect("a parent");
            let line = inner.line;
            let child = self.peel(inner.ty).0;
            let mut part = Expr::new(ExprKind::Field(inner, STRUCT_FIELD), line);
            let plain = self.types.con(Head::Struct(parent), Vec::new());
            let is_struct = matches!(self.types.parts(child), Some((Head::Struct(_), _)));
            part.ty = if is_struct { self.parent_of_ty(child).unwrap_or(plain) } else { plain };
            inner = Box::new(part);
            id = parent;
        }
        inner
    }

    /// A field with the name of a parent's field, after all fields are known.
    pub(super) fn inherited_field_checks(&mut self) {
        for id in 0..self.types.structs.len() {
            let Some(parent) = self.parent_of(id) else { continue };
            let above: Vec<String> = self.flat_fields(parent).into_iter().map(|field| field.name.trim_start_matches('#').to_string()).collect();
            for field in self.struct_decls[id].fields.clone() {
                let name = field.name.trim_start_matches('#').to_string();
                if above.contains(&name) {
                    let message = format!("`{}` already has the field `{name}` from its parent", self.types.structs[id].name);
                    self.errors.push(Error::new(field.line, "name-taken", message));
                }
            }
        }
    }

    /// The version of a parent's method with these arguments, seen from a child: `types` are what the child's method takes.
    fn same_args(&self, keys: &[String], types: &[Ty], panics: bool, map: &HashMap<usize, Ty>) -> Option<String> {
        let none = HashMap::new();
        keys.iter()
            .find(|key| {
                let theirs = &self.fns[*key];
                theirs.panics == panics && theirs.params.len() == types.len() && theirs.params.iter().zip(types).skip(1).all(|(a, b)| self.same_filled(*b, &none, *a, map))
            })
            .cloned()
    }

    /// What the type arguments of a parent, maybe some steps up, are for a class.
    fn map_to_parent(&mut self, id: usize, parent: usize) -> HashMap<usize, Ty> {
        let params = self.types.structs[id].params.clone();
        let own: Vec<Ty> = params.iter().map(|param| self.types.con(Head::Param(*param), Vec::new())).collect();
        let mut ty = self.types.con(Head::Struct(id), own);
        while let Some((Head::Struct(at), args)) = self.types.parts(ty) {
            if at == parent {
                return self.types.structs[parent].params.iter().copied().zip(args).collect();
            }
            let Some(up) = self.parent_of_ty(ty) else { break };
            ty = up;
        }
        HashMap::new()
    }

    /// A child may write one more version of a method of its parent (Plan D9). Then the child gets the other versions of the
    /// parent too, as functions that call `super`, so a call on the child sees all of them by the normal rules. It runs right
    /// after the functions are declared, the parents first, so a grandchild finds everything in its parent.
    pub(super) fn versions_of_parents(&mut self, program: &mut Program) {
        let mut order: Vec<usize> = (0..self.types.structs.len()).filter(|id| self.parent_of(*id).is_some()).collect();
        order.sort_by_key(|id| self.depth(*id));
        for id in order {
            let class = self.types.structs[id].name.clone();
            let mut names: Vec<String> = Vec::new();
            for function in program.functions.iter().filter(|function| self.block_type(&function.scope) == class) {
                let method = function.params.first().is_some_and(|param| param.name == "self") && self.fns.contains_key(&function.key);
                if method && !names.contains(&function.name) {
                    names.push(function.name.clone());
                }
            }
            for name in names {
                let short = name.rsplit('.').next().unwrap_or_default().to_string();
                if short == "drop" && self.types.tree.ops[id].drop {
                    continue;
                }
                // `a == b` and `a < b` take another object of the class itself, so the one of a parent is no other version of it.
                if COMPARING.contains(&short.as_str()) {
                    continue;
                }
                // The nearest parent with a method of this name.
                let mut above = self.parent_of(id);
                while let Some(parent) = above {
                    if self.method_with_self(&format!("{}.{short}", self.types.structs[parent].name)) {
                        break;
                    }
                    above = self.parent_of(parent);
                }
                let Some(parent) = above else { continue };
                let map = self.map_to_parent(id, parent);
                self.other_versions(program, id, &name, parent, &map);
            }
        }
    }

    fn other_versions(&mut self, program: &mut Program, id: usize, name: &str, parent: usize, map: &HashMap<usize, Ty>) {
        let short = name.rsplit('.').next().unwrap_or_default().to_string();
        let theirs = format!("{}.{short}", self.types.structs[parent].name);
        let parent_name = self.types.structs[parent].name.clone();
        let own = self.versions[name].clone();
        let keys: Vec<String> = self.versions[&theirs].iter().filter(|key| self.fns[*key].names.first().is_some_and(|name| name == "self")).cloned().collect();
        // Which one each of the child's versions replaces. With none of them new, nothing changes.
        let replaced: Vec<Option<String>> = own.iter().map(|key| self.same_args(&keys, &self.fns[key].params, self.fns[key].panics, map)).collect();
        // A child may drop the `!` of what it replaces (section 6), and a header that does not fit gets its own message.
        let one = keys.len() == 1 && own.len() == 1;
        let fits_no_mark = |this: &Self, at: usize| this.same_args(&keys, &this.fns[&own[at]].params, !this.fns[&own[at]].panics, map).is_some();
        let new: Vec<usize> = (0..own.len())
            .filter(|at| {
                let over = self.over_keys.contains(&own[*at]);
                replaced[*at].is_none() && !(over && fits_no_mark(self, *at)) && !(over && one && !self.is_general(&keys[0]))
            })
            .collect();
        // With one version there and one here, nothing is left to pass on.
        if new.is_empty() && keys.len() == 1 {
            return;
        }
        // A private method that the child cannot see is no version for it.
        let scope = self.types.structs[id].name.split('.').map(str::to_string).collect();
        let outer = std::mem::replace(&mut self.scope, scope);
        let seen = self.visible(&theirs, self.item_pub.get(&theirs).copied().unwrap_or(false));
        self.scope = outer;
        if !seen && !program.functions.iter().any(|function| function.prot && function.name == theirs) {
            return;
        }
        for key in &keys {
            if replaced.iter().flatten().any(|other| other == key) || own.iter().any(|mine| self.over_keys.contains(mine) && !self.fns[mine].panics && self.fns[key].panics && self.same_args(&[key.clone()], &self.fns[mine].params, true, map).is_some()) {
                continue;
            }
            let sig = self.fns[key].clone();
            let Some(place) = program.functions.iter().position(|function| function.key == *key) else { continue };
            let mut function = program.functions[place].clone();
            // The type arguments: the ones of the child, and then the ones of the function itself.
            let above = self.types.structs[parent].params.clone();
            let mine: Vec<usize> = sig.generics.iter().copied().filter(|id| !above.contains(id)).collect();
            // Their bounds may name a type argument of the class: `E impl Eats<F>` is `E impl Eats<i32>` in a child of `Bowl<i32>`.
            let (map, mine) = self.generics_below(&mine, map);
            let map = &map;
            let mut new_sig = sig.clone();
            let params = self.types.structs[id].params.clone();
            let own_args: Vec<Ty> = params.iter().map(|param| self.types.con(Head::Param(*param), Vec::new())).collect();
            let me = self.types.con(Head::Struct(id), own_args);
            let head = self.types.parts(sig.params[0]).expect("checked above").0;
            // `&T` where the child gives `str` for `T` is a `&str`, as if it was written so.
            let mut given = |ty: Ty| { let ty = self.subst(ty, map); self.lent_text(ty).unwrap_or(ty) };
            new_sig.params = sig.params.iter().map(|ty| given(*ty)).collect();
            new_sig.ret = given(sig.ret);
            new_sig.params[0] = if matches!(head, Head::Struct(_)) { me } else { self.types.con(head, vec![me]) };
            new_sig.generics = params.into_iter().chain(mine).collect();
            // Two versions without type arguments that one call could fit.
            let clash = own.iter().find(|mine| {
                let mine = &self.fns[*mine];
                let (open, other_open) = (mine.generics.len() > self.types.structs[id].params.len(), new_sig.generics.len() > self.types.structs[id].params.len());
                mine.panics == new_sig.panics && !open && !other_open && self.overlaps_after_self(mine, &new_sig)
            });
            if let Some(clash) = clash {
                let message = format!("this version of `{short}` could take the same arguments as the one of `{parent_name}` on line {}, and it is not the same; versions must differ in the number or the types of their arguments", crate::files::line(sig.line));
                self.errors.push(Error::new(self.fns[clash].line, "overlap", message));
                self.chain_failed.insert(clash.clone());
                continue;
            }
            let earlier = self.versions[name].clone();
            // A default reads the names around the class that wrote it.
            for at in (0..function.params.len()).filter(|at| function.params[*at].default.is_some()) {
                self.default_scopes.entry((function.id, at)).or_insert_with(|| function.scope.clone());
            }
            function.name = name.to_string();
            function.key = format!("{name}#{}", (earlier.len()..).find(|at| !self.fns.contains_key(&format!("{name}#{at}"))).expect("endless"));
            function.scope = self.types.structs[id].name.split('.').map(str::to_string).collect();
            function.generic_ids = new_sig.generics.clone();
            function.cond.clear();
            function.passes_on = true;
            let is_over = self.over_keys.contains(key);
            if !function.no_body {
                let args = function.params[1..].iter().map(|param| Arg { name: None, value: Expr::new(ExprKind::Name(param.name.clone()), sig.line) }).collect();
                let target = Box::new(Expr::new(ExprKind::Name("super".to_string()), sig.line));
                let call = Expr::new(ExprKind::Method { target, path: vec![short.clone()], marked: sig.panics, args, opens: false }, sig.line);
                function.body = Block { stmts: Vec::new(), tail: Some(Box::new(call)), line: sig.line, level: None };
                function.native = false;
                function.default_body = false;
            }
            self.chain_later.push((name.to_string(), function.key.clone(), is_over, earlier));
            if is_over {
                self.over_keys.insert(function.key.clone());
            }
            self.versions.get_mut(name).expect("the child has one").push(function.key.clone());
            *self.item_pub.entry(name.to_string()).or_insert(false) |= function.public;
            self.fns.insert(function.key.clone(), new_sig);
            program.functions.push(function);
        }
    }

    /// The type arguments of a function, once more for a child: their bounds are about the types that the child gives its parent.
    fn generics_below(&mut self, own: &[usize], map: &HashMap<usize, Ty>) -> (HashMap<usize, Ty>, Vec<usize>) {
        let first = self.types.params.len();
        let copies: Vec<_> = own.iter().map(|id| self.types.params[*id].clone()).collect();
        self.types.params.extend(copies);
        let new: Vec<usize> = (first..self.types.params.len()).collect();
        let mut map = map.clone();
        for (old, new) in own.iter().zip(&new) {
            let ty = self.types.con(Head::Param(*new), Vec::new());
            map.insert(*old, ty);
        }
        for id in &new {
            let mut info = self.types.params[*id].clone();
            info.bound_args.iter_mut().chain(&mut info.marked_args).flat_map(|(_, args)| args).chain(&mut info.iter_item).for_each(|ty| *ty = self.subst(*ty, &map));
            self.types.params[*id] = info;
        }
        (map, new)
    }

    /// Has this version an argument whose type is open, so that another version can take fewer types?
    fn is_general(&self, key: &str) -> bool {
        let sig = &self.fns[key];
        let mut inside = Vec::new();
        sig.params.iter().skip(1).for_each(|ty| self.params_in(*ty, &mut inside));
        !inside.is_empty()
    }

    /// The type arguments that a child gives to its parent must have the traits the parent asks for (step C6). Asked when it is known what
    /// each class wrote by itself, such as its `fn clone`.
    pub(super) fn parent_bounds(&mut self) {
        for id in 0..self.parent_tys.len() {
            let Some((Head::Struct(parent), args)) = self.parent_tys[id].and_then(|ty| self.types.parts(ty)) else { continue };
            let line = self.struct_decls[id].parent.as_ref().map_or(0, |(_, line)| *line);
            let params = self.types.structs[parent].params.clone();
            for (param, arg) in params.into_iter().zip(args) {
                if let Err(error) = self.check_bound(arg, param, line) {
                    self.errors.push(error);
                }
            }
        }
    }

    /// After all functions are declared: `over` and `open` (step Ib), a method with the name of a parent's one,
    /// unfinished classes, the `prot` members, and what the writer needs to know of the tree.
    pub(super) fn inherited_method_checks(&mut self, program: &mut Program) {
        self.types.tree.parents = self.parents.clone();
        self.trait_methods_visible();
        // What the parents compare or copy for the `=> default` of a class below.
        self.types.tree.part_of = vec![[false; 3]; self.types.structs.len()];
        for id in 0..self.types.structs.len() {
            let ops = &self.types.tree.ops[id];
            let mut wants = [ops.eq_default, ops.ord_default, ops.clone_default];
            let mut at = self.parent_of(id);
            while let Some(parent) = at {
                // What a parent wrote itself is used, and it looks at its own parents.
                let ops = &self.types.tree.ops[parent];
                wants = [wants[0] && ops.eq_written.is_none(), wants[1] && ops.ord_written.is_none(), wants[2] && ops.clone_written.is_none()];
                self.types.tree.part_of[parent] = std::array::from_fn(|which| self.types.tree.part_of[parent][which] || wants[which]);
                at = self.parent_of(parent);
            }
        }
        // The methods that mention `Self` are not inherited, as the version of the parent would leave out the fields of the child.
        for function in program.functions.iter().filter(|function| !crate::mode::std_line(function.line)) {
            let own = function.params.iter().skip(1).any(|param| names_self(&param.ty)) || function.ret.as_ref().is_some_and(names_self);
            if own && function.params.first().is_some_and(|param| param.name == "self") {
                self.self_methods.insert(function.name.clone());
            }
        }
        // The defaults that an `over fn` takes from the method it replaces.
        let mut defaults: Vec<(String, String)> = Vec::new();
        self.types.tree.open = self.struct_decls.iter().map(|decl| decl.open).collect();
        self.types.tree.above = (0..self.types.structs.len()).map(|id| self.classes_above(id)).collect();
        for id in 0..self.types.structs.len() {
            let own = self.types.structs[id].params.clone();
            self.types.tree.downs.insert((id, id), (0..own.len()).collect());
            for (parent, args) in self.types.tree.above[id].clone() {
                let theirs = self.types.structs[parent].params.clone();
                let places: Option<Vec<usize>> = own.iter().map(|param| (0..theirs.len()).find(|at| matches!(self.types.parts(args[*at]), Some((Head::Param(given), _)) if given == *param) && self.asks_no_more(*param, theirs[*at]))).collect();
                // A borrow that only the class below holds: the class above does not say how long it lives.
                let known = self.types.struct_lifetimes(id) == self.types.struct_lifetimes(parent);
                if let Some(places) = places.filter(|_| known) {
                    self.types.tree.downs.insert((parent, id), places);
                }
            }
        }
        let info: HashMap<String, (bool, bool, bool)> = program.functions.iter().map(|function| (function.key.clone(), (function.open, function.over, function.no_body))).collect();
        for function in &program.functions {
            if function.prot {
                self.prot_items.insert(function.name.clone());
            }
            if function.no_body {
                self.no_body.insert(function.key.clone());
            }
        }
        // The methods of each class, the parents first, so a child finds its parents' methods already sorted.
        let mut order: Vec<usize> = (0..self.types.structs.len()).collect();
        order.sort_by_key(|id| self.depth(*id));
        // A function in a catalog of the class (`fn go.fast`, `cat fn go { ... }`) is a method of it too.
        let owners: Vec<Option<usize>> = program.functions.iter().map(|function| (1..=function.scope.len()).rev().find_map(|depth| self.struct_ids.get(&function.scope[..depth].join(".")).copied())).collect();
        for id in order {
            let class = self.types.structs[id].name.clone();
            for function in program.functions.iter().zip(&owners).filter(|(_, owner)| **owner == Some(id)).map(|(function, _)| function) {
                if function.params.first().is_none_or(|param| param.name != "self") {
                    if function.open || function.over && !self.over_known(&function.key) {
                        let message = format!("`{}` has no `self`, so there is nothing to replace", function.name);
                        self.errors.push(Error::new(function.line, "wrong-kind", message));
                    }
                    continue;
                }
                // `attack`, or `go.fast` in a catalog.
                let short = function.name.strip_prefix(&format!("{class}.")).unwrap_or(&function.name).to_string();
                if function.open {
                    let by_value = self.fns.get(&function.key).is_some_and(|sig| !matches!(self.types.parts(sig.params[0]), Some((Head::Ref | Head::RefMut, _))));
                    let why = if !function.generics.is_empty() {
                        Some("has its own type arguments")
                    } else if by_value {
                        Some("takes `self` itself")
                    } else if self.fns.get(&function.key).is_some_and(|sig| sig.params.iter().any(|ty| matches!(self.types.parts(*ty), Some((Head::Iter, _))))) {
                        // It stands for a type argument too.
                        Some("takes an `impl Iterator`")
                    } else {
                        None
                    };
                    if let Some(why) = why {
                        let message = format!("`{short}` {why}, so it cannot be `open`: the real object is found while the program runs (section 5, \"`any`\")");
                        self.errors.push(Error::new(function.line, "wrong-kind", message));
                        continue;
                    }
                }
                // Two versions of an `open fn` each have their own place in the Rust trait: the key of the first `open` one.
                self.types.tree.methods.insert(function.key.clone(), (id, function.key.clone()));
                // What it takes is wrong already.
                if self.chain_failed.contains(&function.key) {
                    continue;
                }
                // A parent and a child both have a `drop`: both run, so it never replaces anything (step Da).
                if short == "drop" && self.types.tree.ops[id].drop {
                    continue;
                }
                // The nearest parent with a method of this name.
                let mut above = None;
                let mut at = self.parent_of(id).filter(|_| !COMPARING.contains(&short.as_str()));
                while let Some(parent) = at {
                    if let Some(theirs) = self.catalog_method(&self.types.structs[parent].name, &short) {
                        above = Some((parent, theirs));
                        break;
                    }
                    at = self.parent_of(parent);
                }
                // The version there that this one replaces: the one with the same arguments. One more version replaces none.
                let mut theirs_key = None;
                if let Some((parent, theirs)) = &above {
                    let map = self.map_to_parent(id, *parent);
                    let keys: Vec<String> = self.versions[theirs].clone();
                    let sig = self.fns.get(&function.key).cloned();
                    theirs_key = sig.as_ref().and_then(|sig| self.same_args(&keys, &sig.params, sig.panics, &map).or_else(|| self.same_args(&keys, &sig.params, !sig.panics, &map).filter(|_| function.over)));
                    let siblings = self.versions[&function.name].len() > 1;
                    if theirs_key.is_none() && siblings && (!function.over || self.over_known(&function.key)) {
                        above = None;
                    }
                    theirs_key = theirs_key.or_else(|| keys.first().cloned());
                }
                if (function.open || function.over && above.is_some()) && self.asks_more_than_class(id, &function.key) {
                    let word = if function.over { "over" } else { "open" };
                    let message = format!("`{word} fn {short}` in a block that asks more of a type argument than the class `{}` does, is", self.types.structs[id].name);
                    self.errors.push(Error::not_supported(function.line, &message));
                }
                let error = |code: &'static str, message: String| Error::new(function.line, code, message);
                let short = shown_name(&short);
                match above {
                    // The parent has a mistake that was told already.
                    None if function.over && self.struct_decls[id].parent.is_some() && self.parents[id].is_none() => {}
                    None if function.over && COMPARING.contains(&function.name.rsplit('.').next().unwrap_or_default()) && !self.over_known(&function.key) => {
                        let message = format!("`over fn {short}` replaces nothing: it takes another `{}`, and the one of a parent takes another parent; leave out the `over`", self.types.structs[id].name);
                        self.errors.push(error("nothing-to-override", message));
                    }
                    None if function.over && !self.over_known(&function.key) && self.asked_by_trait(id, &short) => {
                        let message = format!("`over fn {short}` replaces nothing: `{short}` comes from a trait of `{}`, not from a parent; write it without `over`", self.types.structs[id].name);
                        self.errors.push(error("nothing-to-override", message));
                    }
                    None if function.over && !self.over_known(&function.key) => {
                        let message = format!("`over fn {short}` replaces nothing: no parent of `{0}` has `{short}`, and no other version of `{short}` in `{0}` takes more types", self.types.structs[id].name);
                        self.errors.push(error("nothing-to-override", message));
                    }
                    None => {
                        if (function.open || function.no_body) && self.struct_decls[id].open {
                            self.types.tree.virtuals.insert(function.key.clone(), id);
                        }
                    }
                    // The other versions of the parent, passed on to the child: they stand for the parent's own ones.
                    Some(_) if function.passes_on => {
                        let key = theirs_key.expect("a version of the parent");
                        if let Some(root) = self.types.tree.virtuals.get(&key).copied() {
                            self.types.tree.virtuals.insert(function.key.clone(), root);
                            let place = self.types.tree.methods[&key].1.clone();
                            self.types.tree.methods.insert(function.key.clone(), (id, place));
                        }
                    }
                    Some((parent, theirs)) => {
                        let key = theirs_key.expect("a version of the parent");
                        let (open, over, no_body) = info.get(&key).copied().unwrap_or((false, false, false));
                        // `over` for a more specific version of the parent's class replaces nothing by itself.
                        let over = over && (!self.over_known(&key) || self.types.tree.virtuals.contains_key(&key));
                        let root = self.types.tree.virtuals.get(&key).copied();
                        let parent_name = self.types.structs[parent].name.clone();
                        // An `over fn` may drop the `!` but never add one: the parent promised not to panic (section 6).
                        let parent_marked = self.versions.get(&theirs).is_some_and(|keys| keys.iter().any(|key| self.fns[key].panics));
                        if function.over && function.panics && !parent_marked && !no_body {
                            let message = format!("`{parent_name}.{short}` cannot panic, so `over fn {short}!` cannot add the mark; write `fn {short}!` without `over` for a second function");
                            self.errors.push(error("wrong-mark", message));
                            continue;
                        }
                        if no_body {
                            // A method left unwritten: the child writes it, and nothing is replaced.
                            if function.over {
                                let message = format!("`{parent_name}.{short}` has no body, so nothing is replaced; write `fn {short}` without `over`");
                                self.errors.push(error("nothing-to-override", message));
                            }
                        } else if open || over {
                            if !function.over {
                                let message = format!("`{short}` replaces the `open fn` of `{parent_name}`, so it must be written `over fn {short}`");
                                self.errors.push(error("missing-over", message));
                            }
                        } else if function.over {
                            let message = format!("`{parent_name}.{short}` is not `open`, so it cannot be replaced");
                            self.errors.push(error("nothing-to-override", message));
                            continue;
                        } else {
                            let message = format!("`{class}` already has the method `{short}` from `{parent_name}`, which is not `open`, so it cannot be replaced");
                            self.errors.push(error("name-taken", message));
                            continue;
                        }
                        let map = self.map_to_parent(id, parent);
                        if let Err(error) = self.same_header(&function.key, &key, &map, function.line) {
                            self.errors.push(error);
                        }
                        if function.over {
                            if let Err(error) = self.over_visibility(function, &theirs, &parent_name) {
                                self.errors.push(error);
                            }
                            defaults.push((function.key.clone(), key.clone()));
                        }
                        if let Some(root) = root {
                            self.types.tree.virtuals.insert(function.key.clone(), root);
                            let place = self.types.tree.methods[&key].1.clone();
                            self.types.tree.methods.insert(function.key.clone(), (id, place));
                        }
                    }
                }
            }
        }
        self.over_defaults(program, defaults);
        // A class is unfinished while a method that a trait asks for has no body in it or its parents. A class
        // that is not `open` must write them, as nobody could finish it (section 5).
        self.types.tree.unfinished = vec![false; self.types.structs.len()];
        for id in 0..self.types.structs.len() {
            let missing = self.unwritten(id);
            if missing.is_empty() {
                continue;
            }
            self.types.tree.unfinished[id] = true;
            if !self.struct_decls[id].open {
                let short = self.types.structs[id].name.rsplit('.').next().unwrap_or_default().to_string();
                let message = format!("`{short}` must write {} that its parents leave: {}", if missing.len() == 1 { "a method" } else { "methods" }, missing.join(", "));
                self.errors.push(Error::new(self.struct_decls[id].line, "missing-method", message));
            }
        }
        for decl in &self.struct_decls {
            for field in &decl.fields {
                if field.prot {
                    self.prot_items.insert(format!("{}.{}", decl.name, field.name));
                }
            }
        }
    }

    /// A method that a trait asks for is visible wherever the trait is (section 5, "Privacy").
    fn trait_methods_visible(&mut self) {
        // A trait under a condition too: `Pack<T impl Copy> impl Drawable { .. }`.
        let under = self.cond_traits.iter().map(|cond| (cond.class.clone(), vec![(cond.name.clone(), cond.marked)]));
        for (owner, traits) in self.owner_traits.clone().into_iter().chain(under.collect::<Vec<_>>()) {
            for (name, _) in traits {
                for member in self.trait_family(&name, 0).unwrap_or_default() {
                    for method in self.trait_decls[&member].functions.iter().map(|function| function.name.clone()).collect::<Vec<_>>() {
                        // `sort.by_key` stands in the catalog `sort` of the class, and `sort` can be its `sort.sort`.
                        let short = method.rsplit('.').next().unwrap_or(&method);
                        for full in [format!("{owner}.{method}"), format!("{owner}.{method}.{short}")] {
                            if !self.versions.contains_key(&full) {
                                continue;
                            }
                            self.item_pub.insert(full.clone(), true);
                            for (dot, _) in full.match_indices('.').filter(|(dot, _)| *dot > owner.len()) {
                                self.cats.entry(full[..dot].to_string()).and_modify(|public| *public = true);
                            }
                        }
                    }
                }
            }
        }
    }

    /// An `over fn` is as visible as the method it replaces, or more (section 5, "Inheritance").
    fn over_visibility(&mut self, function: &Function, theirs: &str, parent: &str) -> Result<()> {
        let public = self.item_pub.get(theirs).copied().unwrap_or(false);
        let prot = self.prot_items.contains(theirs);
        if public && function.prot {
            let short = theirs.rsplit('.').next().unwrap_or(theirs);
            let message = format!("`{parent}.{}` is `pub`, and an `over fn` is never less visible; leave out the `prot`", shown_name(short));
            return Err(Error::new(function.line, "less-visible", message));
        }
        if public {
            self.item_pub.insert(function.name.clone(), true);
        } else if prot && !function.public {
            self.prot_items.insert(function.name.clone());
        }
        Ok(())
    }

    /// An `over fn` cannot change defaults (section 3), so it has the ones of the method it replaces. The parents come first.
    fn over_defaults(&mut self, program: &mut Program, pairs: Vec<(String, String)>) {
        for (mine, theirs) in pairs {
            let place = |key: &str| program.functions.iter().position(|function| function.key == *key);
            let (Some(mine_at), Some(theirs_at)) = (place(&mine), place(&theirs)) else { continue };
            for at in 1..program.functions[mine_at].params.len().min(program.functions[theirs_at].params.len()) {
                let theirs = program.functions[theirs_at].params[at].default.clone();
                let line = program.functions[mine_at].line;
                let there = self.default_scopes.get(&(program.functions[theirs_at].id, at)).unwrap_or(&program.functions[theirs_at].scope).clone();
                let mine_id = program.functions[mine_at].id;
                let param = &mut program.functions[mine_at].params[at];
                match (&param.default, theirs) {
                    (Some(own), other) if other.as_ref().is_none_or(|other| value_shape(own) != value_shape(other)) => {
                        let message = format!("an `over fn` cannot change the default of `{}`, so that every call on the same object gives the same answer; leave the default out", param.name);
                        self.errors.push(Error::new(line, "over-default", message));
                    }
                    (None, Some(other)) => {
                        param.default = Some(other);
                        self.default_scopes.insert((mine_id, at), there);
                        if let Some(sig) = self.fns.get_mut(&mine) {
                            sig.defaults[at] = true;
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    /// The method `attack` or `go.fast` of this class itself. `go` may also be the default of a catalog, `go.go`, and the other way round.
    pub(super) fn catalog_method(&self, class: &str, method: &str) -> Option<String> {
        let full = format!("{class}.{method}");
        let last = method.rsplit('.').next().unwrap_or(method);
        let ways = [Some(full.clone()), Some(format!("{full}.{last}")), full.strip_suffix(&format!(".{last}.{last}")).map(|front| format!("{front}.{last}"))];
        ways.into_iter().flatten().find(|way| self.method_with_self(way))
    }

    /// The classes above a class with their type arguments, as this class gives them, the nearest first.
    fn classes_above(&mut self, id: usize) -> Vec<(usize, Vec<Ty>)> {
        let own: Vec<Ty> = self.types.structs[id].params.clone().into_iter().map(|param| self.types.con(Head::Param(param), Vec::new())).collect();
        let mut ty = self.types.con(Head::Struct(id), own);
        let mut above = Vec::new();
        while let Some(up) = self.parent_of_ty(ty).filter(|_| above.len() < self.parents.len()) {
            let Some((Head::Struct(parent), args)) = self.types.parts(up) else { break };
            above.push((parent, args));
            ty = up;
        }
        above
    }

    /// Is this method in a block such as `Box2<T impl As<str>> { ... }`, with a bound that the class does not have? Then not
    /// every object of the class has the method, so the real object cannot be asked for its version.
    fn asks_more_than_class(&self, id: usize, key: &str) -> bool {
        let Some(own) = self.fns.get(key).and_then(|sig| sig.params.first()).map(|ty| self.peel(*ty).0) else { return false };
        let Some((Head::Struct(_), args)) = self.types.parts(own) else { return false };
        args.iter().zip(&self.types.structs[id].params).any(|(arg, param)| matches!(self.types.parts(*arg), Some((Head::Param(mine), _)) if !self.asks_no_more(mine, *param)))
    }

    /// Does the type argument `mine` ask for nothing that `theirs` does not ask for too?
    fn asks_no_more(&self, mine: usize, theirs: usize) -> bool {
        let (mine, theirs) = (&self.types.params[mine], &self.types.params[theirs]);
        let flags = |info: &crate::types::ParamInfo| [info.copy, info.clone, info.eq, info.ord, info.key, info.int, info.float, info.send, info.sync, info.atom, info.show];
        mine.bounds.iter().all(|(bound, _)| theirs.bounds.iter().any(|(other, _)| other == bound))
            && flags(mine).iter().zip(flags(theirs)).all(|(mine, theirs)| !mine || theirs)
            && mine.bound_args.iter().all(|bound| theirs.bound_args.contains(bound))
            && mine.built_in.iter().all(|kind| theirs.built_in.contains(kind))
            && (mine.iter_item.is_none() || mine.iter_item == theirs.iter_item)
            && mine.const_ty.is_some() == theirs.const_ty.is_some()
    }

    /// How many parents a class has above it.
    pub(super) fn depth(&self, mut id: usize) -> usize {
        let mut depth = 0;
        while let Some(parent) = self.parent_of(id) {
            depth += 1;
            id = parent;
            if depth > self.parents.len() {
                break;
            }
        }
        depth
    }

    /// The methods without a body that the nearest version, seen from this class, still leaves unwritten.
    fn unwritten(&self, id: usize) -> Vec<String> {
        let mut names: Vec<String> = Vec::new();
        let mut seen: Vec<String> = Vec::new();
        let mut at = Some(id);
        while let Some(class) = at {
            let prefix = format!("{}.", self.types.structs[class].name);
            let mut here: Vec<(&String, bool)> = self.versions.iter().filter(|(name, _)| name.strip_prefix(&prefix).is_some_and(|rest| !rest.contains('.'))).map(|(name, keys)| (name, keys.iter().any(|key| self.no_body.contains(key)))).collect();
            here.sort();
            for (name, no_body) in here {
                let short = name.rsplit('.').next().unwrap_or_default().to_string();
                if seen.contains(&short) {
                    continue;
                }
                seen.push(short.clone());
                if no_body {
                    names.push(short);
                }
            }
            at = self.parent_of(class);
        }
        names
    }

    /// The headers that had to wait for the body of the parent.
    pub(super) fn late_headers_check(&mut self) {
        for (mine, theirs, map, line) in std::mem::take(&mut self.late_headers) {
            let known = self.fns.get(&theirs).is_some_and(|sig| !matches!(self.types.resolved(sig.ret), Ty::Var(_)));
            if known {
                if let Err(error) = self.same_header(&mine, &theirs, &map, line) {
                    self.errors.push(error);
                }
            }
        }
    }

    /// `over fn` keeps the header of the method it replaces.
    /// `map` says what the type arguments of the parent are here: `put(&mut self, item: T)` is `put(&mut self, item: i32)`.
    fn same_header(&mut self, mine: &str, theirs_key: &str, map: &HashMap<usize, Ty>, line: usize) -> Result<()> {
        let (Some(mut mine), Some(mut theirs)) = (self.fns.get(mine).cloned(), self.fns.get(theirs_key).cloned()) else { return Ok(()) };
        let open = |this: &Self, ty: Ty| matches!(this.types.resolved(ty), Ty::Var(_));
        if !map.is_empty() && open(self, theirs.ret) {
            // `open fn top(&self) => .items.last();` in a class with type arguments: what it gives is known after its body, and
            // only then can the type arguments be put in.
            self.late_headers.push((mine.key, theirs.key, map.clone(), line));
            return Ok(());
        }
        for ty in theirs.params.iter_mut().skip(1).chain([&mut theirs.ret]) {
            *ty = self.types.subst(*ty, map);
        }
        if open(self, mine.ret) {
            // `over fn n(&self) => 2;`: it gives what the parent gives, and the body is checked against that.
            if open(self, theirs.ret) {
                self.parent_first.insert(mine.key.clone(), theirs.key.clone());
            }
            self.unify(theirs.ret, mine.ret, line, "the result")?;
            mine.ret = theirs.ret;
            self.fns.get_mut(&mine.key).expect("found above").ret = theirs.ret;
        }
        let (mine, theirs) = (&mine, &theirs);
        let text = |sig: &Sig| {
            let self_kind = match self.types.parts(sig.params[0]) {
                Some((Head::RefMut, _)) => "&mut self",
                Some((Head::Ref, _)) => "&self",
                _ => "self",
            };
            let rest: Vec<String> = sig.params[1..].iter().map(|ty| self.types.describe(*ty)).collect();
            (self_kind.to_string(), rest, self.types.describe(sig.ret))
        };
        // `-> i32` fits an `-> Option<i32>`, as for a method of a trait (section 6). The Rust trait then gives the good case.
        let (own, asked) = (text(mine), text(theirs));
        let mut wraps = self.types.tree.wraps.get(&theirs.key).cloned().unwrap_or_default();
        let more = match self.types.parts(theirs.ret) {
            Some((Head::Optional, parts)) => Some(("Some", parts[0])),
            Some((Head::Result, parts)) => Some(("Ok", parts[0])),
            _ => None,
        }
        .filter(|(_, good)| (&own.0, &own.1) == (&asked.0, &asked.1) && own.2 != asked.2 && self.types.describe(*good) == own.2);
        wraps.extend(more.map(|(good, _)| good));
        if !wraps.is_empty() {
            self.types.tree.wraps.insert(mine.key.clone(), wraps);
        }
        if more.is_none() && own != asked {
            let parent = theirs_key.split('#').next().unwrap_or(theirs_key);
            let short = parent.rsplit('.').next().unwrap_or(parent);
            let short = shown_name(short);
            // Only the result is another one: say both.
            let results = if (&own.0, &own.1) == (&asked.0, &asked.1) { format!(": that gives {}, and this gives {}", asked.2, own.2) } else { String::new() };
            let message = format!("`{short}` must take and give the same as `{}{short}`, which it replaces{results}", parent.strip_suffix(parent.rsplit('.').next().unwrap_or(parent)).unwrap_or_default());
            return Err(Error::new(line, "type-mismatch", message));
        }
        if asked.0 == "self" {
            // `wrong-kind` stands at the `open` already.
            return Err(Error::poisoned(line));
        }
        Ok(())
    }

    /// `super.attack()`: the nearest parent's method with a body, and how many steps up its class is.
    pub(super) fn super_method(&self, method: &str, line: usize) -> Result<(String, usize)> {
        let class = (1..=self.scope.len()).rev().find_map(|depth| self.struct_ids.get(&self.scope[..depth].join(".")).copied());
        let Some(class) = class.filter(|id| self.parent_of(*id).is_some()) else {
            return Err(Error::new(line, "unknown-name", "`super` is the parent of a class, so it works only in a method of a class with a parent"));
        };
        let mut at = self.parent_of(class);
        let mut levels = 1;
        while let Some(parent) = at {
            if let Some(full) = self.catalog_method(&self.types.structs[parent].name, method).filter(|full| !self.no_body_fn(full)) {
                return Ok((full, levels));
            }
            at = self.parent_of(parent);
            levels += 1;
        }
        let message = format!("no parent of `{}` writes a method `{method}`", self.types.structs[class].name);
        Err(Error::new(line, "no-method", message))
    }

    /// A method that a trait asks for and that an unfinished class leaves to its children.
    fn no_body_fn(&self, full: &str) -> bool {
        self.versions.get(full).is_some_and(|keys| keys.iter().all(|key| self.types.tree.methods.contains_key(key) && self.no_body.contains(key)))
    }

    /// There is no object that is only of an unfinished class, so nothing holds or borrows one: `&any Entity` is what is meant.
    pub(super) fn unfinished_types(&mut self, program: &Program) {
        let mut found: Vec<(usize, Ty, Vec<String>)> = Vec::new();
        for function in program.functions.iter().filter(|function| !crate::mode::std_line(function.line)) {
            let Some(sig) = self.fns.get(&function.key) else { continue };
            let method = function.params.first().is_some_and(|param| param.name == "self") as usize;
            found.extend(sig.params.iter().skip(method).chain([&sig.ret]).map(|ty| (function.line, *ty, function.scope.clone())));
        }
        for (id, decl) in self.struct_decls.iter().enumerate().filter(|(_, decl)| !crate::mode::std_line(decl.line)) {
            for (name, ty) in self.types.structs[id].fields.iter().filter(|(name, _)| name != BASE) {
                let line = decl.fields.iter().find(|field| field.name == *name).map_or(decl.line, |field| field.line);
                found.push((line, *ty, decl.name.split('.').map(str::to_string).collect()));
            }
        }
        for (line, ty, scope) in found {
            let mut open = vec![ty];
            while let Some(ty) = open.pop() {
                let Some((head, parts)) = self.types.parts(ty) else { continue };
                if let Head::Struct(id) = head {
                    let class = self.types.structs[id].name.clone();
                    if self.types.tree.unfinished.get(id).copied().unwrap_or(false) && !scope.join(".").starts_with(&class) {
                        let short = class.rsplit('.').next().unwrap_or(&class);
                        let message = format!("`{short}` is unfinished, so no object is only a `{short}`; write `any {short}`, such as `&any {short}` or `Box<any {short}>`");
                        self.errors.push(Error::new(line, "unfinished-class", message));
                        break;
                    }
                }
                open.extend(parts);
            }
        }
    }

    /// `Entity(60)` of an unfinished class gives an object only to spread it into a child.
    pub(super) fn unfinished_calls(&self, body: &Block, sig: &Sig) -> Result<()> {
        if crate::mode::std_line(sig.line) || !self.types.tree.unfinished.contains(&true) {
            return Ok(());
        }
        let mut spread: HashSet<*const Expr> = HashSet::new();
        let mut found = Ok(());
        body.walk(&mut |expr| {
            if let ExprKind::StructLit { spread: Some(base), .. } = &expr.kind {
                spread.insert(&**base);
            }
            if let (ExprKind::Call { .. }, Some((Head::Struct(id), _))) = (&expr.kind, self.types.parts(expr.ty)) {
                if found.is_ok() && !spread.contains(&(expr as *const Expr)) {
                    found = self.unfinished_check(id, expr.line);
                }
            }
            true
        });
        found
    }

    /// Building an unfinished class outside a spread (section 5, "Unfinished classes").
    pub(super) fn unfinished_check(&self, id: usize, line: usize) -> Result<()> {
        if !self.types.tree.unfinished.get(id).copied().unwrap_or(false) {
            return Ok(());
        }
        // The class's own functions may build it, for its children to spread.
        let class = &self.types.structs[id].name;
        if self.scope.join(".") == *class {
            return Ok(());
        }
        let short = class.rsplit('.').next().unwrap_or(class);
        let message = format!("`{short}` is unfinished: it leaves methods of its traits to its children, so it cannot be built; build a child, or spread it into one: `Child {{ {short}(...)... }}`");
        Err(Error::new(line, "unfinished-class", message))
    }

    /// Does a parent of this class have the trait? A child that lacks it gets a message that says why.
    pub(super) fn parent_trait(&self, ty: Ty, bound: &str) -> bool {
        let Some((Head::Struct(id), _)) = self.types.parts(self.peel(ty).0) else { return false };
        let mut at = self.parent_of(id);
        while let Some(parent) = at {
            if self.owner_traits.get(&self.types.structs[parent].name).is_some_and(|traits| traits.iter().any(|(name, _)| name == bound)) {
                return true;
            }
            at = self.parent_of(parent);
        }
        false
    }

    /// Is there a function with this full name that takes `self`?
    pub(super) fn method_with_self(&self, full: &str) -> bool {
        self.versions.get(full).is_some_and(|keys| keys.iter().any(|key| self.fns[key].names.first().is_some_and(|name| name == "self")))
    }

    /// `boss.hit(5)` where `hit` belongs to a parent: the full name of the method and how many steps up its
    /// class is. Only methods that take `self` come from a parent.
    pub(super) fn inherited_method(&self, class: &str, method: &str) -> Option<(String, usize)> {
        let &id = self.struct_ids.get(class)?;
        let mut at = self.parent_of(id);
        let mut levels = 1;
        while let Some(parent) = at {
            if let Some(full) = self.catalog_method(&self.types.structs[parent].name, method) {
                return Some((full, levels)).filter(|(full, _)| !self.self_methods.contains(full));
            }
            at = self.parent_of(parent);
            levels += 1;
        }
        None
    }

    /// Says why a child does not have this method of its parent.
    pub(super) fn self_method_hint(&self, ty: Ty, method: &str) -> String {
        let Some((Head::Struct(id) | Head::AnyClass(id), _)) = self.types.parts(self.peel(ty).0) else { return String::new() };
        let mut at = self.parent_of(id);
        while let Some(parent) = at {
            let name = &self.types.structs[parent].name;
            if self.self_methods.contains(&format!("{name}.{method}")) {
                return format!(": the one of `{name}` mentions `Self`, so it is not inherited; write one for `{}`", self.types.structs[id].name);
            }
            at = self.parent_of(parent);
        }
        String::new()
    }

    /// A `prot` member is also seen inside a child of its class, anywhere (section 5, "Privacy").
    pub(super) fn prot_visible(&self, full: &str) -> bool {
        if !self.prot_items.contains(full) {
            return false;
        }
        let place = self.place_of(full);
        let Some(&owner) = self.struct_ids.get(&place.join(".")) else { return false };
        // The code is inside a class when its `cat` is the class, or a `cat` inside it.
        (1..=self.scope.len()).rev().any(|depth| self.struct_ids.get(&self.scope[..depth].join(".")).is_some_and(|here| self.is_ancestor(owner, *here)))
    }

    /// The class of a value as a type: `Box2<i32>` for `Box2<i32>` itself and for `any Box2<i32>`.
    pub(super) fn class_part(&mut self, ty: Ty) -> Option<Ty> {
        match self.types.parts(ty)? {
            (Head::Struct(_), _) => Some(ty),
            (Head::AnyClass(id), args) => Some(self.types.con(Head::Struct(id), args)),
            _ => None,
        }
    }

    /// Is `have` the class behind `any` of `want`, or one below it, with the same type arguments? A class below `Box2<i32>` is
    /// no `any Box2<str>`.
    pub(super) fn is_below(&mut self, have: Ty, want: Ty, line: usize) -> bool {
        if matches!(self.types.parts(want), Some((Head::AnyClass(_), _))) && self.cases_below(have, want, line) {
            return true;
        }
        let (Some((Head::AnyClass(parent), wanted)), Some((Head::Struct(child) | Head::AnyClass(child), _))) = (self.types.parts(want), self.types.parts(have)) else { return false };
        if !self.is_ancestor(parent, child) || child == parent && matches!(self.types.parts(have), Some((Head::AnyClass(_), _))) {
            return false;
        }
        let Some(own) = self.class_part(have) else { return false };
        let up = self.up_ty(own, self.levels_between(child, parent));
        let args = self.types.parts(up).map(|(_, args)| args).unwrap_or_default();
        args.iter().zip(&wanted).all(|(a, b)| self.unify(*b, *a, line, "the type arguments of the class").is_ok())
    }

    /// `Upcast`: a child given where a method of its parent wants `self`.
    pub(super) fn upcast_type(&mut self, inner: &mut Expr, levels: usize) -> Result<Ty> {
        let ty = self.expr(inner, None)?;
        let (peeled, borrowed) = self.peel(ty);
        let own = self.class_part(peeled).expect("only a class is made into its parent");
        let parent = self.up_ty(own, levels);
        Ok(match borrowed {
            Some(true) => self.types.con(Head::RefMut, vec![parent]),
            Some(false) => self.types.con(Head::Ref, vec![parent]),
            None => parent,
        })
    }

    // -- `Box` and `any` (step A) --------------------------------------------------------------------

    /// What `any X` holds: an `open` class and its children, a closed class itself, or any class with a trait.
    pub(super) fn resolve_any(&mut self, name: &TypeName) -> Result<Ty> {
        let _file = crate::files::at(name.line);
        if let Some(id) = self.struct_named(&name.name).filter(|_| !self.means_a_trait(&name.name)) {
            if !self.types.structs[id].class || self.types.structs[id].data {
                let message = format!("`{}` is a `struct`, which has no children; `any` is for a class or a trait", name.name);
                return Err(Error::new(name.line, "wrong-kind", message));
            }
            // The type arguments are read as those of the class itself, with its bounds.
            let class = self.resolve_type(name)?;
            let args = self.types.parts(class).map(|(_, args)| args).unwrap_or_default();
            let open = self.struct_decls.get(id).is_some_and(|decl| decl.open);
            return Ok(if open { self.types.con(Head::AnyClass(id), args) } else { class });
        }
        // `any Loader!`: also what may panic (section 6).
        let (word, marked) = name.name.strip_suffix('!').map_or((name.name.as_str(), false), |word| (word, true));
        if let Some(full) = self.trait_named(&self.scope.clone(), word) {
            let some_panic = self.trait_family(&full, name.line)?.iter().any(|member| self.trait_decls[member].functions.iter().any(|function| function.panics));
            if marked && !some_panic {
                let message = format!("no method of `{word}` has a `!`, so it is written `any {word}`");
                return Err(Error::new(name.line, "wrong-mark", message));
            }
            // A trait that Rust supplies has no `any`: Rust must know the type behind it.
            if self.trait_decls[&full].native {
                let header = crate::native::trait_gives(full.rsplit('.').next().unwrap_or(&full)).is_some_and(crate::native::header_only);
                let hint = if header { "it goes in the header of a class".to_string() } else { format!("ask for it as a bound: `T impl {}`", name.name) };
                let message = format!("`{}` comes from Rust, which has no `any` of it; {hint}", name.name);
                return Err(Error::new(name.line, "wrong-kind", message));
            }
            let rust = generics::trait_rust(&full);
            if let Some(index) = self.types.traits.iter().position(|def| def.rust == rust) {
                // `any Holder<i32>`: the type arguments of the trait are part of the type (step GB1).
                let asked = self.trait_decls[&full].params.len();
                if asked != name.args.len() {
                    let message = format!("`{}` takes {asked} type arguments, but got {}", name.name, name.args.len());
                    return Err(Error::new(name.line, "wrong-argument-count", message));
                }
                let mut args = Vec::new();
                for arg in &name.args {
                    args.push(self.resolve_type(arg)?);
                }
                return Ok(self.types.con(Head::AnyTrait(index, marked), args));
            }
        }
        if self.union_named(&name.name).is_some() {
            let message = format!("`{}` is a union, which has no children; `any` is for a class or a trait", name.name);
            return Err(Error::new(name.line, "wrong-kind", message));
        }
        Err(Error::new(name.line, "unknown-name", format!("there is no class or trait called `{}`", name.name)))
    }

    /// `Shared<any Entity>`: a pointer of std to an object whose real class is not known.
    pub(super) fn points_at_any(&self, ty: Ty) -> bool {
        matches!(self.types.parts(ty), Some((Head::Struct(id), parts)) if self.struct_decls[id].native && matches!(parts.first().and_then(|part| self.types.parts(*part)), Some((Head::AnyClass(_) | Head::AnyTrait(..), _))))
    }

    /// `&Entity` of an `open class`: where a method of it is called, `&any Entity` fits too, so it says nothing about a call.
    pub(super) fn may_be_any(&self, ty: Ty) -> bool {
        let Some((Head::Ref | Head::RefMut, parts)) = self.types.parts(ty) else { return false };
        matches!(self.types.parts(parts[0]), Some((Head::Struct(id), _)) if self.struct_decls[id].open)
    }

    /// `Box(x)`: one owner, on the heap.
    pub(super) fn box_call(&mut self, marked: bool, args: &mut [Arg], expect: Option<Ty>, line: usize) -> Result<Ty> {
        if marked {
            return Err(Error::new(line, "wrong-mark", "building a `Box` cannot panic, so write `Box(...)`"));
        }
        if args.len() != 1 || args[0].name.is_some() {
            return Err(Error::new(line, "wrong-argument-count", "`Box` takes one value, what it holds: `Box(x)`"));
        }
        // What is expected inside helps a number or a list find its type, but not a class that goes up.
        let inner_expect = match expect.and_then(|ty| self.types.parts(ty)) {
            Some((Head::Box, parts)) if !matches!(self.types.parts(parts[0]), Some((Head::AnyClass(_) | Head::AnyTrait(..), _))) => Some(parts[0]),
            _ => None,
        };
        let value = &mut args[0].value;
        let mut ty = self.expr(value, inner_expect)?;
        if let Some(want) = inner_expect {
            if self.copy_borrow(value, want) {
                ty = value.ty;
            }
            ty = self.unify(want, ty, value.line, "what the `Box` holds")?;
        }
        if matches!(self.kind(ty), K::Void | K::Never) {
            return Err(Error::new(line, "type-mismatch", "this has no value to put in a `Box`"));
        }
        self.passed_on(value);
        Ok(self.types.con(Head::Box, vec![ty]))
    }

    /// `b.f()` and `b.x` where `b` is a `Box`, maybe behind borrows: they reach what it holds.
    pub(super) fn unbox_target(&mut self, target: &mut Box<Expr>) {
        // `(*x).len()` where `x` is a `&str`: the text that it borrows.
        if let ExprKind::Unary(UnOp::Deref, inner) = &mut target.kind {
            if self.peek_type(inner).is_some_and(|ty| matches!(self.kind(ty), K::RefStr | K::RefAscii)) {
                let line = target.line;
                *target = std::mem::replace(inner, Box::new(Expr::new(ExprKind::Unit, line)));
                return;
            }
        }
        let Some(ty) = self.peek_type(target) else { return };
        if let Some((Head::Box, parts)) = self.types.parts(self.peel(ty).0) {
            let line = target.line;
            let inner = std::mem::replace(target, Box::new(Expr::new(ExprKind::Unit, line)));
            *target = Box::new(Expr::typed(ExprKind::Unbox(inner), line, parts[0]));
        }
    }

    /// The type of `self` in the body: `&any Entity` for the `&Entity` of an `open class`, else the type as it is.
    pub(super) fn any_self(&mut self, ty: Ty) -> Ty {
        let Some((head @ (Head::Ref | Head::RefMut), parts)) = self.types.parts(ty) else { return ty };
        match self.types.parts(parts[0]) {
            Some((Head::Struct(id), args)) if self.struct_decls.get(id).is_some_and(|decl| decl.open) => {
                let any = self.types.con(Head::AnyClass(id), args);
                self.types.con(head, vec![any])
            }
            _ => ty,
        }
    }

    /// Is this an object behind `any` of a class?
    pub(super) fn any_target(&self, target: &Expr) -> bool {
        self.peek_type(target).is_some_and(|ty| matches!(self.types.parts(self.peel(ty).0), Some((Head::AnyClass(_) | Head::AnyTrait(..), _))))
    }

    /// `&any Entity`, `Box<any Drawable>` and the like: a type that a value goes up to.
    pub(super) fn any_behind(&self, ty: Ty) -> bool {
        let Some((head, parts)) = self.types.parts(ty) else { return false };
        let pointer = matches!(head, Head::Ref | Head::RefMut | Head::Box) || matches!(head, Head::Struct(id) if crate::native::pointer(&self.types.structs[id].name).is_some());
        pointer && parts.first().is_some_and(|inner| matches!(self.types.parts(*inner), Some((Head::AnyClass(_) | Head::AnyTrait(..), _))))
    }

    /// Going up (section 5, "Going up and down"): `&boss` where `&any Entity` is expected, `Box(boss)` where
    /// `Box<any Entity>` is, and `&any Boss` where `&any Entity` is. Nothing else changes.
    pub(super) fn any_up(&mut self, expr: &mut Expr, expected: Ty) -> bool {
        // `&str` and `&ascii` are one type here, and a borrow all the same.
        let lent = match self.kind(expected) {
            K::RefStr => Some(Ty::Prim(Prim::Str)),
            K::RefAscii => Some(Ty::Prim(Prim::Ascii)),
            _ => None,
        };
        let Some((want_head, want_parts)) = self.types.parts(expected).or(lent.map(|_| (Head::Ref, Vec::new()))) else { return false };
        // `&kept` where `kept` is a `Box`: a borrow of what it holds, which may then go up.
        if let (Head::Ref | Head::RefMut, Some((have @ (Head::Ref | Head::RefMut), have_parts))) = (want_head, self.types.parts(expr.ty)) {
            if let Some((Head::Box, boxed)) = self.types.parts(have_parts[0]) {
                // A borrow of a `Box`, or of any `T`, takes it as it is.
                let asked = lent.or(want_parts.first().copied()).expect("a borrow has a part");
                if !matches!(self.types.parts(asked), Some((Head::Box, _))) && !matches!(self.types.resolved(asked), Ty::Var(_)) {
                    let line = expr.line;
                    let inner = std::mem::replace(expr, Expr::new(ExprKind::Unit, line));
                    let opened = Expr::typed(ExprKind::Unbox(Box::new(inner)), line, boxed[0]);
                    let op = if have == Head::RefMut { UnOp::BorrowMut } else { UnOp::Borrow };
                    let ty = match self.kind(boxed[0]) {
                        K::Str if have == Head::Ref => Ty::Prim(Prim::RefStr),
                        K::Ascii if have == Head::Ref => Ty::Prim(Prim::RefAscii),
                        _ => self.types.con(have, vec![boxed[0]]),
                    };
                    *expr = Expr::typed(ExprKind::Unary(op, Box::new(opened)), line, ty);
                    self.any_up(expr, expected);
                    return true;
                }
            }
        }
        if lent.is_some() {
            return false;
        }
        // `&text` of an owned text is a borrow of the text itself, so it goes up as a borrow of any other value does.
        // A text that was borrowed somewhere else is not one in Rust (`&str`, not `&String`), so it stays as it is.
        if let (Head::Ref, Some((owned_kind, owned_ty))) = (want_head, self.owned_text(expr.ty)) {
            let owned = matches!(&expr.kind, ExprKind::Unary(UnOp::Borrow, inside) if self.kind(inside.ty) == owned_kind);
            if !owned || !self.has_for_any(owned_ty, want_parts[0], expr.line) {
                return false;
            }
            let line = expr.line;
            let mut inner = std::mem::replace(expr, Expr::new(ExprKind::Unit, line));
            // The borrow of the whole text, which Rust writes `&text`: the type that has the `impl`.
            inner.ty = self.types.con(Head::Ref, vec![owned_ty]);
            *expr = Expr::typed(ExprKind::AnyUp(Box::new(inner)), line, expected);
            return true;
        }
        let Some((have_head, have_parts)) = self.types.parts(expr.ty) else { return false };
        let pointer = |head: Head| matches!(head, Head::Ref | Head::RefMut | Head::Box) || matches!(head, Head::Struct(id) if crate::native::pointer(&self.types.structs[id].name).is_some() && self.struct_decls[id].native);
        if !pointer(want_head) || have_head != want_head && !(want_head == Head::Ref && have_head == Head::RefMut) {
            return false;
        }
        let fits = match (self.types.parts(want_parts[0]), self.types.parts(have_parts[0])) {
            (Some((Head::AnyClass(_), _)), Some((Head::Struct(_) | Head::AnyClass(_) | Head::Union(_), _))) => self.is_below(have_parts[0], want_parts[0], expr.line),
            // A `Box<T>` may hold something with a borrow in it, and a `Box<any Tr>` may not.
            (_, Some((Head::Param(_), _))) if !matches!(want_head, Head::Ref | Head::RefMut) => false,
            _ => self.has_for_any(have_parts[0], want_parts[0], expr.line),
        };
        if !fits {
            return false;
        }
        let line = expr.line;
        let inner = std::mem::replace(expr, Expr::new(ExprKind::Unit, line));
        *expr = Expr::typed(ExprKind::AnyUp(Box::new(inner)), line, expected);
        true
    }

    /// Does this type have the trait that `any Trait` names, with the same type arguments? Any type can: a class, or a
    /// `struct`, a union, a number or a text that took the trait in a block.
    pub(super) fn has_for_any(&mut self, have: Ty, any: Ty, line: usize) -> bool {
        let Some((Head::AnyTrait(index, may_panic), wanted)) = self.types.parts(any) else { return false };
        // `&any Loader` is a `&any Loader!` that never panics. The other way round is no way.
        if let Some((Head::AnyTrait(from, marked), given)) = self.types.parts(have) {
            return from == index && !marked && may_panic && given.len() == wanted.len() && given.iter().zip(&wanted).all(|(a, b)| self.unify(*b, *a, line, "the type arguments of the trait").is_ok());
        }
        let rust = self.types.traits[index].rust.clone();
        // `&any Entity` has what every child has from `Entity`.
        let traits = self.any_traits(have);
        let have = self.class_part(have).unwrap_or(have);
        let Some(name) = traits.iter().find(|(name, _)| generics::trait_rust(name) == rust).map(|(name, _)| name.clone()) else { return false };
        if !may_panic {
            // Every trait under this one must keep its promise too.
            let family = self.trait_family(&name, line).unwrap_or_default();
            let marked = self.marked_leaves(&name);
            let sets = !wanted.is_empty();
            if traits.iter().any(|(other, bang)| *bang && family.contains(other) && !marked.contains(other) && !(sets && *other == name) && self.trait_sigs.get(other).is_some_and(|sig| sig.methods.iter().any(|method| method.panics))) {
                return false;
            }
        }
        if wanted.is_empty() {
            return true;
        }
        let mut all = self.trait_args_all(have, &name);
        if !may_panic && self.trait_sigs.get(&name).is_some_and(|sig| sig.methods.iter().any(|method| method.panics)) {
            all.retain(|(_, bang)| !bang);
        }
        let fits = self.sets_that_fit(&wanted, &all);
        let [only] = fits.as_slice() else { return false };
        all[*only].0.iter().zip(&wanted).all(|(a, b)| self.unify(*b, *a, line, "the type arguments of the trait").is_ok())
    }

    /// The traits of a type, also of an `any`: every child of a class has them, or they are the ones that `any Trait` promises.
    pub(super) fn any_traits(&mut self, ty: Ty) -> Vec<(String, bool)> {
        match self.types.parts(ty) {
            Some((Head::AnyClass(id), _)) => {
                let all = self.owner_traits.get(&self.types.structs[id].name).cloned().unwrap_or_default();
                all.into_iter().filter(|(name, _)| self.trait_goes_down(name)).collect()
            }
            Some((Head::AnyTrait(index, marked), _)) => {
                let Some(full) = self.trait_decls.keys().find(|name| generics::trait_rust(name) == self.types.traits[index].rust).cloned() else { return Vec::new() };
                self.trait_family(&full, 0).unwrap_or_default().into_iter().map(|name| (name, marked)).collect()
            }
            _ => self.traits_of(ty),
        }
    }

    /// Can an `any` stand for this type argument? The function only borrows it, and each method of its bounds works through `any`.
    pub(super) fn any_fills(&self, info: &crate::types::ParamInfo) -> bool {
        info.lent && info.bounds.iter().all(|(bound, _)| {
            self.trait_goes_down(bound) && self.trait_family(bound, 0).unwrap_or_default().iter().all(|member| {
                self.trait_sigs.get(member).is_some_and(|sig| sig.methods.iter().all(|method| {
                    method.self_kind.is_some() && method.generics.is_empty() && !method.params.iter().any(|ty| matches!(self.types.parts(*ty), Some((Head::Iter, _))))
                }))
            })
        })
    }

    /// The type arguments that a function only borrows (`ParamInfo::lent`).
    pub(super) fn lent_params(&mut self, own: &[usize], params: &[Ty], ret: Ty) {
        let holds = |this: &Self, ty: Ty| {
            let mut inside = Vec::new();
            this.params_in(ty, &mut inside);
            inside
        };
        // What was made from the borrow of the borrow cannot leave the call.
        let leaves = self.holds_borrow(ret) || params.iter().any(|ty| match self.types.parts(*ty) {
            Some((Head::RefMut, parts)) => self.holds_borrow(parts[0]),
            Some((Head::Fn { .. }, _)) => true,
            _ => false,
        });
        for id in own.iter().copied() {
            if leaves || holds(self, ret).contains(&id) {
                continue;
            }
            let (mut looks, mut changes, mut other) = (0, 0, false);
            for ty in params {
                match self.types.parts(*ty) {
                    Some((head @ (Head::Ref | Head::RefMut), parts)) if matches!(self.types.parts(parts[0]), Some((Head::Param(found), _)) if found == id) => {
                        if head == Head::Ref { looks += 1 } else { changes += 1 }
                    }
                    _ => other |= holds(self, *ty).contains(&id),
                }
            }
            // Two `&mut T` can be swapped, and then a swap of the borrows would be no swap of the values.
            self.types.params[id].lent = !other && (changes == 0 && looks > 0 || changes == 1 && looks == 0);
        }
    }

    // -- Going down (step Ab) ----------------------------------------------------------------------

    /// `var boss: &Boss` or `cast<&Boss>` on a value behind `any` of a class: the class, the class of the value,
    /// how it is held, and the type the name gets. The class must be the value's class or one below it.
    pub(super) fn down_type(&mut self, ty: &TypeName, value: Ty, line: usize) -> Result<(usize, usize, DownHow, Ty)> {
        // The value: borrows, maybe a `Box`, then `any` of a class.
        let mut at = value;
        let mut outer = None;
        let mut borrows = 0;
        while let Some((head @ (Head::Ref | Head::RefMut), parts)) = self.types.parts(at) {
            outer.get_or_insert(head);
            borrows += 1;
            at = parts[0];
        }
        let boxed = matches!(self.types.parts(at), Some((Head::Box, _)));
        if let Some((Head::Box, parts)) = self.types.parts(at) {
            at = parts[0];
        }
        let (root, root_args) = match self.types.parts(at) {
            Some((Head::AnyClass(root), root_args)) => (root, root_args),
            Some((Head::AnyTrait(..), _)) => (crate::types::TRAIT_ROOT, Vec::new()),
            _ => {
                let message = format!("a type here goes down from `any` of a class or a trait, but this is {}", self.types.describe(value));
                return Err(Error::new(line, "type-mismatch", message));
            }
        };
        // The type: `&Boss`, `&mut any Boss`, `Box<Boss>` ...
        let (held, inner) = if ty.name == "Box" && !ty.borrowed && ty.args.len() == 1 {
            (Head::Box, &ty.args[0])
        } else if ty.borrowed {
            (if ty.mutable { Head::RefMut } else { Head::Ref }, ty)
        } else {
            let message = "the type says how the object is held: `&Boss`, `&mut Boss` or `Box<Boss>`";
            return Err(Error::new(line, "type-mismatch", message));
        };
        if inner.name == "any" && inner.args.is_empty() {
            return Err(Error::syntax(line, "write the class after `any`, as in `&any Boss`"));
        }
        let (any, name) = if inner.name == "any" { (true, &inner.args[0]) } else { (false, inner) };
        if root == crate::types::TRAIT_ROOT {
            let (place, any, target) = self.down_from_trait(name, any, at, held == Head::Box, line)?;
            let how = self.down_how(held, any, borrows > 0 || !boxed, outer == Some(Head::Ref), &name.name, line)?;
            return Ok((place, root, how, self.types.con(held, vec![target])));
        }
        let class = match self.struct_named(&name.name) {
            Some(id) if self.types.structs[id].class && !self.types.structs[id].data => id,
            _ => {
                let message = format!("`{}` is not a class, so there is nothing to go down to", name.name);
                return Err(Error::new(line, "type-mismatch", message));
            }
        };
        if !self.is_ancestor(root, class) {
            let message = format!(
                "`{}` is not `{}` or below it; a cast goes down from the class of the value, never to the side",
                self.types.structs[class].name, self.types.structs[root].name
            );
            return Err(Error::new(line, "type-mismatch", message));
        }
        // The type arguments of the class below are ones of the class above, so the value says what they are.
        let Some(places) = self.types.tree.downs.get(&(root, class)).cloned() else {
            let (below, above) = (&self.types.structs[class].name, &self.types.structs[root].name);
            let message = if self.types.struct_lifetimes(class) != self.types.struct_lifetimes(root) {
                format!("going down to `{below}`, which holds a borrow that `{above}` does not know, is")
            } else {
                format!("going down to `{below}`, whose type arguments `{above}` does not know, is")
            };
            return Err(Error::not_supported(line, &message));
        };
        let args: Vec<Ty> = places.iter().map(|place| root_args[*place]).collect();
        let below = self.types.con(Head::Struct(class), args.clone());
        if !name.args.is_empty() {
            let written = self.resolve_type(&TypeName { borrowed: false, mutable: false, ..name.clone() })?;
            self.unify(below, written, line, "the type to go down to")?;
        }
        if class != root && !self.is_below(below, at, line) {
            let message = format!("{} is never {}", self.types.describe(at), self.types.describe(below));
            return Err(Error::new(line, "type-mismatch", message));
        }
        let open = self.struct_decls.get(class).is_some_and(|decl| decl.open);
        let any = any && open;
        let how = self.down_how(held, any, borrows > 0 || !boxed, outer == Some(Head::Ref), &name.name, line)?;
        let target = if any { self.types.con(Head::AnyClass(class), args) } else { below };
        let bound = self.types.con(held, vec![target]);
        Ok((class, root, how, bound))
    }

    /// Has a trait of this class a method with this name?
    fn asked_by_trait(&self, class: usize, method: &str) -> bool {
        self.owner_traits.get(&self.types.structs[class].name).is_some_and(|traits| traits.iter().any(|(name, _)| self.trait_decls[name].functions.iter().any(|function| shown_name(&function.name) == method)))
    }

    /// How the object is held after it went down. `lent`: there is no `Box` to take, and `read`: the value is borrowed only to read.
    fn down_how(&self, held: Head, any: bool, lent: bool, read: bool, name: &str, line: usize) -> Result<DownHow> {
        match held {
            Head::Box if lent => {
                let message = "taking the object down needs the `Box` itself, not a borrow of it";
                return Err(Error::new(line, "type-mismatch", message));
            }
            Head::RefMut if read => {
                let message = format!("`&mut {name}` changes the object, but this value is only borrowed to read");
                return Err(Error::new(line, "not-mutable", message));
            }
            _ => {}
        }
        Ok(match (held, any) {
            (Head::Ref, false) => DownHow::Ref,
            (Head::Ref, true) => DownHow::RefAny,
            (Head::RefMut, false) => DownHow::RefMut,
            (Head::RefMut, true) => DownHow::RefMutAny,
            (_, false) => DownHow::Box,
            (_, true) => DownHow::BoxAny,
        })
    }

    /// Going down from `any` of a trait, to any type that has the trait: a class, a `struct`, a union or a plain value. Gives the
    /// place in `Types::trait_downs`, whether the children of the class come too, and the type below.
    fn down_from_trait(&mut self, name: &TypeName, any: bool, from: Ty, boxed: bool, line: usize) -> Result<(usize, bool, Ty)> {
        let below = match self.resolve_type(&TypeName { borrowed: false, mutable: false, ..name.clone() }) {
            Err(_) if any && self.trait_named(&self.scope.clone(), &name.name).is_some() => {
                let message = format!("`{}` is a trait, and a program cannot ask whether an object has a trait; go down to a class or another type", name.name);
                return Err(Error::new(line, "type-mismatch", message));
            }
            found => found?,
        };
        if !self.has_for_any(below, from, line) {
            let message = format!("{} is never {}, because it does not have the trait", self.types.describe(from), self.types.describe(below));
            return Err(Error::new(line, "type-mismatch", message));
        }
        let (args, borrows) = match self.types.parts(below) {
            Some((head @ (Head::Struct(_) | Head::Union(_)), args)) => (args.len(), self.types.hidden_lifetimes(&head)),
            Some(_) => (1, 0),
            None => (0, 0),
        };
        let text = matches!(self.kind(below), K::Str | K::RefStr | K::Ascii | K::RefAscii);
        if args > 0 || borrows > 0 || text {
            let why = if borrows > 0 { ", which holds a borrow," } else if args > 0 { ", which has type arguments," } else { "" };
            return Err(Error::not_supported(line, &format!("going down from {} to {}{why} is", self.types.describe(from), self.types.describe(below))));
        }
        let (any, target) = match self.types.parts(below) {
            Some((Head::Struct(id), _)) if any && self.struct_decls.get(id).is_some_and(|decl| decl.open) => (true, self.types.con(Head::AnyClass(id), Vec::new())),
            _ => (false, below),
        };
        let Some((Head::AnyTrait(of, _), _)) = self.types.parts(from) else { unreachable!("the caller looked at it") };
        let shown = self.types.describe(target);
        let place = match self.types.trait_downs.iter().position(|down| down.of == of && self.types.describe(down.target) == shown) {
            Some(place) => place,
            None => {
                self.types.trait_downs.push(crate::types::TraitDown { of, target, boxed: false });
                self.types.trait_downs.len() - 1
            }
        };
        self.types.trait_downs[place].boxed |= boxed;
        Ok((place, any, target))
    }

    /// What a pattern goes down to, as one number: the class, also when it comes from `any` of a trait, or another type.
    pub(super) fn down_place(&self, root: usize, class: usize) -> usize {
        if root != crate::types::TRAIT_ROOT {
            return class;
        }
        match self.types.parts(self.types.trait_downs[class].target) {
            Some((Head::Struct(id) | Head::AnyClass(id), _)) => id,
            _ => usize::MAX - class,
        }
    }
}


impl Checker {
    /// Does the call `x.path(..)` keep its argument at this place, for an `x` of this type? The path may start with fields. Only the
    /// method that the call means counts, from the class itself or from a parent, and not another method of the same name.
    fn call_keeps(&mut self, mut ty: Ty, path: &[String], at: usize) -> bool {
        let mut from = 0;
        while from + 1 < path.len() {
            let (inner, _) = self.peel(ty);
            let Some((Head::Struct(id), args)) = self.types.parts(inner) else { break };
            let Some(field) = self.flat_fields(id).into_iter().find(|field| field.name == path[from]) else { break };
            let map: HashMap<usize, Ty> = self.types.structs[id].params.iter().copied().zip(args).collect();
            ty = self.types.subst(field.ty, &map);
            from += 1;
        }
        let method = path[from..].join(".");
        let mut class = Some(self.peel(ty).0);
        while let Some(ty) = class {
            if let Some(kept) = self.trait_owner(ty).and_then(|(owner, _, _)| self.keeping.method(&owner, &method, at)) {
                return kept;
            }
            class = self.parent_of_ty(ty);
        }
        self.keeping.keeps(path, at)
    }

    /// `fn add(&mut self, word: &str from .words)` (section 13): the argument must be a borrow, the field must exist and hold a
    /// borrow. An argument that is kept in a field with no `from` says what to write.
    pub(super) fn arg_from_checks(&mut self, function: &Function, class_id: Option<usize>) -> Result<()> {
        let fields: Vec<(String, Ty)> = class_id.map(|id| self.types.structs[id].fields.clone()).unwrap_or_default();
        let borrows = |this: &Self, ty: Ty| {
            let mut seen = Vec::new();
            this.types.borrow_count(ty, &mut seen) > 0 || this.types.keeps_any(ty, &mut Vec::new())
        };
        for (arg, field) in &function.arg_from {
            let Some(param) = function.params.iter().find(|param| &param.name == arg) else { continue };
            // Also an object that holds a borrow: a class with a `&str` in it, or a `Box<any Shape>`.
            if !param.ty.borrowed && !kept::is_fn_type(&param.ty.name) && !self.resolve_type(&param.ty).is_ok_and(|ty| self.has_fn(ty) || borrows(self, ty)) {
                let message = format!("`from` is for an argument that is a borrow or a function, and `{arg}` is not one");
                return Err(Error::new(param.line, "wrong-kind", message));
            }
            // `word: &str from out`: kept in another argument, which must hold a borrow inside (`&mut Vec<&str>`).
            if let Some(other) = field.strip_prefix('=') {
                let Some(target) = function.params.iter().find(|param| param.name == other) else {
                    let message = format!("`from {other}` names an argument, but there is none called `{other}`");
                    return Err(Error::new(param.line, "no-field", message));
                };
                if other == arg {
                    return Err(Error::new(param.line, "wrong-kind", format!("`{arg}` cannot be kept in itself")));
                }
                let mut seen = Vec::new();
                // A type argument (`&T`) is not known here yet; rustc checks that one.
                let Ok(target_ty) = self.resolve_type(&target.ty) else { continue };
                if self.types.borrow_count(target_ty, &mut seen) < 2 && !self.types.keeps_any(target_ty, &mut Vec::new()) {
                    let message = format!("`from {other}` needs an argument that holds a borrow inside, like `&mut Vec<&str>`, and `{other}` holds none");
                    return Err(Error::new(param.line, "wrong-kind", message));
                }
                continue;
            }
            match fields.iter().find(|(name, _)| name == field) {
                Some((_, ty)) if borrows(self, *ty) => {}
                Some(_) => {
                    let message = format!("`from .{field}` needs a field that holds a borrow, and `{field}` holds none");
                    return Err(Error::new(param.line, "wrong-kind", message));
                }
                None => {
                    let message = format!("`from .{field}` names a field of the class, but there is none called `{field}`");
                    return Err(Error::new(param.line, "no-field", message));
                }
            }
        }
        // `.words.push(word)` or `.last = word` with `word: &str` and no `from`: rustc would not know how long `word` lives.
        // `out.push(word)` with `word: &str` and no `from out`: the same problem between two arguments.
        // Only a `&mut` argument can keep something.
        for param in function.params.iter().filter(|param| param.ty.borrowed && param.ty.mutable && param.name != "self") {
            let mut seen = Vec::new();
            let Ok(param_ty) = self.resolve_type(&param.ty) else { continue };
            if self.types.borrow_count(param_ty, &mut seen) < 2 {
                continue;
            }
            let mut found: Option<(usize, String)> = None;
            let others: Vec<&str> = function.params.iter().filter(|other| other.ty.borrowed && other.name != param.name && !function.arg_from.iter().any(|(arg, _)| *arg == other.name)).map(|other| other.name.as_str()).collect();
            function.body.walk(&mut |expr| {
                if found.is_some() {
                    return false;
                }
                if let ExprKind::Method { target, path, args, .. } = &expr.kind {
                    if matches!(&target.kind, ExprKind::Name(name) if *name == param.name) {
                        for (_, arg) in args.iter().enumerate().filter(|(at, _)| self.call_keeps(param_ty, path, *at)) {
                            if let ExprKind::Name(name) = &arg.value.kind {
                                if others.contains(&name.as_str()) {
                                    found = Some((expr.line, name.clone()));
                                    return false;
                                }
                            }
                        }
                    }
                }
                true
            });
            if let Some((line, arg)) = found {
                let message = format!("`{arg}` is kept in `{}`, so it must live as long as what that argument borrows: write `{arg}: &... from {}`", param.name, param.name);
                return Err(Error::new(line, "needs-from", message));
            }
        }
        let loose: Vec<&str> = function.params.iter().skip(1).filter(|param| param.ty.borrowed && !function.arg_from.iter().any(|(arg, _)| *arg == param.name)).map(|param| param.name.as_str()).collect();
        if loose.is_empty() || fields.is_empty() {
            return Ok(());
        }
        let mut found: Option<(usize, String, String)> = None;
        let holding: Vec<&(String, Ty)> = fields.iter().filter(|(_, ty)| borrows(self, *ty)).collect();
        let holds = |name: &str| holding.iter().find(|(field, _)| field == name).map(|(_, ty)| *ty);
        function.body.walk(&mut |expr| {
            if found.is_some() {
                return false;
            }
            let mut kept = |field: &str, path: &[String], args: &'_ [Arg]| -> Vec<usize> {
                let Some(ty) = holds(field) else { return Vec::new() };
                (0..args.len()).filter(|at| self.call_keeps(ty, path, *at)).collect()
            };
            let (field, value): (&str, Vec<&Expr>) = match &expr.kind {
                // Only the arguments that the method keeps count.
                ExprKind::Method { target, path, args, .. } => match &target.kind {
                    ExprKind::Dot(inner, field) if matches!(&inner.kind, ExprKind::Name(name) if name == "self") => (field.as_str(), kept(field, path, args).into_iter().map(|at| &args[at].value).collect()),
                    // `.words.push(word)` is a call on `self` with the path `words.push`.
                    ExprKind::Name(name) if name == "self" && path.len() >= 2 => (path[0].as_str(), kept(&path[0], &path[1..], args).into_iter().map(|at| &args[at].value).collect()),
                    _ => return true,
                },
                ExprKind::Assign { target, value, .. } => match &target.kind {
                    ExprKind::Dot(inner, field) if matches!(&inner.kind, ExprKind::Name(name) if name == "self") => (field.as_str(), vec![&**value]),
                    _ => return true,
                },
                _ => return true,
            };
            if holds(field).is_none() {
                return true;
            }
            for value in value {
                if let ExprKind::Name(name) = &value.kind {
                    if loose.contains(&name.as_str()) {
                        found = Some((expr.line, name.clone(), field.to_string()));
                        return false;
                    }
                }
            }
            true
        });
        if let Some((line, arg, field)) = found {
            let message = format!("`{arg}` is kept in `.{field}`, so it must live as long as what that field borrows: write `{arg}: &... from .{field}`");
            return Err(Error::new(line, "needs-from", message));
        }
        Ok(())
    }
}

/// A trait of std text whose method says `=> default` is for every class, `struct`, union and `enum`: each one takes the trait,
/// and the body of the method is the name of the type (`ClassName` in `src/std/traits.cst`). In a class below another the method is
/// an `over`. A type that wrote the method keeps its own. No trait is named here.
pub(super) fn auto_traits(program: &mut Program) {
    let mut autos: Vec<(String, Vec<Function>)> = Vec::new();
    for decl in &mut program.traits {
        if !crate::mode::std_line(decl.line) || !decl.functions.iter().any(|function| function.default_body) {
            continue;
        }
        let mut given = Vec::new();
        for function in &mut decl.functions {
            if function.default_body {
                given.push(function.clone());
                // In the trait itself it is a line with no body.
                function.default_body = false;
                function.no_body = true;
            }
        }
        autos.push((decl.name.clone(), given));
    }
    // A class below a parent with type arguments cannot write an `over fn` yet. It keeps the method of that parent, so it
    // says the name of the parent (docs/spec_issues.md).
    let parent_of = |name: &str| -> Option<(String, bool)> {
        let decl = program.structs.iter().find(|decl| decl.name == name)?;
        let (parent, _) = decl.parent.as_ref()?;
        let full = crate::files::levels(&decl.scope, parent).find(|full| program.structs.iter().any(|decl| decl.name == *full));
        Some((full.unwrap_or_else(|| parent.clone()), !decl.parent_args.is_empty()))
    };
    let under_generic: Vec<bool> = program
        .structs
        .iter()
        .map(|decl| {
            let mut at = decl.name.clone();
            let mut steps = 0;
            while let Some((parent, with_arguments)) = parent_of(&at) {
                if with_arguments {
                    return true;
                }
                at = parent;
                steps += 1;
                if steps > program.structs.len() {
                    break;
                }
            }
            false
        })
        .collect();
    // The types that wrote the trait in a block.
    let written: Vec<(String, Vec<String>, String)> = program.cond_impls.iter().flat_map(|block| block.traits.iter().map(|(name, _)| (crate::own::plain(&block.class).to_string(), block.scope.clone(), name.clone())))
        .chain(program.impls.iter().map(|block| (crate::own::plain(&block.ty).to_string(), block.scope.clone(), block.trait_name.clone())))
        .collect();
    let in_block = |full: &str, scope: &[String], trait_name: &str| {
        let short = crate::own::plain(full.rsplit('.').next().unwrap_or(full));
        written.iter().any(|(name, around, taken)| name == short && around == scope && taken == trait_name)
    };
    let mut added = Vec::new();
    for (at, decl) in program.structs.iter_mut().enumerate() {
        if decl.native || !decl.class || under_generic[at] {
            continue;
        }
        let short = decl.name.rsplit('.').next().unwrap_or(&decl.name).to_string();
        for (trait_name, functions) in &autos {
            if !decl.traits.iter().any(|(taken, _)| taken == trait_name) && !in_block(&decl.name, &decl.scope, trait_name) {
                decl.traits.push((trait_name.clone(), false));
            }
            for function in functions {
                let method = function.name.rsplit('.').next().unwrap_or(&function.name).to_string();
                let mut copy = function.clone();
                copy.name = format!("{}.{method}", decl.name);
                copy.scope = decl.name.split('.').map(str::to_string).collect();
                copy.line = decl.line;
                copy.public = true;
                copy.default_body = false;
                copy.open = decl.open && decl.parent.is_none();
                copy.over = decl.parent.is_some();
                if let Some(param) = copy.params.first_mut() {
                    param.ty.name = short.clone();
                    param.ty.line = decl.line;
                }
                copy.body = Block { stmts: Vec::new(), tail: Some(Box::new(Expr::new(ExprKind::Str(crate::own::plain(&short).to_string()), decl.line))), line: decl.line, level: None };
                added.push(copy);
            }
        }
    }
    // A `struct`, a union and an `enum` take a trait by a block, `Point impl ClassName { .. }`, so each gets one.
    let others: Vec<(String, Vec<String>, Vec<Generic>, usize)> = program.structs.iter()
        .filter(|decl| !decl.native && !decl.class)
        .map(|decl| (decl.name.clone(), decl.scope.clone(), decl.generics.clone(), decl.line))
        .chain(program.unions.iter().map(|decl| (decl.name.clone(), decl.scope.clone(), decl.generics.clone(), decl.line)))
        .collect();
    for (full, scope, generics, line) in others {
        let short = full.rsplit('.').next().unwrap_or(&full).to_string();
        for (trait_name, functions) in &autos {
            if in_block(&full, &scope, trait_name) {
                continue;
            }
            let mut names = Vec::new();
            for function in functions {
                let method = function.name.rsplit('.').next().unwrap_or(&function.name);
                let mut copy = function.clone();
                copy.name = format!("{full}.{method}");
                copy.scope = full.split('.').map(str::to_string).collect();
                copy.line = line;
                copy.public = true;
                copy.default_body = false;
                copy.cond = generics.clone();
                if let Some(param) = copy.params.first_mut() {
                    param.ty.name = short.clone();
                    param.ty.line = line;
                }
                copy.body = Block { stmts: Vec::new(), tail: Some(Box::new(Expr::new(ExprKind::Str(crate::own::plain(&short).to_string()), line))), line, level: None };
                names.push(copy.name.clone());
                added.push(copy);
            }
            if generics.is_empty() {
                program.impls.push(ImplBlock { ty: short.clone(), trait_name: trait_name.clone(), marked: false, functions: names, line, id: DeclId::fresh(), scope: scope.clone() });
            } else {
                program.cond_impls.push(CondImpl { class: short.clone(), scope: scope.clone(), generics: generics.clone(), traits: vec![(trait_name.clone(), false)], line, id: DeclId::fresh(), empty: false, functions: names });
            }
        }
    }
    for copy in added {
        if !program.functions.iter().any(|function| function.name == copy.name) {
            program.functions.push(copy);
        }
    }
}

/// The name of a method as it is written: an operator and `as<str>` have a name of their own inside the compiler.
fn shown_name(short: &str) -> String {
    match super::ops::op_symbol(short) {
        "?" => short.to_string(),
        sign => sign.to_string(),
    }
}

/// The text of a value without its lines.
pub(super) fn value_shape(value: &Expr) -> String {
    format!("{value:?}").split("line: ").map(|part| part.trim_start_matches(|digit: char| digit.is_ascii_digit())).collect()
}

/// Does this type, as it is written, name `Self`?
pub(super) fn names_self(ty: &TypeName) -> bool {
    ty.name == "Self" || ty.args.iter().any(names_self)
}
