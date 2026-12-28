//! The header of a block for a built-in type: `Vec<T> impl Drawable { .. }` in a program, and `Option<T> { .. }`, `[T] { .. }` or
//! `$Num<T impl Integer> { .. }` in std text. There is one rule for all of them. The type arguments of the header become type
//! arguments of each function, and `self` gets the type that the header names. Which type that is, is a table in `native.rs`.

use super::*;

pub(super) fn plain(name: &str, line: usize) -> TypeName {
    TypeName { name: name.to_string(), borrowed: false, mutable: false, args: Vec::new(), size: None, line }
}

impl Checker {
    /// The type of the program that a name means here, or the name itself for a built-in type.
    pub(super) fn type_full(&self, scope: &[String], name: &str, line: usize) -> String {
        let _file = crate::files::at(line);
        self.type_from(scope, name).unwrap_or_else(|| name.to_string())
    }

    /// The type whose functions stand in this place: the class itself, or the type that a block in another `cat` is for.
    pub(super) fn block_type(&self, scope: &[String]) -> String {
        let place = scope.join(".");
        self.block_types.get(&place).cloned().unwrap_or(place)
    }

    /// The nearest type around this place, out of the classes or out of the unions.
    pub(super) fn type_around(&self, scope: &[String], ids: &HashMap<String, usize>) -> Option<usize> {
        (1..=scope.len()).rev().find_map(|depth| ids.get(&self.block_type(&scope[..depth])).copied())
    }

    /// `cat zoo { Vec<T> impl Named { .. } }`: a built-in type is the same type in every `cat`, so the methods of the block get the
    /// name `Vec.name`, as at the top. The text inside still sees the names of its `cat`.
    pub(super) fn blocks_in_cats(&mut self, program: &mut Program) {
        let mut names: HashMap<String, String> = HashMap::new();
        let impls = program.impls.iter_mut().map(|block| (&block.scope, &block.ty, block.line, &mut block.functions));
        let conds = program.cond_impls.iter_mut().map(|block| (&block.scope, &block.class, block.line, &mut block.functions));
        for (scope, ty, line, functions) in impls.chain(conds) {
            if crate::mode::std_line(line) {
                continue;
            }
            // A type of another `cat` keeps its methods under its own name too.
            let (written, full) = (crate::own::join(scope, ty), self.type_full(scope, ty, line));
            if written == full {
                continue;
            }
            if self.declared_type(&full) {
                self.block_types.insert(written.clone(), full.clone());
            }
            for name in functions.iter_mut() {
                if let Some(rest) = name.strip_prefix(&written).filter(|rest| rest.starts_with('.')) {
                    let real = format!("{full}{rest}");
                    names.insert(std::mem::replace(name, real.clone()), real);
                }
            }
        }
        for function in &mut program.functions {
            if let Some(name) = names.get(&function.name) {
                function.name = name.clone();
            }
        }
    }

    /// `Option<i32> impl Named { .. }`: a plain name in the header of a block that is the name of a type is that type. A name with
    /// a condition is new, and so is one that nothing has.
    pub(super) fn types_in_blocks(&mut self, program: &mut Program) {
        let blocks = program.cond_impls.iter_mut().map(|block| (block.line, block.scope.clone(), block.class.clone(), &mut block.generics));
        let functions = program.functions.iter_mut().filter_map(|function| {
            let (class, scope) = function.scope.split_last()?;
            Some((function.line, scope.to_vec(), class.clone(), &mut function.cond))
        });
        for (line, scope, class, generics) in blocks.chain(functions) {
            if generics.is_empty() || crate::mode::std_line(line) || !self.native_types.contains_key(&class) || self.type_full(&scope, &class, line) != class {
                continue;
            }
            let _file = crate::files::at(line);
            let outer = std::mem::replace(&mut self.scope, scope);
            for generic in generics.iter_mut().filter(|generic| generic.is.is_none() && generic.bounds.is_empty() && generic.const_ty.is_none()) {
                let name = &generic.name;
                let full = self.type_full(&self.scope, name, line);
                let ours = self.struct_ids.contains_key(&full) || self.union_ids.contains_key(&full) || self.type_alias(name).is_some();
                if ours || Prim::from_name(name).is_some() || self.native_types.contains_key(name) {
                    generic.is = Some(plain(name, generic.line));
                }
            }
            self.scope = outer;
        }
    }

    /// Reads the header of the block that a function stands in, if it is one for a built-in type. Gives the `native type` of the
    /// block and the number of its arguments, for `Self`.
    pub(super) fn block_header(&mut self, function: &mut Function) -> Result<Option<(String, Vec<TypeName>)>> {
        let (line, path) = (function.line, function.scope.join("."));
        if self.struct_ids.contains_key(&path) || self.union_ids.contains_key(&path) {
            return Ok(None);
        }
        let Some((block, own)) = function.scope.last().and_then(|last| crate::native::block_self(last).map(|own| (last.clone(), own))) else { return Ok(None) };
        let of_trait = self.trait_block_fns.contains(&function.name);
        let library = crate::mode::native_allowed(line);
        // `cat Vec { .. }` of the program is no block: that one names its type arguments.
        if !library && !of_trait && function.cond.is_empty() {
            return Ok(None);
        }
        if !library && !of_trait {
            return Err(Error::not_supported(line, &format!("a block for `{}` without a trait, outside std text, is", crate::native::block_shown(&block))));
        }
        // The methods that std has for the type are taken.
        let short = function.name.rsplit('.').next().unwrap_or(&function.name).to_string();
        let taken = |have: &&str| crate::native::has(&format!("{have}.{short}")) || crate::native::line_starts(have, &short) || self.block_methods.contains(&format!("{have}.{short}"));
        if !function.native && !crate::mode::std_line(line) && (short == "clone" || crate::native::blocks_for(own).iter().any(taken)) {
            return Err(Error::new(line, "name-taken", format!("`{}` already has a method `{short}`, so a block cannot take the name", if own == "(" { crate::native::block_shown(&block) } else { own.to_string() })));
        }
        // The lines of these blocks fit many types at once, so only Rust can be their body.
        let many = !self.native_types.contains_key(own) && matches!(own, "[" | "" | "impl $Iter");
        if many && !function.native {
            return Err(Error::bug(line, &format!("a function with a body in a block for `{block}`")));
        }
        // A tuple has a name for each number of items, and `self` is a `(`.
        let native = if own == "(" { block.clone() } else { own.to_string() };
        let (count, shape) = match self.native_types.get(&native) {
            Some((_, count)) => (*count, function.params.first().is_some_and(|param| param.name == "self" && !param.ty.args.is_empty())),
            None => (function.cond.len(), true),
        };
        // `Option<Option<T>> { .. }`: the parser gave `self` the shape already, and the block names what the shape names.
        if !library && !shape && function.cond.len() != count {
            let message = format!("a block for `{own}` names its {count} type argument{}", if count == 1 { "" } else { "s" });
            return Err(Error::new(line, "wrong-argument-count", message));
        }
        let widened: Vec<Generic> = function.cond.drain(..).collect();
        let named: Vec<TypeName> = widened.iter().map(|generic| generic.is.clone().unwrap_or_else(|| plain(&generic.name, line))).collect();
        let written = named.clone();
        function.generics.splice(0..0, widened.into_iter().filter(|generic| generic.is.is_none()));
        match function.params.first_mut().filter(|param| param.name == "self") {
            // `$Num<T>`: `self` is a `T`.
            Some(param) if own.is_empty() => param.ty.name = named.first().map(|name| name.name.clone()).unwrap_or_default(),
            // `&mut self` takes items out of the loop, so a lazy list that is kept needs `mut`.
            Some(param) if own == "impl $Iter" => {
                if param.ty.mutable {
                    self.loop_changes.insert(function.name.clone());
                }
                param.ty = TypeName { name: own.to_string(), args: std::mem::take(&mut param.ty.args), ..plain(own, param.line) };
            }
            Some(param) => {
                // `&self` of a `Vec` only reads, so it is `&[T]`, which a `&Vec<T>` fits by itself. In a block that gives a trait,
                // `&mut self` is the list itself, so that it can grow.
                let reads = param.ty.args.is_empty() && param.ty.borrowed && !(param.ty.mutable && of_trait);
                if param.ty.args.is_empty() {
                    param.ty.args = named;
                }
                param.ty.name = if own == "Vec" && reads { "[".to_string() } else { own.to_string() };
            }
            // A function of the type itself, `Vec.with_capacity(n)`, is only in std text, or a trait asks for it.
            None if of_trait || crate::mode::std_line(line) && !many => {}
            None => return Err(Error::new(line, "no-self", format!("a function in a block for `{own}` takes `self` first"))),
        }
        Ok((!shape || function.params.first().is_none_or(|param| param.name != "self")).then_some((native, written)).filter(|(own, _)| self.native_types.contains_key(own)))
    }
}
