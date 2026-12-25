//! The header of a block for a built-in type: `Vec<T> impl Drawable { .. }` in a program, and `Option<T> { .. }`, `[T] { .. }` or
//! `$Num<T impl Integer> { .. }` in std text. There is one rule for all of them. The type arguments of the header become type
//! arguments of each function, and `self` gets the type that the header names. Which type that is, is a table in `native.rs`.

use super::*;

fn plain(name: &str, line: usize) -> TypeName {
    TypeName { name: name.to_string(), borrowed: false, mutable: false, args: Vec::new(), size: None, line }
}

impl Checker {
    /// The type of the program that a name means here, or the name itself for a built-in type.
    pub(super) fn type_full(&self, scope: &[String], name: &str) -> String {
        (0..=scope.len()).rev().map(|depth| Self::alias_full(&scope[..depth], name)).find(|full| self.struct_ids.contains_key(full) || self.union_ids.contains_key(full)).unwrap_or_else(|| name.to_string())
    }

    /// `cat zoo { Vec<T> impl Named { .. } }`: a built-in type is the same type in every `cat`, so the methods of the block get the
    /// name `Vec.name`, as at the top. The text inside still sees the names of its `cat`.
    pub(super) fn blocks_in_cats(&self, program: &mut Program) {
        let mut names: HashMap<String, String> = HashMap::new();
        let impls = program.impls.iter_mut().map(|block| (&block.scope, &block.ty, block.line, &mut block.functions));
        let conds = program.cond_impls.iter_mut().map(|block| (&block.scope, &block.class, block.line, &mut block.functions));
        for (scope, ty, line, functions) in impls.chain(conds) {
            if scope.is_empty() || crate::mode::std_line(line) || self.type_full(scope, ty) != *ty {
                continue;
            }
            let front = format!("{}.", scope.join("."));
            for name in functions.iter_mut() {
                if let Some(rest) = name.strip_prefix(&front).filter(|rest| rest.starts_with(&format!("{ty}."))) {
                    let rest = rest.to_string();
                    names.insert(std::mem::replace(name, rest.clone()), rest);
                }
            }
        }
        for function in &mut program.functions {
            if let Some(name) = names.get(&function.name) {
                function.name = name.clone();
            }
        }
    }

    /// Reads the header of the block that a function stands in, if it is one for a built-in type. Gives the `native type` of the
    /// block and the number of its arguments, for `Self`.
    pub(super) fn block_header(&mut self, function: &mut Function) -> Result<Option<(String, usize)>> {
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
            return Err(Error::not_supported(line, &format!("a block for `{block}` without a trait, outside std text, is")));
        }
        // The methods that std has for the type are taken.
        let short = function.name.rsplit('.').next().unwrap_or(&function.name).to_string();
        let taken = |have: &&str| crate::native::has(&format!("{have}.{short}")) || crate::native::line_starts(have, &short) || self.block_methods.contains(&format!("{have}.{short}"));
        if !function.native && !crate::mode::std_line(line) && (short == "clone" || crate::native::blocks_for(own).iter().any(taken)) {
            return Err(Error::new(line, "name-taken", format!("`{own}` already has a method `{short}`, so a block cannot take the name")));
        }
        // The lines of these blocks fit many types at once, so only Rust can be their body.
        let many = !self.native_types.contains_key(own) && matches!(own, "[" | "" | "impl $Iter");
        if many && !function.native {
            return Err(Error::not_supported(line, &format!("a function with a body in a block for `{block}` is")));
        }
        let (count, shape) = match self.native_types.get(own) {
            Some((_, count)) => (*count, function.params.first().is_some_and(|param| param.name == "self" && !param.ty.args.is_empty())),
            None => (function.cond.len(), true),
        };
        // `Option<Option<T>> { .. }`: the parser gave `self` the shape already, and the block names what the shape names.
        if !library && !shape && function.cond.len() != count {
            let message = format!("a block for `{own}` names its {count} type argument{}", if count == 1 { "" } else { "s" });
            return Err(Error::new(line, "wrong-argument-count", message));
        }
        let widened: Vec<Generic> = function.cond.drain(..).collect();
        let named: Vec<TypeName> = widened.iter().map(|generic| plain(&generic.name, line)).collect();
        function.generics.splice(0..0, widened);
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
        Ok((!shape || function.params.first().is_none_or(|param| param.name != "self")).then(|| (own.to_string(), count)).filter(|(own, _)| self.native_types.contains_key(own)))
    }
}
