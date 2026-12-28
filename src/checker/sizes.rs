//! The numbers of `const` arguments, checked where they are given (spec section 6).
//!
//! `x / n`, `a[5]` in an `[i32; n]` and `const assert(n > 2)` need no `!`, because every place that gives `n` its number is checked.
//! A body says what it needs of `n` (`Need`). A call or a type says which numbers it gives (`Given`), or hands on the `n` of the
//! function around. When every body has been read, the numbers are followed from the places where they are written.

use super::*;
use crate::ast::ConstAssert;

/// What a body needs of a `const` argument.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(super) enum Need {
    /// It divides by it.
    NotZero,
    /// It reads or writes a list of this size below this position.
    AtLeast(i128),
}

/// One number, or the `const` argument (by its id) that is handed on.
#[derive(Debug, Clone, Copy, PartialEq)]
enum Num {
    Known(i64),
    Of(usize),
}

#[derive(Debug, Clone)]
struct Given {
    params: Vec<usize>,
    nums: Vec<Num>,
    line: usize,
    /// `Mod<7>` in the text. A class whose numbers came from its arguments is shown at one place only.
    written: bool,
}

/// Numbers for all the `const` arguments of one function or class, and the line in the program that gave them.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct Made {
    params: Vec<usize>,
    nums: Vec<i64>,
    line: usize,
    written: bool,
}

#[derive(Default)]
pub(super) struct Sizes {
    needs: Vec<(usize, Need, usize)>,
    given: Vec<Given>,
    /// A `bool` or a `char` that a call gave: no type can hold it.
    plain: HashMap<usize, i64>,
    /// A `const assert` in a function, with the `const` arguments that it can name.
    asserts: Vec<(Vec<usize>, ConstAssert)>,
}

impl Checker {
    /// The argument that this one is a copy of (a block with more bounds has copies of the class's).
    fn number_root(&self, mut id: usize) -> usize {
        while let Some(from) = self.types.params[id].widened_from {
            id = from;
        }
        id
    }

    pub(super) fn number_need(&mut self, id: usize, need: Need, line: usize) {
        let need = (self.number_root(id), need, line);
        if !self.counts.needs.contains(&need) {
            self.counts.needs.push(need);
        }
    }

    /// Has an array of this size at least `count` items? For `[T; n]` that is a need of `n`.
    pub(super) fn size_reaches(&mut self, size: usize, count: i128, line: usize) -> bool {
        let Some(id) = size.checked_sub(crate::types::SIZE_PARAM) else { return count <= size as i128 };
        // The size of what a call gave, when nothing says it yet.
        if self.types.params[id].call_copy {
            return false;
        }
        if count > 0 {
            self.number_need(id, Need::AtLeast(count), line);
        }
        true
    }

    /// The call gave these to the arguments of what it calls. The numbers are known at the end of the function.
    pub(super) fn numbers_later(&mut self, params: &[usize], fills: &[Ty], line: usize) {
        // Line 0: two versions are compared, nothing is called.
        if line > 0 && params.iter().any(|id| self.types.params[*id].const_ty.is_some()) {
            self.checks.push(Check::Numbers { params: params.to_vec(), fills: fills.to_vec(), line });
        }
    }

    pub(super) fn numbers_given(&mut self, params: &[usize], fills: &[Ty], line: usize, written: bool) {
        let (mut ids, mut nums) = (Vec::new(), Vec::new());
        for (id, fill) in params.iter().zip(fills) {
            if self.types.params[*id].const_ty.is_none() {
                continue;
            }
            let fill = self.types.with_consts(*fill);
            let num = match self.types.parts(fill) {
                Some((Head::ConstArg(number), _)) => Num::Known(number),
                Some((Head::Param(from), _)) => match self.counts.plain.get(&from) {
                    Some(number) => Num::Known(*number),
                    None if self.types.params[from].call_copy => return,
                    None => Num::Of(self.number_root(from)),
                },
                _ => return,
            };
            ids.push(self.number_root(*id));
            nums.push(num);
        }
        if !ids.is_empty() {
            self.counts.given.push(Given { params: ids, nums, line, written });
        }
    }

    pub(super) fn number_plain(&mut self, made: Option<Ty>, number: i64) {
        if let Some((Head::Param(id), _)) = made.and_then(|ty| self.types.parts(ty)) {
            self.counts.plain.insert(id, number);
        }
    }

    /// `const assert(n > 2);` in a function. It runs while compiling, so nothing of it is left in the body.
    pub(super) fn assert_in_function(&mut self, expr: &mut Expr) {
        let line = expr.line;
        let ExprKind::ConstAssert { cond, msg, id } = std::mem::replace(&mut expr.kind, ExprKind::Unit) else { return };
        let mut ids: Vec<usize> = self.type_params.iter().flat_map(|map| map.values()).filter_map(|ty| match self.types.parts(*ty) {
            Some((Head::Param(id), _)) if self.types.params[id].const_ty.is_some() => Some(self.number_root(id)),
            _ => None,
        }).collect();
        ids.sort_unstable();
        ids.dedup();
        let assert = ConstAssert { class: self.scope.join("."), cond: *cond, msg: msg.map(|msg| *msg), line, id };
        if !self.counts.asserts.iter().any(|(_, seen)| seen.id == id) {
            self.counts.asserts.push((ids, assert));
        }
    }

    /// Every set of numbers that reaches a function or a class.
    fn numbers_made(&self) -> Vec<Made> {
        let mut seen: HashSet<Made> = HashSet::new();
        let mut made: Vec<Made> = Vec::new();
        let mut handed = Vec::new();
        for given in &self.counts.given {
            let known: Option<Vec<i64>> = given.nums.iter().map(|num| match num { Num::Known(number) => Some(*number), Num::Of(_) => None }).collect();
            match known {
                Some(nums) => {
                    let new = Made { params: given.params.clone(), nums, line: given.line, written: given.written };
                    if seen.insert(new.clone()) {
                        made.push(new);
                    }
                }
                None => handed.push(given),
            }
        }
        // Each set goes through every place that hands its numbers on. No number is ever calculated here, so this ends.
        let mut at = 0;
        while at < made.len() {
            let from = made[at].clone();
            at += 1;
            for given in &handed {
                let nums: Option<Vec<i64>> = given.nums.iter().map(|num| match num {
                    Num::Known(number) => Some(*number),
                    Num::Of(id) => from.params.iter().position(|own| own == id).map(|place| from.nums[place]),
                }).collect();
                let Some(nums) = nums else { continue };
                let new = Made { params: given.params.clone(), nums, line: from.line, written: given.written };
                if seen.insert(new.clone()) {
                    made.push(new);
                }
            }
        }
        // A class is wrong at the types that are written, or else at the first place that made it.
        let of_class = |one: &Made| one.params.iter().all(|id| !self.types.params[*id].fn_const);
        let mut shown: HashSet<(Vec<usize>, Vec<i64>)> = made.iter().filter(|one| one.written).map(|one| (one.params.clone(), one.nums.clone())).collect();
        made.sort_by_key(|one| (one.line, !one.written));
        made.retain(|one| !of_class(one) || one.written || shown.insert((one.params.clone(), one.nums.clone())));
        made
    }

    /// `Mod<0>` where the class divides by `n`, `at5(&[1, 2])` where the function reads `a[5]`, and every `const assert`.
    pub(super) fn const_numbers_check(&mut self, program: &Program) {
        let made = self.numbers_made();
        let mut errors: Vec<Error> = Vec::new();
        for one in &made {
            for (id, need, at) in &self.counts.needs {
                let Some(place) = one.params.iter().position(|own| own == id) else { continue };
                // What a class needs is checked where the class is made, not again at each call of its functions.
                let own = self.types.params[*id].fn_const;
                if !own && one.params.iter().any(|other| self.types.params[*other].fn_const) {
                    continue;
                }
                let (name, number) = (&self.types.params[*id].name, one.nums[place]);
                let seen = if crate::mode::std_line(*at) || *at == one.line { String::new() } else { format!(" (line {})", crate::files::line(*at)) };
                let message = match need {
                    Need::NotZero if number == 0 => format!("`{name}` is a divisor{seen}, so it may not be 0"),
                    Need::AtLeast(count) if i128::from(number) < *count => format!("position {} is used in a list of size `{name}`{seen}, and here `{name}` is {number}", count - 1),
                    _ => continue,
                };
                if !errors.iter().any(|error| error.line == one.line && error.message == message) {
                    errors.push(Error::new(one.line, "bad-const", message));
                }
            }
        }
        self.errors.extend(errors);
        self.run_const_asserts(program, &made);
    }

    fn run_const_asserts(&mut self, program: &Program, made: &[Made]) {
        let mut asserts = std::mem::take(&mut self.counts.asserts);
        for assert in &program.const_asserts {
            if let Some(info) = self.types.structs.iter().find(|info| assert.class == info.name) {
                let ids = info.params.iter().copied().filter(|id| self.types.params[*id].const_ty.is_some()).collect();
                asserts.push((ids, assert.clone()));
            }
        }
        if asserts.is_empty() {
            return;
        }
        let (functions, typed) = self.assert_functions(program);
        for (ids, assert) in asserts {
            let mut runs: Vec<(Vec<(usize, i64)>, usize)> = Vec::new();
            if ids.is_empty() {
                runs.push((Vec::new(), assert.line));
            }
            for one in made.iter().filter(|one| one.params.len() == ids.len() && one.params.iter().all(|id| ids.contains(id))) {
                runs.push((one.params.iter().copied().zip(one.nums.iter().copied()).collect(), one.line));
            }
            // One run for each set of numbers. The answer is the same at every line.
            let mut answers: HashMap<Vec<(usize, i64)>, Option<String>> = HashMap::new();
            for (numbers, line) in runs {
                let answer = match answers.get(&numbers) {
                    Some(answer) => answer.clone(),
                    None => match self.const_assert_run(&assert, &numbers, &functions, typed) {
                        Ok(answer) => {
                            answers.insert(numbers, answer.clone());
                            answer
                        }
                        Err(error) => {
                            // The error of the condition itself is shown once, at the assert.
                            if !self.errors.iter().any(|seen| seen.line == error.line && seen.code == error.code) {
                                self.errors.push(error);
                            }
                            break;
                        }
                    },
                };
                if let Some(text) = answer {
                    self.errors.push(Error::new(line, "const-assert", text));
                }
            }
        }
    }
}
