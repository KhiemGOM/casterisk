// Own test file: it silences the panic message, which is global for the process.
mod common;
use common::*;
use cstar_tree::Tree;
use std::cell::Cell;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::rc::Rc;

/// A rule that panics on the Nth call (counting every call).
fn rule_panics_at(n: u64) -> Rc<dyn Fn(&Counted, &Counted) -> bool> {
    let calls = Cell::new(0u64);
    Rc::new(move |a: &Counted, b: &Counted| {
        calls.set(calls.get() + 1);
        if calls.get() == n {
            panic!("rule panics on purpose");
        }
        a.0 < b.0
    })
}

fn work(t: &mut Tree<Counted, Counted>, seed: u64) {
    let mut r = Rng(seed);
    for i in 0..400 {
        let k = r.below(120);
        match r.below(5) {
            0 | 1 | 2 => {
                t.insert(Counted::new(k), Counted::new(i));
            }
            3 => {
                t.remove(&Counted::new(k));
            }
            _ => {
                t.get(&Counted::new(k));
            }
        }
    }
}

#[test]
fn rule_panics_at_every_call_number() {
    std::panic::set_hook(Box::new(|_| {}));
    let base = live();
    let mut hit = 0;
    for n in 1..=1500u64 {
        {
            let mut t: Tree<Counted, Counted> = Tree::with_rule(rule_panics_at(n));
            let r = catch_unwind(AssertUnwindSafe(|| work(&mut t, 77)));
            if r.is_err() {
                hit += 1;
            }
            // after the panic the tree is still valid and holds what it says it holds
            t.check().unwrap_or_else(|e| panic!("n={n}: {e}"));
            assert_eq!(t.iter().count(), t.len(), "n={n}");
            assert_eq!(live() - base, 2 * t.len() as i64, "n={n}: leak or double drop");
        }
        assert_eq!(live() - base, 0, "n={n}: leak or double drop after drop");
    }
    assert!(hit > 100, "the rule should have panicked many times, it did {hit}");
}

#[test]
fn rule_panics_inside_remove_split_range_and_pop() {
    std::panic::set_hook(Box::new(|_| {}));
    let base = live();
    for n in 1..=600u64 {
        // the rule is fine while the tree is filled, then it panics on the Nth call after that
        let armed = Rc::new(Cell::new(false));
        let calls = Rc::new(Cell::new(0u64));
        let (a2, c2) = (armed.clone(), calls.clone());
        let mut q: Tree<Counted, Counted> = Tree::with_rule(Rc::new(move |a: &Counted, b: &Counted| {
            if a2.get() {
                c2.set(c2.get() + 1);
                if c2.get() == n {
                    panic!("on purpose");
                }
            }
            a.0 < b.0
        }));
        for i in 0..300 {
            q.insert(Counted::new(i), Counted::new(i));
        }
        armed.set(true);
        let _ = catch_unwind(AssertUnwindSafe(|| {
            for i in 0..300 {
                q.remove(&Counted::new(i * 7 % 300));
            }
        }));
        q.check().unwrap_or_else(|e| panic!("n={n} after remove: {e}"));
        assert_eq!(q.iter().count(), q.len());
        calls.set(0);
        let _ = catch_unwind(AssertUnwindSafe(|| {
            let right = q.split_off(&Counted::new(150));
            drop(right);
        }));
        q.check().unwrap_or_else(|e| panic!("n={n} after split_off: {e}"));
        calls.set(0);
        let _ = catch_unwind(AssertUnwindSafe(|| {
            let _ = q.range(std::ops::Bound::Included(&Counted::new(10)), std::ops::Bound::Unbounded).count();
            q.pop_first();
            q.pop_last();
        }));
        q.check().unwrap_or_else(|e| panic!("n={n} after range and pop: {e}"));
        assert_eq!(live() - base, 2 * q.len() as i64, "n={n}");
        drop(q);
        assert_eq!(live() - base, 0, "n={n}");
    }
}
