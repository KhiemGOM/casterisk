mod common;
use common::*;
use cstar_tree::Tree;
use std::cell::Cell;
use std::ops::Bound::{Excluded, Included, Unbounded};
use std::rc::Rc;

// ---- 1. a bad order rule: no panic, no lost item, the structure stays valid ----

fn hammer(t: &mut Tree<u64, u64>, seed: u64, ops: usize) {
    let mut r = Rng(seed);
    for _ in 0..ops {
        let k = r.below(300);
        match r.below(6) {
            0 | 1 | 2 => {
                t.insert(k, k);
            }
            3 => {
                t.remove(&k);
            }
            4 => {
                t.pop_first();
            }
            _ => {
                t.pop_last();
            }
        }
        // reads must not panic either
        let _ = t.get(&k);
        let _ = t.first_from(&k);
        let _ = t.last_before(&k);
        let _ = t.range(Included(&k), Excluded(&(k + 50))).count();
        t.check().unwrap();
        assert_eq!(t.iter().count(), t.len());
        assert_eq!(t.iter().rev().count(), t.len());
    }
}

#[test]
fn rule_that_is_always_true() {
    let mut t: Tree<u64, u64> = Tree::with_rule(Rc::new(|_, _| true));
    hammer(&mut t, 1, 3000);
}

#[test]
fn rule_that_is_always_false() {
    // every item is "equal" to every other: the set keeps one
    let mut t: Tree<u64, u64> = Tree::with_rule(Rc::new(|_, _| false));
    for n in 0..100 {
        t.insert(n, n);
    }
    assert_eq!(t.len(), 1);
    hammer(&mut t, 2, 3000);
}

#[test]
fn rule_that_is_random_and_unstable() {
    // gives a different answer every call
    let state = Cell::new(0x9E3779B97F4A7C15u64);
    let rule = Rc::new(move |_: &u64, _: &u64| {
        let mut x = state.get();
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        state.set(x);
        x & 1 == 0
    });
    let mut t: Tree<u64, u64> = Tree::with_rule(rule);
    hammer(&mut t, 3, 3000);
}

#[test]
fn rule_that_loops_a_lt_b_lt_c_lt_a() {
    // numbers mod 3 in a circle: 0<1, 1<2, 2<0
    let mut t: Tree<u64, u64> = Tree::with_rule(Rc::new(|a, b| (b % 3) == (a % 3 + 1) % 3));
    hammer(&mut t, 4, 3000);
}

#[test]
fn rule_that_orders_by_the_wrong_thing_halfway() {
    // sane for small numbers, upside down for big ones
    let mut t: Tree<u64, u64> = Tree::with_rule(Rc::new(|a, b| if *a < 150 && *b < 150 { a < b } else { a > b }));
    hammer(&mut t, 5, 3000);
}

// ---- 3. items that need Drop: created and dropped counts must match ----

#[test]
fn drops_are_counted_once() {
    let base = live();
    {
        let mut t: Tree<Counted, Counted> = Tree::with_rule(Rc::new(|a: &Counted, b: &Counted| a.0 < b.0));
        let mut r = Rng(9);
        for i in 0..2000 {
            let k = r.below(500);
            // a replaced value comes back as Some, and is dropped here
            let _ = t.insert(Counted::new(k), Counted::new(i));
            if r.below(3) == 0 {
                let k2 = r.below(500);
                let _ = t.remove(&Counted::new(k2));
            }
            if r.below(50) == 0 {
                let _ = t.pop_first();
            }
            // alive = items in the tree (key and value each)
            assert_eq!(live() - base, 2 * t.len() as i64, "after step {i}");
        }
        t.check().unwrap();
        let mut right = t.split_off(&Counted::new(250));
        assert_eq!(live() - base, 2 * (t.len() + right.len()) as i64);
        right.retain(|k, _| k.0 % 2 == 0);
        assert_eq!(live() - base, 2 * (t.len() + right.len()) as i64);
        let copy = right.clone();
        assert_eq!(live() - base, 2 * (t.len() + 2 * right.len()) as i64);
        drop(copy);
        let all = t.into_vec();
        assert_eq!(live() - base, 2 * (all.len() + right.len()) as i64);
        drop(all);
        right.clear();
        assert_eq!(live() - base, 0);
    }
    assert_eq!(live() - base, 0, "something leaked or was dropped twice");
}

#[test]
fn drop_of_a_full_tree_drops_everything_once() {
    let base = live();
    {
        let mut t: Tree<Counted, ()> = Tree::with_rule(by_num());
        for n in 0..5000 {
            t.insert(Counted::new(n), ());
        }
        assert_eq!(live() - base, 5000);
    }
    assert_eq!(live() - base, 0);
}

// ---- 4. zero-size items ----

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Unit;

#[test]
fn zero_size_keys_and_values() {
    let mut t: Tree<Unit, Unit> = Tree::new();
    for _ in 0..100 {
        t.insert(Unit, Unit);
    }
    assert_eq!(t.len(), 1); // all equal
    assert_eq!(t.remove(&Unit), Some((Unit, Unit)));
    assert!(t.is_empty());
    let mut s: Tree<u64, ()> = Tree::new(); // a set: the value has no size
    for n in (0..1000).rev() {
        s.insert(n, ());
    }
    assert_eq!(s.len(), 1000);
    assert_eq!(s.first().map(|p| *p.0), Some(0));
    s.check().unwrap();
    s.check_order().unwrap();
    // zero-size keys with a rule that says all are different: never equal, so all stay (a bag by hand)
    let mut z: Tree<Unit, u64> = Tree::with_rule(Rc::new({
        let n = Cell::new(0u32);
        move |_: &Unit, _: &Unit| {
            n.set(n.get() + 1);
            n.get() % 2 == 0
        }
    }));
    for i in 0..200 {
        z.insert(Unit, i);
    }
    z.check().unwrap();
    assert_eq!(z.iter().count(), z.len());
}

// ---- 5. equal keys ----

#[test]
fn equal_keys_keep_the_old_key_and_take_the_new_value() {
    // key is (rank, tag); the rule looks at the rank only
    let rule: Rc<dyn Fn(&(u32, char), &(u32, char)) -> bool> = Rc::new(|a, b| a.0 < b.0);
    let mut t: Tree<(u32, char), i32> = Tree::with_rule(rule);
    assert_eq!(t.insert((1, 'a'), 10), None);
    assert_eq!(t.insert((1, 'b'), 20), Some(10));
    assert_eq!(t.len(), 1);
    assert_eq!(t.get_key_value(&(1, 'z')), Some((&(1, 'a'), &20)));
    assert_eq!(t.remove(&(1, 'q')), Some(((1, 'a'), 20)));
    assert!(t.is_empty());
}

// ---- 6. sizes around the node limits, and going empty and full again ----

#[test]
fn sizes_around_the_node_limits() {
    for n in [0usize, 1, 2, 15, 16, 17, 30, 31, 32, 33, 62, 63, 64, 65, 100, 481, 482, 483, 1000, 5000] {
        let mut t: Tree<u64, u64> = Tree::new();
        for i in 0..n as u64 {
            t.insert(i, i);
        }
        ok(&t);
        assert_eq!(t.len(), n);
        // remove front to back
        for i in 0..n as u64 {
            assert_eq!(t.remove(&i).map(|p| p.0), Some(i), "n={n} i={i}");
            t.check().unwrap();
        }
        assert!(t.is_empty());
        // fill again backwards, empty from the back
        for i in (0..n as u64).rev() {
            t.insert(i, i);
        }
        ok(&t);
        while let Some((k, _)) = t.pop_last() {
            assert_eq!(k as usize, t.len());
        }
        t.check().unwrap();
    }
}

#[test]
fn empty_and_fill_in_every_order() {
    let mut r = Rng(21);
    let mut t: Tree<u64, u64> = Tree::new();
    for round in 0..20 {
        let n = 50 + r.below(2000);
        let mut ks: Vec<u64> = (0..n).collect();
        for i in (1..ks.len()).rev() {
            ks.swap(i, r.below(i as u64 + 1) as usize);
        }
        for &k in &ks {
            t.insert(k, k);
        }
        ok(&t);
        for i in (1..ks.len()).rev() {
            ks.swap(i, r.below(i as u64 + 1) as usize);
        }
        for &k in &ks {
            assert!(t.remove(&k).is_some(), "round {round}");
        }
        t.check().unwrap();
        assert!(t.is_empty());
    }
}

// ---- 7. range with a custom rule, ends not in the tree, empty and backward ranges ----

#[test]
fn range_with_a_descending_rule() {
    let mut t: Tree<u64, ()> = Tree::with_rule(desc());
    for n in [10, 20, 30, 40, 50] {
        t.insert(n, ());
    }
    // the order is 50,40,30,20,10. "from 40 up to 20" is 40,30,20
    let r = |lo, hi| t.range(lo, hi).map(|p| *p.0).collect::<Vec<_>>();
    assert_eq!(r(Included(&40), Included(&20)), vec![40, 30, 20]);
    assert_eq!(r(Excluded(&40), Excluded(&20)), vec![30]);
    assert_eq!(r(Included(&45), Included(&15)), vec![40, 30, 20]); // ends not in the tree
    assert_eq!(r(Unbounded, Included(&30)), vec![50, 40, 30]);
    assert_eq!(r(Included(&30), Unbounded), vec![30, 20, 10]);
    // lo after hi in this order: empty (a range that runs the wrong way gives nothing)
    assert_eq!(r(Included(&20), Included(&40)), Vec::<u64>::new());
}

#[test]
fn empty_and_reversed_ranges() {
    let mut t: Tree<u64, ()> = Tree::new();
    for n in [10, 20, 30] {
        t.insert(n, ());
    }
    let r = |lo, hi| t.range(lo, hi).map(|p| *p.0).collect::<Vec<_>>();
    assert_eq!(r(Included(&30), Included(&10)), Vec::<u64>::new()); // reversed
    assert_eq!(r(Included(&20), Excluded(&20)), Vec::<u64>::new());
    assert_eq!(r(Excluded(&20), Included(&20)), Vec::<u64>::new());
    assert_eq!(r(Excluded(&20), Excluded(&20)), Vec::<u64>::new());
    assert_eq!(r(Included(&20), Included(&20)), vec![20]);
    assert_eq!(r(Included(&21), Included(&29)), Vec::<u64>::new()); // nothing between
    let e: Tree<u64, ()> = Tree::new();
    assert_eq!(e.range(Unbounded, Unbounded).count(), 0);
}

// ---- 9. loops that change the tree ----

#[test]
fn pop_in_a_loop_while_adding() {
    // like Dijkstra: pop the smallest, add bigger ones
    let mut t: Tree<u64, u64> = Tree::new();
    t.insert(1, 0);
    let mut seen = vec![];
    while let Some((k, _)) = t.pop_first() {
        seen.push(k);
        if k < 3000 {
            t.insert(k * 2, 0);
            t.insert(k * 2 + 1, 0);
        }
    }
    let mut sorted = seen.clone();
    sorted.sort();
    assert_eq!(seen, sorted);
    assert_eq!(seen, (1..=5999).collect::<Vec<u64>>());
}
