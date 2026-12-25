mod common;
use common::*;
use cstar_tree::Tree;
use std::ops::Bound::{Excluded, Included, Unbounded};

fn filled(ns: &[u64]) -> Tree<u64, u64> {
    let mut t = Tree::new();
    for &n in ns {
        t.insert(n, n * 10);
    }
    t
}

#[test]
fn empty_tree() {
    let t: Tree<u64, u64> = Tree::new();
    assert_eq!(t.len(), 0);
    assert!(t.is_empty());
    assert!(t.first().is_none() && t.last().is_none());
    assert!(t.get(&1).is_none());
    assert_eq!(t.iter().count(), 0);
    assert_eq!(t.iter().next_back(), None);
    assert!(t.first_from(&1).is_none() && t.last_before(&1).is_none());
    t.check().unwrap();
}

#[test]
fn insert_get_and_replace() {
    let mut t = Tree::new();
    assert_eq!(t.insert(5u64, 50u64), None);
    assert_eq!(t.insert(3, 30), None);
    assert_eq!(t.insert(8, 80), None);
    assert_eq!(t.len(), 3);
    assert_eq!(t.get(&3), Some(&30));
    assert_eq!(t.get(&4), None);
    assert!(t.contains(&8) && !t.contains(&9));
    assert_eq!(t.insert(3, 31), Some(30)); // same key: new value, old one comes back
    assert_eq!(t.len(), 3);
    assert_eq!(t.get(&3), Some(&31));
    assert_eq!(t.get_key_value(&8), Some((&8, &80)));
    *t.get_mut(&5).unwrap() += 1;
    assert_eq!(t.get(&5), Some(&51));
    assert!(t.get_mut(&6).is_none());
    ok(&t);
}

#[test]
fn iterates_in_order_and_back() {
    let mut r = Rng(7);
    let ns: Vec<u64> = (0..500).map(|_| r.below(100_000)).collect();
    let t = filled(&ns);
    let mut want: Vec<u64> = ns.clone();
    want.sort();
    want.dedup();
    assert_eq!(keys(&t), want);
    let mut back = want.clone();
    back.reverse();
    assert_eq!(t.iter().rev().map(|(k, _)| *k).collect::<Vec<_>>(), back);
    assert_eq!(t.len(), want.len());
    // both ends at once, meeting in the middle: every item once
    let mut it = t.iter();
    let mut got = vec![];
    loop {
        match it.next() {
            Some((k, _)) => got.push(*k),
            None => break,
        }
        match it.next_back() {
            Some((k, _)) => got.push(*k),
            None => break,
        }
    }
    got.sort();
    assert_eq!(got, want);
    ok(&t);
}

#[test]
fn remove_basics() {
    let mut t = filled(&[1, 2, 3, 4, 5]);
    assert_eq!(t.remove(&3), Some((3, 30)));
    assert_eq!(t.remove(&3), None);
    assert_eq!(t.remove(&99), None);
    assert_eq!(keys(&t), vec![1, 2, 4, 5]);
    assert_eq!(t.len(), 4);
    for k in [1, 2, 4, 5] {
        assert_eq!(t.remove(&k).map(|p| p.0), Some(k));
        ok(&t);
    }
    assert!(t.is_empty());
    assert!(t.first().is_none());
    t.insert(7, 70); // usable again
    assert_eq!(keys(&t), vec![7]);
}

#[test]
fn first_last_pop() {
    let mut t = filled(&[4, 9, 1, 7]);
    assert_eq!(t.first(), Some((&1, &10)));
    assert_eq!(t.last(), Some((&9, &90)));
    assert_eq!(t.pop_first(), Some((1, 10)));
    assert_eq!(t.pop_last(), Some((9, 90)));
    assert_eq!(keys(&t), vec![4, 7]);
    assert_eq!(t.pop_first(), Some((4, 40)));
    assert_eq!(t.pop_last(), Some((7, 70)));
    assert_eq!(t.pop_first(), None);
    assert_eq!(t.pop_last(), None);
    // as a queue, many items: comes out sorted
    let mut r = Rng(3);
    let mut t = Tree::new();
    for _ in 0..2000 {
        t.insert(r.below(1_000_000), 0u64);
    }
    let mut prev = None;
    while let Some((k, _)) = t.pop_first() {
        if let Some(p) = prev {
            assert!(p < k);
        }
        prev = Some(k);
        if t.len() % 97 == 0 {
            ok(&t);
        }
    }
}

#[test]
fn neighbours() {
    let t = filled(&[10, 20, 30, 40]);
    let k = |o: Option<(&u64, &u64)>| o.map(|p| *p.0);
    // first_from: first item >= x
    assert_eq!(k(t.first_from(&5)), Some(10));
    assert_eq!(k(t.first_from(&10)), Some(10));
    assert_eq!(k(t.first_from(&11)), Some(20));
    assert_eq!(k(t.first_from(&40)), Some(40));
    assert_eq!(k(t.first_from(&41)), None);
    // first_after: first item > x
    assert_eq!(k(t.first_after(&5)), Some(10));
    assert_eq!(k(t.first_after(&10)), Some(20));
    assert_eq!(k(t.first_after(&39)), Some(40));
    assert_eq!(k(t.first_after(&40)), None);
    // last_before: last item < x
    assert_eq!(k(t.last_before(&10)), None);
    assert_eq!(k(t.last_before(&11)), Some(10));
    assert_eq!(k(t.last_before(&40)), Some(30));
    assert_eq!(k(t.last_before(&99)), Some(40));
    // last_at_or_before: last item <= x
    assert_eq!(k(t.last_at_or_before(&9)), None);
    assert_eq!(k(t.last_at_or_before(&10)), Some(10));
    assert_eq!(k(t.last_at_or_before(&39)), Some(30));
    assert_eq!(k(t.last_at_or_before(&40)), Some(40));
}

#[test]
fn neighbours_agree_with_a_sorted_vec_on_a_big_tree() {
    let mut r = Rng(11);
    let ns: Vec<u64> = (0..3000).map(|_| r.below(10_000) * 2).collect(); // even only: odd probes miss
    let t = filled(&ns);
    let mut v = ns.clone();
    v.sort();
    v.dedup();
    for _ in 0..3000 {
        let x = r.below(20_100);
        let ge = v.iter().copied().find(|&n| n >= x);
        let gt = v.iter().copied().find(|&n| n > x);
        let lt = v.iter().copied().rev().find(|&n| n < x);
        let le = v.iter().copied().rev().find(|&n| n <= x);
        assert_eq!(t.first_from(&x).map(|p| *p.0), ge, "first_from {x}");
        assert_eq!(t.first_after(&x).map(|p| *p.0), gt, "first_after {x}");
        assert_eq!(t.last_before(&x).map(|p| *p.0), lt, "last_before {x}");
        assert_eq!(t.last_at_or_before(&x).map(|p| *p.0), le, "last_at_or_before {x}");
    }
}

#[test]
fn range_all_bound_kinds() {
    let t = filled(&[10, 20, 30, 40, 50]);
    let r = |lo, hi| t.range(lo, hi).map(|p| *p.0).collect::<Vec<_>>();
    assert_eq!(r(Included(&20), Included(&40)), vec![20, 30, 40]);
    assert_eq!(r(Excluded(&20), Included(&40)), vec![30, 40]);
    assert_eq!(r(Included(&20), Excluded(&40)), vec![20, 30]);
    assert_eq!(r(Excluded(&20), Excluded(&40)), vec![30]);
    assert_eq!(r(Unbounded, Excluded(&30)), vec![10, 20]);
    assert_eq!(r(Included(&30), Unbounded), vec![30, 40, 50]);
    assert_eq!(r(Unbounded, Unbounded), vec![10, 20, 30, 40, 50]);
    // ends that are not in the tree
    assert_eq!(r(Included(&15), Included(&45)), vec![20, 30, 40]);
    assert_eq!(r(Excluded(&15), Excluded(&45)), vec![20, 30, 40]);
    // outside, empty
    assert_eq!(r(Included(&60), Unbounded), Vec::<u64>::new());
    assert_eq!(r(Unbounded, Excluded(&10)), Vec::<u64>::new());
    assert_eq!(r(Included(&41), Included(&49)), Vec::<u64>::new());
    // backwards
    let back: Vec<u64> = t.range(Included(&20), Included(&40)).rev().map(|p| *p.0).collect();
    assert_eq!(back, vec![40, 30, 20]);
}

#[test]
fn range_on_a_big_tree_agrees_with_a_sorted_vec() {
    let mut r = Rng(5);
    let ns: Vec<u64> = (0..4000).map(|_| r.below(50_000)).collect();
    let t = filled(&ns);
    let mut v = ns.clone();
    v.sort();
    v.dedup();
    for _ in 0..500 {
        let a = r.below(50_000);
        let b = r.below(50_000);
        let (a, b) = if a <= b { (a, b) } else { (b, a) };
        let want: Vec<u64> = v.iter().copied().filter(|&n| n >= a && n < b).collect();
        let got: Vec<u64> = t.range(Included(&a), Excluded(&b)).map(|p| *p.0).collect();
        assert_eq!(got, want, "range {a}..{b}");
        let mut wr = want.clone();
        wr.reverse();
        let gr: Vec<u64> = t.range(Included(&a), Excluded(&b)).rev().map(|p| *p.0).collect();
        assert_eq!(gr, wr);
    }
}

#[test]
fn custom_rule_descending() {
    let mut t: Tree<u64, u64> = Tree::with_rule(desc());
    for n in [5, 1, 9, 3, 7] {
        t.insert(n, n);
    }
    assert_eq!(keys(&t), vec![9, 7, 5, 3, 1]);
    assert_eq!(t.first().map(|p| *p.0), Some(9)); // first = first by the rule
    assert_eq!(t.last().map(|p| *p.0), Some(1));
    assert_eq!(t.get(&7), Some(&7));
    assert_eq!(t.remove(&9).map(|p| p.0), Some(9));
    assert_eq!(t.pop_first().map(|p| p.0), Some(7));
    // "from" and "after" follow the rule: from 5, going on, comes 3
    assert_eq!(t.first_from(&5).map(|p| *p.0), Some(5));
    assert_eq!(t.first_after(&5).map(|p| *p.0), Some(3));
    assert_eq!(t.last_before(&5).map(|p| *p.0), None);
    assert_eq!(t.last_before(&3).map(|p| *p.0), Some(5));
    ok(&t);
}

#[test]
fn custom_rule_on_a_field_by_key() {
    // items are (name length, name); the rule looks at the length only
    let rule: std::rc::Rc<dyn Fn(&(usize, &'static str), &(usize, &'static str)) -> bool> =
        std::rc::Rc::new(|a, b| a.0 < b.0);
    let mut t: Tree<(usize, &'static str), ()> = Tree::with_rule(rule);
    t.insert((3, "cat"), ());
    t.insert((5, "horse"), ());
    t.insert((2, "ox"), ());
    // equal under the rule: the old key stays, the set keeps one
    t.insert((3, "dog"), ());
    assert_eq!(t.len(), 3);
    let names: Vec<&str> = t.iter().map(|(k, _)| k.1).collect();
    assert_eq!(names, vec!["ox", "cat", "horse"]);
    assert!(t.contains(&(5, "anything")));
    assert_eq!(t.remove(&(2, "zz")).map(|p| p.0 .1), Some("ox"));
}

#[test]
fn get_or_insert_with_counts_words() {
    let mut t: Tree<u64, u64> = Tree::new();
    for n in [3, 1, 3, 2, 3, 1] {
        *t.get_or_insert_with(n, || 0) += 1;
    }
    assert_eq!(t.iter().map(|(k, v)| (*k, *v)).collect::<Vec<_>>(), vec![(1, 2), (2, 1), (3, 3)]);
    // an existing key must not call the closure
    t.get_or_insert_with(3, || panic!("must not run"));
}

#[test]
fn iter_mut_in_order() {
    let mut t = filled(&[3, 1, 2]);
    for (k, v) in t.iter_mut() {
        *v += *k;
    }
    assert_eq!(t.iter().map(|(_, v)| *v).collect::<Vec<_>>(), vec![11, 22, 33]);
    // big, crosses nodes
    let mut t = filled(&(0..1000).collect::<Vec<_>>());
    for (k, v) in t.iter_mut() {
        *v = *k + 1;
    }
    assert!(t.iter().all(|(k, v)| *v == *k + 1));
}

#[test]
fn retain_keeps_matches() {
    let mut t = filled(&(0..1000).collect::<Vec<_>>());
    t.retain(|k, v| {
        *v += 1;
        k % 3 == 0
    });
    assert_eq!(t.len(), 334);
    assert!(t.iter().all(|(k, v)| k % 3 == 0 && *v == k * 10 + 1));
    ok(&t);
    t.retain(|_, _| false);
    assert!(t.is_empty());
    t.check().unwrap();
}

#[test]
fn clone_is_independent() {
    let mut a = filled(&(0..200).collect::<Vec<_>>());
    let b = a.clone();
    a.remove(&5);
    a.insert(1000, 1);
    assert_eq!(b.len(), 200);
    assert!(b.contains(&5) && !b.contains(&1000));
    ok(&a);
    ok(&b);
    // the clone shares the rule
    let mut d: Tree<u64, u64> = Tree::with_rule(desc());
    d.insert(1, 1);
    d.insert(2, 2);
    let mut e = d.clone();
    e.insert(3, 3);
    assert_eq!(keys(&e), vec![3, 2, 1]);
}

#[test]
fn split_off_cases() {
    let split = |at: u64| {
        let mut t = filled(&(0..100).map(|n| n * 2).collect::<Vec<_>>());
        let right = t.split_off(&at);
        ok(&t);
        ok(&right);
        assert_eq!(t.len() + right.len(), 100);
        assert!(keys(&t).iter().all(|&k| k < at));
        assert!(keys(&right).iter().all(|&k| k >= at));
        (t.len(), right.len())
    };
    assert_eq!(split(0), (0, 100)); // at the first key: all go
    assert_eq!(split(198), (99, 1)); // at the last key
    assert_eq!(split(100), (50, 50)); // in the middle, present
    assert_eq!(split(101), (51, 49)); // in the middle, missing
    assert_eq!(split(5000), (100, 0)); // after the last
    // empty tree
    let mut e: Tree<u64, u64> = Tree::new();
    assert!(e.split_off(&3).is_empty());
    // both halves stay usable
    let mut t = filled(&[1, 2, 3, 4]);
    let mut r = t.split_off(&3);
    t.insert(10, 0);
    r.insert(0, 0);
    assert_eq!(keys(&t), vec![1, 2, 10]);
    assert_eq!(keys(&r), vec![0, 3, 4]);
}

#[test]
fn split_off_with_a_rule() {
    let mut t: Tree<u64, u64> = Tree::with_rule(desc());
    for n in 1..=10 {
        t.insert(n, n);
    }
    // order is 10,9,...,1; "from 5" is 5,4,3,2,1
    let r = t.split_off(&5);
    assert_eq!(keys(&t), vec![10, 9, 8, 7, 6]);
    assert_eq!(keys(&r), vec![5, 4, 3, 2, 1]);
    assert_eq!(r.first().map(|p| *p.0), Some(5)); // the rule came along
}

#[test]
fn into_vec_and_clear() {
    let t = filled(&[3, 1, 2]);
    assert_eq!(t.into_vec(), vec![(1, 10), (2, 20), (3, 30)]);
    let mut t = filled(&(0..500).collect::<Vec<_>>());
    t.clear();
    assert!(t.is_empty());
    t.check().unwrap();
    t.insert(1, 1);
    assert_eq!(keys(&t), vec![1]);
}

#[test]
fn text_keys() {
    let mut t: Tree<String, usize> = Tree::new();
    for w in ["pear", "apple", "fig", "apple", "kiwi"] {
        *t.get_or_insert_with(w.to_string(), || 0) += 1;
    }
    let all: Vec<(&str, usize)> = t.iter().map(|(k, v)| (k.as_str(), *v)).collect();
    assert_eq!(all, vec![("apple", 2), ("fig", 1), ("kiwi", 1), ("pear", 1)]);
    assert_eq!(t.first_from(&"g".to_string()).map(|p| p.0.as_str()), Some("kiwi"));
}
