mod common;
use common::*;
use cstar_tree::Tree;

#[test]
fn a_hundred_thousand_items() {
    let mut t: Tree<u64, u64> = Tree::new();
    let mut r = Rng(1);
    let mut want = std::collections::BTreeSet::new();
    for _ in 0..100_000 {
        let k = r.below(10_000_000);
        t.insert(k, k);
        want.insert(k);
    }
    ok(&t);
    assert_eq!(t.len(), want.len());
    assert!(t.iter().map(|p| *p.0).eq(want.iter().copied()));
    for k in want.iter().copied().collect::<Vec<_>>() {
        assert!(t.remove(&k).is_some());
    }
    assert!(t.is_empty());
    t.check().unwrap();
}

#[test]
fn in_order_inserts_keep_the_tree_balanced() {
    let mut t: Tree<u64, ()> = Tree::new();
    for n in 0..200_000u64 {
        t.insert(n, ());
    }
    t.check().unwrap(); // check() also tests that all leaves are at the same depth
    for n in (0..200_000u64).rev() {
        t.remove(&n);
    }
    assert!(t.is_empty());
}

/// Run by hand: cargo test --release -- --ignored ten_million
#[test]
#[ignore]
fn ten_million_items() {
    let mut t: Tree<u64, ()> = Tree::new();
    let mut r = Rng(5);
    for _ in 0..10_000_000 {
        t.insert(r.next(), ());
    }
    t.check().unwrap();
    let mut prev = 0;
    let mut n = 0usize;
    for (k, _) in t.iter() {
        assert!(*k >= prev);
        prev = *k;
        n += 1;
    }
    assert_eq!(n, t.len());
    while t.pop_first().is_some() {}
}
