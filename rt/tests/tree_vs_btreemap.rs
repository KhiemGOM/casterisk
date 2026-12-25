// Test 10: random operations on our tree and on std's BTreeMap. After every step they must agree.
mod common;
use common::*;
use cstar_tree::Tree;
use std::collections::BTreeMap;
use std::ops::Bound::{Excluded, Included, Unbounded};

fn run(seed: u64, steps: usize, key_range: u64) {
    let mut r = Rng(seed);
    let mut t: Tree<u64, u64> = Tree::new();
    let mut m: BTreeMap<u64, u64> = BTreeMap::new();
    for step in 0..steps {
        let k = r.below(key_range);
        let v = r.next();
        match r.below(14) {
            0..=3 => assert_eq!(t.insert(k, v), m.insert(k, v), "insert {k} step {step}"),
            4 | 5 => assert_eq!(t.remove(&k), m.remove_entry(&k), "remove {k} step {step}"),
            6 => assert_eq!(t.pop_first(), m.pop_first(), "pop_first step {step}"),
            7 => assert_eq!(t.pop_last(), m.pop_last(), "pop_last step {step}"),
            8 => assert_eq!(t.get(&k), m.get(&k)),
            9 => {
                assert_eq!(t.first_from(&k).map(|p| (*p.0, *p.1)), m.range(k..).next().map(|p| (*p.0, *p.1)));
                assert_eq!(
                    t.first_after(&k).map(|p| (*p.0, *p.1)),
                    m.range((Excluded(k), Unbounded)).next().map(|p| (*p.0, *p.1))
                );
            }
            10 => {
                assert_eq!(t.last_before(&k).map(|p| (*p.0, *p.1)), m.range(..k).next_back().map(|p| (*p.0, *p.1)));
                assert_eq!(t.last_at_or_before(&k).map(|p| (*p.0, *p.1)), m.range(..=k).next_back().map(|p| (*p.0, *p.1)));
            }
            11 => {
                let j = k + r.below(key_range / 4 + 1);
                let a: Vec<_> = t.range(Included(&k), Excluded(&j)).map(|p| (*p.0, *p.1)).collect();
                let b: Vec<_> = m.range(k..j).map(|p| (*p.0, *p.1)).collect();
                assert_eq!(a, b, "range {k}..{j}");
                let ar: Vec<_> = t.range(Included(&k), Excluded(&j)).rev().map(|p| (*p.0, *p.1)).collect();
                let br: Vec<_> = m.range(k..j).rev().map(|p| (*p.0, *p.1)).collect();
                assert_eq!(ar, br);
            }
            12 => {
                *t.get_or_insert_with(k, || 0) += 1;
                *m.entry(k).or_insert(0) += 1;
            }
            _ => {
                if r.below(20) == 0 {
                    t.retain(|k, _| k % 5 != 0);
                    m.retain(|k, _| k % 5 != 0);
                }
            }
        }
        assert_eq!(t.len(), m.len(), "len step {step}");
        if step % 50 == 0 {
            t.check().unwrap();
            t.check_order().unwrap();
            assert!(t.iter().map(|p| (*p.0, *p.1)).eq(m.iter().map(|p| (*p.0, *p.1))), "contents step {step}");
        }
    }
    t.check().unwrap();
    assert!(t.iter().map(|p| (*p.0, *p.1)).eq(m.iter().map(|p| (*p.0, *p.1))));
    assert!(t.iter().rev().map(|p| (*p.0, *p.1)).eq(m.iter().rev().map(|p| (*p.0, *p.1))));
}

#[test]
fn small_key_space_lots_of_collisions() {
    for seed in 1..=8 {
        run(seed, 20_000, 40);
    }
}
#[test]
fn medium_key_space() {
    for seed in 1..=6 {
        run(seed * 31, 30_000, 2_000);
    }
}
#[test]
fn big_key_space() {
    run(99, 60_000, 1_000_000);
}
