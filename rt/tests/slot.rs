//! `hash_slot`: keys that look alike spread over the table, and two sizes give two orders.
use cstar_tree::hash_slot;

/// The most keys that share one slot, when there are as many slots as keys.
fn most(keys: impl Iterator<Item = impl std::hash::Hash>, slots: usize) -> usize {
    let mut taken = vec![0; slots];
    for key in keys { taken[hash_slot(&key, slots)] += 1; }
    *taken.iter().max().unwrap()
}

#[test]
fn keys_that_look_alike_spread() {
    const N: usize = 1 << 16;
    for step in [1i64, 2, 8, 1000, 1 << 16, 1 << 20, 1 << 32, 1 << 40, -1] {
        assert!(most((0..N as i64).map(|i| i.wrapping_mul(step)), N) < 14, "{step}");
    }
    assert!(most((0..N).map(|i| i as f64).map(f64::to_bits), N) < 14);
    assert!(most((0..N).map(|i| (i % 256, i / 256)), N) < 14);
    assert!(most((0..N).map(|i| format!("w{i}")), N) < 14);
    assert!(most((0..N).map(|i| format!("a long key with the number {i} in it")), N) < 14);
    assert!(most((0..8).map(|n| "\0".repeat(n)), 1 << 12) < 3);
}

#[test]
fn a_smaller_table_has_another_order() {
    // The keys of the first half of a big table do not all go to the first part of a table with half the slots.
    let first: Vec<u64> = (0..100_000).filter(|key| hash_slot(key, 1 << 18) < 1 << 17).collect();
    let low = first.iter().filter(|key| hash_slot(*key, 1 << 17) < 1 << 16).count();
    assert!(low * 10 > first.len() * 4 && low * 10 < first.len() * 6);
}
