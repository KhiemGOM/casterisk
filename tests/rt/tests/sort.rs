//! `merge_sort`: a stable sort that never loses an item, whatever the order says.
use cstar_tree::merge_sort;
use std::cell::Cell;
use std::panic::{AssertUnwindSafe, catch_unwind};

/// Numbers that look mixed, and are the same in each run.
fn mixed(n: usize, most: u64) -> Vec<(u64, usize)> {
    let mut x = 12345u64 + n as u64;
    (0..n).map(|i| { x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); ((x >> 33) % most, i) }).collect()
}
const SIZES: [usize; 16] = [0, 1, 2, 3, 15, 16, 17, 31, 32, 33, 34, 100, 1000, 1023, 4097, 20000];

#[test]
fn sorts_like_rust_and_keeps_equal_items_in_place() {
    for n in SIZES {
        for most in [1, 2, 10, 1 << 30] {
            let mut mine = mixed(n, most);
            let mut rust = mine.clone();
            merge_sort(&mut mine, |right, left| right.0 < left.0);
            rust.sort_by_key(|item| item.0);
            assert_eq!(mine, rust, "{n} {most}");
            merge_sort(&mut mine, |right, left| right.0 > left.0);
            rust.sort_by_key(|item| std::cmp::Reverse(item.0));
            assert_eq!(mine, rust, "down {n} {most}");
        }
    }
}

#[test]
fn an_order_without_sense_loses_nothing() {
    for n in SIZES {
        for rule in 0..3 {
            let mut items: Vec<String> = (0..n).map(|i| i.to_string()).collect();
            let mut turn = 0u32;
            merge_sort(&mut items, |_, _| { turn = turn.wrapping_mul(1103515245).wrapping_add(12345); [true, false, turn >> 30 == 1][rule] });
            let mut numbers: Vec<usize> = items.iter().map(|item| item.parse().unwrap()).collect();
            numbers.sort();
            assert_eq!(numbers, (0..n).collect::<Vec<_>>());
        }
    }
}

struct Counted<'a>(u64, Box<usize>, &'a Cell<usize>);
impl Drop for Counted<'_> {
    fn drop(&mut self) { self.2.set(self.2.get() + 1); }
}

#[test]
fn an_order_that_panics_leaves_every_item_once() {
    for n in [2, 16, 17, 33, 100, 1000] {
        for stop in [0, 1, 7, 20, 90, 150, 500, 4000] {
            let drops = Cell::new(0);
            let mut items: Vec<Counted> = mixed(n, 50).into_iter().map(|(key, i)| Counted(key, Box::new(i), &drops)).collect();
            let mut calls = 0;
            let _ = catch_unwind(AssertUnwindSafe(|| merge_sort(&mut items, |right, left| {
                if calls == stop { std::panic::resume_unwind(Box::new(())); }
                calls += 1;
                right.0 < left.0
            })));
            assert_eq!(drops.get(), 0);
            let mut seen: Vec<usize> = items.iter().map(|item| *item.1).collect();
            seen.sort();
            assert_eq!(seen, (0..n).collect::<Vec<_>>(), "{n} {stop}");
            drop(items);
            assert_eq!(drops.get(), n);
        }
    }
}

#[test]
fn items_without_a_size() {
    let mut items = vec![(); 1000];
    merge_sort(&mut items, |_, _| true);
    assert_eq!(items.len(), 1000);
}
