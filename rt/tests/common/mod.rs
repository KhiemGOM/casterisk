#![allow(dead_code)]
use cstar_tree::Tree;
use std::cell::Cell;
use std::rc::Rc;

/// Small random numbers (xorshift64*), the same every run.
pub struct Rng(pub u64);
impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545F4914F6CDD1D)
    }
    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

pub fn keys<V>(t: &Tree<u64, V>) -> Vec<u64> {
    t.iter().map(|(k, _)| *k).collect()
}

pub fn ok(t: &Tree<u64, u64>) {
    t.check().unwrap();
    t.check_order().unwrap();
    assert_eq!(t.iter().count(), t.len());
}

pub fn desc() -> Rc<dyn Fn(&u64, &u64) -> bool> {
    Rc::new(|a, b| a > b)
}

thread_local! {
    pub static LIVE: Cell<i64> = const { Cell::new(0) };
}

/// An item that counts how many are alive. Used to find leaks and double drops.
#[derive(Debug)]
pub struct Counted(pub u64);
impl Counted {
    pub fn new(n: u64) -> Self {
        LIVE.with(|c| c.set(c.get() + 1));
        Counted(n)
    }
}
impl Clone for Counted {
    fn clone(&self) -> Self {
        Counted::new(self.0)
    }
}
impl Drop for Counted {
    fn drop(&mut self) {
        LIVE.with(|c| c.set(c.get() - 1));
    }
}
pub fn live() -> i64 {
    LIVE.with(|c| c.get())
}
pub fn by_num() -> Rc<dyn Fn(&Counted, &Counted) -> bool> {
    Rc::new(|a, b| a.0 < b.0)
}
