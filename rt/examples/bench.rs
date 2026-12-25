// Speed test: our tree against std's BTreeSet / BTreeMap. Run: cargo run --release --example bench
use cstar_tree::Tree;
use std::collections::BTreeSet;
use std::ops::Bound::Included;
use std::rc::Rc;
use std::time::Instant;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545F4914F6CDD1D)
    }
}

fn median(mut f: impl FnMut() -> f64) -> f64 {
    let mut v = [f(), f(), f()];
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    v[1]
}
fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1000.0
}

fn row(name: &str, n: usize, std_ms: f64, ours: f64, lam: Option<f64>) {
    match lam {
        Some(l) => println!("{name:<28} {n:>8}  std {std_ms:>9.1} ms  ours {ours:>9.1} ms  x{:.2}  lambda {l:>9.1} ms  x{:.2}", ours / std_ms, l / std_ms),
        None => println!("{name:<28} {n:>8}  std {std_ms:>9.1} ms  ours {ours:>9.1} ms  x{:.2}", ours / std_ms),
    }
}

fn run_u64(n: usize) {
    let mut r = Rng(12345);
    let keys: Vec<u64> = (0..n).map(|_| r.next()).collect();
    let probes: Vec<u64> = (0..n).map(|i| if i % 2 == 0 { keys[i] } else { r.next() }).collect();
    let lam: Rc<dyn Fn(&u64, &u64) -> bool> = Rc::new(|a, b| a < b);

    let s = median(|| { let t = Instant::now(); let mut s = BTreeSet::new(); for &k in &keys { s.insert(k); } std::hint::black_box(&s); ms(t) });
    let o = median(|| { let t = Instant::now(); let mut s: Tree<u64, ()> = Tree::new(); for &k in &keys { s.insert(k, ()); } std::hint::black_box(&s); ms(t) });
    let l = median(|| { let t = Instant::now(); let mut s: Tree<u64, ()> = Tree::with_rule(lam.clone()); for &k in &keys { s.insert(k, ()); } std::hint::black_box(&s); ms(t) });
    row("insert random", n, s, o, Some(l));

    let mut bs = BTreeSet::new();
    let mut ot: Tree<u64, ()> = Tree::new();
    let mut lt: Tree<u64, ()> = Tree::with_rule(lam.clone());
    for &k in &keys { bs.insert(k); ot.insert(k, ()); lt.insert(k, ()); }

    let s = median(|| { let t = Instant::now(); let mut c = 0; for k in &probes { if bs.contains(k) { c += 1; } } std::hint::black_box(c); ms(t) });
    let o = median(|| { let t = Instant::now(); let mut c = 0; for k in &probes { if ot.contains(k) { c += 1; } } std::hint::black_box(c); ms(t) });
    let l = median(|| { let t = Instant::now(); let mut c = 0; for k in &probes { if lt.contains(k) { c += 1; } } std::hint::black_box(c); ms(t) });
    row("lookup (half missing)", n, s, o, Some(l));

    let s = median(|| { let t = Instant::now(); let mut c = 0u64; for k in bs.iter() { c = c.wrapping_add(*k); } std::hint::black_box(c); ms(t) });
    let o = median(|| { let t = Instant::now(); let mut c = 0u64; for (k, _) in ot.iter() { c = c.wrapping_add(*k); } std::hint::black_box(c); ms(t) });
    row("iterate all", n, s, o, None);

    let s = median(|| { let t = Instant::now(); let mut b = bs.clone(); for k in &keys { b.remove(k); } std::hint::black_box(&b); ms(t) });
    let o = median(|| { let t = Instant::now(); let mut b = ot.clone(); for k in &keys { b.remove(k); } std::hint::black_box(&b); ms(t) });
    row("remove random (incl. clone)", n, s, o, None);

    let s = median(|| { let t = Instant::now(); let mut b = BTreeSet::new(); for k in 0..n as u64 { b.insert(k); } std::hint::black_box(&b); ms(t) });
    let o = median(|| { let t = Instant::now(); let mut b: Tree<u64, ()> = Tree::new(); for k in 0..n as u64 { b.insert(k, ()); } std::hint::black_box(&b); ms(t) });
    row("insert in order", n, s, o, None);

    let s = median(|| { let t = Instant::now(); let mut b = bs.clone(); let mut c = 0u64; while let Some(k) = b.pop_first() { c = c.wrapping_add(k); } std::hint::black_box(c); ms(t) });
    let o = median(|| { let t = Instant::now(); let mut b = ot.clone(); let mut c = 0u64; while let Some((k, _)) = b.pop_first() { c = c.wrapping_add(k); } std::hint::black_box(c); ms(t) });
    row("pop_first until empty (incl. clone)", n, s, o, None);
}

fn run_range() {
    let n = 1_000_000usize;
    let ks: Vec<u64> = (0..n as u64).map(|i| i * 3).collect();
    let bs: BTreeSet<u64> = ks.iter().copied().collect();
    let mut ot: Tree<u64, ()> = Tree::new();
    for &k in &ks { ot.insert(k, ()); }
    let mut r = Rng(9);
    let starts: Vec<u64> = (0..100_000).map(|_| r.next() % (n as u64 * 3 - 400)).collect();
    let s = median(|| { let t = Instant::now(); let mut c = 0usize; for &a in &starts { c += bs.range(a..a + 300).count(); } std::hint::black_box(c); ms(t) });
    let o = median(|| { let t = Instant::now(); let mut c = 0usize; for a in &starts { let hi = a + 300; c += ot.range(Included(a), std::ops::Bound::Excluded(&hi)).count(); } std::hint::black_box(c); ms(t) });
    row("range of ~100 items x 100k", n, s, o, None);
}

fn run_string(n: usize) {
    let mut r = Rng(777);
    let keys: Vec<String> = (0..n).map(|_| { let len = 8 + (r.next() % 17) as usize; (0..len).map(|_| (b'a' + (r.next() % 26) as u8) as char).collect() }).collect();
    let s = median(|| { let t = Instant::now(); let mut s = BTreeSet::new(); for k in &keys { s.insert(k.clone()); } std::hint::black_box(&s); ms(t) });
    let o = median(|| { let t = Instant::now(); let mut s: Tree<String, ()> = Tree::new(); for k in &keys { s.insert(k.clone(), ()); } std::hint::black_box(&s); ms(t) });
    row("insert random (String)", n, s, o, None);
    let bs: BTreeSet<String> = keys.iter().cloned().collect();
    let mut ot: Tree<String, ()> = Tree::new();
    for k in &keys { ot.insert(k.clone(), ()); }
    let s = median(|| { let t = Instant::now(); let mut c = 0; for k in &keys { if bs.contains(k) { c += 1; } } std::hint::black_box(c); ms(t) });
    let o = median(|| { let t = Instant::now(); let mut c = 0; for k in &keys { if ot.contains(k) { c += 1; } } std::hint::black_box(c); ms(t) });
    row("lookup (String)", n, s, o, None);
}

fn main() {
    for n in [10_000, 100_000, 1_000_000] {
        run_u64(n);
        println!();
    }
    run_range();
    println!();
    for n in [10_000, 100_000, 1_000_000] {
        run_string(n);
    }
}
