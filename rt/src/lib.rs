//! The native parts of std. First the sorted tree: a B-tree with its nodes in a Vec (an arena). Only `merge` below uses `unsafe`.
//!
//! One tree gives `SortedSet` (value `()`), `SortedBag` (value is a count) and `SortedMap`.
//! The order is `<` of the key, an order with a type (`ordered_by`), or a rule that the owner gives (`with_rule`). The rule is called
//! only to compare, and the tree is valid between any two calls of it. So a rule that panics, or
//! one that is not a real order, can lose nothing and cannot damage the tree.
//!
//! A node holds up to `MAX_KEYS` items. Items sit in inner nodes too (a B-tree, not a B+ tree), so
//! no key is ever copied.
#![deny(unsafe_code)]
/// The fixed Rust that every generated program uses.
pub mod helpers;
use std::ops::Bound;
use std::rc::Rc;

/// Smallest number of children of an inner node (not the root).
const T: usize = 32;
const MAX_KEYS: usize = 2 * T - 1;
const NONE: u32 = u32::MAX;

/// How the order is given. For the key's own `<` the search loops are made for the key type
/// (`lower`, `upper`), so the compare is inline: one call per node, not one per compare.
enum Rule<K> {
    Own { less: fn(&K, &K) -> bool, lower: fn(&[K], &K) -> (usize, bool), upper: fn(&[K], &K) -> usize },
    Custom(Rc<dyn Fn(&K, &K) -> bool>),
}
impl<K> Clone for Rule<K> {
    fn clone(&self) -> Self {
        match self {
            Rule::Own { less, lower, upper } => Rule::Own { less: *less, lower: *lower, upper: *upper },
            Rule::Custom(r) => Rule::Custom(r.clone()),
        }
    }
}

/// First index whose key is not before `k`, and whether that key equals `k`.
#[inline(always)]
fn lower_by<K>(keys: &[K], k: &K, lt: impl Fn(&K, &K) -> bool) -> (usize, bool) {
    let (mut lo, mut hi) = (0, keys.len());
    while lo < hi {
        let mid = (lo + hi) / 2;
        if lt(&keys[mid], k) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    (lo, lo < keys.len() && !lt(k, &keys[lo]))
}
/// First index whose key is after `k`.
#[inline(always)]
fn upper_by<K>(keys: &[K], k: &K, lt: impl Fn(&K, &K) -> bool) -> usize {
    let (mut lo, mut hi) = (0, keys.len());
    while lo < hi {
        let mid = (lo + hi) / 2;
        if lt(k, &keys[mid]) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    lo
}
fn own_less<K: Ord>(a: &K, b: &K) -> bool {
    a < b
}
fn own_lower<K: Ord>(keys: &[K], k: &K) -> (usize, bool) {
    lower_by(keys, k, |a, b| a < b)
}
fn own_upper<K: Ord>(keys: &[K], k: &K) -> usize {
    upper_by(keys, k, |a, b| a < b)
}

/// An order that is known when the program is built, so that the compare is inline (`Tree::ordered_by`).
pub trait Before<K> {
    fn before(a: &K, b: &K) -> bool;
}
fn typed_less<K, O: Before<K>>(a: &K, b: &K) -> bool {
    O::before(a, b)
}
fn typed_lower<K, O: Before<K>>(keys: &[K], k: &K) -> (usize, bool) {
    lower_by(keys, k, O::before)
}
fn typed_upper<K, O: Before<K>>(keys: &[K], k: &K) -> usize {
    upper_by(keys, k, O::before)
}

#[derive(Clone)]
struct Node<K, V> {
    keys: Vec<K>,
    vals: Vec<V>,
    /// Empty for a leaf. Else `keys.len() + 1` node numbers.
    kids: Vec<u32>,
}
impl<K, V> Node<K, V> {
    fn leaf(&self) -> bool {
        self.kids.is_empty()
    }
}

pub struct Tree<K, V> {
    nodes: Vec<Node<K, V>>,
    free: Vec<u32>,
    root: u32,
    len: usize,
    rule: Rule<K>,
}

impl<K: Ord, V> Tree<K, V> {
    /// A tree ordered by the key's own `<`.
    pub fn new() -> Self {
        Tree { nodes: Vec::new(), free: Vec::new(), root: NONE, len: 0, rule: Rule::Own { less: own_less::<K>, lower: own_lower::<K>, upper: own_upper::<K> } }
    }
}
impl<K, V> Tree<K, V> {
    /// A tree ordered by `O` (what the C* bound `Comparable` gives, the order of `cmp`).
    pub fn ordered_by<O: Before<K>>() -> Self {
        Tree { nodes: Vec::new(), free: Vec::new(), root: NONE, len: 0, rule: Rule::Own { less: typed_less::<K, O>, lower: typed_lower::<K, O>, upper: typed_upper::<K, O> } }
    }
}
impl<K: Ord, V> Default for Tree<K, V> {
    fn default() -> Self {
        Self::new()
    }
}
impl<K: Clone, V: Clone> Clone for Tree<K, V> {
    fn clone(&self) -> Self {
        Tree {
            nodes: self.nodes.clone(),
            free: self.free.clone(),
            root: self.root,
            len: self.len,
            rule: self.rule.clone(),
        }
    }
}

/// A place in the tree: a stack of `(node, index)`. The top is an item (`index < keys.len()`).
/// Below it, `index` is the child that we went down into.
#[derive(Clone)]
struct Path {
    a: [(u32, u32); MAX_DEPTH],
    n: usize,
}
/// A node has at least `T` children (the root two), so with fewer than 2^32 nodes the tree is under 10 deep.
const MAX_DEPTH: usize = 24;
impl Path {
    fn new() -> Path {
        Path { a: [(0, 0); MAX_DEPTH], n: 0 }
    }
    fn push(&mut self, (n, i): (u32, usize)) {
        self.a[self.n] = (n, i as u32);
        self.n += 1;
    }
    fn pop(&mut self) -> Option<(u32, usize)> {
        if self.n == 0 {
            return None;
        }
        self.n -= 1;
        let (n, i) = self.a[self.n];
        Some((n, i as usize))
    }
    fn last(&self) -> Option<(u32, usize)> {
        if self.n == 0 { None } else { Some((self.a[self.n - 1].0, self.a[self.n - 1].1 as usize)) }
    }
    fn is_empty(&self) -> bool {
        self.n == 0
    }
}

pub struct Iter<'a, K, V> {
    t: &'a Tree<K, V>,
    front: Path,
    back: Path,
    done: bool,
}

impl<'a, K, V> Iterator for Iter<'a, K, V> {
    type Item = (&'a K, &'a V);
    fn next(&mut self) -> Option<Self::Item> {
        if self.done {
            return None;
        }
        let f = match self.front.last() {
            Some(f) => f,
            None => {
                self.done = true;
                return None;
            }
        };
        let item = self.t.at(f);
        if self.back.last() == Some(f) {
            self.done = true;
        } else {
            // The next item of the same leaf: only the index moves.
            let node = &self.t.nodes[f.0 as usize];
            if node.kids.is_empty() && f.1 + 1 < node.keys.len() {
                self.front.a[self.front.n - 1].1 += 1;
                return Some(item);
            }
            self.t.step_front(&mut self.front);
            if self.front.is_empty() {
                self.done = true;
            }
        }
        Some(item)
    }
}
impl<'a, K, V> DoubleEndedIterator for Iter<'a, K, V> {
    fn next_back(&mut self) -> Option<Self::Item> {
        if self.done {
            return None;
        }
        let b = match self.back.last() {
            Some(b) => b,
            None => {
                self.done = true;
                return None;
            }
        };
        let item = self.t.at(b);
        if self.front.last() == Some(b) {
            self.done = true;
        } else {
            self.t.step_back(&mut self.back);
            if self.back.is_empty() {
                self.done = true;
            }
        }
        Some(item)
    }
}

impl<K, V> Tree<K, V> {
    /// A tree ordered by a rule: `rule(a, b)` is true when `a` comes before `b`.
    pub fn with_rule(rule: Rc<dyn Fn(&K, &K) -> bool>) -> Self {
        Tree { nodes: Vec::new(), free: Vec::new(), root: NONE, len: 0, rule: Rule::Custom(rule) }
    }

    pub fn len(&self) -> usize {
        self.len
    }
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
    pub fn clear(&mut self) {
        self.nodes.clear();
        self.free.clear();
        self.root = NONE;
        self.len = 0;
    }

    // ---- compare ----

    pub fn lt(&self, a: &K, b: &K) -> bool {
        match &self.rule {
            Rule::Own { less, .. } => less(a, b),
            Rule::Custom(r) => r(a, b),
        }
    }
    /// First index whose key is not before `k`, and whether that key equals `k`.
    fn lower(&self, n: &Node<K, V>, k: &K) -> (usize, bool) {
        match &self.rule {
            Rule::Own { lower, .. } => lower(&n.keys, k),
            Rule::Custom(r) => lower_by(&n.keys, k, |a, b| r(a, b)),
        }
    }
    /// First index whose key is after `k`.
    fn upper(&self, n: &Node<K, V>, k: &K) -> usize {
        match &self.rule {
            Rule::Own { upper, .. } => upper(&n.keys, k),
            Rule::Custom(r) => upper_by(&n.keys, k, |a, b| r(a, b)),
        }
    }

    // ---- the arena ----

    fn alloc(&mut self, node: Node<K, V>) -> u32 {
        if let Some(id) = self.free.pop() {
            self.nodes[id as usize] = node;
            id
        } else {
            self.nodes.push(node);
            (self.nodes.len() - 1) as u32
        }
    }
    fn free_node(&mut self, id: u32) {
        let n = &mut self.nodes[id as usize];
        n.keys.clear();
        n.vals.clear();
        n.kids.clear();
        self.free.push(id);
    }
    fn at(&self, (n, i): (u32, usize)) -> (&K, &V) {
        let node = &self.nodes[n as usize];
        (&node.keys[i], &node.vals[i])
    }

    // ---- search ----

    fn find(&self, k: &K) -> Option<(u32, usize)> {
        let mut n = self.root;
        while n != NONE {
            let node = &self.nodes[n as usize];
            let (i, eq) = self.lower(node, k);
            if eq {
                return Some((n, i));
            }
            if node.leaf() {
                return None;
            }
            n = node.kids[i];
        }
        None
    }
    pub fn get(&self, k: &K) -> Option<&V> {
        self.find(k).map(|p| self.at(p).1)
    }
    pub fn get_key_value(&self, k: &K) -> Option<(&K, &V)> {
        self.find(k).map(|p| self.at(p))
    }
    pub fn get_mut(&mut self, k: &K) -> Option<&mut V> {
        let (n, i) = self.find(k)?;
        Some(&mut self.nodes[n as usize].vals[i])
    }
    /// Where a key sits. It stays right until the tree changes.
    pub fn spot(&self, k: &K) -> Option<(u32, usize)> {
        self.find(k)
    }
    /// The value at a spot that `spot` gave.
    pub fn in_spot(&self, spot: (u32, usize)) -> &V {
        self.at(spot).1
    }
    /// The value at a spot that `spot` gave, to change.
    pub fn at_spot(&mut self, (n, i): (u32, usize)) -> &mut V {
        &mut self.nodes[n as usize].vals[i]
    }
    /// Put `v` under `k` and give it back to change.
    pub fn add(&mut self, k: K, v: V) -> &mut V {
        let spot = self.insert_place(k, v).0;
        self.at_spot(spot)
    }
    pub fn contains(&self, k: &K) -> bool {
        self.find(k).is_some()
    }

    // ---- insert ----

    /// Split the full child `ci` of `p`. The middle item goes up into `p` at `ci`.
    fn split_child(&mut self, p: u32, ci: usize) {
        let c = self.nodes[p as usize].kids[ci] as usize;
        let rkeys = self.nodes[c].keys.split_off(T);
        let rvals = self.nodes[c].vals.split_off(T);
        let rkids = if self.nodes[c].leaf() { Vec::new() } else { self.nodes[c].kids.split_off(T) };
        let mk = self.nodes[c].keys.pop().expect("full node has a middle");
        let mv = self.nodes[c].vals.pop().expect("full node has a middle");
        let r = self.alloc(Node { keys: rkeys, vals: rvals, kids: rkids });
        let pn = &mut self.nodes[p as usize];
        pn.keys.insert(ci, mk);
        pn.vals.insert(ci, mv);
        pn.kids.insert(ci + 1, r);
    }

    /// Put `v` under `k`. If an equal key is there, the old key stays, the value is replaced and
    /// the old value comes back.
    pub fn insert(&mut self, k: K, v: V) -> Option<V> {
        self.insert_place(k, v).1
    }

    /// The value under `k`; if there is none, make it with `f` and put it there.
    pub fn get_or_insert_with(&mut self, k: K, f: impl FnOnce() -> V) -> &mut V {
        if let Some((n, i)) = self.find(&k) {
            return &mut self.nodes[n as usize].vals[i];
        }
        let v = f();
        let (n, i) = self.insert_place(k, v).0;
        &mut self.nodes[n as usize].vals[i]
    }

    /// The work of `insert`: gives where the item sits now, and the old value if the key was there.
    fn insert_place(&mut self, k: K, v: V) -> ((u32, usize), Option<V>) {
        if self.root == NONE {
            let id = self.alloc(Node { keys: vec![k], vals: vec![v], kids: Vec::new() });
            self.root = id;
            self.len = 1;
            return ((id, 0), None);
        }
        if self.nodes[self.root as usize].keys.len() == MAX_KEYS {
            let old = self.root;
            let id = self.alloc(Node { keys: Vec::new(), vals: Vec::new(), kids: vec![old] });
            self.root = id;
            self.split_child(id, 0);
        }
        let mut n = self.root;
        loop {
            let node = &self.nodes[n as usize];
            let (mut i, eq) = self.lower(node, &k);
            if eq {
                let slot = &mut self.nodes[n as usize].vals[i];
                return ((n, i), Some(std::mem::replace(slot, v)));
            }
            if node.leaf() {
                let node = &mut self.nodes[n as usize];
                node.keys.insert(i, k);
                node.vals.insert(i, v);
                self.len += 1;
                return ((n, i), None);
            }
            let mut c = node.kids[i];
            if self.nodes[c as usize].keys.len() == MAX_KEYS {
                self.split_child(n, i);
                // the middle item is now at `i`: which side, or equal?
                let mid = &self.nodes[n as usize].keys[i];
                if self.lt(mid, &k) {
                    i += 1;
                } else if !self.lt(&k, mid) {
                    let slot = &mut self.nodes[n as usize].vals[i];
                    return ((n, i), Some(std::mem::replace(slot, v)));
                }
                c = self.nodes[n as usize].kids[i];
            }
            n = c;
        }
    }

    // ---- remove ----

    /// Make sure child `ci` of `n` has at least `T` items before we go down into it.
    /// Takes one from a sibling, or joins with one. Gives the node to go down into.
    fn fix_child(&mut self, n: u32, ci: usize) -> u32 {
        let c = self.nodes[n as usize].kids[ci];
        if self.nodes[c as usize].keys.len() >= T {
            return c;
        }
        if ci > 0 {
            let l = self.nodes[n as usize].kids[ci - 1];
            if self.nodes[l as usize].keys.len() >= T {
                // turn right: the last item of the left sibling goes up, the parent's item comes down
                let ln = &mut self.nodes[l as usize];
                let lk = ln.keys.pop().expect("has items");
                let lv = ln.vals.pop().expect("has items");
                let lkid = ln.kids.pop();
                let pn = &mut self.nodes[n as usize];
                let pk = std::mem::replace(&mut pn.keys[ci - 1], lk);
                let pv = std::mem::replace(&mut pn.vals[ci - 1], lv);
                let cn = &mut self.nodes[c as usize];
                cn.keys.insert(0, pk);
                cn.vals.insert(0, pv);
                if let Some(kid) = lkid {
                    cn.kids.insert(0, kid);
                }
                return c;
            }
        }
        if ci + 1 < self.nodes[n as usize].kids.len() {
            let r = self.nodes[n as usize].kids[ci + 1];
            if self.nodes[r as usize].keys.len() >= T {
                // turn left
                let rn = &mut self.nodes[r as usize];
                let rk = rn.keys.remove(0);
                let rv = rn.vals.remove(0);
                let rkid = if rn.leaf() { None } else { Some(rn.kids.remove(0)) };
                let pn = &mut self.nodes[n as usize];
                let pk = std::mem::replace(&mut pn.keys[ci], rk);
                let pv = std::mem::replace(&mut pn.vals[ci], rv);
                let cn = &mut self.nodes[c as usize];
                cn.keys.push(pk);
                cn.vals.push(pv);
                if let Some(kid) = rkid {
                    cn.kids.push(kid);
                }
                return c;
            }
        }
        if ci > 0 { self.merge(n, ci - 1) } else { self.merge(n, ci) }
    }

    /// Join child `i`, item `i` of `n` and child `i + 1` into child `i`. Gives that node.
    /// If `n` was the root and has no item left, the joined node becomes the root.
    fn merge(&mut self, n: u32, i: usize) -> u32 {
        let pn = &mut self.nodes[n as usize];
        let rid = pn.kids.remove(i + 1);
        let k = pn.keys.remove(i);
        let v = pn.vals.remove(i);
        let cid = pn.kids[i];
        let now_empty = pn.keys.is_empty();
        let rk = std::mem::take(&mut self.nodes[rid as usize].keys);
        let rv = std::mem::take(&mut self.nodes[rid as usize].vals);
        let rkids = std::mem::take(&mut self.nodes[rid as usize].kids);
        let cn = &mut self.nodes[cid as usize];
        cn.keys.push(k);
        cn.vals.push(v);
        cn.keys.extend(rk);
        cn.vals.extend(rv);
        cn.kids.extend(rkids);
        self.free_node(rid);
        if now_empty && self.root == n {
            self.root = cid;
            self.free_node(n);
        }
        cid
    }

    /// Take out the item at `(n, i)`. `n` has at least `T` items, or is the root.
    fn remove_at(&mut self, n: u32, i: usize) -> (K, V) {
        if self.nodes[n as usize].leaf() {
            let node = &mut self.nodes[n as usize];
            return (node.keys.remove(i), node.vals.remove(i));
        }
        let l = self.nodes[n as usize].kids[i];
        let r = self.nodes[n as usize].kids[i + 1];
        if self.nodes[l as usize].keys.len() >= T {
            let (pk, pv) = self.remove_extreme(l, false);
            let node = &mut self.nodes[n as usize];
            (std::mem::replace(&mut node.keys[i], pk), std::mem::replace(&mut node.vals[i], pv))
        } else if self.nodes[r as usize].keys.len() >= T {
            let (sk, sv) = self.remove_extreme(r, true);
            let node = &mut self.nodes[n as usize];
            (std::mem::replace(&mut node.keys[i], sk), std::mem::replace(&mut node.vals[i], sv))
        } else {
            let m = self.merge(n, i);
            self.remove_at(m, T - 1)
        }
    }

    /// Take out the first (or last) item of the subtree at `n`. `n` has at least `T` items, or is the root.
    fn remove_extreme(&mut self, n: u32, front: bool) -> (K, V) {
        if self.nodes[n as usize].leaf() {
            let node = &mut self.nodes[n as usize];
            return if front {
                (node.keys.remove(0), node.vals.remove(0))
            } else {
                (node.keys.pop().expect("not empty"), node.vals.pop().expect("not empty"))
            };
        }
        let ci = if front { 0 } else { self.nodes[n as usize].kids.len() - 1 };
        let c = self.fix_child(n, ci);
        self.remove_extreme(c, front)
    }

    fn remove_from(&mut self, n: u32, k: &K) -> Option<(K, V)> {
        let node = &self.nodes[n as usize];
        let (i, eq) = self.lower(node, k);
        if eq {
            return Some(self.remove_at(n, i));
        }
        if node.leaf() {
            return None;
        }
        let c = self.fix_child(n, i);
        self.remove_from(c, k)
    }

    fn after_remove(&mut self, got: &Option<(K, V)>) {
        if got.is_some() {
            self.len -= 1;
            if self.len == 0 {
                self.clear();
            }
        }
    }

    pub fn remove(&mut self, k: &K) -> Option<(K, V)> {
        if self.root == NONE {
            return None;
        }
        let got = self.remove_from(self.root, k);
        self.after_remove(&got);
        got
    }
    pub fn pop_first(&mut self) -> Option<(K, V)> {
        if self.root == NONE {
            return None;
        }
        let got = Some(self.remove_extreme(self.root, true));
        self.after_remove(&got);
        got
    }
    pub fn pop_last(&mut self) -> Option<(K, V)> {
        if self.root == NONE {
            return None;
        }
        let got = Some(self.remove_extreme(self.root, false));
        self.after_remove(&got);
        got
    }

    // ---- places: stepping, first, last, and seeking ----

    fn leftmost(&self) -> Path {
        let mut st = Path::new();
        let mut n = self.root;
        while n != NONE {
            let node = &self.nodes[n as usize];
            st.push((n, 0));
            n = if node.leaf() { NONE } else { node.kids[0] };
        }
        st
    }
    fn rightmost(&self) -> Path {
        let mut st = Path::new();
        let mut n = self.root;
        while n != NONE {
            let node = &self.nodes[n as usize];
            if node.leaf() {
                st.push((n, node.keys.len() - 1));
                break;
            }
            st.push((n, node.keys.len()));
            n = node.kids[node.keys.len()];
        }
        st
    }
    /// Move to the next item. The path is empty at the end.
    fn step_front(&self, st: &mut Path) {
        let (n, i) = match st.pop() {
            Some(top) => top,
            None => return,
        };
        let node = &self.nodes[n as usize];
        if !node.leaf() {
            st.push((n, i + 1));
            let mut m = node.kids[i + 1];
            loop {
                st.push((m, 0));
                let mn = &self.nodes[m as usize];
                if mn.leaf() {
                    break;
                }
                m = mn.kids[0];
            }
            return;
        }
        if i + 1 < node.keys.len() {
            st.push((n, i + 1));
            return;
        }
        while let Some((a, j)) = st.last() {
            if j < self.nodes[a as usize].keys.len() {
                return;
            }
            st.pop();
        }
    }
    /// Move to the previous item. The path is empty at the start.
    fn step_back(&self, st: &mut Path) {
        let (n, i) = match st.pop() {
            Some(top) => top,
            None => return,
        };
        let node = &self.nodes[n as usize];
        if !node.leaf() {
            st.push((n, i));
            let mut m = node.kids[i];
            loop {
                let mn = &self.nodes[m as usize];
                if mn.leaf() {
                    st.push((m, mn.keys.len() - 1));
                    break;
                }
                st.push((m, mn.keys.len()));
                m = mn.kids[mn.keys.len()];
            }
            return;
        }
        if i > 0 {
            st.push((n, i - 1));
            return;
        }
        Self::back_fixup(st);
    }
    /// The top has index 0 (no item before it in this node): the item before is above.
    fn back_fixup(st: &mut Path) {
        while let Some((a, j)) = st.last() {
            if j > 0 {
                st.pop();
                st.push((a, j - 1));
                return;
            }
            st.pop();
        }
    }

    /// The first item at or after `k` (`inclusive`), or after it. Empty path if none.
    fn seek_front(&self, k: &K, inclusive: bool) -> Path {
        let mut st = Path::new();
        let mut n = self.root;
        while n != NONE {
            let node = &self.nodes[n as usize];
            let (i, eq) = if inclusive { self.lower(node, k) } else { (self.upper(node, k), false) };
            st.push((n, i));
            if eq {
                return st;
            }
            n = if node.leaf() { NONE } else { node.kids[i] };
        }
        while let Some((a, j)) = st.last() {
            if j < self.nodes[a as usize].keys.len() {
                return st;
            }
            st.pop();
        }
        st
    }
    /// The last item at or before `k` (`inclusive`), or before it. Empty path if none.
    fn seek_back(&self, k: &K, inclusive: bool) -> Path {
        let mut st = Path::new();
        let mut n = self.root;
        while n != NONE {
            let node = &self.nodes[n as usize];
            let i = if inclusive { self.upper(node, k) } else { self.lower(node, k).0 };
            st.push((n, i));
            n = if node.leaf() { NONE } else { node.kids[i] };
        }
        // the top is a leaf place `i`: the item before it is `i - 1`, or above
        match st.last() {
            Some((a, j)) if j > 0 => {
                st.pop();
                st.push((a, j - 1));
            }
            Some(_) => Self::back_fixup(&mut st),
            None => {}
        }
        st
    }

    pub fn first(&self) -> Option<(&K, &V)> {
        self.leftmost().last().map(|p| self.at(p))
    }
    pub fn last(&self) -> Option<(&K, &V)> {
        self.rightmost().last().map(|p| self.at(p))
    }
    /// The first item that is `k` or after it.
    pub fn first_from(&self, k: &K) -> Option<(&K, &V)> {
        self.seek_front(k, true).last().map(|p| self.at(p))
    }
    /// The first item after `k`.
    pub fn first_after(&self, k: &K) -> Option<(&K, &V)> {
        self.seek_front(k, false).last().map(|p| self.at(p))
    }
    /// The last item before `k`.
    pub fn last_before(&self, k: &K) -> Option<(&K, &V)> {
        self.seek_back(k, false).last().map(|p| self.at(p))
    }
    /// The last item that is `k` or before it.
    pub fn last_at_or_before(&self, k: &K) -> Option<(&K, &V)> {
        self.seek_back(k, true).last().map(|p| self.at(p))
    }

    // ---- loops ----

    fn make_iter(&self, front: Path, back: Path, check_way: bool) -> Iter<'_, K, V> {
        let mut it = Iter { t: self, front, back, done: false };
        match (it.front.last(), it.back.last()) {
            (Some(f), Some(b)) => {
                // a range that runs the wrong way is empty
                if check_way && f != b && self.lt(self.at(b).0, self.at(f).0) {
                    it.done = true;
                }
            }
            _ => it.done = true,
        }
        it
    }
    pub fn iter(&self) -> Iter<'_, K, V> {
        self.make_iter(self.leftmost(), self.rightmost(), false)
    }
    /// Items from `lo` to `hi` in the order of the tree. A range that runs the wrong way is empty.
    pub fn range(&self, lo: Bound<&K>, hi: Bound<&K>) -> Iter<'_, K, V> {
        let front = match lo {
            Bound::Unbounded => self.leftmost(),
            Bound::Included(k) => self.seek_front(k, true),
            Bound::Excluded(k) => self.seek_front(k, false),
        };
        let back = match hi {
            Bound::Unbounded => self.rightmost(),
            Bound::Included(k) => self.seek_back(k, true),
            Bound::Excluded(k) => self.seek_back(k, false),
        };
        self.make_iter(front, back, true)
    }

    /// All items in order, with the values open to change. It takes a list of the places first,
    /// so it costs memory for `len` entries.
    pub fn iter_mut(&mut self) -> Vec<(&K, &mut V)> {
        let mut places: Vec<(u32, usize)> = Vec::with_capacity(self.len);
        {
            let mut st = self.leftmost();
            while let Some(p) = st.last() {
                places.push(p);
                self.step_front(&mut st);
            }
        }
        self.open_places(places)
    }

    /// The items from `lo` to `hi` in order, with the values open to change (as `iter_mut`). A range that runs the
    /// wrong way is empty.
    pub fn range_mut(&mut self, lo: Bound<&K>, hi: Bound<&K>) -> Vec<(&K, &mut V)> {
        let mut places: Vec<(u32, usize)> = Vec::new();
        {
            let front = match lo {
                Bound::Unbounded => self.leftmost(),
                Bound::Included(k) => self.seek_front(k, true),
                Bound::Excluded(k) => self.seek_front(k, false),
            };
            let back = match hi {
                Bound::Unbounded => self.rightmost(),
                Bound::Included(k) => self.seek_back(k, true),
                Bound::Excluded(k) => self.seek_back(k, false),
            };
            let it = self.make_iter(front, back, true);
            if !it.done {
                let (mut st, back) = (it.front, it.back);
                while let Some(p) = st.last() {
                    places.push(p);
                    if back.last() == Some(p) {
                        break;
                    }
                    self.step_front(&mut st);
                }
            }
        }
        self.open_places(places)
    }

    /// Borrow the values at these places, each once.
    fn open_places(&mut self, places: Vec<(u32, usize)>) -> Vec<(&K, &mut V)> {
        let mut slots: Vec<(&[K], Vec<Option<&mut V>>)> =
            self.nodes.iter_mut().map(|n| (n.keys.as_slice(), n.vals.iter_mut().map(Some).collect())).collect();
        let mut out = Vec::with_capacity(places.len());
        for (n, i) in places {
            let (keys, vals) = &mut slots[n as usize];
            if let Some(v) = vals[i].take() {
                out.push((&keys[i], v));
            }
        }
        out
    }

    /// Keep the items for which `f` says true. `f` may change the value.
    pub fn retain(&mut self, mut f: impl FnMut(&K, &mut V) -> bool) {
        let rule = self.rule.clone();
        let old = std::mem::replace(self, Tree { nodes: Vec::new(), free: Vec::new(), root: NONE, len: 0, rule });
        // In order, so every item goes in at the end: no comparisons are needed to find the place.
        let mut kept = Tree { nodes: Vec::new(), free: Vec::new(), root: NONE, len: 0, rule: old.rule.clone() };
        for (k, mut v) in old.into_vec() {
            if f(&k, &mut v) {
                kept.push_last(k, v);
            }
        }
        *self = kept;
    }

    /// Put an item after all the others. The caller knows it is the biggest.
    fn push_last(&mut self, k: K, v: V) {
        if self.root == NONE {
            let id = self.alloc(Node { keys: vec![k], vals: vec![v], kids: Vec::new() });
            self.root = id;
            self.len = 1;
            return;
        }
        if self.nodes[self.root as usize].keys.len() == MAX_KEYS {
            let old = self.root;
            let id = self.alloc(Node { keys: Vec::new(), vals: Vec::new(), kids: vec![old] });
            self.root = id;
            self.split_child(id, 0);
        }
        let mut n = self.root;
        loop {
            let node = &self.nodes[n as usize];
            if node.leaf() {
                let node = &mut self.nodes[n as usize];
                node.keys.push(k);
                node.vals.push(v);
                self.len += 1;
                return;
            }
            let i = node.kids.len() - 1;
            let mut c = node.kids[i];
            if self.nodes[c as usize].keys.len() == MAX_KEYS {
                self.split_child(n, i);
                c = *self.nodes[n as usize].kids.last().expect("has children");
            }
            n = c;
        }
    }

    /// Cut the tree: items from `k` on (by the order of the tree) go to the new tree.
    /// It costs time in the number of items, not in the log of it.
    pub fn split_off(&mut self, k: &K) -> Tree<K, V> {
        // First all the comparisons, with the tree untouched: if the rule panics, nothing is lost.
        let cut = self.iter().take_while(|(a, _)| self.lt(a, k)).count();
        let rule = self.rule.clone();
        let old = std::mem::replace(self, Tree { nodes: Vec::new(), free: Vec::new(), root: NONE, len: 0, rule: rule.clone() });
        let mut all = old.into_vec();
        let right = all.split_off(cut);
        for (a, b) in all {
            self.push_last(a, b);
        }
        let mut other = Tree { nodes: Vec::new(), free: Vec::new(), root: NONE, len: 0, rule };
        for (a, b) in right {
            other.push_last(a, b);
        }
        other
    }

    /// All items, in order. Consumes the tree.
    pub fn into_vec(mut self) -> Vec<(K, V)> {
        let mut out = Vec::with_capacity(self.len);
        if self.root != NONE {
            let root = self.root;
            self.drain_into(root, &mut out);
        }
        out
    }
    fn drain_into(&mut self, n: u32, out: &mut Vec<(K, V)>) {
        let keys = std::mem::take(&mut self.nodes[n as usize].keys);
        let vals = std::mem::take(&mut self.nodes[n as usize].vals);
        let kids = std::mem::take(&mut self.nodes[n as usize].kids);
        let leaf = kids.is_empty();
        let mut kids = kids.into_iter();
        for (k, v) in keys.into_iter().zip(vals) {
            if !leaf {
                if let Some(c) = kids.next() {
                    self.drain_into(c, out);
                }
            }
            out.push((k, v));
        }
        if let Some(c) = kids.next() {
            self.drain_into(c, out);
        }
    }

    // ---- checks for tests ----

    /// Structure: item counts, depth, child counts, the arena and `len`.
    pub fn check(&self) -> Result<(), String> {
        if self.root == NONE {
            return if self.len == 0 { Ok(()) } else { Err(format!("no root but len {}", self.len)) };
        }
        let mut seen = vec![false; self.nodes.len()];
        let mut count = 0usize;
        let mut leaf_depth: Option<usize> = None;
        let mut stack = vec![(self.root, 0usize)];
        while let Some((n, d)) = stack.pop() {
            let node = self.nodes.get(n as usize).ok_or("node number out of range")?;
            if std::mem::replace(&mut seen[n as usize], true) {
                return Err(format!("node {n} reached twice"));
            }
            if node.keys.len() != node.vals.len() {
                return Err(format!("node {n}: keys and values differ"));
            }
            if node.keys.len() > MAX_KEYS {
                return Err(format!("node {n}: too many items"));
            }
            if n == self.root {
                if node.keys.is_empty() {
                    return Err("root has no items".into());
                }
            } else if node.keys.len() < T - 1 {
                return Err(format!("node {n}: only {} items", node.keys.len()));
            }
            count += node.keys.len();
            if node.leaf() {
                match leaf_depth {
                    None => leaf_depth = Some(d),
                    Some(x) if x != d => return Err("leaves at different depths".into()),
                    _ => {}
                }
            } else {
                if node.kids.len() != node.keys.len() + 1 {
                    return Err(format!("node {n}: {} items but {} children", node.keys.len(), node.kids.len()));
                }
                for &c in &node.kids {
                    stack.push((c, d + 1));
                }
            }
        }
        if count != self.len {
            return Err(format!("len is {} but the nodes hold {count}", self.len));
        }
        let mut freed = vec![false; self.nodes.len()];
        for &f in &self.free {
            if seen[f as usize] || std::mem::replace(&mut freed[f as usize], true) {
                return Err(format!("free node {f} is in use or listed twice"));
            }
        }
        for (i, s) in seen.iter().enumerate() {
            if !s && !freed[i] {
                return Err(format!("node {i} is lost (not in the tree, not free)"));
            }
        }
        Ok(())
    }

    /// The items must go strictly up by the rule. Only for rules that are an order.
    pub fn check_order(&self) -> Result<(), String> {
        let mut prev: Option<&K> = None;
        for (k, _) in self.iter() {
            if let Some(p) = prev {
                if !self.lt(p, k) {
                    return Err("items are not in order".into());
                }
            }
            prev = Some(k);
        }
        Ok(())
    }
}

// glibc's log on a CPU with FMA (__ieee754_log_fma), operation for operation. The algorithm and table are
// from Arm's optimized-routines (MIT, Copyright (c) 2018-2019 Arm Limited).
pub fn ln(x: f64) -> f64 {
    let d = |i: usize| f64::from_bits(CLOG_DATA[i]);
    let (ln2hi, ln2lo) = (d(0), d(1));
    let a = |i: usize| d(2 + i);
    let b = |i: usize| d(7 + i);
    let mut ix = x.to_bits();
    let top = (ix >> 48) as u32;
    const LO: u64 = 0x3fee000000000000;
    const HI: u64 = 0x3ff1090000000000;
    if ix.wrapping_sub(LO) < HI - LO {
        if ix == 1.0f64.to_bits() { return 0.0; }
        let r = x - 1.0;
        let r2 = r * r;
        let r3 = r * r2;
        let q1 = b(2).mul_add(r, b(1));
        let q1 = b(3).mul_add(r2, q1);
        let q2 = b(5).mul_add(r, b(4));
        let q2 = b(6).mul_add(r2, q2);
        let q3 = b(8).mul_add(r, b(7));
        let q3 = r2.mul_add(b(9), q3);
        let q3 = r3.mul_add(b(10), q3);
        let q = q3.mul_add(r3, q2);
        let q = q.mul_add(r3, q1);
        let t = r.mul_add(134217728.0, r);
        let rhi = (-134217728.0f64).mul_add(r, t);
        let rlo = r - rhi;
        let rhi2 = rhi * rhi;
        let hi = rhi2.mul_add(b(0), r);
        let lo = rhi2.mul_add(b(0), r - hi);
        let lo = (b(0) * rlo).mul_add(rhi + r, lo);
        let y = q.mul_add(r3, lo);
        return hi + y;
    }
    if top.wrapping_sub(0x0010) >= 0x7ff0 - 0x0010 {
        if ix << 1 == 0 { return f64::NEG_INFINITY; }
        if ix == f64::INFINITY.to_bits() { return x; }
        if (top & 0x8000) != 0 || (top & 0x7ff0) == 0x7ff0 { return f64::NAN; }
        ix = (x * 4503599627370496.0).to_bits().wrapping_sub(52u64 << 52);
    }
    let tmp = ix.wrapping_sub(0x3fe6000000000000);
    let i = ((tmp >> 45) % 128) as usize;
    let k = (tmp as i64) >> 52;
    let iz = ix.wrapping_sub(tmp & (0xfffu64 << 52));
    let (invc, logc) = (d(18 + 2 * i), d(19 + 2 * i));
    let z = f64::from_bits(iz);
    let kd = k as f64;
    let r = z.mul_add(invc, -1.0);
    let w = kd.mul_add(ln2hi, logc);
    let p1 = r.mul_add(a(2), a(1));
    let hi = r + w;
    let r2 = r * r;
    let lo = kd.mul_add(ln2lo, (w - hi) + r);
    let r3 = r * r2;
    let p2 = r.mul_add(a(4), a(3));
    let lo = r2.mul_add(a(0), lo);
    let p = p2.mul_add(r2, p1);
    let y = r3.mul_add(p, lo);
    y + hi
}
const CLOG_DATA: [u64; 274] = [
    0x3fe62e42fefa3800, 0x3d2ef35793c76730, 0xbfe0000000000001, 0x3fd555555551305b,
    0xbfcfffffffeb4590, 0x3fc999b324f10111, 0xbfc55575e506c89f, 0xbfe0000000000000,
    0x3fd5555555555577, 0xbfcffffffffffdcb, 0x3fc999999995dd0c, 0xbfc55555556745a7,
    0x3fc24924a344de30, 0xbfbfffffa4423d65, 0x3fbc7184282ad6ca, 0xbfb999eb43b068ff,
    0x3fb78182f7afd085, 0xbfb5521375d145cd, 0x3ff734f0c3e0de9f, 0xbfd7cc7f79e69000,
    0x3ff713786a2ce91f, 0xbfd76feec20d0000, 0x3ff6f26008fab5a0, 0xbfd713e31351e000,
    0x3ff6d1a61f138c7d, 0xbfd6b85b38287800, 0x3ff6b1490bc5b4d1, 0xbfd65d5590807800,
    0x3ff69147332f0cba, 0xbfd602d076180000, 0x3ff6719f18224223, 0xbfd5a8ca86909000,
    0x3ff6524f99a51ed9, 0xbfd54f4356035000, 0x3ff63356aa8f24c4, 0xbfd4f637c36b4000,
    0x3ff614b36b9ddc14, 0xbfd49da7fda85000, 0x3ff5f66452c65c4c, 0xbfd445923989a800,
    0x3ff5d867b5912c4f, 0xbfd3edf439b0b800, 0x3ff5babccb5b90de, 0xbfd396ce448f7000,
    0x3ff59d61f2d91a78, 0xbfd3401e17bda000, 0x3ff5805612465687, 0xbfd2e9e2ef468000,
    0x3ff56397cee76bd3, 0xbfd2941b3830e000, 0x3ff54725e2a77f93, 0xbfd23ec58cda8800,
    0x3ff52aff42064583, 0xbfd1e9e129279000, 0x3ff50f22dbb2bddf, 0xbfd1956d2b48f800,
    0x3ff4f38f4734ded7, 0xbfd141679ab9f800, 0x3ff4d843cfde2840, 0xbfd0edd094ef9800,
    0x3ff4bd3ec078a3c8, 0xbfd09aa518db1000, 0x3ff4a27fc3e0258a, 0xbfd047e65263b800,
    0x3ff4880524d48434, 0xbfcfeb224586f000, 0x3ff46dce1b192d0b, 0xbfcf474a7517b000,
    0x3ff453d9d3391854, 0xbfcea4443d103000, 0x3ff43a2744b4845a, 0xbfce020d44e9b000,
    0x3ff420b54115f8fb, 0xbfcd60a22977f000, 0x3ff40782da3ef4b1, 0xbfccc00104959000,
    0x3ff3ee8f5d57fe8f, 0xbfcc202956891000, 0x3ff3d5d9a00b4ce9, 0xbfcb81178d811000,
    0x3ff3bd60c010c12b, 0xbfcae2c9ccd3d000, 0x3ff3a5242b75dab8, 0xbfca45402e129000,
    0x3ff38d22cd9fd002, 0xbfc9a877681df000, 0x3ff3755bc5847a1c, 0xbfc90c6d69483000,
    0x3ff35dce49ad36e2, 0xbfc87120a645c000, 0x3ff34679984dd440, 0xbfc7d68fb4143000,
    0x3ff32f5cceffcb24, 0xbfc73cb83c627000, 0x3ff3187775a10d49, 0xbfc6a39a9b376000,
    0x3ff301c8373e3990, 0xbfc60b3154b7a000, 0x3ff2eb4ebb95f841, 0xbfc5737d76243000,
    0x3ff2d50a0219a9d1, 0xbfc4dc7b8fc23000, 0x3ff2bef9a8b7fd2a, 0xbfc4462c51d20000,
    0x3ff2a91c7a0c1bab, 0xbfc3b08abc830000, 0x3ff293726014b530, 0xbfc31b996b490000,
    0x3ff27dfa5757a1f5, 0xbfc2875490a44000, 0x3ff268b39b1d3bbf, 0xbfc1f3b9f879a000,
    0x3ff2539d838ff5bd, 0xbfc160c8252ca000, 0x3ff23eb7aac9083b, 0xbfc0ce7f57f72000,
    0x3ff22a012ba940b6, 0xbfc03cdc49fea000, 0x3ff2157996cc4132, 0xbfbf57bdbc4b8000,
    0x3ff201201dd2fc9b, 0xbfbe370896404000, 0x3ff1ecf4494d480b, 0xbfbd17983ef94000,
    0x3ff1d8f5528f6569, 0xbfbbf9674ed8a000, 0x3ff1c52311577e7c, 0xbfbadc79202f6000,
    0x3ff1b17c74cb26e9, 0xbfb9c0c3e7288000, 0x3ff19e010c2c1ab6, 0xbfb8a646b372c000,
    0x3ff18ab07bb670bd, 0xbfb78d01b3ac0000, 0x3ff1778a25efbcb6, 0xbfb674f145380000,
    0x3ff1648d354c31da, 0xbfb55e0e6d878000, 0x3ff151b990275fdd, 0xbfb4485cdea1e000,
    0x3ff13f0ea432d24c, 0xbfb333d94d6aa000, 0x3ff12c8b7210f9da, 0xbfb22079f8c56000,
    0x3ff11a3028ecb531, 0xbfb10e4698622000, 0x3ff107fbda8434af, 0xbfaffa6c6ad20000,
    0x3ff0f5ee0f4e6bb3, 0xbfadda8d4a774000, 0x3ff0e4065d2a9fce, 0xbfabbcece4850000,
    0x3ff0d244632ca521, 0xbfa9a1894012c000, 0x3ff0c0a77ce2981a, 0xbfa788583302c000,
    0x3ff0af2f83c636d1, 0xbfa5715e67d68000, 0x3ff09ddb98a01339, 0xbfa35c8a49658000,
    0x3ff08cabaf52e7df, 0xbfa149e364154000, 0x3ff07b9f2f4e28fb, 0xbf9e72c082eb8000,
    0x3ff06ab58c358f19, 0xbf9a55f152528000, 0x3ff059eea5ecf92c, 0xbf963d62cf818000,
    0x3ff04949cdd12c90, 0xbf9228fb8caa0000, 0x3ff038c6c6f0ada9, 0xbf8c317b20f90000,
    0x3ff02865137932a9, 0xbf8419355daa0000, 0x3ff0182427ea7348, 0xbf781203c2ec0000,
    0x3ff008040614b195, 0xbf60040979240000, 0x3fefe01ff726fa1a, 0x3f6feff384900000,
    0x3fefa11cc261ea74, 0x3f87dc41353d0000, 0x3fef6310b081992e, 0x3f93cea3c4c28000,
    0x3fef25f63ceeadcd, 0x3f9b9fc114890000, 0x3feee9c8039113e7, 0x3fa1b0d8ce110000,
    0x3feeae8078cbb1ab, 0x3fa58a5bd001c000, 0x3fee741aa29d0c9b, 0x3fa95c8340d88000,
    0x3fee3a91830a99b5, 0x3fad276aef578000, 0x3fee01e009609a56, 0x3fb07598e598c000,
    0x3fedca01e577bb98, 0x3fb253f5e30d2000, 0x3fed92f20b7c9103, 0x3fb42edd8b380000,
    0x3fed5cac66fb5cce, 0x3fb606598757c000, 0x3fed272caa5ede9d, 0x3fb7da76356a0000,
    0x3fecf26e3e6b2ccd, 0x3fb9ab434e1c6000, 0x3fecbe6da2a77902, 0x3fbb78c7bb0d6000,
    0x3fec8b266d37086d, 0x3fbd431332e72000, 0x3fec5894bd5d5804, 0x3fbf0a3171de6000,
    0x3fec26b533bb9f8c, 0x3fc067152b914000, 0x3febf583eeece73f, 0x3fc147858292b000,
    0x3febc4fd75db96c1, 0x3fc2266ecdca3000, 0x3feb951e0c864a28, 0x3fc303d7a6c55000,
    0x3feb65e2c5ef3e2c, 0x3fc3dfc33c331000, 0x3feb374867c9888b, 0x3fc4ba366b7a8000,
    0x3feb094b211d304a, 0x3fc5933928d1f000, 0x3feadbe885f2ef7e, 0x3fc66acd2418f000,
    0x3feaaf1d31603da2, 0x3fc740f8ec669000, 0x3fea82e63fd358a7, 0x3fc815c0f51af000,
    0x3fea5740ef09738b, 0x3fc8e92954f68000, 0x3fea2c2a90ab4b27, 0x3fc9bb3602f84000,
    0x3fea01a01393f2d1, 0x3fca8bed1c2c0000, 0x3fe9d79f24db3c1b, 0x3fcb5b515c01d000,
    0x3fe9ae2505c7b190, 0x3fcc2967ccbcc000, 0x3fe9852ef297ce2f, 0x3fccf635d5486000,
    0x3fe95cbaeea44b75, 0x3fcdc1bd3446c000, 0x3fe934c69de74838, 0x3fce8c01b8cfe000,
    0x3fe90d4f2f6752e6, 0x3fcf5509c0179000, 0x3fe8e6528effd79d, 0x3fd00e6c121fb800,
    0x3fe8bfce9fcc007c, 0x3fd071b80e93d000, 0x3fe899c0dabec30e, 0x3fd0d46b9e867000,
    0x3fe87427aa2317fb, 0x3fd13687334bd000, 0x3fe84f00acb39a08, 0x3fd1980d67234800,
    0x3fe82a49e8653e55, 0x3fd1f8ffe0cc8000, 0x3fe8060195f40260, 0x3fd2595fd7636800,
    0x3fe7e22563e0a329, 0x3fd2b9300914a800, 0x3fe7beb377dcb5ad, 0x3fd3187210436000,
    0x3fe79baa679725c2, 0x3fd377266dec1800, 0x3fe77907f2170657, 0x3fd3d54ffbaf3000,
    0x3fe756cadbd6130c, 0x3fd432eee32fe000,
];

// The kind of an io error as a code, for the files of std (the text of the error goes next to it): 1 not found, 2 not allowed,
// 3 already there, 4 not text, 5 other.
pub fn io_kind(e: &std::io::Error) -> i32 {
    match e.kind() {
        std::io::ErrorKind::NotFound => 1,
        std::io::ErrorKind::PermissionDenied => 2,
        std::io::ErrorKind::AlreadyExists => 3,
        std::io::ErrorKind::InvalidData => 4,
        _ => 5,
    }
}
// Paths with `/` on every system (library.md section 8), the same text as the built-in `path` functions.
pub fn path_slash(p: &std::path::Path) -> String { p.to_string_lossy().replace('\\', "/") }
fn csep(c: char) -> bool { c == '/' || c == '\\' }
pub fn path_join(parts: &[&str]) -> String {
    let mut out = String::new();
    for part in parts {
        let part = part.replace('\\', "/");
        let whole = part.starts_with('/') || (part.len() > 1 && part.as_bytes()[1] == b':');
        if out.is_empty() || whole {
            out = part;
        } else {
            if !out.ends_with('/') { out.push('/'); }
            out.push_str(&part);
        }
    }
    out
}
pub fn path_name(p: &str) -> Option<String> {
    let name = p.trim_end_matches(csep).rsplit(csep).next()?;
    if name.is_empty() || name == "." || name == ".." { None } else { Some(name.to_string()) }
}
fn path_split(name: &str) -> (&str, Option<&str>) {
    match name.rfind('.') { Some(0) | None => (name, None), Some(at) => (&name[..at], Some(&name[at + 1..])) }
}
pub fn path_stem(p: &str) -> Option<String> { path_name(p).map(|n| path_split(&n).0.to_string()) }
pub fn path_extension(p: &str) -> Option<String> { path_name(p).and_then(|n| path_split(&n).1.map(str::to_string)) }
pub fn path_parent(p: &str) -> Option<String> {
    let trimmed = p.trim_end_matches(csep);
    if trimmed.is_empty() { return None; }
    match trimmed.rfind(csep) {
        Some(0) => Some("/".to_string()),
        Some(at) => Some(trimmed[..at].replace('\\', "/")),
        None => Some(String::new()),
    }
}
pub fn path_with_extension(p: &str, extension: &str) -> String {
    let p = p.replace('\\', "/");
    let Some(name) = path_name(&p) else { return p };
    let start = p.trim_end_matches('/').len() - name.len();
    let stem = path_split(&name).0;
    if extension.is_empty() { format!("{}{stem}", &p[..start]) } else { format!("{}{stem}.{extension}", &p[..start]) }
}

// A file written piece by piece, for `File` of std. The first error is kept and `close` gives it; dropping the file writes the rest.
pub struct FileOut { file: Option<std::fs::File>, buf: Vec<u8>, err: Option<std::io::Error> }
impl FileOut {
    pub fn create(p: &str) -> std::io::Result<FileOut> { std::fs::File::create(p).map(|f| FileOut { file: Some(f), buf: Vec::new(), err: None }) }
    pub fn open(p: &str) -> std::io::Result<FileOut> { std::fs::File::open(p).map(|f| FileOut { file: Some(f), buf: Vec::new(), err: None }) }
    fn write_out(&mut self) {
        use std::io::Write;
        if let Some(f) = &mut self.file {
            if self.err.is_none() && !self.buf.is_empty() {
                if let Err(e) = f.write_all(&self.buf) { self.err = Some(e); }
            }
        }
        self.buf.clear();
    }
    pub fn put(&mut self, text: &str) {
        if self.err.is_some() { return; }
        self.buf.extend_from_slice(text.as_bytes());
        if self.buf.len() >= 1 << 16 { self.write_out(); }
    }
    /// For `Reader(file)`: what was written is written first, then the file is read from the start of what is left.
    pub fn into_reader(mut self) -> Option<Box<dyn std::io::BufRead>> {
        self.write_out();
        self.file.take().map(|f| Box::new(std::io::BufReader::new(f)) as Box<dyn std::io::BufRead>)
    }
    pub fn finish(mut self) -> Option<std::io::Error> {
        use std::io::Write;
        self.write_out();
        if self.err.is_none() {
            if let Some(f) = &mut self.file {
                if let Err(e) = f.flush() { self.err = Some(e); }
            }
        }
        self.err.take()
    }
}
impl Drop for FileOut { fn drop(&mut self) { self.write_out(); } }
// The lines of a file, one at a time.
pub struct LineReader(std::io::Lines<std::io::BufReader<std::fs::File>>);
impl LineReader {
    pub fn open(p: &str) -> std::io::Result<LineReader> {
        use std::io::BufRead;
        std::fs::File::open(p).map(|f| LineReader(std::io::BufReader::new(f).lines()))
    }
    pub fn next_line(&mut self) -> Option<String> { self.0.next().and_then(Result::ok) }
}

/// The hash of the hash table of std. It has no random start, so a program does the same in each run.
struct Mixer(u64);
/// Both halves of a wide product: each bit of `a` reaches all bits of the answer.
fn fold(a: u64, b: u64) -> u64 {
    let wide = u128::from(a) * u128::from(b);
    wide as u64 ^ (wide >> 64) as u64
}
impl std::hash::Hasher for Mixer {
    fn write(&mut self, bytes: &[u8]) {
        let (words, rest) = bytes.as_chunks::<8>();
        for word in words {
            self.write_u64(u64::from_le_bytes(*word));
        }
        if !rest.is_empty() {
            let mut last = [0; 8];
            last[..rest.len()].copy_from_slice(rest);
            self.write_u64(u64::from_le_bytes(last) ^ (rest.len() as u64) << 56);
        }
    }
    fn write_u8(&mut self, x: u8) { self.write_u64(x.into()); }
    fn write_u16(&mut self, x: u16) { self.write_u64(x.into()); }
    fn write_u32(&mut self, x: u32) { self.write_u64(x.into()); }
    fn write_u64(&mut self, x: u64) { self.0 = fold(self.0 ^ x, 0x9E37_79B9_7F4A_7C15).wrapping_add(0xD6E8_FEB8_6659_FD93); }
    fn write_u128(&mut self, x: u128) { self.write_u64(x as u64); self.write_u64((x >> 64) as u64); }
    fn write_usize(&mut self, x: usize) { self.write_u64(x as u64); }
    fn finish(&self) -> u64 { self.0 }
}
/// The slot of `key` in a table with `slots` slots. The size goes into the hash: without it the items of a big table come out
/// in the order in which a smaller one has them, and copying them one by one fills its first half before the rest gets any.
pub fn hash_slot<K: std::hash::Hash + ?Sized>(key: &K, slots: usize) -> usize {
    let mut mixer = Mixer((slots as u64).wrapping_mul(0xA076_1D64_78BD_642F));
    key.hash(&mut mixer);
    (u128::from(fold(mixer.0, 0xE703_7ED1_A0B4_28DB)) * slots as u128 >> 64) as usize
}

pub use merge::merge_sort;

/// `sort.by(f)`: `first(a, b)` says that `a` comes before `b`. An `f` that says yes for both ways keeps the two as they are.
pub fn merge_sort_by<T>(items: &mut [T], mut first: impl FnMut(&T, &T) -> bool) {
    merge_sort(items, |right, left| first(right, left) && !first(left, right));
}

/// `sort.nth.by(k, f)` and `sort.nth.by_key(k, f)`: item `k` in its place, with the ones that come first before it. Rust's own
/// `select_nth_unstable_by` may panic when the order makes no sense. This one only swaps, so it never panics by itself and never
/// loses an item. When the parts stay big, the rest is sorted, so it never takes longer than a sort does.
pub fn nth_by<T>(items: &mut [T], k: usize, mut before: impl FnMut(&T, &T) -> bool) {
    if k >= items.len() {
        return;
    }
    let (mut low, mut high) = (0, items.len());
    let mut rounds = 2 * (usize::BITS - items.len().leading_zeros());
    while high - low > 1 {
        if rounds == 0 {
            return merge_sort_by(&mut items[low..high], before);
        }
        rounds -= 1;
        // The middle one of three goes to the front.
        let (middle, last) = (low + (high - low) / 2, high - 1);
        if before(&items[middle], &items[low]) {
            items.swap(middle, low);
        }
        if before(&items[last], &items[low]) {
            items.swap(last, low);
        }
        if before(&items[last], &items[middle]) {
            items.swap(last, middle);
        }
        items.swap(low, middle);
        // Three parts: before it, equal to it from `start` to `end`, after it.
        let (mut start, mut at, mut end) = (low, low + 1, high);
        while at < end {
            if before(&items[at], &items[start]) {
                items.swap(at, start);
                start += 1;
                at += 1;
            } else if before(&items[start], &items[at]) {
                end -= 1;
                items.swap(at, end);
            } else {
                at += 1;
            }
        }
        if k < start {
            high = start;
        } else if k >= end {
            low = end;
        } else {
            return;
        }
    }
}

/// The sort behind `sort.by` and `sort.by_key`. Rust's own `sort_by` may panic when the order makes no sense, and safe code
/// cannot move items out of a slice, so this part has `unsafe`. The rule for all of it: each item is in one place at any time
/// when `before` runs, or a guard puts it back when `before` panics.
#[allow(unsafe_code)]
mod merge {
    use std::mem::{ManuallyDrop, MaybeUninit};
    use std::ptr;

    /// Up to this many items are sorted by moving each one to its place.
    const SMALL: usize = 16;

    /// A stable sort. `before(right, left)` says that `right`, which stands after `left` now, must come first.
    /// It never loses an item, also when `before` makes no sense or panics.
    pub fn merge_sort<T>(items: &mut [T], mut before: impl FnMut(&T, &T) -> bool) {
        let mut room = Vec::new();
        if items.len() > SMALL {
            room.reserve_exact(items.len() / 2);
        }
        sort(items, &mut room, &mut before);
    }

    fn sort<T>(items: &mut [T], room: &mut Vec<MaybeUninit<T>>, before: &mut impl FnMut(&T, &T) -> bool) {
        if items.len() <= SMALL {
            for end in 1..items.len() {
                place_last(&mut items[..=end], before);
            }
            return;
        }
        let middle = items.len() / 2;
        sort(&mut items[..middle], room, before);
        sort(&mut items[middle..], room, before);
        if before(&items[middle], &items[middle - 1]) {
            merge(items, middle, room, before);
        }
    }

    /// Copies `count` items from `from` to `to` when it goes away: at the end, and when `before` panics.
    struct Back<T> {
        from: *const T,
        to: *mut T,
        count: usize,
    }
    impl<T> Drop for Back<T> {
        fn drop(&mut self) {
            // SAFETY: whoever makes a `Back` keeps `from` as `count` items that live nowhere else, and `to` as the hole for them.
            unsafe { ptr::copy_nonoverlapping(self.from, self.to, self.count) }
        }
    }

    /// All items but the last are in order. Moves the last one to its place.
    fn place_last<T>(items: &mut [T], before: &mut impl FnMut(&T, &T) -> bool) {
        let last = items.len() - 1;
        if last == 0 || !before(&items[last], &items[last - 1]) {
            return;
        }
        let start = items.as_mut_ptr();
        // SAFETY: `item` is taken out of place `last`, and `hole.to` is always the one place whose item is somewhere else. Each
        // step copies the neighbour on the left into it, so the neighbour's place is the new hole. `Back` puts `item` in.
        unsafe {
            let item = ManuallyDrop::new(ptr::read(start.add(last)));
            let mut hole = Back { from: &*item, to: start.add(last), count: 1 };
            let mut at = last;
            loop {
                ptr::copy_nonoverlapping(start.add(at - 1), start.add(at), 1);
                at -= 1;
                hole.to = start.add(at);
                if at == 0 || !before(&item, &*start.add(at - 1)) {
                    break;
                }
            }
        }
    }

    /// `items[..middle]` and `items[middle..]` are in order. Makes one row of them. `room` has space for `middle` items.
    fn merge<T>(items: &mut [T], middle: usize, room: &mut Vec<MaybeUninit<T>>, before: &mut impl FnMut(&T, &T) -> bool) {
        assert!(0 < middle && middle < items.len() && middle <= room.capacity());
        let (start, end, left) = (items.as_mut_ptr(), items.len(), room.as_mut_ptr().cast::<T>());
        // SAFETY: the left part moves to `room`, which is big enough (the assert). From then on the items of the left part that
        // are not placed yet are `rest.count` items at `rest.from`, and `rest.to` is where the next item goes. The free places
        // are those from `rest.to` to `right`, and there are exactly `rest.count` of them: each step fills one and either takes
        // one from `rest` or moves `right` on by one. So a copy never meets a place that is in use, and `Back` fills the rest.
        unsafe {
            ptr::copy_nonoverlapping(start, left, middle);
            let mut rest = Back { from: left, to: start, count: middle };
            let mut right = middle;
            while rest.count > 0 && right < end {
                if before(&*start.add(right), &*rest.from) {
                    ptr::copy_nonoverlapping(start.add(right), rest.to, 1);
                    right += 1;
                } else {
                    ptr::copy_nonoverlapping(rest.from, rest.to, 1);
                    rest.from = rest.from.add(1);
                    rest.count -= 1;
                }
                rest.to = rest.to.add(1);
            }
        }
    }
}

/// `Reader(file)` of `import std.files.*;`: the `File` is written in C* (`src/std/files.cst`); the reader takes its native part.
impl helpers::CIn {
    pub fn file(f: FileOut) -> helpers::CIn {
        let src = f.into_reader();
        helpers::CIn { text: String::new(), at: 0, done: src.is_none(), src, bad: Vec::new() }
    }
}

// What `print` shows of a type from here (see `cshow_native` in `helpers.rs`).
impl<K, V> helpers::CShow for Tree<K, V> {
    fn show(&self, out: &mut String, _top: bool) { out.push_str("BTree(..)"); }
}
impl helpers::CShow for FileOut {
    fn show(&self, out: &mut String, _top: bool) { out.push_str("FileOut(..)"); }
}
impl helpers::CShow for LineReader {
    fn show(&self, out: &mut String, _top: bool) { out.push_str("LineReader(..)"); }
}
