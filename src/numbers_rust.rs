// The number methods of C* that Rust does not have on every number type. This text goes into every program (`writer.rs`), and
// `checker/const_native.rs` includes it, so a constant and the running program use the same code. It needs a trait `CShow`.
trait CBits: Sized + Copy {
    fn on(self, i: i128) -> bool;
    fn set(self, i: i128) -> Self;
    fn clear(self, i: i128) -> Self;
    fn and(self, other: Self) -> Self;
    fn or(self, other: Self) -> Self;
    fn xor(self, other: Self) -> Self;
    fn left(self, n: i128) -> Self;
    fn right(self, n: i128) -> Self;
    fn count(self) -> i32;
}
macro_rules! cbits {
    ($($t:ty),*) => {$(
        impl CBits for $t {
            fn on(self, i: i128) -> bool {
                let bits = <$t>::BITS as i128;
                i >= 0 && i < bits && ((self >> i) & 1) == 1
            }
            fn set(self, i: i128) -> Self {
                let bits = <$t>::BITS as i128;
                if i >= 0 && i < bits { self | ((1 as $t) << i) } else { self }
            }
            fn clear(self, i: i128) -> Self {
                let bits = <$t>::BITS as i128;
                if i >= 0 && i < bits { self & !((1 as $t) << i) } else { self }
            }
            fn and(self, other: Self) -> Self { self & other }
            fn or(self, other: Self) -> Self { self | other }
            fn xor(self, other: Self) -> Self { self ^ other }
            fn left(self, n: i128) -> Self {
                let bits = <$t>::BITS as i128;
                if n >= 0 && n < bits { self << n } else { 0 }
            }
            fn right(self, n: i128) -> Self {
                let bits = <$t>::BITS as i128;
                if n >= 0 && n < bits { self >> n } else { 0 }
            }
            fn count(self) -> i32 { self.count_ones() as i32 }
        }
    )*};
}
cbits!(i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, u128, usize);
/// `big.to.capped<i32>()`: the largest or the smallest value, when the number does not fit. A decimal that is no number gives 0.
trait CCap: Copy {
    fn c_capped<U: CCap>(self) -> U;
    fn c_cap_whole(value: i128) -> Self;
    fn c_cap_f32(value: f32) -> Self;
    fn c_cap_f64(value: f64) -> Self;
}
macro_rules! ccap {
    ($($t:ty),*) => {$(
        impl CCap for $t {
            fn c_capped<U: CCap>(self) -> U { U::c_cap_whole(self as i128) }
            fn c_cap_whole(value: i128) -> Self { <$t>::try_from(value).unwrap_or(if value < 0 { <$t>::MIN } else { <$t>::MAX }) }
            fn c_cap_f32(value: f32) -> Self { value as $t }
            fn c_cap_f64(value: f64) -> Self { value as $t }
        }
    )*};
}
ccap!(i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, u128, usize);
impl CCap for f32 {
    fn c_capped<U: CCap>(self) -> U { U::c_cap_f32(self) }
    fn c_cap_whole(value: i128) -> Self { value as f32 }
    fn c_cap_f32(value: f32) -> Self { value }
    fn c_cap_f64(value: f64) -> Self { value.clamp(f32::MIN as f64, f32::MAX as f64) as f32 }
}
impl CCap for f64 {
    fn c_capped<U: CCap>(self) -> U { U::c_cap_f64(self) }
    fn c_cap_whole(value: i128) -> Self { value as f64 }
    fn c_cap_f32(value: f32) -> Self { value as f64 }
    fn c_cap_f64(value: f64) -> Self { value }
}
/// The number methods of `docs/library.md`, section 6, that Rust does not have on every number type.
trait CNumber: CCap + PartialOrd + std::fmt::Display {
    fn c_sign(self) -> Self;
    fn c_abs(self) -> Self;
    fn c_positive(self) -> bool;
    fn c_negative(self) -> bool;
    fn c_midpoint(self, other: Self) -> Self;
    fn c_max(self, other: Self) -> Self;
    fn c_min(self, other: Self) -> Self;
    /// Never panics: when `low` is above `high`, it gives `low`.
    fn c_clamp(self, low: Self, high: Self) -> Self {
        if low > high || self < low { low } else if self > high { high } else { self }
    }
}
/// What an atomic can hold: a whole number or a `bool`. Every step is sequentially consistent.
trait CAtom: Copy + Send + Sync + 'static {
    type Cell: Send + Sync;
    fn cell(self) -> Self::Cell;
    fn get(cell: &Self::Cell) -> Self;
    fn set(cell: &Self::Cell, value: Self);
    fn swap(cell: &Self::Cell, value: Self) -> Self;
    fn update(cell: &Self::Cell, change: &mut dyn FnMut(Self) -> Self) -> Self;
    fn add(cell: &Self::Cell, value: Self) -> Self;
    fn sub(cell: &Self::Cell, value: Self) -> Self;
    fn max(cell: &Self::Cell, value: Self) -> Self;
    fn min(cell: &Self::Cell, value: Self) -> Self;
}
macro_rules! catom {
    ($($t:ty => $c:ident, $add:ident $sub:ident $max:ident $min:ident;)*) => {$(
        impl CAtom for $t {
            type Cell = std::sync::atomic::$c;
            fn cell(self) -> Self::Cell { <Self::Cell>::new(self) }
            fn get(cell: &Self::Cell) -> Self { cell.load(std::sync::atomic::Ordering::SeqCst) }
            fn set(cell: &Self::Cell, value: Self) { cell.store(value, std::sync::atomic::Ordering::SeqCst) }
            fn swap(cell: &Self::Cell, value: Self) -> Self { cell.swap(value, std::sync::atomic::Ordering::SeqCst) }
            fn update(cell: &Self::Cell, change: &mut dyn FnMut(Self) -> Self) -> Self {
                cell.fetch_update(std::sync::atomic::Ordering::SeqCst, std::sync::atomic::Ordering::SeqCst, |v| Some(change(v))).unwrap_or_else(|v| v)
            }
            fn add(cell: &Self::Cell, value: Self) -> Self { cell.$add(value, std::sync::atomic::Ordering::SeqCst) }
            fn sub(cell: &Self::Cell, value: Self) -> Self { cell.$sub(value, std::sync::atomic::Ordering::SeqCst) }
            fn max(cell: &Self::Cell, value: Self) -> Self { cell.$max(value, std::sync::atomic::Ordering::SeqCst) }
            fn min(cell: &Self::Cell, value: Self) -> Self { cell.$min(value, std::sync::atomic::Ordering::SeqCst) }
        }
    )*};
}
catom!(i8 => AtomicI8, fetch_add fetch_sub fetch_max fetch_min; i16 => AtomicI16, fetch_add fetch_sub fetch_max fetch_min;
    i32 => AtomicI32, fetch_add fetch_sub fetch_max fetch_min; i64 => AtomicI64, fetch_add fetch_sub fetch_max fetch_min;
    isize => AtomicIsize, fetch_add fetch_sub fetch_max fetch_min; u8 => AtomicU8, fetch_add fetch_sub fetch_max fetch_min;
    u16 => AtomicU16, fetch_add fetch_sub fetch_max fetch_min; u32 => AtomicU32, fetch_add fetch_sub fetch_max fetch_min;
    u64 => AtomicU64, fetch_add fetch_sub fetch_max fetch_min; usize => AtomicUsize, fetch_add fetch_sub fetch_max fetch_min;
    bool => AtomicBool, fetch_xor fetch_xor fetch_or fetch_and;);
/// `x.power(n)` of a decimal, with a whole number or a decimal.
trait CPowerOf {
    fn c_raise<F: CDecimal>(self, base: F) -> F;
}
impl CPowerOf for i32 { fn c_raise<F: CDecimal>(self, base: F) -> F { base.powi(self) } }
impl CPowerOf for f64 { fn c_raise<F: CDecimal>(self, base: F) -> F { base.powf(F::c_of(self)) } }
impl CPowerOf for f32 { fn c_raise<F: CDecimal>(self, base: F) -> F { base.powf(F::c_of(self as f64)) } }
trait CWhole: CNumber + CBits + std::ops::Not<Output = Self> {
    // Rust's own methods on every whole number, for a `T` that is one.
    fn checked_ilog2(self) -> Option<u32>;
    fn checked_ilog10(self) -> Option<u32>;
    fn checked_ilog(self, base: Self) -> Option<u32>;
    fn leading_zeros(self) -> u32;
    fn trailing_zeros(self) -> u32;
    fn leading_ones(self) -> u32;
    fn trailing_ones(self) -> u32;
    fn reverse_bits(self) -> Self;
    fn rotate_left(self, by: u32) -> Self;
    fn rotate_right(self, by: u32) -> Self;
    fn checked_add(self, other: Self) -> Option<Self>;
    fn saturating_add(self, other: Self) -> Self;
    fn wrapping_add(self, other: Self) -> Self;
    fn checked_sub(self, other: Self) -> Option<Self>;
    fn saturating_sub(self, other: Self) -> Self;
    fn wrapping_sub(self, other: Self) -> Self;
    fn checked_mul(self, other: Self) -> Option<Self>;
    fn saturating_mul(self, other: Self) -> Self;
    fn wrapping_mul(self, other: Self) -> Self;
    fn checked_div(self, other: Self) -> Option<Self>;
    fn checked_rem(self, other: Self) -> Option<Self>;
    fn checked_neg(self) -> Option<Self>;
    fn wrapping_neg(self) -> Self;
    fn c_neg_capped(self) -> Self;
    fn c_rem_positive(self, other: Self) -> Option<Self>;
    fn c_cmp(self, other: Self) -> std::cmp::Ordering;
    /// The lowest bits, for a rotation.
    fn c_low(self) -> u32;
    type Unsigned: CWhole<Unsigned = Self::Unsigned> + CAtom + CShow + COrd + Eq + std::hash::Hash;
    fn c_i128(self) -> i128;
    fn c_abs_diff(self, other: Self) -> Self::Unsigned;
    fn c_div_floor(self, other: Self) -> Option<Self>;
    fn c_div_ceil(self, other: Self) -> Option<Self>;
    fn c_next_multiple_of(self, other: Self) -> Option<Self>;
    fn c_multiple_of(self, other: Self) -> bool;
    fn c_sqrt_floor(self) -> Option<Self>;
    fn c_power_of_two(self) -> bool;
    fn c_next_power_of_two(self) -> Option<Self>;
    fn c_highest(self) -> Option<i32>;
    fn c_lowest(self) -> Option<i32>;
    fn c_width(self) -> i32;
    /// How far the last number of a range is from the first, and the number so far from this one.
    fn c_reach(self, end: Self, inclusive: bool) -> Option<u64>;
    fn c_far(self, far: u64) -> Self;
    fn c_pow(self, power: u64) -> Self;
    fn c_pow_checked(self, power: u64) -> Option<Self>;
    fn c_pow_wrapping(self, power: u64) -> Self;
    fn c_pow_capped(self, power: u64) -> Self;
    /// The number as the widest whole number, for a position that may be negative. One that is too big becomes the biggest.
    fn c_wide(self) -> i128;
}
/// A decimal: `f32` and `f64`.
trait CDecimal: CNumber + CPowerOf + std::ops::Add<Output = Self> + std::ops::Sub<Output = Self> + std::ops::Mul<Output = Self> + std::ops::Div<Output = Self> + std::ops::Rem<Output = Self> + std::ops::Neg<Output = Self> {
    fn c_of(x: f64) -> Self;
    fn c_f64(self) -> f64;
    fn powi(self, n: i32) -> Self;
    fn powf(self, n: Self) -> Self;
    fn hypot(self, b: Self) -> Self;
    fn log(self, base: Self) -> Self;
    fn atan2(self, x: Self) -> Self;
    fn copysign(self, b: Self) -> Self;
    fn mul_add(self, a: Self, b: Self) -> Self;
    fn total_cmp(&self, b: &Self) -> std::cmp::Ordering;
    fn is_nan(self) -> bool;
    fn is_infinite(self) -> bool;
    fn is_finite(self) -> bool;
    fn sqrt(self) -> Self;
    fn cbrt(self) -> Self;
    fn exp(self) -> Self;
    fn ln(self) -> Self;
    fn log2(self) -> Self;
    fn log10(self) -> Self;
    fn sin(self) -> Self;
    fn cos(self) -> Self;
    fn tan(self) -> Self;
    fn asin(self) -> Self;
    fn acos(self) -> Self;
    fn atan(self) -> Self;
    fn sinh(self) -> Self;
    fn cosh(self) -> Self;
    fn tanh(self) -> Self;
    fn round(self) -> Self;
    fn floor(self) -> Self;
    fn ceil(self) -> Self;
    fn trunc(self) -> Self;
    fn fract(self) -> Self;
    fn to_degrees(self) -> Self;
    fn to_radians(self) -> Self;
}
macro_rules! cwhole {
    ($($t:ty => $u:ty),*) => {$(
        impl CNumber for $t {
            fn c_sign(self) -> Self { if self > 0 { 1 } else if self == 0 { 0 } else { (0 as $t).wrapping_sub(1) } }
            #[track_caller]
            fn c_abs(self) -> Self { if self < 0 { 0 - self } else { self } }
            fn c_positive(self) -> bool { self > 0 }
            fn c_negative(self) -> bool { self < 0 }
            fn c_midpoint(self, other: Self) -> Self {
                let floor = (self >> 1) + (other >> 1) + (self & other & 1);
                if floor < 0 && (self ^ other) & 1 == 1 { floor + 1 } else { floor }
            }
            fn c_max(self, other: Self) -> Self { self.max(other) }
            fn c_min(self, other: Self) -> Self { self.min(other) }
        }
        impl CWhole for $t {
            type Unsigned = $u;
            fn c_i128(self) -> i128 { self as i128 }
            fn checked_ilog2(self) -> Option<u32> { self.checked_ilog2() }
            fn checked_ilog10(self) -> Option<u32> { self.checked_ilog10() }
            fn checked_ilog(self, base: Self) -> Option<u32> { self.checked_ilog(base) }
            fn leading_zeros(self) -> u32 { self.leading_zeros() }
            fn trailing_zeros(self) -> u32 { self.trailing_zeros() }
            fn leading_ones(self) -> u32 { self.leading_ones() }
            fn trailing_ones(self) -> u32 { self.trailing_ones() }
            fn reverse_bits(self) -> Self { self.reverse_bits() }
            fn rotate_left(self, by: u32) -> Self { self.rotate_left(by) }
            fn rotate_right(self, by: u32) -> Self { self.rotate_right(by) }
            fn checked_add(self, other: Self) -> Option<Self> { self.checked_add(other) }
            fn saturating_add(self, other: Self) -> Self { self.saturating_add(other) }
            fn wrapping_add(self, other: Self) -> Self { self.wrapping_add(other) }
            fn checked_sub(self, other: Self) -> Option<Self> { self.checked_sub(other) }
            fn saturating_sub(self, other: Self) -> Self { self.saturating_sub(other) }
            fn wrapping_sub(self, other: Self) -> Self { self.wrapping_sub(other) }
            fn checked_mul(self, other: Self) -> Option<Self> { self.checked_mul(other) }
            fn saturating_mul(self, other: Self) -> Self { self.saturating_mul(other) }
            fn wrapping_mul(self, other: Self) -> Self { self.wrapping_mul(other) }
            fn checked_div(self, other: Self) -> Option<Self> { self.checked_div(other) }
            fn checked_rem(self, other: Self) -> Option<Self> { self.checked_rem(other) }
            fn checked_neg(self) -> Option<Self> { self.checked_neg() }
            fn wrapping_neg(self) -> Self { self.wrapping_neg() }
            fn c_neg_capped(self) -> Self { (0 as $t).saturating_sub(self) }
            fn c_rem_positive(self, other: Self) -> Option<Self> { if other == 0 { None } else { Some(self.wrapping_rem_euclid(other)) } }
            fn c_cmp(self, other: Self) -> std::cmp::Ordering { self.cmp(&other) }
            fn c_low(self) -> u32 { self as u32 }
            fn c_wide(self) -> i128 { i128::try_from(self).unwrap_or(i128::MAX) }
            fn c_abs_diff(self, other: Self) -> $u { self.abs_diff(other) }
            fn c_div_floor(self, other: Self) -> Option<Self> {
                if other == 0 { return None; }
                let q = self.wrapping_div(other);
                let r = self.wrapping_rem(other);
                Some(if r != 0 && ((r < 0) != (other < 0)) { q - 1 } else { q })
            }
            fn c_div_ceil(self, other: Self) -> Option<Self> {
                if other == 0 { return None; }
                let q = self.wrapping_div(other);
                let r = self.wrapping_rem(other);
                Some(if r != 0 && ((r < 0) == (other < 0)) { q + 1 } else { q })
            }
            fn c_next_multiple_of(self, other: Self) -> Option<Self> {
                if other == 0 { return None; }
                let r = self.wrapping_rem(other);
                if r == 0 { Some(self) } else if (r > 0) == (other > 0) { self.checked_add(other - r) } else { self.checked_sub(r) }
            }
            fn c_multiple_of(self, other: Self) -> bool {
                if other == 0 { self == 0 } else { self.wrapping_rem(other) == 0 }
            }
            fn c_sqrt_floor(self) -> Option<Self> { if self < 0 { None } else { Some(self.isqrt()) } }
            fn c_power_of_two(self) -> bool { self > 0 && self & (self - 1) == 0 }
            fn c_next_power_of_two(self) -> Option<Self> {
                let mut power: $t = 1;
                while power < self { power = power.checked_mul(2)?; }
                Some(power)
            }
            fn c_highest(self) -> Option<i32> {
                if self == 0 { None } else { Some((<$t>::BITS - 1 - self.leading_zeros()) as i32) }
            }
            fn c_lowest(self) -> Option<i32> { if self == 0 { None } else { Some(self.trailing_zeros() as i32) } }
            fn c_reach(self, end: Self, inclusive: bool) -> Option<u64> {
                let far = end as i128 - self as i128 - if inclusive { 0 } else { 1 };
                if far < 0 { None } else { Some(far as u64) }
            }
            fn c_far(self, far: u64) -> Self { (self as i128 + far as i128) as Self }
            fn c_width(self) -> i32 { (<$t>::BITS - self.leading_zeros()) as i32 }
            /// `*` again and again, so an overflow does what it does there (spec section 1). No `*` more than needed.
            #[track_caller]
            fn c_pow(self, power: u64) -> Self {
                let (mut base, mut power, mut result): (Self, u64, Self) = (self, power, 1);
                loop {
                    if power & 1 == 1 { result = result * base; }
                    power >>= 1;
                    if power == 0 { return result; }
                    base = base * base;
                }
            }
            // The exponent is a `u64` (spec issue 51), so these square and multiply themselves; Rust's take a `u32`.
            fn c_pow_checked(self, power: u64) -> Option<Self> {
                let (mut base, mut power, mut result): (Self, u64, Self) = (self, power, 1);
                loop {
                    if power & 1 == 1 { result = result.checked_mul(base)?; }
                    power >>= 1;
                    if power == 0 { return Some(result); }
                    base = base.checked_mul(base)?;
                }
            }
            fn c_pow_wrapping(self, power: u64) -> Self {
                let (mut base, mut power, mut result): (Self, u64, Self) = (self, power, 1);
                while power > 0 {
                    if power & 1 == 1 { result = result.wrapping_mul(base); }
                    power >>= 1;
                    base = base.wrapping_mul(base);
                }
                result
            }
            fn c_pow_capped(self, power: u64) -> Self {
                match self.c_pow_checked(power) {
                    Some(value) => value,
                    None if self < 0 && power % 2 == 1 => <$t>::MIN,
                    None => <$t>::MAX,
                }
            }
        }
    )*};
}
cwhole!(i8 => u8, i16 => u16, i32 => u32, i64 => u64, isize => usize,
        u8 => u8, u16 => u16, u32 => u32, u64 => u64, usize => usize);
macro_rules! cforward {
    ($($name:ident)*) => { $(fn $name(self) -> Self { self.$name() })* };
}
macro_rules! cdecimal {
    ($($t:ty),*) => {$(
        impl CNumber for $t {
            fn c_sign(self) -> Self { if self > 0.0 { 1.0 } else if self < 0.0 { -1.0 } else if self == 0.0 { 0.0 } else { self } }
            fn c_abs(self) -> Self { self.abs() }
            fn c_positive(self) -> bool { self > 0.0 }
            fn c_negative(self) -> bool { self < 0.0 }
            fn c_midpoint(self, other: Self) -> Self { self.midpoint(other) }
            fn c_max(self, other: Self) -> Self { self.max(other) }
            fn c_min(self, other: Self) -> Self { self.min(other) }
        }
        impl CDecimal for $t {
            fn c_of(x: f64) -> Self { x as $t }
            fn c_f64(self) -> f64 { self as f64 }
            fn powi(self, n: i32) -> Self { self.powi(n) }
            fn powf(self, n: Self) -> Self { self.powf(n) }
            fn hypot(self, b: Self) -> Self { self.hypot(b) }
            fn log(self, base: Self) -> Self { self.log(base) }
            fn atan2(self, x: Self) -> Self { self.atan2(x) }
            fn copysign(self, b: Self) -> Self { self.copysign(b) }
            fn mul_add(self, a: Self, b: Self) -> Self { self.mul_add(a, b) }
            fn total_cmp(&self, b: &Self) -> std::cmp::Ordering { self.total_cmp(b) }
            fn is_nan(self) -> bool { self.is_nan() }
            fn is_infinite(self) -> bool { self.is_infinite() }
            fn is_finite(self) -> bool { self.is_finite() }
            cforward!(sqrt cbrt exp ln log2 log10 sin cos tan asin acos atan sinh cosh tanh round floor ceil trunc fract to_degrees to_radians);
        }
    )*};
}
cdecimal!(f32, f64);
