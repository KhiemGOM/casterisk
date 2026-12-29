<img src="assets/logo.svg" alt="The C* logo" width="140">

# Casterisk (C*)

A hobby programming language: Rust's ownership, with classes, inheritance and no surprise panics.

`cstar` turns C* into safe Rust and lets `rustc` build it. The generated code starts with `#![forbid(unsafe_code)]`, and Rust's borrow checker checks your program.

```
open class Animal {
    pub name: str;
    open fn sound(&self) -> str => "...";
    fn speak(&self) { print(f"{.name} says {.sound()}"); }
}

class Dog inher Animal {
    over fn sound(&self) -> str => "woof";
}

fn main() {
    var pets: Vec<Box<any Animal>> = [Box(Dog("Rex")), Box(Animal("Blob"))];
    for pet in &pets { pet.speak(); }
}
```

```
Rex says woof
Blob says ...
```

## What is different from Rust

**You can see what panics.** A function that can panic has a `!` in its name, and so does every call. Leave it out and the program does not compile. `trust` turns the mark off where you know better.

```
fn third!(numbers: &[i32]) -> i32 => numbers[2];                // can panic, and says so
fn third_safe(numbers: &[i32]) -> Option<i32> => numbers.get(2);
```

**Classes and inheritance.** `open class`, `inher`, `over` and `super`, with the same borrow rules as everything else.

**Overloads and default arguments.** Two functions can share a name. The compiler never picks between two that fit equally well: that is an error.

**One idea, one name.** Variants live under the name they belong to: `sort`, `sort.by_key`, `sort.by`. No `sort_unstable_by_key`.

**Less to write.** `f"{name}: {score}"` for text, `=>` for short functions, `Grid[0; 3; 4]` for a grid, no lifetimes like `'a`.

## Try it

You need [Rust](https://rustup.rs) 1.88 or newer.

```
git clone https://github.com/KhiemGOM/casterisk
cd casterisk
cargo build --release
target/release/cstar run examples/1_hello.cst
```

The build takes a few minutes. The first run takes a few seconds, later ones about one. To see the Rust that comes out:

```
target/release/cstar rust examples/1_hello.cst
```

| Example | Shows |
|---|---|
| `1_hello.cst` | variables, default arguments, lists |
| `2_panics.cst` | `!`, `Option` and `^` |
| `3_pets.cst` | classes, inheritance, going down to a child |
| `4_islands.cst` | a small puzzle with a `Grid` |
| `5_errors.cst` | errors as values, `A \| B` |
| `6_variants.cst` | `sort` and its variants |

## Reference

The [wiki](https://github.com/KhiemGOM/casterisk/wiki) describes the whole language and the standard library, one page for each thing.

## State

This is a hobby project, not something to build a product on. The language can still change.

- Compiling is slower than Rust, because `rustc` runs after `cstar`.
- C* programs cannot use Rust crates. The standard library has what they get.
- Something that is not built yet gives the error `not-supported`.
- It is developed and tested on Windows. Linux and macOS have not been tried.

If `rustc` shows an error that is not about borrowing, that is a bug in `cstar`. Please open an issue with the program.

## How it was made

I designed the language. AI agents wrote most of the compiler, against a written spec and a test suite.

## License

MIT, see [LICENSE](LICENSE). Code from other projects is named in [THIRD_PARTY.md](THIRD_PARTY.md).
