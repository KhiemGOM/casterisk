<div align="center">

<img src="assets/logo.svg" alt="The C* logo" width="160">

# Casterisk (C*)

**Rust with class.**

Rust's ownership, with classes, inheritance and no surprise panics.

[![Tests](https://github.com/KhiemGOM/casterisk/actions/workflows/tests.yml/badge.svg)](https://github.com/KhiemGOM/casterisk/actions/workflows/tests.yml)
[![License: MIT](https://img.shields.io/badge/license-MIT-B7410E)](LICENSE)
[![Rust 1.88+](https://img.shields.io/badge/rust-1.88%2B-B7410E?logo=rust)](https://rustup.rs)
[![Generated code: no unsafe](https://img.shields.io/badge/generated_code-no_unsafe-2E7D32)](#how-it-works)
[![Wiki](https://img.shields.io/badge/docs-wiki-1F6FEB)](https://github.com/KhiemGOM/casterisk/wiki)
[![Status: hobby project](https://img.shields.io/badge/status-hobby_project-6E7781)](#state)

[Install](#install) · [Features](#features) · [Examples](#examples) · [Wiki](https://github.com/KhiemGOM/casterisk/wiki) · [State](#state)

</div>

```rust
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

## Install

You need [Rust](https://rustup.rs) 1.88 or newer.

```
cargo install --git https://github.com/KhiemGOM/casterisk
```

This takes a few minutes and gives you the command `cstar`. Put this in `hello.cst`:

```rust
fn main() {
    var name = "world";
    print(f"Hello, {name}!");
}
```

```
cstar run hello.cst      run it
cstar rust hello.cst     show the Rust that comes out
```

The first run takes a few seconds, later ones about one.

## Features

### Classes and inheritance

`open class`, `inher`, `over` and `super`, with the same borrow rules as everything else.

<img src="assets/classes.png" alt="The same program in Rust, 17 lines, and in C*, 11 lines" width="760">

### You can see what panics

A function that can panic has a `!` in its name, and so does every call. Leave it out and the program does not compile. `trust` turns the mark off where you know better.

```rust
fn third!(numbers: &[i32]) -> i32 => numbers[2];                // can panic, and says so
fn third_safe(numbers: &[i32]) -> Option<i32> => numbers.get(2);
```

### Errors without the extra code

Join the errors with `|`, and pass one on with `^`.

<img src="assets/errors.png" alt="A function with two kinds of errors: 21 lines in Rust, 7 in C*" width="760">

### Default and named arguments

```rust
fn connect(host: &str, port: u16 = 80, retries: u32 = 3) {
    print(host, port, retries);
}

fn main() {
    connect("a.com");
    connect("a.com", retries: 5);
}
```

### Properties

A field can check its value each time it changes.

```rust
class Player {
    pub cat hp: i32 {
        fn get => default;
        fn set(value) => hp = max(value, 0);
    }
}

fn main() {
    mut p = Player(100);
    p.hp -= 130;
    print(p.hp);        // 0
}
```

### And more

- **The compiler never guesses.** Two functions can share a name. If two of them fit a call equally well, that is an error.
- **One idea, one name.** Variants live under the name they belong to: `sort`, `sort.by_key`, `sort.by`. No `sort_unstable_by_key`.
- **Less to write.** `=>` for short functions, `Grid[0; 3; 4]` for a grid, no lifetimes like `'a`.

The [wiki](https://github.com/KhiemGOM/casterisk/wiki) describes the whole language and the standard library, one page for each thing.

## Examples

They are in the folder [`examples`](examples).

| Example | Shows |
|---|---|
| [`1_hello.cst`](examples/1_hello.cst) | variables, default arguments, lists |
| [`2_panics.cst`](examples/2_panics.cst) | `!`, `Option` and `^` |
| [`3_pets.cst`](examples/3_pets.cst) | classes, inheritance, going down to a child |
| [`4_islands.cst`](examples/4_islands.cst) | a small puzzle with a `Grid` |
| [`5_errors.cst`](examples/5_errors.cst) | errors as values, `A \| B` |
| [`6_variants.cst`](examples/6_variants.cst) | `sort` and its variants |

## How it works

`cstar` turns C* into safe Rust and lets `rustc` build it. The generated code starts with `#![forbid(unsafe_code)]`, and Rust's borrow checker checks your program. A small runtime library that comes with `cstar` does use `unsafe`.

To build it from a copy of this repository:

```
git clone https://github.com/KhiemGOM/casterisk
cd casterisk
cargo build --release
target/release/cstar run examples/1_hello.cst
```

## State

This is a hobby project, not something to build a product on. The language can still change.

- Compiling is slower than Rust, because `rustc` runs after `cstar`.
- C* programs cannot use Rust crates. The standard library has what they get.
- Something that is not built yet gives the error `not-supported`.
- It is developed on Windows. GitHub runs the examples on Windows, Linux and macOS after each change.

If `rustc` shows an error that is not about borrowing, that is a bug in `cstar`. Please open an issue with the program.

## How it was made

I designed the language. AI agents wrote most of the compiler, against a written spec and a test suite.

## License

MIT, see [LICENSE](LICENSE). Code from other projects is named in [THIRD_PARTY.md](THIRD_PARTY.md).
