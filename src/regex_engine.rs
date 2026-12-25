//! Checks the pattern of `Regex("...")` while compiling (spec section 10). The engine that runs a pattern is C*, in
//! `std/regex.cst`. This is only its parser: it finds the same mistakes with the same words, and counts how big the program of the
//! pattern gets. The compiler cannot run the C* one without a second run of `rustc` for each program with a pattern.

const MAX_REPEAT: u32 = 1000;
const MAX_PROGRAM: usize = 100_000;

struct Parser<'a> {
    chars: Vec<char>,
    at: usize,
    groups: usize,
    names: Vec<(String, usize)>,
    _text: &'a str,
}

impl<'a> Parser<'a> {
    fn peek(&self) -> Option<char> {
        self.chars.get(self.at).copied()
    }
    fn eat(&mut self, c: char) -> bool {
        if self.peek() == Some(c) {
            self.at += 1;
            true
        } else {
            false
        }
    }

    fn alternation(&mut self, depth: usize) -> Result<usize, String> {
        if depth > 200 {
            return Err("the pattern has too many brackets inside brackets".to_string());
        }
        let mut choices = vec![self.concat(depth)?];
        while self.eat('|') {
            choices.push(self.concat(depth)?);
        }
        Ok(if choices.len() == 1 { choices.pop().expect("one choice") } else { choices.iter().fold(2 * (choices.len() - 1), |all, one| all.saturating_add(*one)) })
    }

    fn concat(&mut self, depth: usize) -> Result<usize, String> {
        let mut parts = Vec::new();
        while let Some(c) = self.peek() {
            if c == '|' || c == ')' {
                break;
            }
            let atom = self.atom(depth)?;
            parts.push(self.repeats(atom)?);
        }
        Ok(match parts.len() {
            0 => 0,
            1 => parts.pop().expect("one part"),
            _ => parts.iter().fold(0, |all: usize, one| all.saturating_add(*one)),
        })
    }

    /// `*`, `+`, `?` and `{n,m}` after an atom, and `?` after them for the lazy way.
    fn repeats(&mut self, mut node: usize) -> Result<usize, String> {
        loop {
            let (min, max) = match self.peek() {
                Some('*') => (0, None),
                Some('+') => (1, None),
                Some('?') => (0, Some(1)),
                Some('{') => match self.braces()? {
                    Some(pair) => {
                        // `braces` has moved past the closing brace; the lazy mark is next.
                        self.eat('?');
                        node = repeated(node, pair.0, pair.1);
                        if matches!(self.peek(), Some('*' | '+' | '?')) {
                            return Err("a repeat cannot follow a repeat, put the first one in brackets".to_string());
                        }
                        continue;
                    }
                    None => return Ok(node),
                },
                _ => return Ok(node),
            };
            self.at += 1;
            self.eat('?');
            node = repeated(node, min, max);
            if matches!(self.peek(), Some('*' | '+' | '?')) {
                return Err("a repeat cannot follow a repeat, put the first one in brackets".to_string());
            }
        }
    }

    /// `{2}`, `{2,}` or `{2,3}`. When what follows `{` is not such a repeat, the brace is a letter and this gives `None`.
    fn braces(&mut self) -> Result<Option<(u32, Option<u32>)>, String> {
        let start = self.at;
        self.at += 1;
        let number = |this: &mut Self| -> Option<u32> {
            let from = this.at;
            while this.peek().is_some_and(|c| c.is_ascii_digit()) {
                this.at += 1;
            }
            if this.at == from {
                return None;
            }
            let text: String = this.chars[from..this.at].iter().collect();
            Some(text.parse::<u32>().unwrap_or(u32::MAX))
        };
        let min = number(self);
        let (min, max) = match (min, self.peek()) {
            (Some(n), Some('}')) => (n, Some(n)),
            (Some(n), Some(',')) => {
                self.at += 1;
                let max = number(self);
                (n, max)
            }
            _ => {
                self.at = start;
                return Ok(None);
            }
        };
        if !self.eat('}') {
            self.at = start;
            return Ok(None);
        }
        if min > MAX_REPEAT || max.is_some_and(|m| m > MAX_REPEAT) {
            return Err(format!("a repeat can be at most {MAX_REPEAT} times"));
        }
        if max.is_some_and(|m| m < min) {
            return Err("in a repeat `{a,b}`, a must not be bigger than b".to_string());
        }
        Ok(Some((min, max)))
    }

    fn atom(&mut self, depth: usize) -> Result<usize, String> {
        let c = self.peek().expect("an atom needs a letter");
        self.at += 1;
        Ok(match c {
            '.' => 1,
            '^' => 1,
            '$' => 1,
            '*' | '+' | '?' => return Err(format!("`{c}` has nothing in front of it to repeat")),
            '(' => return self.group(depth),
            '[' => self.class()?,
            '\\' => self.escape()?,
            _ => 1,
        })
    }

    fn group(&mut self, depth: usize) -> Result<usize, String> {
        let mut index = None;
        if self.eat('?') {
            if self.eat(':') {
                // A group without a number.
            } else if self.peek() == Some('<') || self.peek() == Some('P') {
                if self.eat('P') && self.peek() != Some('<') {
                    return Err("`(?P` must be followed by `<name>`".to_string());
                }
                self.at += 1;
                if matches!(self.peek(), Some('=' | '!')) {
                    return Err("looking ahead or back is not in `Regex`, so the time stays short".to_string());
                }
                let mut name = String::new();
                loop {
                    match self.peek() {
                        Some('>') => {
                            self.at += 1;
                            break;
                        }
                        Some(c) if c.is_alphanumeric() || c == '_' => {
                            name.push(c);
                            self.at += 1;
                        }
                        _ => return Err("a group name is letters, digits and `_`, then `>`".to_string()),
                    }
                }
                if name.is_empty() || name.chars().next().is_some_and(|c| c.is_ascii_digit()) {
                    return Err("a group name starts with a letter or `_`".to_string());
                }
                if self.names.iter().any(|(n, _)| *n == name) {
                    return Err(format!("two groups are called `{name}`"));
                }
                self.groups += 1;
                self.names.push((name, self.groups));
                index = Some(self.groups);
            } else if matches!(self.peek(), Some('=' | '!')) {
                return Err("looking ahead is not in `Regex`, so the time stays short".to_string());
            } else {
                return Err("this kind of bracket `(?...)` is not in `Regex`; only `(?:...)` and `(?<name>...)` are".to_string());
            }
        } else {
            self.groups += 1;
            index = Some(self.groups);
        }
        let inner = self.alternation(depth + 1)?;
        if !self.eat(')') {
            return Err("a `(` has no `)` to close it".to_string());
        }
        Ok(if index.is_some() { inner.saturating_add(2) } else { inner })
    }

    fn escape(&mut self) -> Result<usize, String> {
        let Some(c) = self.peek() else { return Err("a `\\` at the end needs a letter after it".to_string()) };
        self.at += 1;
        Ok(match c {
            'd' => 1,
            'D' => 1,
            'w' => 1,
            'W' => 1,
            's' => 1,
            'S' => 1,
            'b' => 1,
            'B' => 1,
            '1'..='9' => return Err("`\\1` and the other back references are not in `Regex`, so the time stays short".to_string()),
            c => self.simple_escape(c).map(|_| 1)?,
        })
    }

    /// `\n`, `\t`, `\r`, `\0` and a letter written with a `\` in front (`\.`, `\\`).
    fn simple_escape(&self, c: char) -> Result<char, String> {
        Ok(match c {
            'n' => '\n',
            't' => '\t',
            'r' => '\r',
            '0' => '\0',
            c if c.is_ascii_alphanumeric() => return Err(format!("`\\{c}` is not known; write `\\\\{c}` for a `\\` and the letter")),
            c => c,
        })
    }

    fn class(&mut self) -> Result<usize, String> {
        self.eat('^');
        let mut first = true;
        loop {
            let Some(c) = self.peek() else { return Err("a `[` has no `]` to close it".to_string()) };
            self.at += 1;
            if c == ']' && !first {
                break;
            }
            first = false;
            let low = if c == '\\' {
                let Some(e) = self.peek() else { return Err("a `\\` at the end needs a letter after it".to_string()) };
                self.at += 1;
                match e {
                    'd' => continue,
                    'D' => continue,
                    'w' => continue,
                    'W' => continue,
                    's' => continue,
                    'S' => continue,
                    e => self.simple_escape(e)?,
                }
            } else {
                c
            };
            // A range `a-z`; a `-` at the end is a letter.
            if self.peek() == Some('-') && self.chars.get(self.at + 1).is_some_and(|n| *n != ']') {
                self.at += 1;
                let mut high = self.peek().expect("checked above");
                self.at += 1;
                if high == '\\' {
                    let Some(e) = self.peek() else { return Err("a `\\` at the end needs a letter after it".to_string()) };
                    self.at += 1;
                    high = self.simple_escape(e)?;
                }
                if high < low {
                    return Err(format!("the range `{low}-{high}` goes backwards"));
                }
            }
        }
        Ok(1)
    }
}

/// The size of a part that is repeated: `min` copies, and then one that loops or one for each extra copy.
fn repeated(node: usize, min: u32, max: Option<u32>) -> usize {
    let rest = match max {
        None => node.saturating_add(2),
        Some(max) => node.saturating_add(1).saturating_mul(max.saturating_sub(min) as usize),
    };
    node.saturating_mul(min as usize).saturating_add(rest)
}

/// Is this a good pattern? The error says what is wrong, in simple words.
pub fn check(pattern: &str) -> Result<(), String> {
    let mut parser = Parser { chars: pattern.chars().collect(), at: 0, groups: 0, names: Vec::new(), _text: pattern };
    let size = parser.alternation(0)?;
    if parser.peek() == Some(')') {
        return Err("a `)` has no `(` before it".to_string());
    }
    // The whole match is a group too, and the last step says that it is done.
    if size.saturating_add(3) > MAX_PROGRAM {
        return Err("the pattern is too big".to_string());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bad(pattern: &str) -> String {
        check(pattern).expect_err("a bad pattern")
    }

    // Bad patterns.
    #[test]
    fn bad_patterns() {
        for pattern in ["(", ")", "(a", "a)", "[a", "[", "*", "+a", "?", "a**", "a{2,1}", "\\", "(?<n>a)(?<n>b)", "(?=a)", "(?!a)", r"\1", r"(a)\1", "(?<a", "(?<>a)", "(?i)a", "a{99999}", "(?<1a>x)", r"\q", "[z-a]", "a|*", "(|", "x{"] {
            // `x{` is a letter, so it is not bad; all others are.
            if pattern == "x{" {
                assert!(check(pattern).is_ok());
                continue;
            }
            let message = bad(pattern);
            assert!(!message.is_empty(), "`{pattern}` needs a message");
        }
    }
    #[test]
    fn messages_are_simple() {
        assert!(bad("(").contains("(") || bad("(").contains("bracket"));
        assert!(bad(r"\1").contains("1") || bad(r"\1").contains("back"));
    }
    #[test]
    fn big_patterns() {
        assert!(check("a{1000}").is_ok());
        assert!(check("(a{1000}){99}").is_ok());
        assert_eq!(bad("(a{1000}){100}"), "the pattern is too big");
        assert_eq!(bad("((a{1000}){1000}){1000}"), "the pattern is too big");
    }
}
