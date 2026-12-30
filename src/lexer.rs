//! Step 1 of compiling: text to tokens.

use crate::error::{Error, Result};

#[derive(Debug, Clone, PartialEq)]
pub enum TokenKind {
    /// A name or keyword, with its `?` or `!` if it has one.
    Name(String),
    Number(String),
    Text(String),
    Char(char),
    /// `a"..."`
    AText(String),
    /// `a'x'`
    AChar(char),
    /// `f"..."`: the text parts, and the tokens of each `{...}` part.
    FText(Vec<FToken>),
    /// `af"..."`: the same, and it gives an `ascii` (section 10).
    AFText(Vec<FToken>),
    Symbol(&'static str),
    End,
}

#[derive(Debug, Clone, PartialEq)]
pub enum FToken {
    Text(String),
    /// The code, and the format after `:`. A trailing `=` gives the format `=` plus the code as written.
    Code(Vec<Token>, Option<String>),
}

#[derive(Debug, Clone, PartialEq)]
pub struct Token {
    pub kind: TokenKind,
    pub line: usize,
}

/// Longest first, so `..=` is never read as `..` and `=`. `<...` is no range, so `<` and `...` stay two signs (`Lexer::token`).
const SYMBOLS: &[&str] = &[
    "...", "<..=", "<..", "..=", "==", "!=", "<=", ">=", "&&", "||", "+=", "-=", "*=", "/=", "%=", "->", "=>", "..",
    "(", ")", "{", "}", "[", "]", ";", ",", ":", ".", "=", "<", ">", "+", "-", "*", "/", "%", "&",
    "|", "!", "#", "^", "@",
];

pub fn lex(source: &str) -> Result<Vec<Token>> {
    Lexer { rest: source.strip_prefix('\u{feff}').unwrap_or(source), line: 1, marks: false }.run()
}

/// Text that starts at a later line: std text, which stands after the program.
pub fn lex_at(source: &str, line: usize) -> Result<Vec<Token>> {
    Lexer { rest: source, line, marks: false }.run()
}

/// Text that the compiler wrote itself. The names in it may have a mark (`own.rs`).
pub fn lex_own(source: &str) -> Result<Vec<Token>> {
    lex_own_at(source, 1)
}

/// The same for a place in the program.
pub fn lex_own_at(source: &str, line: usize) -> Result<Vec<Token>> {
    Lexer { rest: source, line, marks: true }.run()
}

struct Lexer<'a> {
    rest: &'a str,
    line: usize,
    marks: bool,
}

impl<'a> Lexer<'a> {
    fn run(mut self) -> Result<Vec<Token>> {
        let mut tokens = Vec::new();
        loop {
            self.skip_blanks()?;
            let line = self.line;
            let kind = self.token()?;
            let done = kind == TokenKind::End;
            tokens.push(Token { kind, line });
            if done {
                return Ok(tokens);
            }
        }
    }

    fn peek(&self) -> Option<char> {
        self.rest.chars().next()
    }

    /// Cuts the first `length` bytes off the rest and counts their lines.
    fn take(&mut self, length: usize) -> &'a str {
        let (taken, rest) = self.rest.split_at(length);
        self.line += taken.matches('\n').count();
        self.rest = rest;
        taken
    }

    fn take_while(&mut self, wanted: impl Fn(char) -> bool) -> &'a str {
        let length = self.rest.find(|c| !wanted(c)).unwrap_or(self.rest.len());
        self.take(length)
    }

    fn skip_blanks(&mut self) -> Result<()> {
        loop {
            self.take_while(char::is_whitespace);
            if self.rest.starts_with("//") {
                self.take_while(|c| c != '\n');
            } else if self.rest.starts_with("/*") {
                self.block_comment()?;
            } else {
                return Ok(());
            }
        }
    }

    /// Block comments can contain other block comments, as in Rust.
    fn block_comment(&mut self) -> Result<()> {
        let start = self.line;
        let mut depth = 0;
        loop {
            if self.rest.starts_with("/*") {
                self.take(2);
                depth += 1;
            } else if self.rest.starts_with("*/") {
                self.take(2);
                depth -= 1;
                if depth == 0 {
                    return Ok(());
                }
            } else if let Some(c) = self.peek() {
                self.take(c.len_utf8());
            } else {
                return Err(Error::syntax(start, "this comment is never closed with `*/`"));
            }
        }
    }

    fn token(&mut self) -> Result<TokenKind> {
        let Some(first) = self.peek() else { return Ok(TokenKind::End) };
        if first == '"' {
            return self.text();
        }
        if first == '\'' {
            return self.char_literal();
        }
        if self.rest.starts_with("f\"") {
            self.take(1);
            return self.fstring(false);
        }
        if first.is_ascii_digit() {
            return self.number();
        }
        if first.is_ascii_alphabetic() || first == '_' {
            return self.name();
        }
        // A name that std keeps for itself starts with `$`. Only std text may write one, so a program can neither use
        // it nor take it for something of its own.
        if first == '$' && (self.marks || crate::mode::native_allowed(self.line)) && self.rest[1..].starts_with(|c: char| c.is_ascii_alphabetic()) {
            self.take(1);
            let TokenKind::Name(name) = self.name()? else { return Err(Error::syntax(self.line, "`$` goes before a name")) };
            return Ok(TokenKind::Name(format!("${name}")));
        }
        if self.marks && [crate::own::OWN, crate::own::STD].contains(&first) {
            self.take(first.len_utf8());
            let TokenKind::Name(name) = self.token()? else { return Err(Error::syntax(self.line, "a mark goes before a name")) };
            return Ok(TokenKind::Name(format!("{first}{name}")));
        }
        for &symbol in SYMBOLS {
            if self.rest.starts_with(symbol) && !(symbol == "<.." && self.rest.starts_with("<...")) {
                self.take(symbol.len());
                return Ok(TokenKind::Symbol(symbol));
            }
        }
        Err(Error::syntax(self.line, format!("`{first}` does not mean anything here")))
    }

    fn name(&mut self) -> Result<TokenKind> {
        let mut name = self.take_while(|c| c.is_ascii_alphanumeric() || c == '_').to_string();
        if name == "a" && self.rest.starts_with('"') {
            let TokenKind::Text(text) = self.text()? else { unreachable!("text gives text") };
            return Ok(TokenKind::AText(text));
        }
        // Raw texts have no escapes (section 10). The prefixes come in the order `a`, `f`, `r`.
        if self.rest.starts_with('"') && matches!(name.as_str(), "r" | "ar") {
            let TokenKind::Text(text) = self.raw_or_plain(true)? else { unreachable!("text gives text") };
            return Ok(if name == "ar" { TokenKind::AText(text) } else { TokenKind::Text(text) });
        }
        if self.rest.starts_with('"') && name == "fr" {
            return self.fstring(true);
        }
        if (name == "af" || name == "afr") && self.rest.starts_with('"') {
            let line = self.line;
            let TokenKind::FText(parts) = self.fstring(name == "afr")? else { unreachable!("an f-string gives an f-string") };
            // The fixed text of an `af"..."` must be ascii, as in `a"..."`.
            if parts.iter().any(|part| matches!(part, FToken::Text(text) if !text.is_ascii())) {
                return Err(Error::new(line, "not-ascii", format!("the text of an `{name}\"...\"` must be ascii; a letter here is not")));
            }
            return Ok(TokenKind::AFText(parts));
        }
        if name == "a" && self.rest.starts_with('\'') {
            let TokenKind::Char(letter) = self.char_literal()? else { unreachable!("a letter gives a letter") };
            return Ok(TokenKind::AChar(letter));
        }
        if self.rest.starts_with('"') {
            // `ra"..."` and the like: the letters are right, the order is not.
            let mut letters: Vec<char> = name.chars().collect();
            letters.sort_by_key(|c| "afr".find(*c));
            let unique = letters.windows(2).all(|pair| pair[0] != pair[1]);
            if unique && name.chars().all(|c| "afr".contains(c)) {
                let right: String = letters.into_iter().collect();
                return Err(Error::syntax(self.line, format!("the prefixes of a text come in the order `a`, `f`, `r`: write `{right}\"...\"`")));
            }
            return Err(Error::syntax(self.line, format!("there is no `{name}\"...\"` text")));
        }
        // `empty?`, `parse!` and `empty?!` are names, but `a!=b` is a comparison.
        if self.rest.starts_with('?') {
            name.push_str(self.take(1));
        }
        // `sort~`: the version that gives a new value (section 5, "The mark `~`").
        if self.rest.starts_with('~') {
            name.push_str(self.take(1));
        }
        if self.rest.starts_with('!') && !self.rest.starts_with("!=") {
            name.push_str(self.take(1));
        }
        Ok(TokenKind::Name(name))
    }

    fn number(&mut self) -> Result<TokenKind> {
        let digit = |c: char| c.is_ascii_digit() || c == '_';
        // `0xff`, `0b1011` and `0o17`, as in Rust.
        let mut prefix = self.rest.chars();
        if let (Some('0'), Some(kind @ ('x' | 'b' | 'o')), Some(first)) = (prefix.next(), prefix.next(), prefix.next()) {
            let fits = |c: char, kind: char| match kind {
                'x' => c.is_ascii_hexdigit(),
                'b' => matches!(c, '0' | '1'),
                _ => matches!(c, '0'..='7'),
            };
            let mut after = prefix.clone();
            let starts = fits(first, kind) || (first == '_' && after.next().is_some_and(|c| fits(c, kind)));
            if starts {
                let mut number = self.take(2).to_string();
                number.push_str(self.take_while(|c| fits(c, kind) || c == '_'));
                // `0xffu8`: only whole number types, because `f` is a hex digit (as in Rust).
                if let Some(suffix) = self.suffix(true) {
                    number.push_str(suffix);
                    return Ok(TokenKind::Number(number));
                }
                if self.rest.starts_with(|c: char| c.is_ascii_alphanumeric()) {
                    let name = match kind { 'x' => "a hexadecimal", 'b' => "a binary", _ => "an octal" };
                    let bad = self.rest.chars().next().unwrap_or(' ');
                    return Err(Error::syntax(self.line, format!("`{bad}` is not a digit of {name} number")));
                }
                return Ok(TokenKind::Number(number));
            }
            if first.is_ascii_alphanumeric() {
                let name = match kind { 'x' => "a hexadecimal", 'b' => "a binary", _ => "an octal" };
                return Err(Error::syntax(self.line, format!("`{first}` is not a digit of {name} number")));
            }
        }
        let mut number = self.take_while(digit).to_string();
        // `1.5` is a number, but `1..5` is a range and `1.max(2)` is a call.
        let mut next = self.rest.chars();
        if next.next() == Some('.') && next.next().is_some_and(|c| c.is_ascii_digit()) {
            number.push_str(self.take(1));
            number.push_str(self.take_while(digit));
        }
        // `1e9`, `1.5e3` and `1e-3`: the `e` belongs to the number only when a digit follows it.
        let mut next = self.rest.chars();
        if let Some('e' | 'E') = next.next() {
            let sign = next.clone().next().filter(|c| matches!(c, '+' | '-'));
            let after = if sign.is_some() { next.nth(1) } else { next.next() };
            if after.is_some_and(|c| c.is_ascii_digit()) {
                number.push_str(self.take(if sign.is_some() { 2 } else { 1 }));
                number.push_str(self.take_while(digit));
            }
        }
        // `5u8`, `2.5f32` (section 2, Literals).
        if let Some(suffix) = self.suffix(false) {
            number.push_str(suffix);
        } else if self.rest.starts_with(|c: char| c.is_ascii_alphabetic()) {
            let word: String = self.rest.chars().take_while(|c| c.is_ascii_alphanumeric()).collect();
            return Err(Error::syntax(self.line, format!("`{number}{word}`: `{word}` is not a number type, so it cannot end a number")));
        }
        Ok(TokenKind::Number(number))
    }

    /// The type at the end of a number, such as `u8` in `5u8`, taken when nothing that fits a name follows it.
    fn suffix(&mut self, whole_only: bool) -> Option<&'a str> {
        const TYPES: [&str; 14] = ["u128", "usize", "u16", "u32", "u64", "u8", "i128", "isize", "i16", "i32", "i64", "i8", "f32", "f64"];
        let found = TYPES.iter().find(|name| {
            self.rest.starts_with(**name)
                && !(whole_only && name.starts_with('f'))
                && !self.rest[name.len()..].starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_')
        })?;
        Some(self.take(found.len()))
    }

    /// Reads the letter after a `\\`, and gives the letter it stands for.
    fn escape(&mut self, unclosed: &dyn Fn() -> Error) -> Result<char> {
        let escape = self.peek().ok_or_else(unclosed)?;
        let letter = match escape {
            'n' => '\n',
            't' => '\t',
            'r' => '\r',
            '0' => '\0',
            '"' => '"',
            '\'' => '\'',
            '\\' => '\\',
            _ => {
                let message = format!("`\\{escape}` is not a known escape");
                return Err(Error::syntax(self.line, message));
            }
        };
        self.take(escape.len_utf8());
        Ok(letter)
    }

    fn text(&mut self) -> Result<TokenKind> {
        self.raw_or_plain(false)
    }

    /// `"..."` or `"""..."""`; with `raw` a `\` is only a `\` (section 10).
    fn raw_or_plain(&mut self, raw: bool) -> Result<TokenKind> {
        let start = self.line;
        let unclosed = || Error::syntax(start, "this text is never closed with `\"`");
        // `"""..."""` may hold a `"` (section 10).
        let close = if self.rest.starts_with("\"\"\"") { "\"\"\"" } else { "\"" };
        self.take(close.len());
        let mut text = String::new();
        loop {
            if self.rest.starts_with(close) {
                self.take(close.len());
                return Ok(TokenKind::Text(text));
            }
            let c = self.peek().ok_or_else(unclosed)?;
            self.take(c.len_utf8());
            match c {
                '\\' if !raw => text.push(self.escape(&unclosed)?),
                _ => text.push(c),
            }
        }
    }

    fn char_literal(&mut self) -> Result<TokenKind> {
        let start = self.line;
        let unclosed = || Error::syntax(start, "this letter is never closed with `'`");
        self.take(1);
        let c = self.peek().ok_or_else(unclosed)?;
        self.take(c.len_utf8());
        let letter = match c {
            '\'' => return Err(Error::syntax(start, "a letter needs something between the `'` marks")),
            '\\' => self.escape(&unclosed)?,
            _ => c,
        };
        if self.peek() != Some('\'') {
            return Err(unclosed());
        }
        self.take(1);
        Ok(TokenKind::Char(letter))
    }

    /// `f"text {code} text"`. The `f` is already taken.
    fn fstring(&mut self, raw: bool) -> Result<TokenKind> {
        let start = self.line;
        let unclosed = || Error::syntax(start, "this text is never closed with `\"`");
        // `f"""..."""` may hold a `"` (section 10).
        let close = if self.rest.starts_with("\"\"\"") { "\"\"\"" } else { "\"" };
        self.take(close.len());
        let mut parts = Vec::new();
        let mut text = String::new();
        loop {
            let c = self.peek().ok_or_else(unclosed)?;
            if self.rest.starts_with(close) {
                self.take(close.len());
                break;
            }
            if c == '{' && self.rest.starts_with("{{") {
                self.take(2);
                text.push('{');
            } else if c == '}' && self.rest.starts_with("}}") {
                self.take(2);
                text.push('}');
            } else if c == '}' {
                return Err(Error::syntax(self.line, "a lone `}` in f\"...\" text, write `}}`"));
            } else if c == '{' {
                if !text.is_empty() {
                    parts.push(FToken::Text(std::mem::take(&mut text)));
                }
                parts.push(self.fpart()?);
            } else if c == '\\' && !raw {
                self.take(1);
                text.push(self.escape(&unclosed)?);
            } else {
                self.take(c.len_utf8());
                text.push(c);
            }
        }
        if !text.is_empty() || parts.is_empty() {
            parts.push(FToken::Text(text));
        }
        Ok(TokenKind::FText(parts))
    }

    /// One `{code}` inside `f"..."`, starting at the `{`.
    fn fpart(&mut self) -> Result<FToken> {
        let line = self.line;
        let end = find_closing_brace(self.rest)
            .ok_or_else(|| Error::syntax(line, "this `{` in f\"...\" text is never closed with `}`"))?;
        let code = &self.rest[1..end];
        if code.trim().is_empty() {
            return Err(Error::syntax(line, "there is nothing between `{` and `}`"));
        }
        let (code, format) = match format_start(code) {
            Some(at) if debug_name(&code[..at]).is_some() => {
                return Err(Error::new(line, "bad-format", "`=` and a format cannot be used together yet; write `name={name:...}`"));
            }
            Some(at) => (&code[..at], Some(code[at + 1..].to_string())),
            None => match debug_name(code) {
                Some(name) => (name, Some(format!("={}", name.trim()))),
                None => (code, None),
            },
        };
        let inner = Lexer { rest: code, line, marks: self.marks };
        let tokens = inner.run()?;
        self.take(end + 1);
        Ok(FToken::Code(tokens, format))
    }
}

/// Finds the `}` that closes the `{` at the start. Letters and text inside are skipped.
fn find_closing_brace(rest: &str) -> Option<usize> {
    let chars: Vec<(usize, char)> = rest.char_indices().collect();
    let mut depth = 0;
    let mut i = 0;
    while i < chars.len() {
        match chars[i].1 {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    return Some(chars[i].0);
                }
            }
            '"' => {
                i += 1;
                while i < chars.len() && chars[i].1 != '"' {
                    if chars[i].1 == '\\' {
                        i += 1;
                    }
                    i += 1;
                }
            }
            '\'' => {
                // a letter such as 'z', '\n' or '}'
                let escaped = chars.get(i + 1).is_some_and(|c| c.1 == '\\');
                let closing = if escaped { i + 3 } else { i + 2 };
                if chars.get(closing).is_some_and(|c| c.1 == '\'') {
                    i = closing;
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// The code before a trailing `=`, as in `f"{score=}"`.
fn debug_name(code: &str) -> Option<&str> {
    let end = code.trim_end();
    let debug = end.ends_with('=') && !end.ends_with("==") && !end.ends_with("!=") && !end.ends_with("<=") && !end.ends_with(">=");
    if debug { Some(&end[..end.len() - 1]) } else { None }
}

/// Where the `:` of a format is, outside brackets and quotes.
fn format_start(code: &str) -> Option<usize> {
    let mut depth = 0;
    let mut quoted = None;
    let mut previous = ' ';
    for (at, c) in code.char_indices() {
        if let Some(q) = quoted {
            if c == q && previous != '\\' {
                quoted = None;
            }
        } else if c == '"' || c == '\'' {
            quoted = Some(c);
        } else if "([{".contains(c) {
            depth += 1;
        } else if ")]}".contains(c) {
            depth -= 1;
        } else if c == ':' && depth == 0 {
            return Some(at);
        }
        previous = c;
    }
    None
}

