/// A mistake in the user's C* program.
#[derive(Debug, Clone)]
pub struct Error {
    pub line: usize,
    pub code: &'static str,
    pub message: String,
}

impl Error {
    pub fn new(line: usize, code: &'static str, message: impl Into<String>) -> Self {
        Error { line, code, message: message.into() }
    }

    pub fn syntax(line: usize, message: impl Into<String>) -> Self {
        Error::new(line, "syntax", message)
    }

    /// An error that only follows from an earlier one. It is never shown (step 3b).
    pub fn poisoned(line: usize) -> Self {
        Error::new(line, "poisoned", "")
    }

    /// A place that no program should reach: an earlier check says something better. `what` tells which place it was. It is shown as
    /// a mistake of the compiler, never of the program, and only when there is no other error (`report` in `main.rs`).
    pub fn bug(line: usize, what: &str) -> Self {
        Error::new(line, "bug", what)
    }

    /// Valid C*, but this version of the compiler cannot handle it.
    pub fn not_supported(line: usize, what: &str) -> Self {
        Error::new(line, "not-supported", format!("{what} not supported yet"))
    }
}

pub type Result<T> = std::result::Result<T, Error>;
