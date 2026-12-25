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

    /// Valid C*, but this version of the compiler cannot handle it.
    pub fn not_supported(line: usize, what: &str) -> Self {
        Error::new(line, "not-supported", format!("{what} not supported yet"))
    }
}

pub type Result<T> = std::result::Result<T, Error>;
