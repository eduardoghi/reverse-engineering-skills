use std::ffi::OsStr;
use std::io;

use crate::common::escape_os;

pub type Result<T> = std::result::Result<T, Error>;

pub const NOT_ENOUGH_MEMORY: &str = "not enough memory for this installer";

#[derive(Debug)]
pub enum Error {
    /// What is wrong with the installer. Its name goes in front when this is shown.
    Installer(String),
    /// Something else that failed, with the name of the file it is about.
    Other(String),
    /// Stdout can't be written.
    Output(io::Error),
    Interrupted,
}

pub fn fail<T>(message: impl Into<String>) -> Result<T> {
    Err(Error::Installer(message.into()))
}

/// Names the file that an operation failed on.
pub fn at(path: &(impl AsRef<OsStr> + ?Sized)) -> impl Fn(io::Error) -> Error {
    move |error| {
        let path = shorten(escape_os(path.as_ref()));
        Error::Other(format!("{path}: {error}"))
    }
}

/// Cuts a text that a message shows, since the names of an installer can be long.
pub fn shorten(mut text: String) -> String {
    const LONGEST: usize = 1000;
    if let Some((end, _)) = text.char_indices().nth(LONGEST) {
        text.truncate(end);
        text.push_str("...");
    }
    text
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_long_name_is_cut() {
        assert_eq!(shorten("é".repeat(1000)), "é".repeat(1000));
        assert_eq!(shorten("é".repeat(1001)), "é".repeat(1000) + "...");
    }
}
