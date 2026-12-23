//! What ends a command early.

use std::io;
use std::path::Path;

use crate::common::escape_os;

pub type Result<T, E = Failure> = std::result::Result<T, E>;

/// What a shell reports for a program that SIGINT ends.
pub const INTERRUPTED_CODE: u8 = 130;

#[derive(Debug)]
pub enum Failure {
    /// The input can't be read, or is refused.
    File(String),
    /// The output can't be written.
    Output(io::Error),
    Interrupted,
}

impl From<String> for Failure {
    fn from(message: String) -> Self {
        Self::File(message)
    }
}

impl From<&str> for Failure {
    fn from(message: &str) -> Self {
        Self::File(message.to_owned())
    }
}

/// The failure of a file that can't be written.
pub fn not_written(path: &Path) -> impl Fn(io::Error) -> Failure + Copy {
    move |error| {
        let message = format!("{}: {error}", escape_os(path.as_os_str()));
        Failure::Output(io::Error::new(error.kind(), message))
    }
}
