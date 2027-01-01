use std::io;

pub type Result<T> = std::result::Result<T, Error>;

#[derive(Debug)]
pub enum Error {
    /// The data breaks the format. Inside a value this becomes a note in the listing.
    Malformed(String),
    /// Ends the run wherever it happens.
    Fatal(String),
    /// The output can't be written.
    Write(io::Error),
    /// A signal came while a file was written.
    Interrupted,
}

/// None where the data breaks the format, for what is read only to see whether it is there.
pub fn tried<T>(result: Result<T>) -> Result<Option<T>> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(Error::Malformed(_)) => Ok(None),
        Err(error) => Err(error),
    }
}

macro_rules! malformed {
    ($($arg:tt)*) => { $crate::error::Error::Malformed(format!($($arg)*)) };
}
pub(crate) use malformed;
