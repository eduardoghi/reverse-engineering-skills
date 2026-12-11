#![forbid(unsafe_code)]

mod address;
mod file_map;
mod image;
mod limits;
mod resources;
mod strings;
mod symbols;
mod unicode_printable;

pub use address::{FileOffset, Rva, Va};
pub use image::{AddressRegion, ImageBytes, PeKind, PeView, Section};
pub use limits::{Budget, Counters, Limits};
pub use resources::{ResourceEntry, Resources};
pub use strings::{StringReport, analyze as string_analysis};
pub use symbols::{
    BaseRelocation, ExportName, ExportTable, ExportTarget, Forwarder, ForwarderTarget, Highlow,
    HighlowEntries, Import, ImportTable, ImportTarget, Relocations, TableIssue, TableState,
    TableStatus,
};

use std::fmt;
use std::io;

#[derive(Debug)]
pub enum Error {
    Io(io::Error),
    NotRegularFile,
    FileChanged,
    Allocation,
    Limit(&'static str),
    Overflow(&'static str),
    Malformed(&'static str),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(err) => err.fmt(f),
            Self::NotRegularFile => f.write_str("expected a regular file"),
            Self::FileChanged => f.write_str("file length changed while reading"),
            Self::Allocation => f.write_str("could not allocate analysis memory"),
            Self::Limit(resource) => write!(f, "{resource} limit exceeded"),
            Self::Overflow(where_) => write!(f, "PE arithmetic overflow ({where_})"),
            Self::Malformed(reason) => write!(f, "invalid PE ({reason})"),
        }
    }
}

impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Io(err) => Some(err),
            _ => None,
        }
    }
}

impl From<io::Error> for Error {
    fn from(err: io::Error) -> Self {
        Self::Io(err)
    }
}

pub type Result<T> = std::result::Result<T, Error>;
