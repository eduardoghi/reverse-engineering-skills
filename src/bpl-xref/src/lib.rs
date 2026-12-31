// The counting allocator of the unit tests is the only unsafe code, and it
// is not compiled outside them.
#![cfg_attr(not(test), forbid(unsafe_code))]
#![cfg_attr(test, deny(unsafe_code))]

pub mod abi;
mod address;
pub mod analysis;
pub mod callers;
mod calls;
pub mod case;
pub mod cfg;
pub mod claim;
pub mod classes;
pub mod code_index;
mod commands;
pub mod dataflow;
pub mod denial;
mod dfm;
mod events;
mod file_map;
pub mod fingerprint;
mod hash_bytes;
mod image;
pub mod images;
pub mod interfaces;
mod limits;
mod listed;
pub mod locate;
pub mod methods;
pub mod program;
mod resources;
mod rtti;
mod semantics;
mod sha256;
pub mod sites;
pub mod slots;
mod sorting;
mod strings;
mod symbols;
#[cfg(test)]
mod test_alloc;

#[cfg(test)]
#[path = "../tests/support/class_images.rs"]
mod class_images;

// Comparisons and looks of the searches in the tables of an image, counted
// apart from what their callers charge, so that the tests compare both.
#[cfg(test)]
thread_local! {
    pub(crate) static LOOKED: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[inline]
pub(crate) fn look() {
    #[cfg(test)]
    LOOKED.with(|looked| looked.set(looked.get() + 1));
}
pub mod types;
mod unicode_printable;
pub mod values;
pub mod vcall;
pub mod x86;
mod xref;

pub use address::{FileOffset, Rva, Va};
pub use calls::{
    CallsError, CallsOptions, CallsReport, HexInt, StoppedScan, parse_hex_address, parse_hex_int,
    run_calls as calls_command,
};
pub use code_index::{
    CandidateCounts, CodeIndex, ExportFunction, FunctionStart, IndexState, ScanCounts,
    StartEvidence, StateCounts, boundary,
};
pub use commands::{
    CommandError, CommandReport, DfmCommandError, DfmOptions, DfmReport, EnumCommandError,
    EnumReport, FileTables, FlagsReport, ReferenceSummary, TableSummary, VmtCommandError,
    VmtOptions, VmtReport, run_dfm as dfm_command, run_enum as enum_command,
    run_flags as flags_command, run_str as str_command, run_vmt as vmt_command,
};
pub use events::{DfmEvent, EventReport};
pub use image::{AddressRegion, CodeClass, ImageBytes, ImageId, PeKind, PeView, Section};
pub use limits::{Budget, Counters, Limits};
pub use resources::{ResourceEntry, Resources};
pub use rtti::{
    CandidateSource, ClassEntry, ClassIndex, EnumScan, EnumValues, EnumeratedType, InterfaceEntry,
    MethodTarget, Parent, PublishedField, PublishedMethod, VmtLayout, enumerated_types,
    method_target,
};
pub use strings::{StringReport, analyze as string_analysis};
pub use symbols::{
    BaseRelocation, ExportKind, ExportName, ExportTable, ExportTarget, Forwarder, ForwarderTarget,
    Highlow, HighlowEntries, Import, ImportSlot, ImportTable, ImportTarget, Patched, Relocations,
    TableIssue, TableState, TableStatus, classify_export_name,
};
pub use xref::{ReferenceIndex, ReferenceSource};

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

impl Error {
    /// Whether a quota or a limit ended the work, so a larger one or a smaller
    /// question may have the answer. The other errors are of the file.
    pub fn is_limit(&self) -> bool {
        matches!(self, Self::Limit(_) | Self::Allocation)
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
