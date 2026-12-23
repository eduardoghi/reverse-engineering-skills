//! Runs functions of a Windows PE file in the Unicorn emulator, outside the program.

#![deny(unsafe_code, unsafe_op_in_unsafe_fn)]

pub mod cli;
mod diff;
mod emu;
mod explain;
mod fixes;
mod image;
pub mod libc;
mod live;
mod native;
mod pages;
pub mod process;
mod run;
pub mod serve;
mod startup;
mod win32;

pub use diff::{CodeChange, Compared, Jump};
pub use emu::{Emu, HEAP, Limits, Options, Target};
pub use image::{Image, Import, Tls};
pub use live::{CodeFrom, Source};
pub use run::{Arg, Call, Conv, Ret, Returned, Trouble};

use std::fmt;
use std::io;

#[derive(Debug)]
pub enum Error {
    /// The request or the file can't be used. The emulator stays as it was.
    Refused(String),
    /// The emulated code stopped. The text says where and what it needed.
    Fault(String),
    /// The input or the output of the program itself failed.
    Io(io::Error),
}

pub type Result<T> = std::result::Result<T, Error>;

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Self::Refused(text) | Self::Fault(text) => f.write_str(text),
            Self::Io(e) => e.fmt(f),
        }
    }
}

impl std::error::Error for Error {}

impl From<io::Error> for Error {
    fn from(e: io::Error) -> Self {
        Self::Io(e)
    }
}
