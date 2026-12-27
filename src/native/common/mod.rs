//! What every compiled tool of this repository does the same way. How it reads its file and writes another, how it tells the
//! user about a problem, how it ends when its output can't be written, which characters of an untrusted text reach a terminal,
//! and how a listing writes numbers and quoted text.
//!
//! Each crate includes this folder with `#[path]`, because a path dependency would put the directory of the build into the
//! executable. Text that a tool reads from a file has escapes that are part of the output of that tool, so they stay in the
//! tool and only `is_printable` and `quote` are shared.
#![forbid(unsafe_code)]
// Not every tool uses all of it.
#![allow(dead_code, unused_imports)]

mod failure;
mod input;
mod output;
mod printable;
mod repr;
mod text;

pub use failure::{complain, message_lost, output_failed, usage_error};
pub use input::{read_file, read_open};
pub use output::{is_device, stdout, write_file};
pub use repr::{float, quote};
pub use text::{escape, escape_os, is_printable, push_escaped};
