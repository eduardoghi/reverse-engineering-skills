//! The calls of Windows that `extract` needs to replace a file without showing it to more people
//! than the old one did, behind functions that are safe to call.
//!
//! This is a crate of its own because the tool forbids `unsafe`. Only `system` calls Windows, and
//! what it gives and takes is read and written by `descriptor` and `streams`, which are safe code. `accounts` is
//! only for the tests.
//!
//! `Security` doesn't have the audit entries, which take a privilege to read, nor the process trust
//! label and the access filters, which are other entries of the same list. It tells whether there can
//! be any, and whoever compares two of them doesn't see a difference in those.
//!
//! On another system there is nothing here but the tests of `descriptor` and `streams`.

#[cfg(any(windows, test))]
#[forbid(unsafe_code)]
mod descriptor;
#[cfg(any(windows, test))]
#[forbid(unsafe_code)]
mod streams;
#[cfg(windows)]
#[allow(unsafe_code)]
mod system;

#[cfg(all(windows, feature = "accounts"))]
#[allow(unsafe_code)]
pub mod accounts;

#[cfg(windows)]
pub use descriptor::Security;
#[cfg(windows)]
pub use streams::Stream;
#[cfg(windows)]
pub use system::{
    Identity, Over, compress, create_new, discard, give_access, has_no_security, identity,
    is_not_supported, is_on_fat, is_on_udf, rename, security, set_attributes, streams,
    tells_of_hidden_entries,
};
