//! The calls of Windows that `extract` needs to replace a file without showing it to more people
//! than the old one did, behind functions that are safe to call.
//!
//! This is a crate of its own because the tool forbids `unsafe`. Only `system` calls Windows, and
//! what it gives and takes is read and written by `descriptor`, which is safe code. `accounts` is
//! only for the tests.
//!
//! `Security` doesn't have the audit entries, which take a privilege to read, nor the process trust
//! label and the access filters, which are other entries of the same list. Whoever compares two of
//! them doesn't see a difference in those. On another system there is nothing here but the tests of `descriptor`.

#[cfg(any(windows, test))]
#[forbid(unsafe_code)]
mod descriptor;
#[cfg(windows)]
#[allow(unsafe_code)]
mod system;

#[cfg(all(windows, feature = "accounts"))]
#[allow(unsafe_code)]
pub mod accounts;

#[cfg(windows)]
pub use descriptor::Security;
#[cfg(windows)]
pub use system::{Identity, create_new, give_access, identity, move_new, replace, security};
