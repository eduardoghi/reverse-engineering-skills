//! Writes the files of `extract`, each one under its name only when it is complete.
//!
//! A file is written apart, under a temporary name beside its destination or without a name, and
//! gets its name when it is complete, so a failure leaves the file that was there as it was. Only a
//! new name or a regular file is written.
//! A link, a junction, a pipe or a folder in its place is refused. `Folder` holds DIR open, and
//! what that protects against differs between the systems, as `unix.rs` and `windows.rs` say.

use std::cell::Cell;
use std::fs::File;
use std::io;
#[cfg(target_os = "linux")]
use std::io::Seek;
use std::path::Path;

#[cfg(any(target_os = "linux", target_vendor = "apple"))]
mod mount;
#[cfg(unix)]
mod unix;
#[cfg(unix)]
use unix as system;
#[cfg(windows)]
mod windows;
#[cfg(windows)]
use windows as system;

/// How many names are tried for one temporary file.
const TRIES: u32 = 100;

/// How many of them Windows can deny before that is taken as the answer of the folder.
#[cfg(windows)]
const DENIED_TRIES: u32 = 3;

/// The folder that `extract` writes to.
pub struct Folder {
    system: system::Folder,
    next: Cell<u32>,
}

impl Folder {
    /// Opens DIR, which exists and can be a link.
    pub fn open(path: &Path) -> io::Result<Self> {
        let next = Cell::new(0);
        let system = system::Folder::open(path, &next)?;
        Ok(Self { system, next })
    }

    /// Writes what `fill` puts in a file under `name`, which is one component. `input` is still
    /// read, so it isn't replaced, by any of its names. `failed` turns an error into the one of the
    /// tool.
    pub fn publish<E>(
        &self,
        name: &str,
        input: &Path,
        failed: impl Fn(io::Error) -> E,
        fill: impl FnOnce(&File) -> Result<(), E>,
    ) -> Result<(), E> {
        let old = self.system.existing(name, input).map_err(&failed)?;
        #[cfg(target_os = "linux")]
        if old.is_none()
            && let Some(unnamed) = self.system.create_unnamed()
        {
            fill(&unnamed)?;
            let is_named = self.system.name_unnamed(&unnamed, name);
            if !is_named.map_err(&failed)? {
                // It is copied into a file that has a name from the start.
                self.publish_named(name, None, &failed, |mut new| {
                    let mut unnamed = &unnamed;
                    let copied = unnamed.rewind();
                    let copied = copied.and_then(|()| io::copy(&mut unnamed, &mut new));
                    copied.map(drop).map_err(&failed)
                })?;
            }
            return Ok(());
        }
        self.publish_named(name, old, failed, fill)
    }

    /// Writes a file under a temporary name, and then gives it its name.
    fn publish_named<E>(
        &self,
        name: &str,
        old: Option<system::Old>,
        failed: impl Fn(io::Error) -> E,
        fill: impl FnOnce(&File) -> Result<(), E>,
    ) -> Result<(), E> {
        let created = create_free(&self.next, "part", |temporary| {
            self.system.create(temporary, old.as_ref())
        });
        #[cfg(windows)]
        let created = created.map_err(|error| system::not_created(error, old.is_some()));
        let (temporary, (file, made)) = created.map_err(&failed)?;
        let mut temporary = Temporary {
            folder: &self.system,
            name: temporary,
            made,
            is_placed: false,
        };
        // Moved after `temporary`, so that it is closed before its name is removed.
        let file = file;
        fill(&file)?;
        let placed = self.system.commit(file, &temporary.name, name, old);
        let placed = placed.map_err(&failed)?;
        temporary.is_placed = true;
        placed.map_err(&failed)
    }

    /// Fails when DIR no longer leads to the folder that was written to.
    pub fn check_place(&self, path: &Path) -> io::Result<()> {
        self.system.check_place(path)
    }
}

/// A file that this created, which is removed unless it gets the name of its destination.
struct Temporary<'a> {
    folder: &'a system::Folder,
    name: String,
    made: system::Made,
    is_placed: bool,
}

impl Drop for Temporary<'_> {
    fn drop(&mut self) {
        if !self.is_placed {
            // There is nothing more to do about a file that can't be removed.
            let _ = self.folder.remove(&self.name, &self.made);
        }
    }
}

/// A name of this process. The names of the entries never start with a dot, so none of them is one.
fn temporary_name(number: u32, kind: &str) -> String {
    format!(".hsp-unpack-{}-{number}.{kind}", std::process::id())
}

/// Calls `create` with one name after another until one is free. `create` must fail on a name that
/// is taken.
fn create_free<T>(
    next: &Cell<u32>,
    kind: &str,
    create: impl Fn(&str) -> io::Result<T>,
) -> io::Result<(String, T)> {
    #[cfg(windows)]
    let mut denied = 0;
    for _ in 0..TRIES {
        let number = next.get();
        next.set(number.wrapping_add(1));
        let name = temporary_name(number, kind);
        match create(&name) {
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
            // The name can be of a file that was removed and is still open somewhere.
            #[cfg(windows)]
            Err(error) if system::is_denied(&error) && denied + 1 < DENIED_TRIES => denied += 1,
            done => return done.map(|file| (name, file)),
        }
    }
    Err(io::Error::other(
        "every name tried for the temporary file is taken",
    ))
}

/// The destination isn't what it was when the file began to be written.
fn changed() -> io::Error {
    io::Error::other("the output changed while it was written, so nothing was replaced")
}

/// The failure of a piece of the old file that the new one can't have.
fn not_kept(what: &str, error: io::Error) -> io::Error {
    let message =
        format!("a new file can't keep the {what} of the old one ({error}), so the old one stays");
    io::Error::new(error.kind(), message)
}
