//! DIR and every folder on the way to it are held open without `FILE_SHARE_DELETE`, from the root
//! down, so none of them can be renamed, deleted or replaced by a junction while files are written.
//! A file is also held open inside DIR, which keeps it from being empty, since Windows can turn an
//! empty folder into a junction. Files are then written by the path without links that this holds.
//!
//! A file is replaced with `ReplaceFileW`, which keeps its access list, creation time and named
//! streams, but not its owner. Windows doesn't promise that it is atomic, so it always gets a
//! backup name, and the old file goes back to its name when it fails.

use std::cell::Cell;
use std::fs::{self, File, OpenOptions};
use std::io;
use std::os::windows::fs::{MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};

use winsafe::{HFILE, MoveFileEx, ReplaceFile, co};

use super::create_free;

const SHARE_READ_AND_WRITE: u32 = 0x1 | 0x2;
const FLAG_DELETE_ON_CLOSE: u32 = 0x0400_0000;
const FLAG_BACKUP_SEMANTICS: u32 = 0x0200_0000;
const FLAG_OPEN_REPARSE_POINT: u32 = 0x0020_0000;
const GENERIC_WRITE: u32 = 0x4000_0000;
const DELETE: u32 = 0x0001_0000;
const ATTRIBUTE_REPARSE_POINT: u32 = 0x400;
/// The hidden, system and not content indexed attributes, which the new file is created with.
const KEPT_ATTRIBUTES: u32 = 0x2 | 0x4 | 0x2000;

pub struct Folder {
    /// DIR without links.
    path: PathBuf,
    /// The file that keeps DIR from being empty, which goes away when it is closed.
    _guard: File,
    /// DIR and the folders above it.
    _held: Vec<File>,
}

/// The regular file that is replaced.
pub struct Old {
    /// Its volume and index.
    identity: (u32, u64),
    attributes: u32,
}

impl Folder {
    pub fn open(path: &Path, next: &Cell<u32>) -> io::Result<Self> {
        let path = fs::canonicalize(path)?;
        let mut on_the_way: Vec<_> = path.ancestors().collect();
        on_the_way.reverse();
        // Each one is looked at once the one above can't change.
        let held = on_the_way
            .into_iter()
            .map(hold)
            .collect::<io::Result<_>>()?;
        let (_, guard) = create_free(next, "lock", |name| {
            OpenOptions::new()
                .write(true)
                .create_new(true)
                .access_mode(GENERIC_WRITE | DELETE)
                .share_mode(0)
                .custom_flags(FLAG_DELETE_ON_CLOSE)
                .open(path.join(name))
        })?;
        Ok(Self {
            path,
            _guard: guard,
            _held: held,
        })
    }

    /// The folder that is written to is held, so its path still leads to it.
    pub fn check_place(&self, _: &Path) -> io::Result<()> {
        Ok(())
    }

    pub fn existing(&self, name: &str, _: &Path) -> io::Result<Option<Old>> {
        let path = self.path.join(name);
        let found = match fs::symlink_metadata(&path) {
            Ok(found) => found,
            Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(error) => return Err(error),
        };
        check_is_file(&found)?;
        // A reparse point that isn't a link is a file like any other when it can be followed, as
        // one of OneDrive. A socket or an app alias can't.
        if found.file_attributes() & ATTRIBUTE_REPARSE_POINT != 0 {
            check_is_file(&fs::metadata(&path)?)?;
        }
        // Without sharing, Windows refuses a file that is open, as the input is, and as a program
        // that runs.
        let file = OpenOptions::new()
            .write(true)
            .share_mode(0)
            .custom_flags(FLAG_OPEN_REPARSE_POINT)
            .open(&path)?;
        let found = file.metadata()?;
        check_is_file(&found)?;
        drop(file);
        Ok(Some(Old {
            identity: identity(&path)?,
            attributes: found.file_attributes() & KEPT_ATTRIBUTES,
        }))
    }

    pub fn create(&self, name: &str, old: Option<&Old>) -> io::Result<File> {
        let mut options = OpenOptions::new();
        options.write(true).create_new(true).share_mode(0);
        let attributes = old.map_or(0, |old| old.attributes);
        if attributes != 0 {
            options.attributes(attributes);
        }
        options.open(self.path.join(name))
    }

    pub fn commit(
        &self,
        file: File,
        temporary: &str,
        name: &str,
        old: Option<Old>,
        next: &Cell<u32>,
    ) -> io::Result<()> {
        drop(file);
        let Some(old) = old else {
            return self.place_new(temporary, name);
        };
        let path = self.path.join(name);
        let is_unchanged = match fs::symlink_metadata(&path) {
            Ok(now) => now.is_file() && identity(&path)? == old.identity,
            Err(error) if error.kind() == io::ErrorKind::NotFound => false,
            Err(error) => return Err(error),
        };
        if !is_unchanged {
            return Err(io::Error::other(
                "the file that was there changed while the new one was written",
            ));
        }
        self.replace(temporary, name, next)
    }

    fn place_new(&self, temporary: &str, name: &str) -> io::Result<()> {
        let (from, to) = (self.path.join(temporary), self.path.join(name));
        let (from, to) = (text(&from)?, text(&to)?);
        // Without the flag that replaces, a name that is taken is refused.
        MoveFileEx(from, Some(to), co::MOVEFILE::default()).map_err(|error| {
            if error == co::ERROR::ALREADY_EXISTS || error == co::ERROR::FILE_EXISTS {
                io::Error::other("a file appeared under this name while the new one was written")
            } else {
                system_error(error)
            }
        })
    }

    fn replace(&self, temporary: &str, name: &str, next: &Cell<u32>) -> io::Result<()> {
        // `ReplaceFileW` would take over a backup that exists, so its name has to be free.
        let (backup, ()) = create_free(next, "bak", |backup| {
            match fs::symlink_metadata(self.path.join(backup)) {
                Ok(_) => Err(io::ErrorKind::AlreadyExists.into()),
                Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(()),
                Err(error) => Err(error),
            }
        })?;
        let (from, to, aside) = (
            self.path.join(temporary),
            self.path.join(name),
            self.path.join(&backup),
        );
        let flags = co::REPLACEFILE::default();
        match ReplaceFile(text(&to)?, text(&from)?, Some(text(&aside)?), flags) {
            Ok(()) => fs::remove_file(&aside).map_err(|error| {
                let message = format!(
                    "the new file is in place, but the old one stays as {backup}, since it can't \
                     be removed: {error}"
                );
                io::Error::new(error.kind(), message)
            }),
            Err(error) => {
                let failed = system_error(error);
                // One of the failures leaves the old file under the backup name.
                let is_gone = fs::symlink_metadata(&to)
                    .is_err_and(|error| error.kind() == io::ErrorKind::NotFound);
                if is_gone && fs::rename(&aside, &to).is_err() {
                    let message = format!("{failed}. The old file is now {backup}");
                    return Err(io::Error::new(failed.kind(), message));
                }
                Err(failed)
            }
        }
    }

    pub fn remove(&self, name: &str) -> io::Result<()> {
        fs::remove_file(self.path.join(name))
    }
}

/// Holds a folder open. While it is, nobody can rename or delete it.
fn hold(path: &Path) -> io::Result<File> {
    let mut options = OpenOptions::new();
    options
        .share_mode(SHARE_READ_AND_WRITE)
        .custom_flags(FLAG_BACKUP_SEMANTICS | FLAG_OPEN_REPARSE_POINT);
    // Windows only keeps others away from what is opened to be read or written. Someone who can't
    // list a folder above DIR still holds it, and then what is held below it keeps it in place.
    let file = options
        .clone()
        .read(true)
        .open(path)
        .or_else(|_| options.access_mode(0).open(path))?;
    if !file.metadata()?.is_dir() {
        return Err(io::Error::other(
            "a folder on the way to DIR became a link or a file",
        ));
    }
    Ok(file)
}

fn check_is_file(found: &fs::Metadata) -> io::Result<()> {
    let kind = if found.is_symlink() {
        "a link or a junction"
    } else if found.is_dir() {
        "a folder"
    } else if found.is_file() {
        return Ok(());
    } else {
        "not a regular file"
    };
    let message = format!("this is {kind}, which extract doesn't replace");
    Err(io::Error::other(message))
}

/// The volume and the index of a file, without following a link.
fn identity(path: &Path) -> io::Result<(u32, u64)> {
    let share = co::FILE_SHARE::READ | co::FILE_SHARE::WRITE | co::FILE_SHARE::DELETE;
    let (file, _) = HFILE::CreateFile(
        text(path)?,
        co::GENERIC::default(),
        Some(share),
        None,
        co::DISPOSITION::OPEN_EXISTING,
        co::FILE_ATTRIBUTE::NORMAL,
        Some(co::FILE_FLAG::OPEN_REPARSE_POINT | co::FILE_FLAG::BACKUP_SEMANTICS),
        None,
        None,
    )
    .map_err(system_error)?;
    let found = file.GetFileInformationByHandle().map_err(system_error)?;
    Ok((found.dwVolumeSerialNumber, found.nFileIndex()))
}

/// The calls of `winsafe` take a path as text.
fn text(path: &Path) -> io::Result<&str> {
    path.to_str()
        .ok_or_else(|| io::Error::other("the path isn't valid Unicode, so it can't be replaced"))
}

fn system_error(error: co::ERROR) -> io::Error {
    io::Error::from_raw_os_error(error.raw() as i32)
}
