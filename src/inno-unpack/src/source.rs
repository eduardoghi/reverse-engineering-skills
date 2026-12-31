//! The installer, read by position. A mapping would end the process if the file shrank meanwhile.

use std::ffi::OsStr;
use std::fs::{self, File};
use std::io::{self, Write};
use std::path::{Path, PathBuf};

use crate::common::write_file;
use crate::error::{Error, Result, at, fail};

pub struct Source {
    path: PathBuf,
    file: File,
    pub len: u64,
}

fn unreadable(error: io::Error) -> Error {
    Error::Installer(error.to_string())
}

impl Source {
    pub fn open(path: &OsStr) -> Result<Self> {
        // Opening a pipe would block, so its kind is checked first.
        if !fs::metadata(path).map_err(unreadable)?.is_file() {
            return fail("not a regular file");
        }
        let file = File::open(path).map_err(unreadable)?;
        let len = file.metadata().map_err(unreadable)?.len();
        if len == 0 {
            return fail("empty file");
        }
        let path = path.into();
        Ok(Source { path, file, len })
    }

    /// Fills the start of the buffer and returns how much of it lies inside the file.
    pub fn read_at(&self, pos: u64, buffer: &mut [u8]) -> io::Result<usize> {
        let left = usize::try_from(self.len.saturating_sub(pos)).unwrap_or(usize::MAX);
        let size = buffer.len().min(left);
        let mut done = 0;
        while let Some(rest) = buffer.get_mut(done..size).filter(|rest| !rest.is_empty()) {
            match read_some(&self.file, rest, pos + done as u64) {
                Ok(0) => {
                    let message = "the file shrank while it was being read";
                    return Err(io::Error::other(message));
                }
                Ok(read) => done += read,
                Err(error) if error.kind() == io::ErrorKind::Interrupted => {}
                Err(error) => return Err(error),
            }
        }
        Ok(size)
    }

    /// Reads up to `size` bytes, less when the file ends first.
    pub fn bytes(&self, pos: u64, size: usize) -> Result<Vec<u8>> {
        let mut raw = vec![0; size];
        let read = self.read_at(pos, &mut raw).map_err(unreadable)?;
        raw.truncate(read);
        Ok(raw)
    }

    /// Writes a file with this content, unless it is the installer itself, by any of its names.
    pub fn write(&self, target: &OsStr, data: &[u8]) -> Result<()> {
        write_file(Path::new(target), &self.path, at(target), |mut file| {
            file.write_all(data).map_err(at(target))
        })
    }
}

#[cfg(unix)]
fn read_some(file: &File, buffer: &mut [u8], pos: u64) -> io::Result<usize> {
    std::os::unix::fs::FileExt::read_at(file, buffer, pos)
}

#[cfg(windows)]
fn read_some(file: &File, buffer: &mut [u8], pos: u64) -> io::Result<usize> {
    std::os::windows::fs::FileExt::seek_read(file, buffer, pos)
}

/// A file with this content that is deleted right away, to test what reads one.
#[cfg(test)]
pub fn with_file<T>(data: &[u8], test: impl FnOnce(&Source) -> T) -> T {
    use std::sync::atomic::{AtomicU32, Ordering};
    static NUMBER: AtomicU32 = AtomicU32::new(0);
    let number = NUMBER.fetch_add(1, Ordering::Relaxed);
    let name = format!("inno-unpack-{}-{number}", std::process::id());
    let path = std::env::temp_dir().join(name);
    fs::write(&path, data).unwrap();
    let source = Source::open(path.as_os_str()).unwrap();
    let result = test(&source);
    fs::remove_file(&path).unwrap();
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_regular_file_is_opened() {
        let folder = std::env::temp_dir();
        let error = Source::open(folder.as_os_str()).err();
        assert!(matches!(error, Some(Error::Installer(text)) if text == "not a regular file"));
    }

    #[test]
    fn a_file_shorter_than_it_was_is_an_error() {
        with_file(b"abcdef", |source| {
            assert_eq!(source.bytes(4, 10).unwrap(), b"ef");
            assert_eq!(source.bytes(u64::MAX, 10).unwrap(), b"");
            let file = source.file.try_clone().unwrap();
            let before = Source {
                path: PathBuf::new(),
                file,
                len: 7,
            };
            assert_eq!(before.bytes(4, 2).unwrap(), b"ef");
            assert!(before.bytes(4, 10).is_err());
        });
    }

    #[test]
    fn the_installer_is_not_written_over() {
        with_file(b"abc", |source| {
            assert!(source.write(source.path.as_os_str(), b"x").is_err());
            assert_eq!(source.bytes(0, 10).unwrap(), b"abc");
        });
    }
}
