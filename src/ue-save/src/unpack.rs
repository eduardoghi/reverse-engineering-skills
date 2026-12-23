//! Writes the GVAS data to a file.

use std::fs::{self, File, OpenOptions};
use std::io::{self, Write};
use std::path::Path;

use crate::common::escape_os;
use crate::cursor::Data;
use crate::error::{Error, Result};
use crate::save::Save;

const COPY: u64 = 64 << 10;

/// The save is read as it is written out, so it can't be its own output, by any of its names.
pub fn unpack(save: &mut Save, file: &Path, out: &Path) -> Result<()> {
    let failed = |error: io::Error| {
        let message = format!("{}: {error}", escape_os(out.as_os_str()));
        Error::Write(io::Error::new(error.kind(), message))
    };
    let is_new = out.symlink_metadata().is_err();
    let mut options = OpenOptions::new();
    options.write(true).create(true).truncate(false);
    // Windows then refuses a file that is open, as the save is.
    #[cfg(windows)]
    std::os::windows::fs::OpenOptionsExt::share_mode(&mut options, 0);
    let target = options.open(out).map_err(failed)?;
    if is_same(&target, file) {
        return Err(Error::Fatal("the output is the save itself".to_owned()));
    }
    // A device, such as NUL or /dev/null, has no length to cut.
    if target.metadata().is_ok_and(|info| info.len() > 0) {
        target.set_len(0).map_err(failed)?;
    }
    let done = copy(save, target, failed);
    if done.is_err() && is_new {
        // There is nothing more to do about a file that can't be removed.
        let _ = fs::remove_file(out);
    }
    done
}

#[cfg(unix)]
fn is_same(target: &File, save: &Path) -> bool {
    use std::os::unix::fs::MetadataExt;
    let id = |info: fs::Metadata| (info.dev(), info.ino());
    target.metadata().ok().map(id) == fs::metadata(save).ok().map(id)
}

#[cfg(not(unix))]
fn is_same(_: &File, _: &Path) -> bool {
    false
}

fn copy(save: &mut Save, mut out: File, failed: impl Fn(io::Error) -> Error) -> Result<()> {
    let (mut pos, len) = (0, save.len());
    while pos < len {
        let size = COPY.min(len - pos);
        out.write_all(save.bytes(pos, size as usize)?)
            .map_err(&failed)?;
        pos += size;
    }
    Ok(())
}
