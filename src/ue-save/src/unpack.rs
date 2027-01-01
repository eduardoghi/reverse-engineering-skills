//! Writes the GVAS data to a file.

use std::fs;
use std::io::{self, Write};
use std::path::Path;
use std::sync::atomic::AtomicBool;

use crate::common::{escape_os, write_file};
use crate::cursor::Data;
use crate::error::{Error, Result};
use crate::interrupt;
use crate::save::Save;

const COPY: u64 = 64 << 10;

/// Set by a signal that comes while the file is written.
static INTERRUPTED: AtomicBool = AtomicBool::new(false);

pub fn unpack(save: &mut Save, file: &Path, out: &Path) -> Result<()> {
    let failed = |error: io::Error| {
        let message = format!("{}: {error}", escape_os(out.as_os_str()));
        Error::Write(io::Error::new(error.kind(), message))
    };
    let mut write = || {
        write_file(out, file, failed, |mut target| {
            let (mut pos, len) = (0, save.len());
            while pos < len {
                let size = COPY.min(len - pos);
                target
                    .write_all(save.bytes(pos, size as usize)?)
                    .map_err(failed)?;
                pos += size;
            }
            Ok(())
        })
    };
    // A pipe or a device has no old content to lose, and can wait for who takes it for long.
    if fs::metadata(out).is_ok_and(|found| !found.is_file()) {
        return write();
    }
    let (done, was_signalled) = interrupt::defer(&INTERRUPTED, write);
    done?;
    if was_signalled {
        return Err(Error::Interrupted);
    }
    Ok(())
}
