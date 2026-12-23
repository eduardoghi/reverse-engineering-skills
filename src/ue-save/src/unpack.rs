//! Writes the GVAS data to a file.

use std::io::{self, Write};
use std::path::Path;

use crate::common::{escape_os, write_file};
use crate::cursor::Data;
use crate::error::{Error, Result};
use crate::save::Save;

const COPY: u64 = 64 << 10;

pub fn unpack(save: &mut Save, file: &Path, out: &Path) -> Result<()> {
    let failed = |error: io::Error| {
        let message = format!("{}: {error}", escape_os(out.as_os_str()));
        Error::Write(io::Error::new(error.kind(), message))
    };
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
}
