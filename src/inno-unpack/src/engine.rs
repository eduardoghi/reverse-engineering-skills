//! The setup engine, which is the program that actually runs, and the command `engine`.

use std::ffi::OsStr;

use sha2::{Digest, Sha256};

use crate::block;
use crate::cursor::{u16_at, u32_at};
use crate::error::{Result, fail};
use crate::filter;
use crate::output::{Output, hex};
use crate::setup::Setup;

const IMAGE_FILE_MACHINE_AMD64: u16 = 0x8664;

fn read(setup: &Setup) -> Result<Vec<u8>> {
    let position = setup.table.engine_offset;
    let (mut engine, _) = block::read(&setup.source, position, setup.format, None)?;
    // The whole file goes through the filter at once, unlike the pieces of a data file.
    filter::undo(&mut engine, 0);
    Ok(engine)
}

/// Whether the engine is an x64 program, or None when it can't be read.
pub fn is_64bit(setup: &Setup) -> Option<bool> {
    let engine = read(setup).ok()?;
    let pe = engine.get(u32_at(&engine, 0x3C).ok()? as usize..)?;
    let is_program = engine.starts_with(b"MZ") && pe.starts_with(b"PE\0\0");
    let machine = u16_at(pe, 4).ok().filter(|_| is_program)?;
    Some(machine == IMAGE_FILE_MACHINE_AMD64)
}

pub fn engine(setup: &Setup, target: &OsStr, out: &mut Output) -> Result<()> {
    let engine = read(setup)?;
    let (size, expected) = (engine.len(), setup.table.engine_size as usize);
    let matches = setup.format.checksum.of(&engine) == setup.table.engine_check;
    out.line(&format!("size\t{size} of {expected} expected"))?;
    out.line(&format!("sha256\t{}", hex(&Sha256::digest(&engine))))?;
    out.line(if matches {
        "checksum\tmatches"
    } else {
        "checksum\tdiffers"
    })?;
    if !matches || size != expected {
        return fail(
            "the engine doesn't match the checksum in the offset table, nothing was written",
        );
    }
    setup.source.write(target, &engine)
}
