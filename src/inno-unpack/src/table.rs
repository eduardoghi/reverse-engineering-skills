//! The offset table, which says where the parts of the installer are.

use memchr::memmem;

use crate::TOOL;
use crate::common::complain;
use crate::crypto::Checksum;
use crate::cursor::{u32_at, u64_at};
use crate::error::{Result, fail};
use crate::pe::{self, Place};
use crate::source::Source;

pub const TABLE_ID: &[u8; 12] = b"rDlPtS\xcd\xe6\xd7\x7b\x0b\x2a";
pub const SETUP_ID: &[u8] = b"Inno Setup Setup Data (";
const TABLE_MAX: usize = 64;
const WINDOW: usize = 1 << 20;

#[derive(Clone, Copy)]
pub struct Table {
    pub pos: u64,
    size: usize,
    /// Size of the installer, without what comes after it, such as a signature.
    pub total_size: u64,
    pub setup_offset: u64,
    /// Zero when the data is in setup-1.bin.
    pub data_offset: u64,
    /// The program that runs the installation, which the compiler puts last.
    pub engine_offset: u64,
    pub engine_size: u32,
    pub engine_check: u32,
    /// The checksum that matches, if any does.
    pub checksum: Option<Checksum>,
}

/// Reads a table of either version, or returns None for one of another size or version.
fn parse(raw: &[u8], pos: u64) -> Option<Table> {
    let short = |at| u32_at(raw, at).ok();
    let long = |at| u64_at(raw, at).ok();
    let mut table = match short(12)? {
        1 => Table {
            pos,
            size: 44,
            total_size: short(16)?.into(),
            engine_offset: short(20)?.into(),
            engine_size: short(24)?,
            engine_check: short(28)?,
            setup_offset: short(32)?.into(),
            data_offset: short(36)?.into(),
            checksum: None,
        },
        2 => Table {
            pos,
            size: 64,
            total_size: long(16)?,
            engine_offset: long(24)?,
            engine_size: short(32)?,
            engine_check: short(36)?,
            setup_offset: long(40)?,
            data_offset: long(48)?,
            checksum: None,
        },
        _ => return None,
    };
    let (covered, stored) = raw.get(..table.size)?.split_last_chunk()?;
    table.checksum = [Checksum::Crc32, Checksum::Xxh32]
        .into_iter()
        .find(|each| each.of(covered) == u32::from_le_bytes(*stored));
    Some(table)
}

/// Visits every table that carries the ID, which is also a constant in old loaders.
pub fn search(source: &Source, mut visit: impl FnMut(Table) -> Result<()>) -> Result<()> {
    let finder = memmem::Finder::new(TABLE_ID);
    for start in (0..source.len).step_by(WINDOW) {
        // A table may cross into the next window.
        let window = source.bytes(start, WINDOW + TABLE_MAX - 1)?;
        for hit in finder.find_iter(&window).take_while(|hit| *hit < WINDOW) {
            let raw = window.get(hit..).unwrap_or_default();
            if let Some(table) = parse(raw, start + hit as u64) {
                visit(table)?;
            }
        }
    }
    Ok(())
}

/// Finds the offset table that the loader uses, with the checksum that matches it. The loader checks the size, version and
/// checksum of resource 11111, but not its ID. A table anywhere else means nothing to Windows, so only a file without PE
/// headers is searched for one.
pub fn find(source: &Source) -> Result<(Table, Checksum)> {
    let mut valid = None;
    let mut modified = None;
    let mut look = |table: Table| -> Result<()> {
        if let Some(checksum) = table.checksum {
            valid.get_or_insert((table, checksum));
        } else if source.bytes(table.setup_offset, SETUP_ID.len())? == SETUP_ID {
            modified = Some(table.pos);
        }
        Ok(())
    };
    let place = pe::offset_table(source)?;
    let problem = if let Place::At { pos, size } = place {
        let table = parse(&source.bytes(pos, TABLE_MAX)?, pos);
        let Some(table) = table.filter(|table| table.size as u64 == size) else {
            return fail("resource 11111 isn't an offset table this tool knows");
        };
        look(table)?;
        "the checksum of the offset table in resource 11111 is wrong"
    } else {
        search(source, look)?;
        "no Inno Setup offset table found, this isn't an Inno Setup 5.1.5 or newer installer"
    };
    match (place, valid, modified) {
        (Place::Missing, Some((table, _)), _) => fail(format!(
            "no offset table in resource 11111, and Windows wouldn't use the one at {:#x}",
            table.pos
        )),
        (Place::Missing, None, _) | (_, None, None) => fail(problem),
        (_, None, Some(pos)) => fail(format!(
            "the offset table at {pos:#x} points to setup data but its checksum is neither CRC32 nor \
             XXH32, so this is a modified build of Inno Setup"
        )),
        (place, Some((table, checksum)), _) => {
            if matches!(place, Place::NotPe) {
                complain(
                    TOOL,
                    &format!(
                        "this file has no PE headers, so Windows can't run it. \
                         The offset table at {:#x} was found by searching",
                        table.pos
                    ),
                );
            }
            if table.total_size > source.len {
                complain(
                    TOOL,
                    &format!(
                        "the file was cut short, it has {} of {} bytes. \
                         Setup refuses it, and files may be missing from its data",
                        source.len, table.total_size
                    ),
                );
            }
            Ok((table, checksum))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::with_file;

    #[test]
    fn a_table_between_two_windows_is_seen_once() {
        // One of version 1 is shorter, so at the start of a window it is also whole in what the window before reads.
        for number in 0..8 {
            let version = 1 + number % 2_u32;
            let at = [WINDOW - TABLE_MAX, WINDOW - 1, WINDOW, WINDOW + 1][number as usize / 2];
            let mut data = vec![0; at];
            data.extend(TABLE_ID);
            data.extend(version.to_le_bytes());
            data.resize(at + TABLE_MAX, 0);
            let mut found = Vec::new();
            let see = |table: Table| {
                found.push(table.pos);
                Ok(())
            };
            with_file(&data, |source| search(source, see)).unwrap();
            assert_eq!(found, [at as u64]);
        }
    }
}
