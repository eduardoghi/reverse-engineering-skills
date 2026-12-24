//! The resource that the loader of Inno Setup reads its offset table from.
//!
//! A program that this reader and Windows could read differently is refused, because guessing would let a file show one
//! installer here and run another.

use crate::cursor::{u16_at, u32_at, u64_at};
use crate::error::{Result, fail};
use crate::source::Source;

/// More certificates than a program has. What comes after them isn't taken for a signature.
const MAX_SIGNATURES: usize = 16;
/// RT_RCDATA and SetupLdrOffsetTableResID.
const TABLE_RESOURCE: [u32; 2] = [10, 11111];
/// Indexes of the data directories.
const RESOURCES: u32 = 2;
const CERTIFICATES: u32 = 4;
const RELOCATIONS: u32 = 5;
const TLS: u32 = 9;
/// Official loaders have about 60 KiB of them.
const MAX_RELOCATIONS: u64 = 1 << 24;
const REL_DIR64: u16 = 10;

pub enum Place {
    /// The file has no PE headers, so Windows can't run it.
    NotPe,
    Missing,
    At {
        pos: u64,
        size: u64,
    },
}

fn refuse<T>(reason: &str) -> Result<T> {
    fail(format!(
        "the offset table can't be read the way Windows does, {reason}"
    ))
}

struct Section {
    start: u64,
    /// How much of it comes from the file.
    stored: u64,
    end: u64,
    data: u64,
}

struct Program<'a> {
    source: &'a Source,
    pe: u64,
    /// What the headers of a 64-bit program have more than the ones of a 32-bit one.
    wide: u64,
    directories: u32,
    sections: Vec<Section>,
}

/// Bytes of the program, all of which have to be there.
fn exact(source: &Source, pos: u64, size: usize) -> Result<Vec<u8>> {
    let raw = source.bytes(pos, size)?;
    if raw.len() < size {
        return refuse("the file is cut short");
    }
    Ok(raw)
}

impl<'a> Program<'a> {
    fn open(source: &'a Source, pe: u64) -> Result<Self> {
        const UNUSUAL: &str = "the sections have an unusual layout";
        let short = |pos| u16_at(&exact(source, pe + pos, 2)?, 0);
        let long = |pos| u32_at(&exact(source, pe + pos, 4)?, 0);
        let (count, optional) = (short(6)?, u64::from(short(20)?));
        let wide = match short(24)? {
            0x10B => 0,
            0x20B => 16,
            _ => return refuse("the optional header is unusual"),
        };
        let directories = long(116 + wide)?;
        if optional < 120 + wide || directories <= RESOURCES {
            return refuse("the optional header is unusual");
        }
        let (section_alignment, file_alignment) = (long(56)?, long(60)?);
        if section_alignment < 0x1000 || file_alignment < 0x200 || !(1..=96).contains(&count) {
            return refuse(UNUSUAL);
        }
        let mut sections: Vec<Section> = Vec::new();
        for index in 0..u64::from(count) {
            let raw = exact(source, pe + 24 + optional + 40 * index + 8, 16)?;
            let field = |pos| u32_at(&raw, pos).map(u64::from);
            let (mapped, start, stored, data) = (field(0)?, field(4)?, field(8)?, field(12)?);
            // Windows rounds an unaligned file position down, and maps nothing past the virtual size.
            let overlaps = sections.last().is_some_and(|last| start < last.end);
            if overlaps || stored != 0 && data % 0x200 != 0 {
                return refuse(UNUSUAL);
            }
            let size = if mapped == 0 { stored } else { mapped };
            sections.push(Section {
                start,
                stored: size.min(stored),
                end: start + size,
                data,
            });
        }
        Ok(Program {
            source,
            pe,
            wide,
            directories,
            sections,
        })
    }

    /// The section that stores these bytes.
    fn section(&self, address: u64, size: u64) -> Result<&Section> {
        let holds = |s: &&Section| s.start <= address && address + size <= s.start + s.stored;
        match self.sections.iter().find(holds) {
            Some(section) => Ok(section),
            None => refuse("a structure lies outside the stored part of its section"),
        }
    }

    fn position(&self, address: u64, size: u64) -> Result<u64> {
        let section = self.section(address, size)?;
        Ok(section.data + (address - section.start))
    }

    fn read(&self, address: u64, size: usize) -> Result<Vec<u8>> {
        exact(self.source, self.position(address, size as u64)?, size)
    }

    /// Address and size of a data directory, zeros when it isn't there.
    fn directory(&self, index: u32) -> Result<(u64, u64)> {
        if index >= self.directories {
            return Ok((0, 0));
        }
        let pos = self.pe + 120 + self.wide + 8 * u64::from(index);
        let raw = exact(self.source, pos, 8)?;
        Ok((u32_at(&raw, 0)?.into(), u32_at(&raw, 4)?.into()))
    }

    /// Address and size of the resource with the offset table.
    fn resource(&self, root: u64) -> Result<Option<(u64, u64)>> {
        let read = |at: u64, size: usize| {
            // One section has to hold the whole directory, because it is the one that `refuse_writes` looks at.
            self.section(root, at + size as u64)?;
            self.read(root + at, size)
        };
        let mut node = 0;
        for wanted in TABLE_RESOURCE.map(Some).into_iter().chain([None]) {
            let raw = read(node + 12, 4)?;
            let (named, numbered) = (u64::from(u16_at(&raw, 0)?), u64::from(u16_at(&raw, 2)?));
            if wanted.is_none() && named + numbered != 1 {
                return refuse("the resource has more than one language, or none");
            }
            let (mut child, mut last) = (None, None);
            for index in 0..named + numbered {
                let raw = read(node + 16 + 8 * index, 8)?;
                let (number, target) = (u32_at(&raw, 0)?, u32_at(&raw, 4)?);
                if index >= named {
                    // Windows searches the sorted numbers by halves and compares only their low 16 bits.
                    if number > 0xFFFF || last.is_some_and(|last| last >= number) {
                        return refuse("the resource directory isn't sorted");
                    }
                    last = Some(number);
                }
                if wanted.is_none() || index >= named && wanted == Some(number) {
                    child = Some(target);
                }
            }
            let Some(child) = child else {
                return Ok(None);
            };
            if (child >> 31 == 1) != wanted.is_some() {
                return refuse("the resource directory has an unusual layout");
            }
            node = u64::from(child & 0x7FFF_FFFF);
        }
        let raw = read(node, 8)?;
        Ok(Some((u32_at(&raw, 0)?.into(), u32_at(&raw, 4)?.into())))
    }

    /// Refuses a program where Windows writes over the resources before the loader reads them, which it does for the
    /// relocations and for the index of the thread-local storage.
    fn refuse_writes(&self, kept: [&Section; 2]) -> Result<()> {
        let check = |address: u64, size: u64| {
            let hit = |s: &&Section| address < s.end && address + size > s.start;
            if kept.iter().any(hit) {
                return refuse("it writes over the resources when it loads the program");
            }
            Ok(())
        };
        let (at, size) = self.directory(RELOCATIONS)?;
        if at != 0 && size != 0 {
            const UNUSUAL: &str = "the relocations are unusual";
            if size > MAX_RELOCATIONS {
                return refuse(UNUSUAL);
            }
            let raw = self.read(at, size as usize)?;
            let mut rest = raw.as_slice();
            while !rest.is_empty() {
                let (page, length) = (u32_at(rest, 0)?, u32_at(rest, 4)? as usize);
                let Some((block, after)) = rest.split_at_checked(length).filter(|_| length >= 8)
                else {
                    return refuse(UNUSUAL);
                };
                for entry in block.as_chunks().0.iter().skip(4) {
                    let entry = u16::from_le_bytes(*entry);
                    let size = match entry >> 12 {
                        0 => continue, // fills the block up
                        REL_DIR64 => 8,
                        _ => 4,
                    };
                    check(u64::from(page) + u64::from(entry & 0xFFF), size)?;
                }
                rest = after;
            }
        }
        let (at, _) = self.directory(TLS)?;
        if at != 0 {
            let address = if self.wide == 0 {
                let base = u32_at(&exact(self.source, self.pe + 52, 4)?, 0)?;
                u32_at(&self.read(at + 8, 4)?, 0)?.wrapping_sub(base).into()
            } else {
                let base = u64_at(&exact(self.source, self.pe + 48, 8)?, 0)?;
                u64_at(&self.read(at + 16, 8)?, 0)?.wrapping_sub(base)
            };
            check(address.min(u64::MAX - 4), 4)?;
        }
        Ok(())
    }
}

/// Where each digital signature of a program starts and ends, without what was added to the certificate table.
pub fn signatures(source: &Source) -> Result<Vec<(u64, u64)>> {
    let mut found = Vec::new();
    let start = source.bytes(0, 0x40)?;
    let Ok(pe) = u32_at(&start, 0x3C).map(u64::from) else {
        return Ok(found);
    };
    let optional = source.bytes(pe + 24, 160)?;
    let is_program = start.starts_with(b"MZ") && source.bytes(pe, 4)? == b"PE\0\0";
    if !is_program || optional.len() < 160 {
        return Ok(found);
    }
    let wide = if u16_at(&optional, 0)? == 0x20B {
        16
    } else {
        0
    };
    if u32_at(&optional, 92 + wide)? <= CERTIFICATES {
        return Ok(found);
    }
    // Unlike the other directories, this one has a position in the file.
    let mut pos = u64::from(u32_at(&optional, 128 + wide)?);
    let end = source
        .len
        .min(pos + u64::from(u32_at(&optional, 132 + wide)?));
    while pos != 0 && end.saturating_sub(pos) >= 16 && found.len() < MAX_SIGNATURES {
        // The size and the type of the entry, and then the size of the signature itself, in DER.
        let head = source.bytes(pos, 16)?;
        let (entry, kind) = (u64::from(u32_at(&head, 0)?), u16_at(&head, 6)?);
        let [tag, form, digits @ ..] = head.get(8..).unwrap_or_default() else {
            break;
        };
        let count = usize::from(form.wrapping_sub(0x80));
        let Some(digits) = digits.get(..count).filter(|_| (2..=4).contains(&count)) else {
            break;
        };
        let size = digits
            .iter()
            .fold(0, |size, digit| size << 8 | u64::from(*digit));
        let signed = 10 + count as u64 + size;
        if kind != 2 || *tag != 0x30 || signed > entry.min(end - pos) {
            break;
        }
        let padding = source.bytes(pos + signed, (signed.next_multiple_of(8) - signed) as usize)?;
        let is_padding = padding.iter().all(|byte| *byte == 0);
        let kept = if is_padding { padding.len() as u64 } else { 0 };
        found.push((pos, pos + signed + kept));
        pos += entry.next_multiple_of(8);
    }
    Ok(found)
}

pub fn offset_table(source: &Source) -> Result<Place> {
    let start = source.bytes(0, 0x40)?;
    let Ok(pe) = u32_at(&start, 0x3C).map(u64::from) else {
        return Ok(Place::NotPe);
    };
    if !start.starts_with(b"MZ") || source.bytes(pe, 4)? != b"PE\0\0" {
        return Ok(Place::NotPe);
    }
    let program = Program::open(source, pe)?;
    let (root, _) = program.directory(RESOURCES)?;
    if root == 0 {
        return Ok(Place::Missing);
    }
    let Some((address, size)) = program.resource(root)? else {
        return Ok(Place::Missing);
    };
    let pos = program.position(address, size)?;
    if size == 0 {
        return Ok(Place::Missing);
    }
    program.refuse_writes([program.section(root, 16)?, program.section(address, size)?])?;
    Ok(Place::At { pos, size })
}
