//! The part of a PE image that names a frame, which is its code sections, its exports and the bytes before a return address.
//! The names and the code are read from the file when a frame asks for them.

use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::ErrorKind;
use std::os::unix::fs::FileExt;
use std::path::Path;

use crate::bytes::{u16_at, u32_at};
use crate::common::escape;

const EXECUTE: u32 = 0x2000_0000;
/// The loader takes the data of a section from a multiple of this in the file.
const SECTOR: u32 = 0x200;
/// With an alignment below this, the loader maps the whole file as it is.
const PAGE: u32 = 0x1000;
const MAX_SECTIONS: u16 = 512;
/// Many times the 65,536 that an ordinal can tell apart.
const MAX_EXPORTS: u32 = 1 << 20;
/// The longest name that the Microsoft compiler writes.
const MAX_NAME: usize = 4096;

/// Addresses are relative to the image.
struct Section {
    start: u32,
    virtual_size: u32,
    /// What it takes of memory, in whole pages.
    mapped: u32,
    /// Where its data starts in the file, and the length of the data. The rest of the memory is zero.
    offset: u32,
    held: u32,
    code: bool,
}

struct Export {
    ordinal: u64,
    /// The address of the name, zero when there is only the ordinal.
    name: u32,
}

pub struct Image {
    pub name: String,
    base: u32,
    file: File,
    pub file_size: u64,
    /// Sorted by address.
    sections: Vec<Section>,
    exports: BTreeMap<u32, Export>,
}

impl Image {
    pub fn load(path: &Path, name: String, base: u32) -> Result<Image, String> {
        // Opening a FIFO would wait for a writer, so the type is asked first.
        let kind = fs::metadata(path).map_err(|e| e.to_string())?;
        if !kind.is_file() {
            return Err("not a regular file".to_string());
        }
        let file = File::open(path).map_err(|e| e.to_string())?;
        let (sections, directory) = headers(&file).ok_or("can't read it as a PE image")?;
        let mut image = Image {
            name,
            base,
            file,
            file_size: kind.len(),
            sections,
            exports: BTreeMap::new(),
        };
        // An image without a table that can be read still names its frames, by its own name and the offset.
        image.exports = image.read_exports(directory).unwrap_or_default();
        Ok(image)
    }

    pub fn export_count(&self) -> usize {
        self.exports.len()
    }

    /// The first address of each code section, and the one after its last.
    pub fn code(&self) -> impl Iterator<Item = (u64, u64)> {
        self.sections.iter().filter(|s| s.code).map(|s| {
            let low = u64::from(self.base) + u64::from(s.start);
            (low, low + u64::from(s.virtual_size))
        })
    }

    /// The section that `rva` is in or after, and how far from its start.
    fn section(&self, rva: u32) -> Option<(&Section, u32)> {
        let after = self.sections.partition_point(|s| s.start <= rva);
        let section = self.sections.get(after.checked_sub(1)?)?;
        Some((section, rva - section.start))
    }

    /// Up to `length` bytes of the memory of the image, fewer when the section ends first.
    fn read(&self, rva: u32, length: usize) -> Option<Vec<u8>> {
        let (section, into) = self.section(rva)?;
        let length = length.min(section.mapped.checked_sub(into)? as usize);
        let held = section.held.saturating_sub(into) as usize;
        let at = u64::from(section.offset) + u64::from(into);
        let mut bytes = read_at(&self.file, at, held.min(length));
        bytes.resize(length, 0);
        Some(bytes)
    }

    /// The exports by address. One with a name stands for the others at its address, and the last name wins.
    fn read_exports(&self, directory: u32) -> Option<BTreeMap<u32, Export>> {
        let directory = self.read(directory, 40)?;
        let field = |at| u32_at(&directory, at);
        let table = |at, count: u32, size: usize| match count {
            0 => Some(Vec::new()),
            1..=MAX_EXPORTS => {
                let length = count as usize * size;
                self.read(field(at)?, length).filter(|t| t.len() == length)
            }
            _ => None,
        };
        let base = u64::from(field(16)?);
        let (functions, names) = (field(20)?, field(24)?);
        let addresses = table(28, functions, 4)?;
        let pointers = table(32, names, 4)?;
        let ordinals = table(36, names, 2)?;

        let address = |index: usize| u32_at(&addresses, 4 * index).filter(|&a| a != 0);
        let mut found = BTreeMap::new();
        for i in 0..names as usize {
            let (name, index) = (u32_at(&pointers, 4 * i)?, u16_at(&ordinals, 2 * i)?);
            let ordinal = base + u64::from(index);
            if let Some(address) = address(index.into()) {
                found.insert(address, Export { ordinal, name });
            }
        }
        for i in 0..functions as usize {
            let ordinal = base + i as u64;
            if let Some(address) = address(i) {
                found.entry(address).or_insert(Export { ordinal, name: 0 });
            }
        }
        Some(found)
    }

    /// Whether a call instruction ends right at `address`, `call rel32` (E8) to code of this image or `call r/m32` (FF /2)
    /// whose ModRM, SIB and displacement end there.
    pub fn follows_call(&self, address: u32) -> bool {
        let before = address
            .checked_sub(self.base)
            .and_then(|rva| self.read(rva.checked_sub(7)?, 7))
            .unwrap_or_default();
        let Some(&[_, _, opcode, a, b, c, d]) = before.first_chunk() else {
            return false;
        };
        let target = address.wrapping_add(u32::from_le_bytes([a, b, c, d]));
        opcode == 0xE8 && self.is_code(target)
            || [2, 3, 4, 6, 7].into_iter().any(|length| {
                let call = before.get(7 - length..).unwrap_or_default();
                call.strip_prefix(&[0xFF]).and_then(call_length) == Some(length)
            })
    }

    fn is_code(&self, address: u32) -> bool {
        let section = address
            .checked_sub(self.base)
            .and_then(|rva| self.section(rva));
        section.is_some_and(|(section, into)| section.code && into < section.virtual_size)
    }

    /// `export+offset` of the export at or before an address of this image, or `image+offset` before the first.
    pub fn symbol(&self, address: u32) -> String {
        let rva = address.saturating_sub(self.base);
        let Some((&start, export)) = self.exports.range(..=rva).next_back() else {
            return format!("{}+{rva:x}", self.name);
        };
        let bytes = self.read(export.name, MAX_NAME).unwrap_or_default();
        // One character for each byte, since nothing tells the encoding of a name.
        let name: String = bytes
            .iter()
            .take_while(|&&b| b != 0)
            .map(|&b| char::from(b))
            .collect();
        let offset = rva - start;
        if name.is_empty() {
            format!("#{}+{offset:x}", export.ordinal)
        } else {
            format!("{}+{offset:x}", escape(&name))
        }
    }
}

/// Up to `length` bytes, fewer when the file ends first or can't be read.
fn read_at(file: &File, at: u64, length: usize) -> Vec<u8> {
    let mut out = vec![0; length];
    let mut read = 0;
    while let Some(rest) = out.get_mut(read..).filter(|rest| !rest.is_empty()) {
        match file.read_at(rest, at.saturating_add(read as u64)) {
            Ok(n @ 1..) => read += n,
            Err(error) if error.kind() == ErrorKind::Interrupted => {}
            _ => break,
        }
    }
    out.truncate(read);
    out
}

/// The sections and the address of the export directory, zero when there is none. `None` when it isn't a PE image.
fn headers(file: &File) -> Option<(Vec<Section>, u32)> {
    let dos = read_at(file, 0, 64);
    let nt = u64::from(u32_at(dos.strip_prefix(b"MZ")?, 0x3c - 2)?);
    let head = read_at(file, nt, 24 + 120);
    let optional = head.strip_prefix(b"PE\0\0")?.get(20..)?;
    let directories = match u16_at(optional, 0)? {
        0x10b => 92,
        0x20b => 108,
        _ => return None,
    };
    let exports = match u32_at(optional, directories)? {
        0 => 0,
        _ => u32_at(optional, directories + 4)?,
    };
    let flat = u32_at(optional, 32)? < PAGE;
    let (count, optional_size) = (u16_at(&head, 6)?, u16_at(&head, 20)?);
    if count > MAX_SECTIONS {
        return None;
    }
    let table = read_at(
        file,
        nt + 24 + u64::from(optional_size),
        usize::from(count) * 40,
    );
    let mut sections = Vec::new();
    for header in table.as_chunks::<40>().0 {
        let field = |at| u32_at(header, at);
        let (start, raw_size, raw_start) = (field(12)?, field(16)?, field(20)?);
        // Some linkers leave the virtual size at zero, and then the loader takes the size of the data.
        let virtual_size = match field(8)? {
            0 => raw_size,
            size => size,
        };
        let before = raw_start % SECTOR;
        // The loader reads whole sectors, and nothing for a section that starts at zero.
        let (offset, held) = if flat {
            (start, u32::MAX)
        } else if raw_start == 0 {
            (0, 0)
        } else {
            let end = raw_size.saturating_add(before);
            (
                raw_start - before,
                end.checked_next_multiple_of(SECTOR).unwrap_or(end),
            )
        };
        sections.push(Section {
            start,
            virtual_size,
            mapped: virtual_size
                .checked_next_multiple_of(PAGE)
                .unwrap_or(u32::MAX),
            offset,
            held,
            code: field(36)? & EXECUTE != 0,
        });
    }
    sections.sort_by_key(|s| s.start);
    (sections.len() == usize::from(count)).then_some((sections, exports))
}

/// The length of `call r/m32` (FF /2) from its ModRM byte on, or `None` when the ModRM isn't /2.
fn call_length(rest: &[u8]) -> Option<usize> {
    let modrm = *rest.first()?;
    let (mode, reg, rm) = (modrm >> 6, (modrm >> 3) & 7, modrm & 7);
    if reg != 2 {
        return None;
    }
    if mode == 3 {
        return Some(2);
    }
    let sib = rm == 4;
    let no_base = sib && mode == 0 && rest.get(1).is_some_and(|b| b & 7 == 5);
    let displacement = match mode {
        0 if rm == 5 || no_base => 4,
        0 => 0,
        1 => 1,
        _ => 4,
    };
    Some(2 + usize::from(sib) + displacement)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn length_of_each_form_of_call_through_modrm() {
        for (bytes, length) in [
            (&[0xD0][..], 2),
            (&[0x10], 2),
            (&[0x50, 0], 3),
            (&[0x54, 0x24, 0], 4),
            (&[0x15, 0, 0, 0, 0], 6),
            (&[0x90, 0, 0, 0, 0], 6),
            (&[0x14, 0x25, 0, 0, 0, 0], 7),
            (&[0x94, 0x24, 0, 0, 0, 0], 7),
        ] {
            assert_eq!(call_length(bytes), Some(length), "{bytes:02x?}");
        }
        assert_eq!(call_length(&[0xE0]), None);
        assert_eq!(call_length(&[]), None);
    }
}
