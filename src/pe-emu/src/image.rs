//! A PE file laid out in memory as the Windows loader does it, with the tables that the emulator needs.
//!
//! Every value read here comes from a file that can be hostile. An offset is only used through `get`, and a size
//! is compared with the image or with a constant before it decides anything.

use std::fs::File;
use std::io::Read;
use std::ops::Range;
use std::path::Path;

use crate::{Error, Result};

pub const PAGE: u64 = 0x1000;
/// The loader puts an image at a multiple of this, and nothing is ever at 0.
const PLACE: u64 = 0x1_0000;

const MAX_FILE: u64 = 2 << 30;
const MAX_IMPORTS: usize = 1 << 16;
const MAX_DLLS: u64 = 1 << 12;
const MAX_EXPORTS: u32 = 1 << 20;
const MAX_NAME: usize = 4096;
/// Bytes of all the names of a table, because many entries can point to the same long one.
const MAX_NAMES: usize = 64 << 20;
/// Parts of an image that the program can write, with others between them. A real file has a few.
pub const MAX_WRITABLE: usize = 1 << 8;

const WRITE: u64 = 0x8000_0000;
const EXECUTE: u64 = 0x2000_0000;
const RELOCS_STRIPPED: u16 = 1;

pub struct Image {
    pub x64: bool,
    /// The major version of the linker, which for one of Microsoft is that of its Visual Studio.
    pub linker: u8,
    pub base: u64,
    /// Distance from the base that the file prefers, which wraps around.
    pub moved: u64,
    /// Headers and sections at the place they have in memory, a whole number of pages.
    pub memory: Vec<u8>,
    /// Address of each section, in order.
    pub sections: Vec<u64>,
    /// Address ranges that the program can write, sorted and without overlaps. It can read and run the rest.
    pub writable: Vec<Range<u64>>,
    /// The same for the sections with code.
    pub code: Vec<Range<u64>>,
    /// Address and name of each exported function, in the order of the export table.
    pub exports: Vec<(u64, String)>,
    pub imports: Vec<Import>,
    pub tls: Option<Tls>,
}

pub struct Import {
    /// Name of the DLL in lowercase.
    pub dll: String,
    /// Name of the function, or its ordinal in decimal.
    pub name: String,
    /// Address of the pointer that the code calls through.
    pub slot: u64,
}

/// Static thread variables. The template is copied to a block of each thread.
pub struct Tls {
    pub template: Range<u64>,
    pub zero_fill: u32,
    /// Address where the loader writes the index of this image.
    pub index: u64,
}

/// End of the addresses that a program can use, on a 64-bit Windows.
pub fn address_limit(x64: bool) -> u64 {
    if x64 { 0x7FFF_FFFF_0000 } else { 0xFFFF_0000 }
}

/// Whether a character is not there to be seen, or changes how a terminal shows the ones around it.
pub fn is_hidden(c: char) -> bool {
    c.is_control()
        || matches!(c, '\u{200B}'..='\u{200F}' | '\u{2028}'..='\u{202E}' | '\u{2060}'..='\u{206F}' | '\u{FEFF}')
}

/// Text from a file for people to read, without what a terminal would obey.
fn printable(bytes: &[u8]) -> String {
    let shown = |b: &u8| Some(char::from(*b)).filter(|c| !c.is_control());
    bytes.iter().map(|b| shown(b).unwrap_or('?')).collect()
}

pub fn read_file(path: &Path) -> Result<Vec<u8>> {
    let failed = |e| Error::Refused(format!("{} can't be read, {e}", path.display()));
    let meta = std::fs::metadata(path).map_err(failed)?;
    if !meta.is_file() {
        return Err(Error::Refused(format!("{} is not a file", path.display())));
    }
    let mut data = Vec::new();
    let file = File::open(path).map_err(failed)?;
    file.take(MAX_FILE + 1)
        .read_to_end(&mut data)
        .map_err(failed)?;
    if data.len() as u64 > MAX_FILE {
        return Err(Error::Refused(format!(
            "{} is larger than 2 GiB",
            path.display()
        )));
    }
    Ok(data)
}

/// Little endian fields of a table, `None` past the end.
struct Bytes<'a>(&'a [u8]);

impl<'a> Bytes<'a> {
    fn array<const N: usize>(&self, at: u64) -> Option<[u8; N]> {
        let at = usize::try_from(at).ok()?;
        self.0.get(at..at.checked_add(N)?)?.try_into().ok()
    }

    fn u16(&self, at: u64) -> Option<u16> {
        self.array(at).map(u16::from_le_bytes)
    }

    fn u32(&self, at: u64) -> Option<u32> {
        self.array(at).map(u32::from_le_bytes)
    }

    fn word(&self, at: u64, x64: bool) -> Option<u64> {
        if x64 {
            self.array(at).map(u64::from_le_bytes)
        } else {
            self.u32(at).map(u64::from)
        }
    }

    /// Text that ends in a zero byte.
    fn text(&self, at: u64) -> Option<&'a [u8]> {
        let rest = self.0.get(usize::try_from(at).ok()?..)?;
        let end = rest.iter().take(MAX_NAME).position(|b| *b == 0)?;
        Some(&rest[..end])
    }
}

struct Directory {
    rva: u64,
    size: u64,
}

struct Section {
    rva: u64,
    size: u64,
    /// Place of its data in the file, empty when it has none.
    raw: Range<u64>,
    writable: bool,
    code: bool,
}

impl Section {
    /// The part of the file that fills the first `pages` bytes. It starts at a sector, ends at the alignment of
    /// the file and is no longer than the pages of the data, so it can hold bytes that are not in `raw`.
    fn data<'a>(&self, file: &'a [u8], alignment: u64, pages: u64) -> &'a [u8] {
        if self.raw.is_empty() {
            return &[];
        }
        let start = self.raw.start & !0x1FF;
        let end = self.raw.end.next_multiple_of(alignment);
        let own = (self.raw.end - self.raw.start).next_multiple_of(PAGE);
        let size = (end - start).min(own).min(pages);
        &file[start as usize..(start + size).min(file.len() as u64) as usize]
    }

    fn read(file: &Bytes, header: u64) -> Result<Self> {
        let field = |at: u64| {
            let value = file.u32(header + at).map(u64::from);
            value.ok_or_else(|| bad("the section table is cut"))
        };
        let (virtual_size, rva, raw_size, raw_at) = (field(8)?, field(12)?, field(16)?, field(20)?);
        let raw = raw_at..raw_at + if raw_at == 0 { 0 } else { raw_size };
        let length = file.0.len() as u64;
        if !raw.is_empty() && raw.end > length {
            return Err(bad(&format!(
                "a section has data up to {:#x} and the file ends at {length:#x}",
                raw.end
            )));
        }
        Ok(Self {
            rva,
            size: if virtual_size == 0 {
                raw_size
            } else {
                virtual_size
            },
            raw,
            writable: field(36)? & WRITE != 0,
            code: field(36)? & EXECUTE != 0,
        })
    }
}

/// The functions that an export table names, by offset. An address inside the table is the text of a forwarder to another
/// DLL, which is left out.
fn exports<'a>(bytes: Bytes<'a>, table: &Directory) -> impl Iterator<Item = (u64, &'a [u8])> {
    let field = |at: u64| u64::from(bytes.u32(table.rva + at).unwrap_or(0));
    let count = field(24).min(MAX_EXPORTS.into());
    let (functions, names, ordinals) = (field(28), field(32), field(36));
    let own = table.rva..table.rva + table.size;
    let entries = (0..count).map_while(move |index| {
        let name = bytes.u32(names + index * 4)?;
        let ordinal = bytes.u16(ordinals + index * 2)?;
        let rva = bytes.u32(functions + u64::from(ordinal) * 4);
        Some(rva.zip(bytes.text(name.into())))
    });
    entries
        .flatten()
        .map(|(rva, name)| (u64::from(rva), name))
        .filter(move |(rva, _)| *rva != 0 && !own.contains(rva))
}

/// Offset of a function that an image in memory exports by name. `read` fills a buffer from an offset of the image or
/// answers false.
pub fn exported(read: &mut dyn FnMut(u64, &mut [u8]) -> bool, name: &str) -> Option<u64> {
    let mut header = [0; PAGE as usize];
    if !read(0, &mut header) {
        return None;
    }
    let header = Bytes(&header);
    let optional = u64::from(header.u32(0x3C)?) + 24;
    let at = optional
        + if header.u16(optional)? == 0x20B {
            112
        } else {
            96
        };
    let (rva, size) = (header.u32(at)?, header.u32(at + 4)?);
    let table = Directory {
        rva: rva.into(),
        size: size.into(),
    };
    // The texts and the lists are in the table, and what comes before it stays zero
    let end = usize::try_from(table.rva + table.size).ok()?;
    if end > MAX_NAMES {
        return None;
    }
    let mut memory = vec![0; end];
    if !read(table.rva, memory.get_mut(rva as usize..)?) {
        return None;
    }
    let mut all = exports(Bytes(&memory), &table);
    let found = all.find(|(_, found)| *found == name.as_bytes());
    found.map(|(rva, _)| rva)
}

fn bad(what: &str) -> Error {
    Error::Refused(format!("this is not a valid PE file, {what}"))
}

impl Image {
    /// Lays the file out at its preferred base, or at another one with the relocations applied.
    /// `limit` is the largest image to accept, in bytes.
    pub fn load(data: &[u8], base: Option<u64>, limit: u64) -> Result<Self> {
        let file = Bytes(data);
        if !data.starts_with(b"MZ") {
            return Err(bad("the MZ signature is missing"));
        }
        let pe = u64::from(file.u32(0x3C).ok_or_else(|| bad("the DOS header is cut"))?);
        if file.u32(pe) != Some(0x4550) {
            return Err(bad("the PE signature is missing"));
        }
        let cut = || bad("the headers are cut");
        let machine = file.u16(pe + 4).ok_or_else(cut)?;
        let x64 = match machine {
            0x14C => false,
            0x8664 => true,
            _ => {
                return Err(Error::Refused(format!(
                    "machine {machine:#x} is not x86 or x64"
                )));
            }
        };
        let sections = u64::from(file.u16(pe + 6).ok_or_else(cut)?);
        let optional_size = u64::from(file.u16(pe + 20).ok_or_else(cut)?);
        let characteristics = file.u16(pe + 22).ok_or_else(cut)?;
        let optional = pe + 24;
        if file.u16(optional) != Some(if x64 { 0x20B } else { 0x10B }) {
            return Err(bad("the optional header doesn't match the machine"));
        }
        let field = |at: u64| file.u32(optional + at).ok_or_else(cut);
        let [linker] = file.array(optional + 2).ok_or_else(cut)?;
        let preferred = file
            .word(optional + if x64 { 24 } else { 28 }, x64)
            .ok_or_else(cut)?;
        let alignment = u64::from(field(32)?);
        let file_alignment = u64::from(field(36)?);
        let size = u64::from(field(56)?).next_multiple_of(PAGE);
        let headers = u64::from(field(60)?);
        let count = u64::from(field(if x64 { 108 } else { 92 })?);
        let directory = |index: u64| {
            let at = optional + if x64 { 112 } else { 96 } + index * 8;
            let entry = (file.u32(at), file.u32(at + 4));
            let (Some(rva), Some(size)) = entry else {
                return None;
            };
            let listed = index < count && at + 8 <= optional + optional_size;
            (listed && rva != 0).then_some(Directory {
                rva: rva.into(),
                size: size.into(),
            })
        };

        let base = base.unwrap_or(preferred);
        if base == 0 || !base.is_multiple_of(PLACE) {
            return Err(Error::Refused(format!(
                "no program is loaded at {base:#x}, pass --base with a multiple of 64 KiB"
            )));
        }
        if size == 0 {
            return Err(bad("the image is empty"));
        }
        if size > limit {
            let (size, limit) = (size >> 20, limit >> 20);
            return Err(Error::Refused(format!(
                "the image takes {size} MiB of memory and {limit} MiB are left, raise --max-memory"
            )));
        }
        if base
            .checked_add(size)
            .is_none_or(|end| end > address_limit(x64))
        {
            return Err(Error::Refused(format!(
                "an image of {size:#x} bytes at {base:#x} doesn't fit in the addresses of a program, pass --base"
            )));
        }

        let mut image = Self {
            x64,
            linker,
            base,
            moved: base.wrapping_sub(preferred),
            memory: zeroed(size)?,
            sections: Vec::new(),
            writable: Vec::new(),
            code: Vec::new(),
            exports: Vec::new(),
            imports: Vec::new(),
            tls: None,
        };
        if sections == 0 {
            return Err(bad("it has no sections"));
        }
        if !alignment.is_power_of_two() || !file_alignment.is_power_of_two() {
            return Err(bad("the alignment of the sections is not a power of two"));
        }
        let table = optional + optional_size;
        let sections = (0..sections).map(|index| Section::read(&file, table + index * 40));
        if alignment < PAGE {
            image.map_flat(data, sections)?;
        } else {
            image.map_sections(data, headers, [alignment, file_alignment], sections)?;
        }

        // The loader doesn't look at the size of the other two, which end by themselves
        let sized = |index| directory(index).filter(|table: &Directory| table.size != 0);
        if base != preferred {
            match sized(5) {
                Some(table) => image.relocate(&table)?,
                None if characteristics & RELOCS_STRIPPED != 0 => {
                    return Err(Error::Refused(format!(
                        "the file has no relocations, so it only runs at {preferred:#x}"
                    )));
                }
                None => {}
            }
        }
        if let Some(table) = sized(0) {
            image.read_exports(&table);
        }
        if let Some(table) = directory(1) {
            image.read_imports(table.rva)?;
        }
        if let Some(table) = directory(9) {
            image.read_tls(table.rva)?;
        }
        Ok(image)
    }

    /// Copies the headers and the sections. The loader refuses a section that doesn't start where the one before
    /// ends, so they never overlap and are not larger than the image together. The alignments are that of the
    /// sections in memory and that of their data in the file.
    fn map_sections(
        &mut self,
        data: &[u8],
        headers: u64,
        [alignment, file_alignment]: [u64; 2],
        sections: impl Iterator<Item = Result<Section>>,
    ) -> Result<()> {
        let (length, image) = (data.len() as u64, self.memory.len() as u64);
        if headers == 0 || headers > length.min(image) {
            return Err(bad(&format!(
                "the headers have {headers:#x} bytes and the file {length:#x}"
            )));
        }
        self.memory[..headers as usize].copy_from_slice(&data[..headers as usize]);
        let mut next = headers.next_multiple_of(alignment);
        for section in sections {
            let section = section?;
            let Section { rva, size, .. } = section;
            if rva != next {
                return Err(bad(&format!(
                    "the section at {rva:#x} should start at {next:#x}, where the one before ends"
                )));
            }
            next += size.next_multiple_of(alignment);
            if size == 0 || next > image {
                return Err(bad(&format!(
                    "the section at {rva:#x} is empty or goes past the end of the image"
                )));
            }
            let pages = size.next_multiple_of(PAGE);
            let source = section.data(data, file_alignment, pages);
            self.memory[rva as usize..][..source.len()].copy_from_slice(source);
            self.sections.push(self.base + rva);
            let range = self.base + rva..self.base + rva + pages;
            if section.writable {
                self.writable.push(range.clone());
            }
            if section.code {
                self.code.push(range);
            }
        }
        merge(&mut self.writable);
        merge(&mut self.code);
        if self.writable.len() > MAX_WRITABLE {
            return Err(bad(&format!(
                "it has more than {MAX_WRITABLE} writable parts"
            )));
        }
        Ok(())
    }

    /// Copies the file as it is, which is what the loader does when the sections are closer than a page. The program
    /// can write all of it.
    fn map_flat(
        &mut self,
        data: &[u8],
        mut sections: impl Iterator<Item = Result<Section>>,
    ) -> Result<()> {
        sections.try_for_each(|section| {
            let Section {
                rva,
                size,
                raw,
                code,
                ..
            } = section?;
            if raw.is_empty() || raw.start == rva {
                self.sections.push(self.base + rva);
                let end = (rva + size).min(self.memory.len() as u64);
                if code && rva < end {
                    self.code.push(self.base + rva..self.base + end);
                }
                return Ok(());
            }
            Err(bad(&format!(
                "the section at {rva:#x} is at {:#x} in the file, and both are the same when sections are this close",
                raw.start
            )))
        })?;
        self.sections.sort_unstable();
        merge(&mut self.code);
        let length = data.len().min(self.memory.len());
        self.memory[..length].copy_from_slice(&data[..length]);
        self.writable
            .push(self.base..self.base + self.memory.len() as u64);
        Ok(())
    }

    fn relocate(&mut self, table: &Directory) -> Result<()> {
        let outside = || bad("the relocations point outside the image");
        let end = table.rva + table.size;
        let mut block = table.rva;
        while block + 8 <= end {
            let bytes = Bytes(&self.memory);
            let page = u64::from(bytes.u32(block).ok_or_else(outside)?);
            let size = u64::from(bytes.u32(block + 4).ok_or_else(outside)?);
            if size == 0 {
                break;
            }
            if size < 8 || block + size > end {
                return Err(bad("a block of relocations has a wrong size"));
            }
            for at in (block + 8..block + size - 1).step_by(2) {
                let entry = Bytes(&self.memory).u16(at).ok_or_else(outside)?;
                let place = (page + u64::from(entry & 0xFFF)) as usize;
                let width = match entry >> 12 {
                    0 => continue,
                    3 => 4,
                    10 => 8,
                    kind => return Err(bad(&format!("relocation type {kind} is not supported"))),
                };
                let value = self
                    .memory
                    .get_mut(place..place + width)
                    .ok_or_else(outside)?;
                let mut wide = [0; 8];
                wide[..width].copy_from_slice(value);
                let moved = u64::from_le_bytes(wide)
                    .wrapping_add(self.moved)
                    .to_le_bytes();
                value.copy_from_slice(&moved[..width]);
            }
            block += size;
        }
        Ok(())
    }

    /// Exports only name addresses, so an entry that makes no sense is left out.
    fn read_exports(&mut self, table: &Directory) {
        let size = self.memory.len() as u64;
        let mut room = MAX_NAMES;
        for (rva, name) in exports(Bytes(&self.memory), table) {
            if rva >= size || name.is_empty() {
                continue;
            }
            if name.len() > room {
                break;
            }
            room -= name.len();
            self.exports.push((self.base + rva, printable(name)));
        }
    }

    fn read_imports(&mut self, table: u64) -> Result<()> {
        let outside = || bad("the import table points outside the image");
        let bytes = Bytes(&self.memory);
        let width = if self.x64 { 8 } else { 4 };
        let by_ordinal = if self.x64 { 1 << 63 } else { 1 << 31 };
        let mut room = MAX_NAMES;
        for index in 0.. {
            if index == MAX_DLLS {
                return Err(bad("there are more than 4096 imported DLLs"));
            }
            let at = table + index * 20;
            let field = |offset: u64| bytes.u32(at + offset).map(u64::from).ok_or_else(outside);
            let (lookup, dll, slots) = (field(0)?, field(12)?, field(16)?);
            if dll == 0 || slots == 0 {
                break;
            }
            let dll = bytes
                .text(dll)
                .map_or("?".into(), |n| printable(n).to_lowercase());
            let lookup = if lookup == 0 { slots } else { lookup };
            for index in 0.. {
                let value = bytes
                    .word(lookup + index * width, self.x64)
                    .ok_or_else(outside)?;
                let slot = slots + index * width;
                bytes.word(slot, self.x64).ok_or_else(outside)?;
                if value == 0 {
                    break;
                }
                if self.imports.len() == MAX_IMPORTS {
                    return Err(bad("there are more than 65536 imports"));
                }
                let name = if value & by_ordinal != 0 {
                    (value & 0xFFFF).to_string()
                } else {
                    // A file saved from memory can have addresses here, and the import still gets a name
                    let name = bytes
                        .text(value.saturating_add(2))
                        .filter(|n| !n.is_empty());
                    name.map_or_else(|| format!("{value:#x}"), printable)
                };
                room = room
                    .checked_sub(dll.len() + name.len())
                    .ok_or_else(|| bad("the imported names are longer than 64 MiB"))?;
                self.imports.push(Import {
                    dll: dll.clone(),
                    name,
                    slot: self.base + slot,
                });
            }
        }
        Ok(())
    }

    fn read_tls(&mut self, table: u64) -> Result<()> {
        let bytes = Bytes(&self.memory);
        let width = if self.x64 { 8 } else { 4 };
        let cut = || bad("the thread variables point outside the image");
        let field = |index: u64| bytes.word(table + index * width, self.x64).ok_or_else(cut);
        let (start, end, index) = (field(0)?, field(1)?, field(2)?);
        let zero_fill = bytes.u32(table + 4 * width).ok_or_else(cut)?;
        let image = self.base..self.base + self.memory.len() as u64;
        if start > end || start != end && !(image.contains(&start) && end <= image.end) {
            return Err(cut());
        }
        self.tls = Some(Tls {
            template: start..end,
            zero_fill,
            index,
        });
        Ok(())
    }
}

fn zeroed(size: u64) -> Result<Vec<u8>> {
    let mut memory = Vec::new();
    let size = usize::try_from(size).unwrap_or(usize::MAX);
    memory.try_reserve_exact(size).map_err(|_| {
        Error::Refused(format!(
            "there is no memory for an image of {size:#x} bytes"
        ))
    })?;
    memory.resize(size, 0);
    Ok(memory)
}

/// Sorts the ranges and joins those that touch.
pub fn merge(ranges: &mut Vec<Range<u64>>) {
    ranges.sort_unstable_by_key(|r| r.start);
    ranges.dedup_by(|next, last| {
        let joined = next.start <= last.end;
        if joined {
            last.end = last.end.max(next.end);
        }
        joined
    });
}

/// What is left of some ranges without another one.
pub fn without(ranges: &[Range<u64>], taken: &Range<u64>) -> Vec<Range<u64>> {
    let rest = |r: &Range<u64>| {
        [
            r.start..r.end.min(taken.start),
            r.start.max(taken.end)..r.end,
        ]
    };
    let rest = ranges.iter().flat_map(rest);
    rest.filter(|r| !r.is_empty()).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An image in memory with a table at 0x2000 that names a function, a forwarder and one that isn't there.
    fn module(x64: bool, table: (u32, u32)) -> Vec<u8> {
        let mut memory = vec![0; 0x3000];
        let mut put = |at: usize, value: u32| {
            memory[at..at + 4].copy_from_slice(&value.to_le_bytes());
        };
        put(0x3C, 0x40);
        put(0x58, if x64 { 0x20B } else { 0x10B });
        let directory = 0x58 + if x64 { 112 } else { 96 };
        put(directory, table.0);
        put(directory + 4, table.1);
        let names = ["first", "forwarder", "nowhere"];
        for (at, value) in [(24, 3), (28, 0x2040), (32, 0x2060), (36, 0x2080)] {
            put(0x2000 + at, value);
        }
        for (index, rva) in [0x1234, 0x2090, 0].into_iter().enumerate() {
            put(0x2040 + 4 * index, rva);
            put(0x2060 + 4 * index, 0x20A0 + 0x10 * index as u32);
        }
        for (index, name) in names.into_iter().enumerate() {
            memory[0x2080 + 2 * index] = index as u8;
            memory[0x20A0 + 0x10 * index..][..name.len()].copy_from_slice(name.as_bytes());
        }
        memory
    }

    #[test]
    fn a_function_of_an_image_in_memory_is_found_by_its_name() {
        let ask = |memory: &[u8], name: &str| {
            let mut read = |at: u64, into: &mut [u8]| {
                let from = memory.get(at as usize..at as usize + into.len());
                from.map(|from| into.copy_from_slice(from)).is_some()
            };
            exported(&mut read, name)
        };
        for x64 in [false, true] {
            let whole = module(x64, (0x2000, 0x100));
            assert_eq!(ask(&whole, "first"), Some(0x1234));
            for name in ["forwarder", "nowhere", "firs", "first2", ""] {
                assert_eq!(ask(&whole, name), None);
            }
            // A table that isn't there, one past the end and one that would take too much memory
            for table in [
                (0, 0),
                (0x2000, 0x1001),
                (0x2000, u32::MAX),
                (u32::MAX, u32::MAX),
            ] {
                assert_eq!(ask(&module(x64, table), "first"), None);
            }
        }
        assert_eq!(ask(&[], "first"), None);
        assert_eq!(ask(&[0xFF; 0x1000], "first"), None);
    }
}
