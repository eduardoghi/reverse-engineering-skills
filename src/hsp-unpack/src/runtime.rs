//! Whether the runtime at the start of an executable opens an archive.

use std::ops::Range;

use memchr::{memchr, memmem};

use crate::bytes::{u16_at, u32_at};
use crate::source::Source;

/// The options of the runtime (optmes in hsp3win.cpp and hsp3cl.cpp), which the tool that packs a
/// program fills in. A runtime with one of the letters of `UNPACKED` still in place opens a file
/// beside it. The offset of the archive, less 0x10000, follows in decimal, then the window size,
/// the checksum and the key, each in its own place.
const OPTIONS_SIZE: u64 = 36;
const OPTIONS_FIELDS: [u64; 15] = [0, 1, 2, 3, 4, 5, 6, 7, 9, 17, 20, 23, 26, 29, 32];
/// No official runtime reads fewer than these.
const OPTIONS_READ_BY_ALL: [u64; 4] = [0, 9, 29, 32];
const PE_32_BITS: u16 = 0x10b;
const PE_64_BITS: u16 = 0x20b;
const PAGE: u64 = 0x1000;
const SECTION_CODE: u32 = 0x2000_0000;
const SECTION_WRITABLE: u32 = 0x8000_0000;
const SECTION_SIZE: usize = 40;
/// The code of the largest official runtime has less than 2 MB.
const CODE_LIMIT: u64 = 4 << 20;
/// The loader refuses more.
const SECTION_LIMIT: u16 = 96;
const CHUNK: u64 = 1 << 20;

/// What starts also depends on two texts in the data of the runtime. The letters that it compares
/// with the options are less 48 each, and its code names them near the first use of the options.
const UNPACKED: [u8; 8] = *b"HSPHED~~";
const UNPACKED_LESS: u8 = 48;
const UNPACKED_REACH: usize = 64;
/// The letters of the name of the script are less 40 each. The code names it right before it checks
/// their sum, which other names have too.
const SCRIPT_NAME: &[u8] = b"START.AX";
const SCRIPT_NAME_LESS: u8 = 40;
const SCRIPT_NAME_SUM: u32 = 0x6cce_d385;
const SCRIPT_NAME_REACH: usize = 512;

/// The key in the options of the runtime, if they point to the archive at `pos`.
pub fn key(source: &mut Source, pos: u64) -> Result<Option<u32>, String> {
    if source.read(0, 2)? != b"MZ" {
        return Ok(None);
    }
    let options =
        read_options(source)?.filter(|options| opened_offset(options) == i64::try_from(pos).ok());
    Ok(options.map(|options| key_of(&options)))
}

fn read_options(source: &mut Source) -> Result<Option<Vec<u8>>, String> {
    let at = find_options(source)?;
    at.map(|at| source.read(at, OPTIONS_SIZE)).transpose()
}

fn key_of(options: &[u8]) -> u32 {
    u32_at(options, 32)
}

/// Refuses the archive at `pos` unless the runtime starts it, and returns the key in its options.
pub fn check(source: &mut Source, pos: u64) -> Result<u32, String> {
    let Some(options) = read_options(source)? else {
        return Err(format!(
            "the runtime was compressed or changed, or isn't an official one, so the archive at \
             {pos:#x} may not be what it starts. Look at it with --archive=OFFSET"
        ));
    };
    if opened_offset(&options) != i64::try_from(pos).ok() {
        return Err(format!(
            "the options of the runtime don't point to the archive at {pos:#x}, so it may start \
             another file, such as a start.ax or a data.dpm beside it"
        ));
    }
    if !adds_up(source, pos, &options)? {
        return Err(format!(
            "the archive at {pos:#x} doesn't add up to the checksum in the options of the runtime, \
             so the program stops before its script. Look at it with --archive=OFFSET"
        ));
    }
    Ok(key_of(&options))
}

/// Whether the runtime takes the archive, which it does if every byte from there to the end of the
/// file adds up to the checksum in its options (dpm_ini in dpmread.cpp and filepack.cpp).
fn adds_up(source: &mut Source, pos: u64, options: &[u8]) -> Result<bool, String> {
    let seed = u64::from(key_of(options) >> 24) / 7;
    let mut sum = 0_u64;
    for at in (pos..source.len()).step_by(CHUNK as usize) {
        let part = source.read(at, CHUNK)?;
        // 65,536 is a factor of the size of the counter, so wrapping leaves the 16 bits that count
        // as they are.
        sum = part
            .iter()
            .fold(sum, |sum, byte| sum.wrapping_add(u64::from(*byte) + seed));
    }
    Ok(sum & 0xffff == u64::from(u16_at(options, 29)))
}

/// Offset of the archive that the runtime opens with these options, or `None` if it opens a file
/// beside it or if they don't hold the whole number.
fn opened_offset(options: &[u8]) -> Option<i64> {
    // The tool that packs a program leaves zeros here. Any other byte could match a letter that the
    // loader changes.
    let (zeros, _) = options.split_at_checked(UNPACKED.len())?;
    let number = options.get(9..)?;
    if options.len() as u64 != OPTIONS_SIZE || zeros.iter().any(|byte| *byte != 0) {
        return None;
    }
    // atoi skips the spaces and stops at what isn't a digit. The runtime reads on past the options
    // without that.
    let spaces = number
        .iter()
        .take_while(|byte| matches!(byte, b' ' | b'\t'..=b'\r'));
    let number = number.get(spaces.count()..)?;
    let signs = usize::from(matches!(number, [b'+' | b'-', ..]));
    let digits = number.iter().skip(signs).take_while(|b| b.is_ascii_digit());
    let end = signs + digits.count();
    number.get(end)?;
    let number: i64 = str::from_utf8(number.get(..end)?).ok()?.parse().ok()?;
    number.checked_add(0x10000)
}

/// A section where the loader puts it, and where the file has it.
struct Section {
    memory: Range<u64>,
    raw: u64,
    is_writable: bool,
}

/// The program as the loader maps it.
struct Image {
    /// What the addresses in the code count from. In 64 bits that is the end of each instruction.
    base: Option<u64>,
    sections: Vec<Section>,
    code_start: u64,
    code: Vec<u8>,
}

/// Offset in the file of the options that the code of the runtime reads, or `None` when the code
/// doesn't settle it or when the data beside them makes it start something else.
///
/// The options sit at a fixed address, so the code names the address of each field. What the bytes
/// there look like proves nothing, since whoever edits the file can leave a normal block somewhere
/// else.
fn find_options(source: &mut Source) -> Result<Option<u64>, String> {
    let Some(image) = Image::map(source)? else {
        return Ok(None);
    };
    if !image.names_the_script(source)? {
        return Ok(None);
    }
    let Some((address, offset)) = image.options() else {
        return Ok(None);
    };
    let is_compared = image.compares_with_the_letters(source, address)?;
    Ok(is_compared.then_some(offset))
}

impl Image {
    /// `None` for what no official runtime has.
    fn map(source: &mut Source) -> Result<Option<Self>, String> {
        let header = u64::from(u32_at(&source.read(60, 4)?, 0));
        let pe = source.read(header, 60)?;
        let (count, optional_size, magic) = (u16_at(&pe, 6), u16_at(&pe, 20), u16_at(&pe, 24));
        let [entry, image_base, alignment] = [40, 52, 56].map(|at| u64::from(u32_at(&pe, at)));
        // Below a page the loader maps the file as it is.
        if !pe.starts_with(b"PE\0\0")
            || !matches!(magic, PE_32_BITS | PE_64_BITS)
            || alignment < PAGE
            || count > SECTION_LIMIT
        {
            return Ok(None);
        }
        let table_size = u64::from(count) * SECTION_SIZE as u64;
        let table = source.read(header + 24 + u64::from(optional_size), table_size)?;
        if table.len() as u64 != table_size {
            return Ok(None);
        }
        let mut sections = Vec::new();
        let (mut code, mut mapped) = (None, 0);
        for section in table.as_chunks::<SECTION_SIZE>().0 {
            let [virtual_size, start, size, raw] =
                [8, 12, 16, 20].map(|at| u64::from(u32_at(section, at)));
            let flags = u32_at(section, 36);
            if start < mapped {
                return Ok(None);
            }
            // The loader rounds the offset of a section down to a disk sector and maps whole pages.
            let raw = raw & !511;
            let size = match virtual_size {
                0 => size,
                _ => size.min(virtual_size.next_multiple_of(PAGE)),
            };
            mapped = start + size;
            let memory = start..mapped;
            let is_code = flags & SECTION_CODE != 0;
            if is_code {
                // An official runtime has one, where it starts. Another one could name whatever
                // suits a decoy and never run.
                if size > CODE_LIMIT || !memory.contains(&entry) {
                    return Ok(None);
                }
                code = Some((start, source.read(raw, size)?));
            }
            sections.push(Section {
                memory,
                raw,
                is_writable: !is_code && flags & SECTION_WRITABLE != 0,
            });
        }
        Ok(code.map(|(code_start, code)| Self {
            base: (magic == PE_32_BITS).then_some(image_base),
            sections,
            code_start,
            code,
        }))
    }

    /// Memory of the program, with zeros where the file has nothing.
    fn read(&self, source: &mut Source, address: u64, size: usize) -> Result<Vec<u8>, String> {
        let mut memory = vec![0; size];
        for section in &self.sections {
            let start = address.max(section.memory.start);
            let end = address.saturating_add(size as u64).min(section.memory.end);
            if start < end {
                let part = source.read(section.raw + start - section.memory.start, end - start)?;
                let target = memory.iter_mut().skip((start - address) as usize);
                target.zip(part).for_each(|(target, byte)| *target = byte);
            }
        }
        Ok(memory)
    }

    /// The addresses in `within` that this part of the code may name.
    fn named(&self, part: Range<usize>, within: Range<u64>) -> Vec<u64> {
        let start = self.code_start + part.start as u64;
        let code = self.code.get(part).unwrap_or_default();
        let words = code
            .array_windows()
            .map(|word| u64::from(u32::from_le_bytes(*word)));
        if let Some(base) = self.base {
            let named = base + within.start..base + within.end;
            return words
                .filter(|word| named.contains(word))
                .map(|word| word - base)
                .collect();
        }
        // The ModRM byte comes right before the operand, and the address counts from the end of
        // both.
        let operands = code.iter().zip(words.skip(1)).enumerate();
        operands
            .filter(|(_, (modrm, _))| **modrm & 0xc7 == 5)
            .map(|(at, (_, word))| (start + at as u64 + 5 + word) & 0xffff_ffff)
            .filter(|address| within.contains(address))
            .collect()
    }

    /// Whether start.ax is the name whose sum the code checks. Four bytes of code can look like an
    /// address that it doesn't use, so what tells the name is its sum.
    fn names_the_script(&self, source: &mut Source) -> Result<bool, String> {
        let sum = memmem::find(&self.code, &SCRIPT_NAME_SUM.to_le_bytes()).unwrap_or_default();
        let before = sum.saturating_sub(SCRIPT_NAME_REACH)..sum;
        let end = self.sections.last().map_or(0, |last| last.memory.end);
        let mut is_named = false;
        for address in self.named(before, 0..end) {
            let mut text = self.read(source, address, SCRIPT_NAME_REACH)?;
            text.truncate(memchr(0, &text).unwrap_or(text.len()));
            for letter in &mut text {
                *letter = letter.wrapping_add(SCRIPT_NAME_LESS);
            }
            if name_sum(&text) == SCRIPT_NAME_SUM {
                if text != SCRIPT_NAME {
                    return Ok(false);
                }
                is_named = true;
            }
        }
        Ok(is_named)
    }

    /// Address of the options and their offset in the file.
    fn options(&self) -> Option<(u64, u64)> {
        let writable = || self.sections.iter().filter(|section| section.is_writable);
        let span = writable().next()?.memory.start..writable().next_back()?.memory.end;
        let mut named = self.named(0..self.code.len(), span);
        named.sort_unstable();
        named.dedup();
        let is_named = |address| named.binary_search(&address).is_ok();
        let mut blocks = Vec::new();
        for &address in &named {
            let mut fields = OPTIONS_READ_BY_ALL.iter().map(|field| address + field);
            let section = writable().find(|section| {
                section.memory.contains(&address) && address + OPTIONS_SIZE <= section.memory.end
            });
            if let Some(section) = section
                && fields.all(is_named)
            {
                let fields = OPTIONS_FIELDS.iter().map(|field| address + field);
                let named = fields.filter(|address| is_named(*address)).count();
                blocks.push((named, address, section.raw + address - section.memory.start));
            }
        }
        // The addresses of the fields can also fit a block a few bytes away, with fewer of them.
        let &(most, best, offset) = blocks.iter().max()?;
        blocks
            .iter()
            .all(|&(named, address, _)| {
                address == best || named < most && address.abs_diff(best) < OPTIONS_SIZE
            })
            .then_some((best, offset))
    }

    /// Whether the letters that the options are compared with are the ones of an official runtime.
    /// They are right before the options, unless the code has them, as in 64 bits.
    fn compares_with_the_letters(&self, source: &mut Source, options: u64) -> Result<bool, String> {
        let Some(base) = self.base else {
            return Ok(true);
        };
        let letters = options.wrapping_sub(UNPACKED.len() as u64);
        let [options, named] =
            [options, letters].map(|address| (base.wrapping_add(address) as u32).to_le_bytes());
        let first_use = memmem::find(&self.code, &options).unwrap_or_default();
        let near = first_use.saturating_sub(UNPACKED_REACH)
            ..self.code.len().min(first_use + UNPACKED_REACH);
        let near = self.code.get(near).unwrap_or_default();
        Ok(memmem::find(near, &named).is_none()
            || self.read(source, letters, UNPACKED.len())?
                == UNPACKED.map(|letter| letter - UNPACKED_LESS))
    }
}

/// The sum by which the runtime checks the name of its script.
fn name_sum(name: &[u8]) -> u32 {
    name.iter().fold(0, |sum: u32, letter| {
        sum.wrapping_mul(17).wrapping_add(u32::from(*letter))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Addresses of the data, of the options at its end and of the code.
    const DATA: u32 = 0x2000;
    const OPTIONS: u32 = 0x11c00;
    const CODE: u32 = 0x10_0000;
    const BASE: u32 = 0x40_0000;
    const PE: usize = 0x8000;
    const TABLE: usize = PE + 24;
    const ARCHIVE: usize = 0x10024;

    fn put(data: &mut [u8], at: usize, bytes: &[u8]) {
        data[at..at + bytes.len()].copy_from_slice(bytes);
    }

    fn section(start: u32, memory: u32, size: u32, raw: u32, flags: u32) -> [u8; SECTION_SIZE] {
        let mut section = [0; SECTION_SIZE];
        let fields = [memory, start, size, raw].map(u32::to_le_bytes);
        put(&mut section, 8, fields.as_flattened());
        put(&mut section, 36, &flags.to_le_bytes());
        section
    }

    /// A runtime of 32 bits and its archive. The code names these addresses, the letters and the
    /// name of the script.
    fn runtime(named: &[u32]) -> Vec<u8> {
        let mut data = vec![0; ARCHIVE];
        put(&mut data, 60, &(PE as u32).to_le_bytes());
        put(&mut data, PE, b"PE\0\0");
        put(&mut data, PE + 6, &[2]);
        put(&mut data, PE + 24, &PE_32_BITS.to_le_bytes());
        let fields = [(40, CODE), (52, BASE), (56, PAGE as u32)];
        for (at, field) in fields {
            put(&mut data, PE + at, &field.to_le_bytes());
        }
        put(&mut data, PE + 20, &60_u16.to_le_bytes());
        let end = ARCHIVE as u32 - 0x400;
        let sections = [
            section(DATA, end, end, 0x400, SECTION_WRITABLE),
            section(CODE, 0x200, 0x200, 0x200, SECTION_CODE),
        ];
        put(&mut data, TABLE + 60, sections.as_flattened());
        let named = named.iter().chain(&[OPTIONS - 8, OPTIONS - 24]);
        let code: Vec<_> = named
            .flat_map(|address| (BASE + address).to_le_bytes())
            .collect();
        put(&mut data, 0x200, &code);
        put(
            &mut data,
            0x200 + code.len(),
            &SCRIPT_NAME_SUM.to_le_bytes(),
        );
        put(
            &mut data,
            ARCHIVE - 60,
            &SCRIPT_NAME.iter().map(|c| c - 40).collect::<Vec<_>>(),
        );
        put(&mut data, ARCHIVE - 44, &UNPACKED.map(|letter| letter - 48));
        put(&mut data, ARCHIVE - 36 + 9, b"36");
        put(&mut data, ARCHIVE - 36 + 29, &5_u16.to_le_bytes());
        data.extend([2, 3]);
        data
    }

    const FIELDS: [u32; 5] = [
        OPTIONS,
        OPTIONS + 9,
        OPTIONS + 17,
        OPTIONS + 29,
        OPTIONS + 32,
    ];

    fn starts(data: Vec<u8>) -> bool {
        check(&mut Source::from_bytes(data), ARCHIVE as u64).is_ok()
    }

    /// Whether the runtime still starts its archive with these bytes in place of its own.
    fn starts_with(at: usize, bytes: &[u8]) -> bool {
        let mut data = runtime(&FIELDS);
        put(&mut data, at, bytes);
        starts(data)
    }

    #[test]
    fn a_program_that_the_loader_maps_in_another_way_is_refused() {
        let table = TABLE + 60;
        assert!(starts(runtime(&FIELDS)));
        assert!(!starts_with(PE + 56, &0x800_u32.to_le_bytes()));
        // What the file has beyond the pages of a section isn't mapped.
        let size = CODE - DATA + 1;
        let end = ARCHIVE as u32 - 0x400;
        let data = |memory| section(DATA, memory, size, 0x400, SECTION_WRITABLE);
        assert!(starts_with(table, &data(end)));
        assert!(!starts_with(table, &data(0)));
        let code = |size| section(CODE, 0, size, 0x200, SECTION_CODE);
        assert!(starts_with(table + 40, &code(CODE_LIMIT as u32)));
        assert!(!starts_with(table + 40, &code(CODE_LIMIT as u32 + 1)));
        for (count, expected) in [(SECTION_LIMIT, true), (SECTION_LIMIT + 1, false)] {
            let mut data = runtime(&FIELDS);
            put(&mut data, PE + 6, &count.to_le_bytes());
            for index in 2..usize::from(count) {
                put(
                    &mut data,
                    table + 40 * index,
                    &section(CODE + 0x1000, 0, 0, 0, 0),
                );
            }
            assert_eq!(starts(data), expected);
        }
    }

    #[test]
    fn options_in_the_code_are_refused() {
        let place = CODE + 0x100;
        let mut data = runtime(&FIELDS.map(|field| field - OPTIONS + place));
        data.copy_within(ARCHIVE - 44..ARCHIVE, 0x300 - 8);
        let flags = SECTION_CODE | SECTION_WRITABLE;
        put(
            &mut data,
            TABLE + 100,
            &section(CODE, 0x200, 0x200, 0x200, flags),
        );
        assert!(!starts(data));
    }

    #[test]
    fn a_block_that_fits_other_fields_has_to_be_near_and_have_fewer() {
        let with = |distance: u32, count: usize| {
            let other = [0, 9, 29, 32, 17].map(|field| OPTIONS - distance + field);
            starts(runtime(&[&FIELDS[..], &other[..count]].concat()))
        };
        assert!(with(35, 4));
        assert!(!with(35, 5));
        assert!(!with(36, 4));
        assert!(with(36, 3));
    }

    #[test]
    fn the_name_is_taken_from_the_code_right_before_its_sum() {
        let mut data = runtime(&FIELDS);
        let name = 0x200 + 4 * 6;
        put(&mut data, name + 4, &[0; 4]);
        data.copy_within(0x200..0x220, 0x1000);
        for (distance, expected) in [(512, true), (513, false)] {
            let mut data = data.clone();
            put(
                &mut data,
                TABLE + 100,
                &section(CODE, 0x400, 0x400, 0x1000, SECTION_CODE),
            );
            put(
                &mut data,
                0x1000 + 24 + distance,
                &SCRIPT_NAME_SUM.to_le_bytes(),
            );
            assert_eq!(starts(data), expected, "{distance}");
        }
    }

    #[test]
    fn code_of_64_bits_names_addresses_after_a_modrm_byte() {
        for (modrm, expected) in [(0x05, true), (0x3d, true), (0x45, false), (0x04, false)] {
            let mut data = runtime(&FIELDS);
            put(&mut data, PE + 24, &PE_64_BITS.to_le_bytes());
            let mut code = Vec::new();
            for address in FIELDS.iter().chain(&[OPTIONS - 24]) {
                code.push(modrm);
                let end = CODE + code.len() as u32 + 4;
                code.extend(address.wrapping_sub(end).to_le_bytes());
            }
            code.extend(SCRIPT_NAME_SUM.to_le_bytes());
            put(&mut data, 0x200, &code);
            assert_eq!(starts(data), expected, "{modrm:#x}");
        }
    }

    #[test]
    fn options_are_read_as_atoi_reads_them() {
        let read = |number: &[u8]| {
            let mut options = [0; OPTIONS_SIZE as usize];
            options[9..9 + number.len()].copy_from_slice(number);
            opened_offset(&options)
        };
        assert_eq!(read(b"155648"), Some(0x36000));
        assert_eq!(read(b" \t\x0b+12x"), Some(0x1000c));
        assert_eq!(read(b"-12"), Some(0xfff4));
        for wrong in [
            &b""[..],
            b"x1",
            b"+-1",
            b"99999999999999999999",
            &[b'1'; 27],
        ] {
            assert_eq!(read(wrong), None, "{wrong:?}");
        }
        assert_eq!(opened_offset(&[0; 35]), None);
    }
}
