//! Finds the header of an installer and unpacks it with the method that its code has, reading only what it needs of the file.

use std::fs::File;
use std::io::{self, BufRead, BufReader, Read, Seek, SeekFrom};

use crate::unpack;

const MAGIC: &[u8; 16] = b"\xef\xbe\xad\xdeNullsoftInst";
const FIRST_HEADER: u64 = 28;
/// The installer reads itself in blocks of 512 bytes and takes the first that starts with a first header whose flags it
/// knows (loadHeaders in fileform.c of the exehead).
const HEADER_ALIGN: usize = 512;
const FH_FLAGS_MASK: u32 = 15;
const FH_FLAGS_UNINSTALL: u32 = 1;
const COMPRESSED_FLAG: u32 = 0x8000_0000;
/// The installer keeps the size of its file in 32 bits.
const MAX_FILE: u64 = u32::MAX as u64;
/// The longest header this tool unpacks.
const MAX_HEADER: u32 = 1 << 26;
/// Compressed data longer than twice the header plus this only wastes time.
const INPUT_ROOM: u64 = 1 << 16;
/// The fields before the first block (fileform.h).
pub const COMMON_HEADER: usize = 300;
pub const CALLBACKS_AT: usize = 108;
/// Where the common header keeps the path of the copy that an uninstaller makes of itself, before its command.
pub const SELF_COPY_AT: usize = 288;
pub const ENTRY_SIZE: usize = 28;
pub const PAGE_SIZE: usize = 64;
/// Where a page keeps the addresses of its code, and a section the address of its own.
pub const PAGE_CODE: usize = 8;
pub const SECTION_CODE: usize = 12;
/// Where the name of a section starts, after its other fields.
pub const SECTION_NAME: usize = 24;
/// How much of the file is in memory at a time while the first header is looked for.
const CHUNK: usize = 1 << 20;
/// How much of the compressed data is in memory at a time.
const INPUT_BUFFER: usize = 1 << 16;
/// How much of what comes before the first header is looked at. The code of the official builds is in the first MiB, and
/// an installer whose code or texts aren't all in that is refused.
const MAX_STUB: u64 = 1 << 24;
/// The sections with the code and the texts of the installer in every build.
const CODE_SECTIONS: [&[u8; 8]; 3] = [b".text\0\0\0", b".rdata\0\0", b".data\0\0\0"];
const RESOURCE_SECTION: &[u8; 8] = b".rsrc\0\0\0";
/// The loader of Windows reads a section in units of 512 bytes and maps it in whole pages.
const SECTOR: u32 = 512;
const PAGE: u32 = 0x1000;
const PE32_PLUS: u16 = 0x20b;

/// Texts in the code of the installer. Every build has the first one, in ASCII when it is an ANSI build, only the ones for a
/// solid stream have the second, and only the ones with NSIS_CONFIG_LOG the third, which LogSet writes.
const VERIFYING: &str = "verifying installer: %d%%";
const UNPACKING: &str = "unpacking data: %d%%";
const LOGGING: &str = "settings logging to %d";
/// The installer has this name since NSIS 3.06, where opcode 37 became LoadAndSetImage, which writes a variable. It was
/// SetBrandingImage, with a text in the same parameter.
const KNOWN_FOLDER: &[u8] = b"SHGetKnownFolderPath";
/// NSISBI, a fork for large installers, has other fields in the first header and in the instructions. It takes 7 flags there.
const NSISBI_FLAGS: u32 = !127;
/// What only the code of each method has. LZMA has the number of odds before the ones of the literals and their size in bytes
/// (LZMADecode.c), deflate the table of copy lengths (INFBLOCK.C) and bzip2 the size of the largest block.
const LZMA_ODDS: u32 = 1846;
const COPY_LENGTHS: [u16; 29] = [
    3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131,
    163, 195, 227, 258,
];
const BZIP2_BLOCK: u32 = 900_000;
/// The Unicode fork of NSIS 2 keeps a variable, a folder and a language string of a text after U+E001, U+E002 and U+E003, so
/// only its code has these numbers. Its opcodes differ from 44 on.
const FORK_CODES: [u32; 3] = [0xe001, 0xe002, 0xe003];
pub const FORK: &str =
    "this is an installer of the Unicode fork of NSIS 2, whose instructions have other numbers";

/// An error that says why the file isn't an installer this tool reads.
pub fn refuse<T>(text: impl Into<String>) -> io::Result<T> {
    Err(io::Error::other(text.into()))
}

/// Whether an error is about the machine, such as a disk that fails or too little memory, and not about the file.
fn is_of_the_system(error: &io::Error) -> bool {
    error.raw_os_error().is_some() || error.kind() == io::ErrorKind::OutOfMemory
}

pub fn u16_at(data: &[u8], at: usize) -> Option<u16> {
    Some(u16::from_le_bytes(*data.get(at..)?.first_chunk()?))
}

pub fn u32_at(data: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(*data.get(at..)?.first_chunk()?))
}

pub fn i32_at(data: &[u8], at: usize) -> Option<i32> {
    u32_at(data, at).map(|value| value as i32)
}

/// The offset in the header and the count of one of its eight blocks.
pub fn block(header: &[u8], index: usize) -> Option<(u32, u32)> {
    Some((
        u32_at(header, 4 + 8 * index)?,
        u32_at(header, 8 + 8 * index)?,
    ))
}

/// What follows each place of a byte, which is a fast way to look for something that starts with it.
fn after(data: &[u8], byte: u8) -> impl Iterator<Item = &[u8]> {
    let mut rest = data;
    std::iter::from_fn(move || {
        // Reading from a slice can't fail.
        rest.skip_until(byte).ok()?;
        (!rest.is_empty()).then_some(rest)
    })
}

fn holds(data: &[u8], mark: &[u8]) -> bool {
    mark.split_first()
        .is_some_and(|(&first, others)| after(data, first).any(|rest| rest.starts_with(others)))
}

/// Numbers of 16 bits as a file has them.
fn bytes(units: impl IntoIterator<Item = u16>) -> Vec<u8> {
    units.into_iter().flat_map(u16::to_le_bytes).collect()
}

/// How the data of an installer is compressed.
#[derive(Clone, Copy)]
pub enum Method {
    Lzma,
    Deflate,
    Bzip2,
}

/// What an installer says about itself in its code and in its first header.
#[derive(Default)]
pub struct Build {
    /// None when the code doesn't tell it, as in a packed one.
    pub method: Option<Method>,
    /// Whether the header and the files are one stream.
    solid: bool,
    ansi: bool,
    /// Whether it is of the Unicode fork of NSIS 2.
    fork: bool,
    /// Whether it is of a build with NSIS_CONFIG_LOG.
    pub logs: bool,
    /// Whether it is of NSIS 3.06 or later.
    pub loads_image: bool,
    /// Whether it is an uninstaller, which the first header tells.
    pub uninstalls: bool,
    /// The size of a section, or 0 when the code doesn't show it.
    pub section_size: usize,
}

/// The header that the installer uses, and what its code says about it.
pub fn read(file: &mut File) -> io::Result<(Vec<u8>, Build)> {
    let total = file.seek(SeekFrom::End(0))?;
    if total > MAX_FILE {
        return refuse(format!(
            "larger than {MAX_FILE} bytes, which an installer can't be"
        ));
    }
    let (start, first) = first_header(file, total)?;
    let mut build = read_build(&read_at(file, 0, start.min(MAX_STUB))?)?;
    build.uninstalls = u32_at(&first, 0).is_some_and(|flags| flags & FH_FLAGS_UNINSTALL != 0);
    if build.ansi {
        return refuse(
            "the code of this installer is of an ANSI build, only Unicode ones can be read",
        );
    }
    if build.fork {
        return refuse(FORK);
    }
    let size = u32_at(&first, 20).unwrap_or(0);
    let following = u32_at(&first, 24).unwrap_or(0);
    if u64::from(following) > total - start {
        return refuse(
            "the first header declares more data than the file holds, so the installer refuses it",
        );
    }
    if size == 0 {
        return refuse("header size makes no sense");
    }
    if size > MAX_HEADER {
        return refuse(format!(
            "the header has {size} bytes, more than the {MAX_HEADER} that this reads"
        ));
    }
    let header = read_header(file, start + FIRST_HEADER, total, size, &build)?;
    Ok((header, build))
}

/// The bytes of the file from an offset on, fewer than `length` when it ends before.
fn read_at(file: &mut File, at: u64, length: u64) -> io::Result<Vec<u8>> {
    let mut data = Vec::with_capacity(length.min(CHUNK as u64) as usize);
    file.seek(SeekFrom::Start(at))?;
    file.take(length).read_to_end(&mut data)?;
    Ok(data)
}

/// The first header that the installer itself would use, with its offset.
fn first_header(file: &mut File, total: u64) -> io::Result<(u64, [u8; FIRST_HEADER as usize])> {
    let mut elsewhere = None;
    // The installer takes the offset 0 as none found.
    for base in (HEADER_ALIGN as u64..total).step_by(CHUNK) {
        let chunk = read_at(file, base, CHUNK as u64 + FIRST_HEADER)?;
        for (index, block) in chunk.chunks(HEADER_ALIGN).enumerate() {
            if let Some(first) = block.first_chunk()
                && first[4..20] == MAGIC[..]
                && u32_at(first, 0).is_some_and(|flags| flags & !FH_FLAGS_MASK == 0)
            {
                return Ok((base + (index * HEADER_ALIGN) as u64, *first));
            }
        }
        if elsewhere.is_none() {
            let found = after(&chunk, MAGIC[0]).find(|rest| rest.starts_with(&MAGIC[1..]));
            elsewhere = found.map(|rest| base + (chunk.len() - rest.len() - 1) as u64);
        }
    }
    match elsewhere.and_then(|at| at.checked_sub(4)) {
        Some(at) if at.is_multiple_of(HEADER_ALIGN as u64) => {
            let flags = u32_at(&read_at(file, at, 4)?, 0).unwrap_or(0);
            refuse(format!(
                "the NSIS header at {at:#x} has flags this doesn't know, {flags:#x}, so it isn't of an official build"
            ))
        }
        // Anything else, such as a header hidden in a resource, is never run.
        Some(at) => refuse(format!(
            "the only NSIS header, at {at:#x}, isn't at a multiple of {HEADER_ALIGN}, where the installer looks for it"
        )),
        None => refuse("no NSIS header found"),
    }
}

/// The header block, from a stored, a compressed or a solid installer.
fn read_header(
    file: &mut File,
    at: u64,
    end: u64,
    size: u32,
    build: &Build,
) -> io::Result<Vec<u8>> {
    if let Some(method) = build.method {
        return header_block(file, at, end, size, method, build.solid);
    }
    // Every way is tried, since the start of the data doesn't tell them apart. The first bytes of a solid LZMA stream,
    // 5d 00 00 80, also read as the compressed flag.
    let mut found: Option<Vec<u8>> = None;
    for method in [Method::Lzma, Method::Deflate] {
        for solid in [true, false] {
            match header_block(file, at, end, size, method, solid) {
                Ok(plain) if found.as_ref().is_some_and(|other| *other != plain) => {
                    return refuse(
                        "the header reads in more than one way, and the code of the installer, which is packed or isn't the \
                         usual one, doesn't say which one it uses, so this may be a decoy",
                    );
                }
                Ok(plain) => found = Some(plain),
                Err(error) if is_of_the_system(&error) => return Err(error),
                Err(_) => {}
            }
        }
    }
    found.map_or_else(
        || refuse("the header isn't LZMA or deflate, or it is corrupt"),
        Ok,
    )
}

/// The header at the start of the data of an installer with the code of this method.
fn header_block(
    file: &mut File,
    at: u64,
    end: u64,
    size: u32,
    method: Method,
    solid: bool,
) -> io::Result<Vec<u8>> {
    let length = size as usize;
    let (inside, plain) = if solid {
        let mut plain = decode(file, at, end - at, length + 4, method, true)?;
        let inside = u32_at(&plain, 0).unwrap_or(0);
        plain.drain(..4);
        (inside, plain)
    } else {
        let inside = u32_at(&read_at(file, at, 4)?, 0).unwrap_or(0);
        let packed = u64::from(inside & !COMPRESSED_FLAG);
        if inside & COMPRESSED_FLAG != 0 && at + 4 + packed <= end {
            return decode(file, at + 4, packed, length, method, false);
        }
        (inside, read_at(file, at + 4, size.into())?)
    };
    if inside != size || plain.len() < length {
        return refuse(
            "the header is cut or isn't of the size that the first header declares, which no compiler writes",
        );
    }
    Ok(plain)
}

/// The first bytes that a part of the file gives, all of them or an error.
fn decode(
    file: &mut File,
    at: u64,
    packed: u64,
    length: usize,
    method: Method,
    solid: bool,
) -> io::Result<Vec<u8>> {
    file.seek(SeekFrom::Start(at))?;
    let data = file.take(packed.min(INPUT_ROOM + 2 * length as u64));
    let plain = match method {
        Method::Lzma => unpack::lzma(data, length),
        Method::Deflate => {
            unpack::deflate(BufReader::with_capacity(INPUT_BUFFER, data), length, solid)
        }
        Method::Bzip2 => {
            return refuse("the header is compressed with bzip2, which this doesn't read");
        }
    };
    match plain {
        Err(error) if !is_of_the_system(&error) => refuse(
            "the header is corrupt, or only the installer can unpack it, so this may be a decoy",
        ),
        plain => plain,
    }
}

/// What Windows loads from the file of the program that comes before the data.
#[derive(Default)]
struct Program<'a> {
    /// The pieces of the sections that hold the code in every build, by name.
    code: [Vec<&'a [u8]>; 3],
    /// The pieces of every section but the resources.
    loaded: Vec<&'a [u8]>,
    /// Whether it isn't laid out as compilers write it, so what is loaded may be something else.
    odd: bool,
}

/// The bytes of the ranges, each one only once, so what many sections share is looked at once.
fn apart(stub: &[u8], mut ranges: Vec<(usize, usize)>) -> Vec<&[u8]> {
    ranges.sort_unstable();
    let mut merged: Vec<(usize, usize)> = Vec::new();
    for (start, end) in ranges {
        match merged.last_mut() {
            Some(last) if start < last.1 => last.1 = last.1.max(end),
            _ if start < end => merged.push((start, end)),
            _ => {}
        }
    }
    let pieces = merged
        .into_iter()
        .filter_map(|(start, end)| stub.get(start..end));
    pieces.collect()
}

/// What Windows loads from the file of the program that comes before the data, by the PE format. Anything else, such as
/// the resources, what no section maps or what follows the program, can change while the code stays the same.
fn program_parts(stub: &[u8]) -> io::Result<Program<'_>> {
    let outside = || {
        refuse(format!(
            "the code of this installer isn't all before its data and in the first {MAX_STUB} bytes of the file, which is \
             all that this looks at"
        ))
    };
    let pe = u32_at(stub, 0x3c).unwrap_or(0) as usize;
    // The headers of a program take 26 bytes up to the number that tells a 32-bit one.
    if stub.starts_with(b"MZ") && pe.saturating_add(26) > stub.len() {
        return outside();
    }
    let Some(headers) = stub.get(pe..).filter(|rest| rest.starts_with(b"PE\0\0")) else {
        return Ok(Program::default());
    };
    if u16_at(headers, 24) == Some(PE32_PLUS) {
        // The table of blocks has offsets of 8 bytes there.
        return refuse(
            "the code of this installer is of a 64-bit build, only 32-bit ones can be read",
        );
    }
    let count = usize::from(u16_at(headers, 6).unwrap_or(0));
    let table = 24 + usize::from(u16_at(headers, 20).unwrap_or(0));
    let Some(table) = headers.get(table..table + 40 * count) else {
        return outside();
    };
    // The loader reads these at the same places whatever size the optional header says it has.
    let field = |at| u32_at(headers, at).unwrap_or(0);
    let mut odd = false;
    let mut section_alignment = field(56);
    if section_alignment != PAGE {
        (section_alignment, odd) = (PAGE, true);
    }
    let mut file_alignment = field(60);
    if !file_alignment.is_power_of_two() || !(SECTOR..=section_alignment).contains(&file_alignment)
    {
        (file_alignment, odd) = (SECTOR, true);
    }
    let resources = if field(116) > 2 { field(136) } else { 0 };
    let in_memory = |size: u32| u64::from(size).next_multiple_of(section_alignment.into());
    let mut end = 0;
    let mut code: [Vec<(usize, usize)>; 3] = Default::default();
    let mut loaded = Vec::new();
    for section in table.as_chunks::<40>().0 {
        let value = |at| u32_at(section, at).unwrap_or(0);
        let (size, address, raw, offset) = (value(8), value(12), value(16), value(20));
        let memory = if size != 0 { size } else { raw };
        odd |= u64::from(address) < end;
        end = u64::from(address) + in_memory(memory);
        // Resources are told by their name and by where the headers say they start, and only they are left out.
        if section.starts_with(RESOURCE_SECTION) && resources == address {
            continue;
        }
        // The whole pages of the section are mapped, so what the file has after its size in memory is too, and a size of 0
        // in memory stands for the one in the file.
        let mut mapped = u64::from(raw).next_multiple_of(file_alignment.into());
        if size != 0 {
            mapped = mapped.min(in_memory(size));
        }
        // Compilers write both sizes, and the one in the file in multiples of its alignment. What Windows makes of others
        // isn't in the format, so they are read as it is known to load them, and refused.
        odd |= raw != 0 && (size == 0 || raw % file_alignment != 0);
        // The headers are at the start of the file, so no section has its data there.
        odd |= mapped != 0 && (offset == 0 || offset % SECTOR != 0);
        let past = mapped != 0 && u64::from(offset) + mapped > stub.len() as u64;
        let index = CODE_SECTIONS
            .iter()
            .position(|name| section.starts_with(*name));
        if past && index.is_some() {
            return outside();
        }
        odd |= past;
        let to = (u64::from(offset) + mapped).min(stub.len() as u64) as usize;
        let place = (offset as usize, to);
        if let Some(places) = index.and_then(|index| code.get_mut(index)) {
            // Compilers write one section of each name.
            odd |= !places.is_empty();
            places.push(place);
        }
        loaded.push(place);
    }
    Ok(Program {
        code: code.map(|places| apart(stub, places)),
        loaded: apart(stub, loaded),
        odd,
    })
}

/// What the code of the installer says about it. Packed code says nothing.
fn read_build(stub: &[u8]) -> io::Result<Build> {
    let program = program_parts(stub)?;
    let parts = || program.code.iter().flatten();
    let has = |mark: &[u8]| parts().any(|part| holds(part, mark));
    let has_text = |text: &str| has(&bytes(text.encode_utf16()));
    let has_number = |number: u32| has(&number.to_le_bytes());
    let method = match (
        has_number(LZMA_ODDS) && has_number(2 * LZMA_ODDS),
        has(&bytes(COPY_LENGTHS)),
        has_number(BZIP2_BLOCK),
    ) {
        (true, false, false) => Some(Method::Lzma),
        (false, true, false) => Some(Method::Deflate),
        (false, false, true) => Some(Method::Bzip2),
        _ => None,
    };
    // The installer reaches a section with imul r32, r32, size, and no other number that the official builds multiply by is
    // larger.
    let numbers = parts().flat_map(|part| after(part, 0x69));
    let sizes = numbers.filter_map(|rest| match *rest {
        [0xc0..=0xff, low, high, 0, 0, ..] => Some(u16::from_le_bytes([low, high]).into()),
        _ => None,
    });
    // NSISBI is told by .text alone, and deflate by the other two sections, so without .text it can be either.
    let [text, ..] = &program.code;
    let method =
        method.filter(|_| !text.is_empty() && has_text(VERIFYING) && !has_number(NSISBI_FLAGS));
    // Compilers put these texts only in the sections that have the code.
    let wide = [VERIFYING, UNPACKING, LOGGING].map(|text| bytes(text.encode_utf16()));
    let strayed = wide
        .iter()
        .map(Vec::as_slice)
        .chain([VERIFYING.as_bytes(), KNOWN_FOLDER])
        .any(|mark| program.loaded.iter().any(|part| holds(part, mark)) && !has(mark));
    if method.is_some() && (program.odd || strayed) {
        return refuse(
            "the program of this installer is laid out as no compiler writes it, so what Windows loads of it can't be told",
        );
    }
    Ok(Build {
        method,
        solid: has_text(UNPACKING),
        ansi: has(VERIFYING.as_bytes()),
        fork: FORK_CODES.into_iter().all(has_number),
        logs: has_text(LOGGING),
        loads_image: has(KNOWN_FOLDER),
        uninstalls: false,
        section_size: sizes.max().unwrap_or(0),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn everything_after_a_byte_is_looked_at() {
        let found: Vec<&[u8]> = after(b"xaxxb", b'x').collect();
        assert_eq!(found, [&b"axxb"[..], b"xb", b"b"]);
        assert_eq!(after(b"ab", b'x').count(), 0);
    }

    /// A program of 32 bits laid out as a compiler does, with sections of these names, sizes in memory and contents.
    fn program(sections: &[(&[u8; 8], u32, &[u8])]) -> Vec<u8> {
        let mut program = vec![0; 0x400];
        put(&mut program, 0, b"MZ");
        put(&mut program, 0x3c, &[64]);
        put(&mut program, 64, b"PE\0\0");
        put(&mut program, 70, &[sections.len() as u8]);
        put(&mut program, 84, &[0xe0, 0, 2, 0, 0x0b, 1]);
        field(&mut program, 120, 0x1000);
        field(&mut program, 124, 0x200);
        field(&mut program, 180, 16);
        let mut address = 0x1000;
        for (index, (name, size, content)) in sections.iter().enumerate() {
            let at = entry(index);
            let raw = content.len().next_multiple_of(0x200);
            put(&mut program, at, *name);
            field(&mut program, at + 8, *size);
            field(&mut program, at + 12, address);
            field(&mut program, at + 16, raw as u32);
            let offset = program.len();
            field(&mut program, at + 20, offset as u32);
            program.extend(*content);
            program.resize(offset + raw, 0);
            address += size.max(&1).next_multiple_of(0x1000);
        }
        program
    }

    /// Where the entry of a section is.
    fn entry(index: usize) -> usize {
        312 + 40 * index
    }

    fn put(program: &mut [u8], at: usize, value: &[u8]) {
        program[at..at + value.len()].copy_from_slice(value);
    }

    fn field(program: &mut [u8], at: usize, value: u32) {
        put(program, at, &value.to_le_bytes());
    }

    /// The length of what is read of each of the three sections of code and of all of them.
    fn lengths(program: &[u8]) -> ([usize; 3], usize) {
        let parts = program_parts(program).unwrap();
        let sum = |pieces: &[&[u8]]| pieces.iter().map(|piece| piece.len()).sum();
        let [text, texts, data] = &parts.code;
        ([sum(text), sum(texts), sum(data)], sum(&parts.loaded))
    }

    #[test]
    fn sections_are_read_as_windows_loads_them() {
        let text: (&[u8; 8], u32, &[u8]) = (b".text\0\0\0", 100, &[1; 100]);
        let second = |name, size, length| {
            program(&[
                text,
                (name, size, &vec![2; length]),
                (b".data\0\0\0", 0, &[]),
            ])
        };
        let texts = b".rdata\0\0";
        // The whole page is mapped, up to what the file has for the section, which is rounded up to its alignment.
        assert_eq!(lengths(&second(texts, 100, 200)), ([512, 512, 0], 1024));
        assert_eq!(
            lengths(&second(texts, 1, 0x2000)),
            ([512, 0x1000, 0], 0x1200)
        );
        // The size in the file is rounded up to its alignment.
        let mut short = second(texts, 100, 200);
        field(&mut short, entry(1) + 16, 16);
        assert_eq!(lengths(&short), ([512, 512, 0], 1024));
        assert!(program_parts(&short).unwrap().odd);
        // A size of 0 in memory stands for the one in the file.
        assert_eq!(
            lengths(&second(texts, 0, 0x2000)),
            ([512, 0x2000, 0], 0x2200)
        );
        // Within a page, so that nothing overlaps.
        assert!(program_parts(&second(texts, 0, 200)).unwrap().odd);
        assert!(!program_parts(&second(texts, 100, 200)).unwrap().odd);
        // A section with another name is only among all of them, and one of the same name adds to it.
        assert_eq!(
            lengths(&second(b".ndata\0\0", 100, 200)),
            ([512, 0, 0], 1024)
        );
        assert_eq!(
            lengths(&second(b".text\0\0\0", 100, 200)),
            ([1024, 0, 0], 1024)
        );
        // The resources are left out when the headers say that they are there.
        let mut resources = second(b".rsrc\0\0\0", 100, 200);
        assert_eq!(lengths(&resources), ([512, 0, 0], 1024));
        field(&mut resources, 64 + 136, 0x2010);
        assert_eq!(lengths(&resources), ([512, 0, 0], 1024));
        field(&mut resources, 64 + 136, 0x2000);
        assert_eq!(lengths(&resources), ([512, 0, 0], 512));
        assert_eq!(lengths(b"MZ nothing else, and no PE signature").1, 0);
        // What many sections share is read once.
        let mut shared = second(texts, 100, 200);
        field(&mut shared, entry(1) + 20, 0x400);
        assert_eq!(lengths(&shared).1, 512);
    }

    #[test]
    fn code_that_is_not_all_in_what_is_read_is_refused() {
        let own = program(&[
            (b".text\0\0\0", 100, &[1; 100]),
            (b".data\0\0\0", 100, &[2; 100]),
        ]);
        assert!(program_parts(&own).is_ok());
        // The end of the second section, the table, the headers, and where they are said to be.
        for stub in [&own[..own.len() - 1], &own[..entry(2) - 1], &own[..80]] {
            assert!(program_parts(stub).is_err(), "{}", stub.len());
        }
        let mut far = own.clone();
        field(&mut far, 0x3c, 1 << 30);
        assert!(program_parts(&far).is_err());
        // Without the signature of a program it isn't one, wherever the headers are said to be.
        put(&mut far, 0, b"XX");
        assert!(program_parts(&far).is_ok());
        // A section with nothing in the file has nothing to be read.
        let mut empty = own;
        field(&mut empty, entry(1) + 16, 0);
        field(&mut empty, entry(1) + 20, 1 << 30);
        assert!(program_parts(&empty).is_ok());
    }

    #[test]
    fn a_text_in_another_section_is_refused() {
        let wide = |text: &str| bytes(text.encode_utf16());
        let odds = [LZMA_ODDS, 2 * LZMA_ODDS].map(u32::to_le_bytes).concat();
        let (verifying, logging) = (wide(VERIFYING), wide(LOGGING));
        let read = |name| {
            read_build(&program(&[
                (b".text\0\0\0", 8, &odds),
                (b".rdata\0\0", 100, &verifying),
                (name, 100, &logging),
            ]))
        };
        assert!(read(b".data\0\0\0").unwrap().logs);
        assert!(read(b".xdata\0\0").is_err());
    }

    #[test]
    fn a_layout_that_no_compiler_writes_is_told() {
        let own = program(&[
            (b".text\0\0\0", 100, &[1; 100]),
            (b".other\0\0", 100, &[2; 100]),
        ]);
        assert!(!program_parts(&own).unwrap().odd);
        let text = (b".text\0\0\0", 100, &[1; 100][..]);
        assert!(program_parts(&program(&[text, text])).unwrap().odd);
        // With one section, so that nothing overlaps.
        let mut coarse = program(&[text]);
        field(&mut coarse, 120, 0x2000);
        assert!(program_parts(&coarse).unwrap().odd);
        let changes = [
            (120, 0x200),
            (124, 0),
            (124, 0x2000),
            (entry(1) + 12, 0x1000),
            (entry(1) + 20, 0),
            (entry(1) + 20, 0x5f0),
            // A section that isn't of the code goes past what is read.
            (entry(1) + 20, 0x800),
        ];
        for (at, value) in changes {
            let mut program = own.clone();
            field(&mut program, at, value);
            assert!(program_parts(&program).unwrap().odd, "{at} {value:#x}");
        }
    }
}
