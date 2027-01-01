//! Finds the header of an installer and unpacks it with the method that its code has, reading only what it needs of the file.

use std::fs::File;
use std::io::{self, BufRead, BufReader, Read, Seek, SeekFrom};
use std::ops::Range;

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
const CODE_SECTIONS: [&[u8]; 3] = [b".text", b".rdata", b".data"];
/// The sections of the programs that the NSIS compiler writes, in order, by the official stubs and the ones that Debian and
/// MSYS2 build. Each may also end with .reloc.
const LAYOUTS: [&str; 3] = [
    ".text .rdata .data .ndata .rsrc",
    ".text .rdata .data .idata .ndata .rsrc",
    ".text .data .rdata .bss .idata .ndata .rsrc",
];
/// The loader of Windows reads a section in units of 512 bytes and maps it in whole pages.
const SECTOR: u32 = 512;
const PAGE: u32 = 0x1000;
const EXECUTABLE: u32 = 0x2000_0000;
/// The sections of the longest of those, with .reloc. A table can say it has up to 65,535, so no more than this are looked
/// at.
const MOST_SECTIONS: usize = 8;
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

/// Where a mark is in the data.
fn places<'a>(data: &'a [u8], mark: &'a [u8]) -> impl Iterator<Item = usize> + 'a {
    mark.split_first()
        .into_iter()
        .flat_map(move |(&first, others)| {
            after(data, first)
                .filter(move |rest| rest.starts_with(others))
                .map(move |rest| data.len() - rest.len() - 1)
        })
}

fn holds(data: &[u8], mark: &[u8]) -> bool {
    places(data, mark).next().is_some()
}

/// Where each imul r32, r32, number with a number of 16 bits is, and the number.
fn multiplications(data: &[u8]) -> impl Iterator<Item = (usize, u16)> {
    after(data, 0x69).filter_map(|rest| match *rest {
        [0xc0..=0xff, low, high, 0, 0, ..] => {
            Some((data.len() - rest.len() - 1, u16::from_le_bytes([low, high])))
        }
        _ => None,
    })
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

/// What the program that comes before the data has of the code.
#[derive(Default)]
struct Program {
    /// Where the file has the sections that hold the code in every build.
    code: Vec<Range<usize>>,
    /// Where it has the headers and the resources.
    others: Vec<Range<usize>>,
    /// Whether .text has something, since some marks tell something only with it.
    text: bool,
    /// Whether it is laid out as the NSIS compiler writes it, which is when what is in `code` is what runs.
    written: bool,
}

/// The name of the section of an entry of the table, which fills 8 bytes with zeros after it.
fn section_name(entry: &[u8; 40]) -> &[u8] {
    let name = entry.get(..8).unwrap_or_default();
    let length = name
        .iter()
        .rposition(|&byte| byte != 0)
        .map_or(0, |at| at + 1);
    name.get(..length).unwrap_or_default()
}

/// Reads the program by the PE format.
fn program_parts(stub: &[u8]) -> io::Result<Program> {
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
    // The alignments in memory and in the file.
    let field = |at| u32_at(headers, at).unwrap_or(0);
    let mut program = Program {
        written: count <= MOST_SECTIONS && field(56) == PAGE && field(60) == SECTOR,
        ..Program::default()
    };
    let mut names = Vec::new();
    let mut variables = Vec::new();
    let mut due = u64::from(PAGE);
    // Where the data of the sections so far ends in the file.
    let mut end = 0;
    let sections = table.as_chunks::<40>().0.iter().take(MOST_SECTIONS);
    for (index, section) in sections.enumerate() {
        let value = |at| u32_at(section, at).unwrap_or(0);
        let (size, address, raw, offset) = (value(8), value(12), value(16), value(20));
        let name = section_name(section);
        let pages = u64::from(size).next_multiple_of(PAGE.into());
        let (start, length) = (offset as usize, raw as usize);
        let data = stub.get(start..).unwrap_or_default();
        // One after the other in memory, each with its data in whole sectors after the headers, and only the first one runs.
        // The data of the three with the code is also one after the other in the file.
        program.written &= size != 0
            && u64::from(address) == due
            && raw % SECTOR == 0
            && u64::from(raw) <= pages
            && (raw == 0 || offset != 0 && offset % SECTOR == 0)
            && (value(36) & EXECUTABLE != 0) == (index == 0)
            && (raw == 0 || !(1..=2).contains(&index) || start == end);
        due = u64::from(address) + pages;
        if raw != 0 {
            end = start.saturating_add(length);
        }
        if index == 0 {
            program.others.push(0..start);
        }
        if name == b".rsrc" {
            program.others.push(start..start.saturating_add(length));
        }
        if matches!(name, b".ndata" | b".bss") && raw != 0 {
            variables.push(start..start.saturating_add(length));
        }
        let first = !names.contains(&name);
        names.push(name);
        if !first || !CODE_SECTIONS.contains(&name) {
            continue;
        }
        // The whole pages are mapped, so what the file has after the size in memory is there too.
        let mapped = u64::from(raw).min(pages) as usize;
        if mapped != 0 {
            if data.len() < mapped {
                return outside();
            }
            program.code.push(start..start + mapped);
            program.text |= name == b".text";
        }
    }
    let names = names.join(&b' ');
    let names = names.strip_suffix(b" .reloc").unwrap_or(&names);
    program.written &= LAYOUTS.iter().any(|layout| layout.as_bytes() == names);
    // The variables have only zeros in the file, which are looked for when the rest of the layout is the one.
    if program.written {
        for range in variables {
            let Some(data) = stub.get(range) else {
                return outside();
            };
            program.written &= data.iter().all(|&byte| byte == 0);
        }
    }
    Ok(program)
}

/// Whether each of these places of something of this length is all in one of the ranges.
fn all_within<'a>(
    mut places: impl Iterator<Item = usize>,
    length: usize,
    ranges: impl Iterator<Item = &'a Range<usize>> + Clone,
) -> bool {
    places.all(|at| {
        ranges
            .clone()
            .any(|range| range.start <= at && at + length <= range.end)
    })
}

/// Whether what tells something about a build is only where an installer as the compiler writes it may have it.
fn marks_in_place(stub: &[u8], program: &Program) -> bool {
    let wide = |text: &str| bytes(text.encode_utf16());
    let number = |number: u32| number.to_le_bytes().to_vec();
    let texts = [
        wide(VERIFYING),
        VERIFYING.into(),
        wide(UNPACKING),
        wide(LOGGING),
        KNOWN_FOLDER.to_vec(),
        bytes(COPY_LENGTHS),
    ];
    let numbers = [LZMA_ODDS, 2 * LZMA_ODDS, BZIP2_BLOCK, NSISBI_FLAGS]
        .into_iter()
        .chain(FORK_CODES);
    // Whoever builds the installer chooses what is in the headers and the resources, such as the version, so what is there
    // is neither counted nor held against it.
    let allowed = program.code.iter().chain(&program.others);
    texts
        .into_iter()
        .chain(numbers.map(number))
        .all(|mark| all_within(places(stub, &mark), mark.len(), allowed.clone()))
        && all_within(multiplications(stub).map(|(at, _)| at), 6, allowed.clone())
}

/// What the code of the installer says about it. Packed code says nothing.
fn read_build(stub: &[u8]) -> io::Result<Build> {
    let program = program_parts(stub)?;
    // Every build has this text. With it, a program laid out in another way may run something else than what is read here.
    let wide = bytes(VERIFYING.encode_utf16());
    if !program.written && (holds(stub, &wide) || holds(stub, VERIFYING.as_bytes())) {
        return refuse(
            "the program before the data isn't laid out as the NSIS compiler writes it, so what Windows loads of it can't be told",
        );
    }
    if program.written && !marks_in_place(stub, &program) {
        return refuse(
            "the program before the data has outside its code what tells how the installer reads itself, so that can't be told",
        );
    }
    let code = || {
        program
            .code
            .iter()
            .map(|range| stub.get(range.clone()).unwrap_or_default())
    };
    let has = |mark: &[u8]| code().any(|section| holds(section, mark));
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
    let sizes = code()
        .flat_map(multiplications)
        .map(|(_, size)| size.into());
    // NSISBI is told by .text alone, and deflate by the other two sections, so without .text it can be either.
    let method =
        method.filter(|_| program.text && has_text(VERIFYING) && !has_number(NSISBI_FLAGS));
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

    const NAMES: [&str; 5] = [".text", ".rdata", ".data", ".ndata", ".rsrc"];

    /// A program of 32 bits with sections of these names and contents, one after the other. Only the first one runs.
    fn program(sections: &[(&str, &[u8])]) -> Vec<u8> {
        let mut program = vec![0; 0x400];
        put(&mut program, 0, b"MZ");
        put(&mut program, 0x3c, &[64]);
        put(&mut program, 64, b"PE\0\0");
        put(&mut program, 70, &[sections.len() as u8]);
        put(&mut program, 84, &[0xe0, 0, 2, 0, 0x0b, 1]);
        field(&mut program, 120, 0x1000);
        field(&mut program, 124, 0x200);
        let mut address = 0x1000;
        for (index, (name, content)) in sections.iter().enumerate() {
            let at = entry(index);
            let (size, raw) = (content.len().max(1), content.len().next_multiple_of(0x200));
            put(&mut program, at, name.as_bytes());
            field(&mut program, at + 8, size as u32);
            field(&mut program, at + 12, address);
            field(&mut program, at + 16, raw as u32);
            let offset = program.len();
            field(&mut program, at + 20, offset as u32);
            let flags = if index == 0 { 0x6000_0020 } else { 0x4000_0040 };
            field(&mut program, at + 36, flags);
            program.extend(*content);
            program.resize(offset + raw, 0);
            address += size.next_multiple_of(0x1000) as u32;
        }
        program
    }

    /// A program laid out as the NSIS compiler writes it, with these in its sections of code.
    fn standard(text: &[u8], texts: &[u8], data: &[u8]) -> Vec<u8> {
        let contents = [text, texts, data, &[], &[]];
        program(&NAMES.into_iter().zip(contents).collect::<Vec<_>>())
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

    /// The sections of code as they are read.
    fn code(stub: &[u8]) -> Vec<Range<usize>> {
        program_parts(stub).unwrap().code
    }

    #[test]
    fn sections_are_read_as_windows_maps_them() {
        let own = standard(&[1; 100], &[2; 0x1000], &[3; 100]);
        let parts = program_parts(&own).unwrap();
        assert!(parts.written && parts.text);
        assert_eq!(parts.code, [0x400..0x600, 0x600..0x1600, 0x1600..0x1800]);
        // What the file has after the size in memory is mapped too.
        let mut longer = own.clone();
        field(&mut longer, entry(0) + 8, 1);
        assert_eq!(code(&longer), parts.code);
        for layout in LAYOUTS {
            for end in ["", " .reloc"] {
                let names = format!("{layout}{end}");
                let sections: Vec<_> = names.split(' ').map(|name| (name, &[][..])).collect();
                assert!(
                    program_parts(&program(&sections)).unwrap().written,
                    "{names}"
                );
            }
        }
    }

    #[test]
    fn code_that_is_not_all_in_what_is_read_is_refused() {
        let own = standard(&[1; 100], &[2; 100], &[3; 100]);
        assert!(program_parts(&own).is_ok());
        // The end of the last section of code, the table, the headers, and where they are said to be.
        for stub in [&own[..own.len() - 1], &own[..entry(5) - 1], &own[..80]] {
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
        field(&mut empty, entry(2) + 16, 0);
        field(&mut empty, entry(2) + 20, 1 << 30);
        assert!(program_parts(&empty).is_ok());
    }

    #[test]
    fn another_layout_is_told() {
        let own = standard(&[1; 100], &[2; 100], &[3; 100]);
        assert!(program_parts(&own).unwrap().written);
        let offset = u32_at(&own, entry(2) + 20).unwrap();
        let changes = [
            (120, 0x2000),
            (124, 0x1000),
            (entry(1) + 12, 0x1000),
            (entry(4) + 12, 0x6000),
            (entry(4) + 8, 0),
            (entry(1) + 20, offset),
            (entry(2) + 36, 0x6000_0020),
            (entry(0) + 36, 0x4000_0040),
        ];
        for (at, value) in changes {
            let mut program = own.clone();
            field(&mut program, at, value);
            assert!(!program_parts(&program).unwrap().written, "{at} {value:#x}");
        }
        // The resources, whose data doesn't have to be right after the one before it.
        let contents: [&[u8]; 5] = [&[1; 100], &[2; 100], &[3; 100], &[], &[4; 100]];
        let resources = program(&NAMES.into_iter().zip(contents).collect::<Vec<_>>());
        assert!(program_parts(&resources).unwrap().written);
        let at = u32_at(&resources, entry(4) + 20).unwrap();
        for (field_at, value) in [
            (entry(4) + 16, 4),
            (entry(4) + 20, 0),
            (entry(4) + 20, at - 16),
        ] {
            let mut program = resources.clone();
            field(&mut program, field_at, value);
            assert!(
                !program_parts(&program).unwrap().written,
                "{field_at} {value:#x}"
            );
        }
        // More in the file than the pages of the section, with the sections after it where they would be.
        let mut long = standard(&[1; 100], &[2; 0x1200], &[3; 100]);
        assert!(program_parts(&long).unwrap().written);
        for (index, address) in [(2, 0x3000), (3, 0x4000), (4, 0x5000)] {
            field(&mut long, entry(index) + 12, address);
        }
        field(&mut long, entry(1) + 8, 0x1000);
        assert!(!program_parts(&long).unwrap().written);
        let names = [
            ".code .rdata .data .ndata .rsrc",
            ".text .rdata .data",
            ".text .rdata .data .data .ndata .rsrc",
            ".text .data .rdata .ndata .rsrc",
            ".text .rdata .data .ndata .rsrc .reloc .xdata",
            ".text .data .rdata .bss .idata .ndata .rsrc .reloc .xdata",
        ];
        for names in names {
            let sections: Vec<_> = names.split(' ').map(|name| (name, &[][..])).collect();
            assert!(
                !program_parts(&program(&sections)).unwrap().written,
                "{names}"
            );
        }
    }

    #[test]
    fn a_name_fills_8_bytes_with_zeros_after_it() {
        let mut own = standard(&[1; 100], &[2; 100], &[3; 100]);
        put(&mut own, entry(2), b".data\0x\0");
        let parts = program_parts(&own).unwrap();
        assert!(!parts.written && parts.code.len() == 2);
    }

    #[test]
    fn the_variables_have_only_zeros_in_the_file() {
        for name in [".ndata", ".bss"] {
            let names = if name == ".ndata" {
                ".text .rdata .data .ndata .rsrc"
            } else {
                ".text .data .rdata .bss .idata .ndata .rsrc"
            };
            for (content, written) in [(&[0; 100][..], true), (&[1; 100], false)] {
                let sections: Vec<_> = names
                    .split(' ')
                    .map(|each| (each, if each == name { content } else { &[] }))
                    .collect();
                assert_eq!(
                    program_parts(&program(&sections)).unwrap().written,
                    written,
                    "{name} {written}"
                );
            }
        }
    }

    #[test]
    fn variables_past_what_is_read_are_refused() {
        let own = standard(&[1; 100], &[2; 100], &[3; 100]);
        let mut past = own.clone();
        field(&mut past, entry(3) + 16, 0x200);
        field(&mut past, entry(3) + 20, own.len() as u32);
        assert!(program_parts(&past).is_err());
        past.resize(own.len() + 0x200, 0);
        assert!(program_parts(&past).unwrap().written);
        // They are looked at only in a program of the layout.
        field(&mut past, 120, 0x2000);
        past.truncate(own.len());
        assert!(!program_parts(&past).unwrap().written);
    }

    #[test]
    fn no_more_sections_than_the_longest_layout_has_are_looked_at() {
        let longest = LAYOUTS.map(|layout| layout.split(' ').count());
        assert_eq!(longest.into_iter().max(), Some(MOST_SECTIONS - 1));
        // The section after those says its code is far past the end, which would be refused if it were looked at.
        for (before, refused) in [(MOST_SECTIONS - 1, true), (MOST_SECTIONS, false)] {
            let mut sections = vec![(".ndata", &[][..]); before];
            sections.push((".data", &[1]));
            let mut stub = program(&sections);
            field(&mut stub, entry(before) + 20, 1 << 30);
            assert_eq!(program_parts(&stub).is_err(), refused, "{before}");
        }
    }

    #[test]
    fn a_mark_is_only_where_the_compiler_puts_it() {
        let wide = |text: &str| bytes(text.encode_utf16());
        let texts = [
            wide(VERIFYING),
            VERIFYING.into(),
            wide(UNPACKING),
            wide(LOGGING),
            KNOWN_FOLDER.to_vec(),
            LZMA_ODDS.to_le_bytes().to_vec(),
            (2 * LZMA_ODDS).to_le_bytes().to_vec(),
            bytes(COPY_LENGTHS),
            BZIP2_BLOCK.to_le_bytes().to_vec(),
        ];
        let numbers = [
            NSISBI_FLAGS.to_le_bytes().to_vec(),
            FORK_CODES[0].to_le_bytes().to_vec(),
            FORK_CODES[1].to_le_bytes().to_vec(),
            FORK_CODES[2].to_le_bytes().to_vec(),
            vec![0x69, 0xc0, 0, 0x10, 0, 0],
        ];
        let in_place = |stub: &[u8]| {
            let program = program_parts(stub).unwrap();
            assert!(program.written);
            marks_in_place(stub, &program)
        };
        // A program with relocations whose section of that name has this.
        let with = |name: &str, mark: &[u8]| {
            let sections: Vec<_> = NAMES
                .into_iter()
                .chain([".reloc"])
                .map(|each| {
                    let other: &[u8] = if each == ".text" { &[1] } else { &[] };
                    (each, if each == name { mark } else { other })
                })
                .collect();
            program(&sections)
        };
        for mark in texts.iter().chain(&numbers) {
            for name in [".text", ".rdata", ".data", ".rsrc"] {
                assert!(in_place(&with(name, mark)), "{name} {mark:x?}");
            }
            let mut header = with(".data", &[1]);
            put(&mut header, 0x300, mark);
            assert!(in_place(&header), "{mark:x?}");
            assert!(!in_place(&with(".reloc", mark)), "{mark:x?}");
            // The end of one section and the start of the next.
            let (first, last) = mark.split_at(2);
            let mut before = vec![0; 0x200 - 2];
            before.extend(first);
            assert!(!in_place(&standard(&[1], &before, last)), "{mark:x?}");
        }
        assert!(read_build(&with(".reloc", &texts[3])).is_err());
        assert!(!read_build(&with(".rsrc", &texts[3])).unwrap().logs);
        let mut variables = with(".ndata", &[0; 16]);
        assert!(in_place(&variables));
        // Zeros are all that the variables have, so a mark there makes the layout another one.
        let at = variables.len() - 16;
        put(&mut variables, at, &texts[3][..16]);
        assert!(!program_parts(&variables).unwrap().written);
    }

    #[test]
    fn what_the_author_chooses_for_the_resources_is_not_a_mark() {
        let wide = |text: &str| bytes(text.encode_utf16());
        let texts = wide(VERIFYING);
        let lzma = [LZMA_ODDS, 2 * LZMA_ODDS].map(u32::to_le_bytes).concat();
        // The last two numbers of VIProductVersion are one of 32 bits in the VS_FIXEDFILEINFO of the resources.
        let version = |low: u32| {
            [0xfeef_04bd, 0x0001_0000, 0x0001_0000, low]
                .map(u32::to_le_bytes)
                .concat()
        };
        let chosen = [
            version(LZMA_ODDS),
            version(2 * LZMA_ODDS),
            version(BZIP2_BLOCK),
            wide(VERIFYING),
            VERIFYING.into(),
            wide(UNPACKING),
            wide(LOGGING),
            KNOWN_FOLDER.to_vec(),
        ];
        for content in &chosen {
            let contents: [&[u8]; 5] = [&lzma, &texts, &[], &[], content];
            let sections: Vec<_> = NAMES.into_iter().zip(contents).collect();
            let build = read_build(&program(&sections)).unwrap();
            assert!(matches!(build.method, Some(Method::Lzma)), "{content:x?}");
            assert!(
                !build.solid && !build.logs && !build.loads_image && !build.ansi,
                "{content:x?}"
            );
        }
    }

    #[test]
    fn another_layout_with_a_text_of_nsis_is_refused() {
        let wide = bytes(VERIFYING.encode_utf16());
        for text in [&wide[..], VERIFYING.as_bytes()] {
            assert!(read_build(&program(&[(".code", text)])).is_err());
        }
        let packed = read_build(&program(&[(".code", b"packed")])).unwrap();
        assert!(packed.method.is_none());
    }
}
