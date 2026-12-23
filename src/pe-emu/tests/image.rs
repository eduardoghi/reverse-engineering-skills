//! Files that the loader accepts or refuses.

mod support;

use pe_emu::{Emu, Image, Options};
use support::*;

/// Place of the optional header in the files of these tests.
const OPTIONAL: usize = 0x58;

fn load(file: &[u8]) -> Result<Image, pe_emu::Error> {
    Image::load(file, None, 64 << 20)
}

/// Place of the headers of the sections.
fn sections(x64: bool) -> usize {
    OPTIONAL + if x64 { 240 } else { 224 }
}

fn directories(x64: bool) -> usize {
    OPTIONAL + if x64 { 112 } else { 96 }
}

fn put(file: &mut [u8], at: usize, values: &[u32]) {
    for (i, value) in values.iter().enumerate() {
        file[at + 4 * i..at + 4 * i + 4].copy_from_slice(&value.to_le_bytes());
    }
}

#[track_caller]
fn refused(file: &[u8], part: &str) {
    has(&refusal(load(file)), part);
}

#[test]
fn headers_that_are_not_a_pe_are_refused() {
    let good = pe(&["c3"]).build();
    refused(b"", "MZ signature is missing");
    refused(b"MZ", "DOS header is cut");
    for (at, value, part) in [
        (0x3C, 0xFFFF_FFFF, "PE signature is missing"),
        (0x3C, 0x41, "PE signature is missing"),
        (0x40, 0, "PE signature is missing"),
        (0x44, 0x3_01C4, "machine 0x1c4 is not x86 or x64"),
        (0x44, 0x3_8664, "optional header doesn't match the machine"),
        (OPTIONAL + 28, 0x40_0001, "no program is loaded at 0x400001"),
        (OPTIONAL + 28, 0x40_1000, "no program is loaded at 0x401000"),
        (OPTIONAL + 28, 0, "no program is loaded at 0x0, pass --base"),
        (
            OPTIONAL + 28,
            0xFFFF_0000,
            "doesn't fit in the addresses of a program",
        ),
        (OPTIONAL + 32, 0, "sections is not a power of two"),
        (OPTIONAL + 32, 0x1800, "sections is not a power of two"),
        (OPTIONAL + 36, 0, "sections is not a power of two"),
        (OPTIONAL + 36, 0x300, "sections is not a power of two"),
        (OPTIONAL + 56, 0, "the image is empty"),
        (
            OPTIONAL + 60,
            0,
            "the headers have 0x0 bytes and the file 0x1800",
        ),
        (OPTIONAL + 60, 0x1801, "the headers have 0x1801 bytes"),
        (OPTIONAL + 56, 0xFFFF_FFFF, "raise --max-memory"),
        (
            OPTIONAL + 56,
            (64 << 20) + 1,
            "the image takes 64 MiB of memory and 64 MiB are left",
        ),
    ] {
        let mut file = good.clone();
        put(&mut file, at, &[value]);
        refused(&file, part);
    }
    // As many as the file has, and more than the image
    let mut file = good.clone();
    put(&mut file, OPTIONAL + 56, &[0x1000, 0x1200]);
    refused(&file, "the headers have 0x1200 bytes");
    // Every shorter file is an error or a smaller image, and never a panic
    for x64 in [false, true] {
        let mut pe = pe(&["c3"]).imports("ext.dll", &["a"]);
        pe.x64 = x64;
        let good = pe.build();
        for length in 0..good.len() {
            let _ = load(&good[..length]);
        }
        assert!(load(&good).is_ok());
    }
}

#[test]
fn a_file_with_any_wrong_byte_never_panics() {
    // Every byte of the headers and tables with values that tend to break arithmetic, and the calls after it
    for x64 in [false, true] {
        let mut pe =
            pe(&["8b442404 c3", "ff1500244000 c3"]).imports("msvcrt.dll", &["strlen", "none"]);
        pe.x64 = x64;
        pe.exports = vec![(TEXT as u32, "first".into())];
        pe.relocations = vec![0x42];
        pe.tls = Some((DATA as u32, 40));
        let good = pe.build();
        let tables = 0x600..0x600 + 0xB00;
        let mut opened = 0;
        for at in (0..0x200).chain(tables).chain(0x1600..0x1610) {
            for value in [0x00, 0x01, 0x7F, 0x80, 0xFF] {
                let mut file = good.clone();
                file[at] = value;
                for base in [None, Some(0x1000_0000)] {
                    let Ok(image) = Image::load(&file, base, 1 << 20) else {
                        continue;
                    };
                    opened += 1;
                    if opened % 40 == 0
                        && let Ok(mut emu) = Emu::new(image, Options::default())
                    {
                        let at = emu.base() + TEXT;
                        let _ = run(&mut emu, &to(at, &[]));
                        let _ = run(&mut emu, &to(at + 0x40, &[]));
                    }
                }
            }
        }
        assert!(opened > 1000, "{opened}");
    }
}

// Places in the header of a section
const SIZE: usize = 8;
const RVA: usize = 12;
const RAW_SIZE: usize = 16;
const RAW_AT: usize = 20;
const FLAGS: usize = 36;

/// A copy of a file with other fields.
fn with(file: &[u8], fields: &[(usize, u32)]) -> Vec<u8> {
    let mut file = file.to_vec();
    for (at, value) in fields {
        put(&mut file, *at, &[*value]);
    }
    file
}

#[test]
fn sections_are_mapped_as_the_loader_does() {
    for x64 in [false, true] {
        let mut pe = pe(&["c3"]).data(0, &[1, 2, 3]).data(0xFFF, &[4]);
        pe.x64 = x64;
        let good = pe.build();
        let [text, data, reloc] = [0, 40, 80].map(|at| sections(x64) + at);
        let image = load(&good).unwrap();
        let writable = pe.base() + DATA..pe.base() + RELOC;
        assert_eq!(image.writable, vec![writable.clone(); 1]);
        assert_eq!(image.code, vec![pe.base() + TEXT..pe.base() + DATA; 1]);
        let expected = |at: usize| match at {
            0..0x400 => good[at],
            0x1000..0x1200 => good[at - 0xC00],
            0x2000..0x3000 => good[at - 0x1A00],
            0x3000..0x3200 => good[at - 0x1A00],
            _ => 0,
        };
        assert!((0..0x4000).all(|at| image.memory[at] == expected(at)));
        assert_eq!(
            [0x1000, 0x2002, 0x2FFF].map(|at| image.memory[at]),
            [0xC3, 3, 4]
        );

        // What the file has after its last section, a size of the image that is not a whole number of pages, a size
        // that only the raw data gives, and more data than the section shows
        for file in [
            [&good[..], &[9; 100]].concat(),
            with(&good, &[(OPTIONAL + 56, 0x3001)]),
            with(&good, &[(data + SIZE, 0)]),
            with(&good, &[(data + SIZE, 3)]),
            // An offset is rounded down to the start of its sector
            with(&good, &[(data + RAW_AT, 0x7FF), (data + RAW_SIZE, 0x1000)]),
        ] {
            let other = load(&file).unwrap();
            assert_eq!(other.memory[0x1000..], image.memory[0x1000..]);
            assert_eq!(other.writable, image.writable);
        }
        let larger = load(&with(&good, &[(OPTIONAL + 56, 0x8000)])).unwrap();
        assert_eq!(larger.memory.len(), 0x8000);
        // Without data, wherever it is said to be
        for fields in [
            [(data + RAW_AT, 0), (data + RAW_SIZE, 0x1000)],
            [(data + RAW_AT, 0xFFFF_F000), (data + RAW_SIZE, 0)],
        ] {
            let image = load(&with(&good, &fields)).unwrap();
            assert!(image.memory[0x2000..0x3000].iter().all(|b| *b == 0));
        }
        // More data than the pages of the section stays out of the next one
        let file = with(&good, &[(data + RAW_SIZE, 0x1200), (reloc + RAW_SIZE, 0)]);
        assert_eq!(good[0x1600..0x1700], [0; 0x100]);
        let file = [&file[..0x1600], &[0x55; 0x200]].concat();
        assert_eq!(load(&file).unwrap().memory[0x3000], 0);

        // Each of these is a file that Windows doesn't load
        let mut swapped = good.clone();
        swapped[text..data].copy_from_slice(&good[data..reloc]);
        swapped[data..reloc].copy_from_slice(&good[text..data]);
        let mut empty = good.clone();
        empty[0x46..0x48].fill(0);
        let mut many = good.clone();
        many[0x46..0x48].fill(0xFF);
        let one = |at, value| with(&good, &[(at, value)]);
        for (file, part) in [
            (swapped, "section at 0x2000 should start at 0x1000"),
            (one(data + RVA, 0x1000), "0x1000 should start at 0x2000"),
            (one(data + RVA, 0x3000), "0x3000 should start at 0x2000"),
            (one(text + SIZE, 0x1001), "0x2000 should start at 0x3000"),
            (one(reloc + SIZE, 0x1001), "0x3000 is empty or goes past"),
            (one(OPTIONAL + 56, 0x3000), "0x3000 is empty or goes past"),
            (
                with(&good, &[(reloc + SIZE, 0), (reloc + RAW_SIZE, 0)]),
                "0x3000 is empty or goes past",
            ),
            (one(OPTIONAL + 32, 0x2000), "0x1000 should start at 0x2000"),
            (
                one(data + RAW_AT, 0xFFFF_F000),
                "a section has data up to 0x100000000 and the file ends at 0x1800",
            ),
            (
                good[..0x17FF].to_vec(),
                "a section has data up to 0x1800 and the file ends at 0x17ff",
            ),
            (empty, "it has no sections"),
            (many, "not a valid PE file"),
        ] {
            refused(&file, part);
        }
    }
}

#[test]
fn data_starts_at_its_sector_and_ends_at_the_alignment_of_the_file() {
    // Each sector of the data has its own number
    let sectors: Vec<u8> = (0..0x1000).map(|at| (at / 0x200 + 1) as u8).collect();
    for x64 in [false, true] {
        let mut pe = pe(&["c3"]).data(0, &sectors);
        pe.x64 = x64;
        let good = pe.build();
        let [data, reloc] = [40, 80].map(|at| sections(x64) + at);
        // Alignment of the file, size in memory, size and place in the file, and the part of it that is seen, which is
        // what Windows maps for the same fields
        for (alignment, size, raw_size, raw_at, seen) in [
            (0x200, 0x1000, 0x3FF, 0x600, 0x600..0xA00),
            (0x200, 0x1000, 0x401, 0x600, 0x600..0xC00),
            (0x200, 0x1000, 0x4, 0x600, 0x600..0x800),
            (0x200, 0x1000, 0x400, 0x601, 0x600..0xC00),
            (0x200, 0x1000, 0x400, 0x9FF, 0x800..0xE00),
            (0x200, 0x100, 0x400, 0x600, 0x600..0xA00),
            (0x200, 0x1800, 0x1000, 0x680, 0x600..0x1600),
            (0x400, 0x1000, 0x200, 0x800, 0x800..0xC00),
            (0x400, 0x1000, 0x400, 0x600, 0x600..0xC00),
            (0x1000, 0x1000, 0x200, 0x600, 0x600..0x1000),
            (0x1000, 0x1000, 0x1000, 0x600, 0x600..0x1600),
        ] {
            let end = DATA as u32 + 0x2000;
            let file = with(
                &good,
                &[
                    (OPTIONAL + 36, alignment),
                    (OPTIONAL + 56, end + 0x1000),
                    (data + SIZE, size),
                    (data + RAW_SIZE, raw_size),
                    (data + RAW_AT, raw_at),
                    (reloc + RVA, DATA as u32 + size.next_multiple_of(0x1000)),
                ],
            );
            let image = load(&file).unwrap();
            let pages = &image.memory[0x2000..][..size.next_multiple_of(0x1000) as usize];
            let (filled, rest) = pages.split_at(seen.len());
            assert_eq!(filled, &file[seen], "{alignment:#x} {raw_size:#x}");
            assert!(rest.iter().all(|b| *b == 0), "{alignment:#x} {raw_size:#x}");
        }
    }
}

#[test]
fn sections_closer_than_a_page_are_the_file_as_it_is() {
    let good = pe(&["c3"]).data(0, &[1, 2, 3]).build();
    let [text, data, reloc] = [0, 40, 80].map(|at| sections(false) + at);
    let close = [
        (OPTIONAL + 32, 0x200),
        (text + RVA, 0x400),
        (data + RVA, 0x600),
        (reloc + RVA, 0x1600),
        // One without data can be anywhere
        (reloc + RAW_AT, 0),
    ];
    let file = with(&good, &close);
    let image = load(&file).unwrap();
    assert_eq!(image.memory[..file.len()], file);
    assert!(image.memory[file.len()..].iter().all(|b| *b == 0));
    assert_eq!(image.writable, vec![BASE32..BASE32 + 0x4000; 1]);
    assert_eq!(image.code, vec![BASE32 + 0x400..BASE32 + 0x1400; 1]);
    // In order, whatever the table has, because the name of a function doesn't go past its section
    let swapped = [
        (text + RVA, 0x600),
        (text + RAW_AT, 0x600),
        (data + RVA, 0x400),
        (data + RAW_AT, 0x400),
    ];
    for file in [&file, &with(&file, &swapped)] {
        let sections = load(file).unwrap().sections;
        assert_eq!(sections, [0x400, 0x600, 0x1600].map(|at| BASE32 + at));
    }
    // Parts with code that overlap are one
    let both = [&swapped[..], &[(data + FLAGS, 0x6000_0020)]].concat();
    let code = load(&with(&file, &both)).unwrap().code;
    assert_eq!(code, vec![BASE32 + 0x400..BASE32 + 0x1600; 1]);
    assert_eq!(
        value(
            &mut Emu::new(image, Options::default()).unwrap(),
            &to(BASE32 + 0x400, &[])
        ) as u32,
        0xBAD0_BAD0
    );
    refused(
        &with(&good, &close[..2]),
        "the section at 0x2000 is at 0x600 in the file, and both are the same",
    );
    // A file larger than the image, with a section that starts after its end
    let small = [
        (OPTIONAL + 56, 0x1000),
        (text + SIZE, 0x2000),
        (reloc + FLAGS, 0x6000_0020),
    ];
    let file = with(&file, &small);
    let image = load(&file).unwrap();
    assert_eq!(image.memory, file[..0x1000]);
    assert_eq!(image.code, vec![BASE32 + 0x400..BASE32 + 0x1000; 1]);
}

/// A file with many sections of one page, and every other one takes writes.
fn many_sections(count: u16) -> Vec<u8> {
    let mut file = pe(&["c3"]).build();
    let table = sections(false);
    let headers = (table + 40 * usize::from(count)).next_multiple_of(0x1000);
    file.resize(headers, 0);
    file[0x46..0x48].copy_from_slice(&count.to_le_bytes());
    let image = headers as u32 + u32::from(count) * 0x1000;
    put(&mut file, OPTIONAL + 56, &[image, headers as u32]);
    put(&mut file, directories(false) + 40, &[0, 0]);
    for index in 0..u32::from(count) {
        let flags = [0xC000_0040, 0x4000_0040][index as usize % 2];
        put(
            &mut file,
            table + 40 * index as usize + SIZE,
            &[
                0x1000,
                headers as u32 + index * 0x1000,
                0,
                0,
                0,
                0,
                0,
                flags,
            ],
        );
    }
    file
}

#[test]
fn an_image_with_many_parts_opens_up_to_a_limit() {
    let file = many_sections(512);
    let image = load(&file).unwrap();
    let parts = image.writable.clone();
    assert_eq!(parts.len(), 256);
    let mut emu = Emu::new(image, Options::default()).unwrap();
    let id = emu.snapshot().unwrap();
    for part in [&parts[0], &parts[255]] {
        emu.write(part.end - 4, &[1]).unwrap();
        emu.unlock(part.end, 0x1000).unwrap();
        emu.write(part.end, &[2]).unwrap();
    }
    assert_eq!(emu.changes(id, 40).unwrap().0.len(), 4);
    emu.restore(id).unwrap();
    assert_eq!(emu.changes(id, 40).unwrap().0, []);
    refused(&many_sections(514), "more than 256 writable parts");
}

#[test]
fn an_image_is_made_writable_in_a_limited_number_of_parts() {
    // One read-only section of 8 MiB after the others
    let good = pe(&["c3"]).build();
    let reloc = sections(false) + 80;
    let file = with(
        &good,
        &[(reloc + SIZE, 8 << 20), (OPTIONAL + 56, (8 << 20) + 0x3000)],
    );
    let mut emu = Emu::new(load(&file).unwrap(), Options::default()).unwrap();
    // The one in the middle first, then those of each half, because the engine copies the part that it cuts
    let page = |index: u32| BASE32 + RELOC + u64::from(index.reverse_bits() >> 22) * 0x2000;
    let refused = (0..1024).find_map(|index| emu.unlock(page(index), 1).err().map(|e| (index, e)));
    let (index, e) = refused.expect("a limit");
    assert!((400..512).contains(&index), "{index}");
    has(
        &e.to_string(),
        "too many parts of the image were made writable, do it once for all of it",
    );
    // Whole sections still go, even when a heap that grew left no room for a part, and what was open stays open
    assert_eq!(value(&mut emu, &to(BASE32 + TEXT, &[])) as u32, 0xBAD0_BAD0);
    for size in [1 << 20, 2 << 20] {
        emu.alloc(size, None, 16).unwrap();
    }
    emu.unlock(BASE32, RELOC + (8 << 20)).unwrap();
    emu.unlock(page(index), 1).unwrap();
}

#[test]
fn bytes_outside_the_image_are_not_made_writable() {
    let pe = pe(&["c3"]);
    let mut emu = pe.emu();
    let end = emu.base() + emu.size();
    for (at, size) in [
        (emu.base() - 1, 1),
        (end, 1),
        (end - 1, 2),
        (emu.teb(), 1),
        (emu.heap(), 1),
        (emu.base(), u64::MAX),
        (0, 1),
        (u64::MAX, 1),
    ] {
        has(
            &refusal(emu.unlock(at, size)),
            &format!("{size:#x} bytes at {at:#x} are not all in the image"),
        );
    }
    emu.unlock(emu.base(), emu.size()).unwrap();
}

#[test]
fn relocations_move_every_address() {
    let mut pe = pe(&["a100204000 c3", "68aaaaaaaa c3"]);
    pe.relocations = vec![1, 0x41];
    let good = pe.build();
    let at = 0x400 + 0x200 + 0x1000;
    let move_to = |file: &[u8], base| Image::load(file, Some(base), 64 << 20);
    let image = move_to(&good, 0x30_0000).unwrap();
    assert_eq!(image.memory[0x1001..0x1005], 0x30_2000u32.to_le_bytes());
    assert_eq!(image.memory[0x1041..0x1045], 0xAA9A_AAAAu32.to_le_bytes());
    // At its own base, nothing changes and nothing is read
    let mut file = good.clone();
    put(&mut file, at + 4, &[7]);
    assert_eq!(
        load(&file).unwrap().memory[0x1001..0x1005],
        0x40_2000u32.to_le_bytes()
    );
    has(
        &refusal(move_to(&file, 0x30_0000)),
        "a block of relocations has a wrong size",
    );
    for (offset, value, part) in [
        (4, 0x7FFF_FFFF, "a block of relocations has a wrong size"),
        (0, 0xFFFF_F000, "the relocations point outside the image"),
        (0, 0x3FBC, "the relocations point outside the image"),
        (8, 0x3041_4001, "relocation type 4 is not supported"),
    ] {
        let mut file = good.clone();
        put(&mut file, at + offset, &[value]);
        has(&refusal(move_to(&file, 0x30_0000)), part);
    }
    // A table with no blocks, and a file that says that it lost them
    let mut file = support::pe(&["c3"]).build();
    assert!(move_to(&file, 0x30_0000).is_ok());
    file[0x56] |= 1;
    has(
        &refusal(move_to(&file, 0x30_0000)),
        "has no relocations, so it only runs at 0x400000",
    );
    assert!(load(&file).is_ok());
    for base in [0, 0x30_0800, 0x30_1000] {
        has(
            &refusal(move_to(&file, base)),
            &format!("no program is loaded at {base:#x}"),
        );
    }
}

#[test]
fn exports_that_make_no_sense_are_left_out() {
    let mut pe = pe(&["c3", "c3"]);
    let in_table = DATA as u32 + 0x510;
    pe.exports = [
        (0x1040, "good"),
        (0, "zero"),
        (0x9000_0000, "far"),
        (in_table, "forwarder"),
        (0x1000, "last"),
    ]
    .map(|(at, name)| (at, name.to_string()))
    .into();
    let mut file = pe.build();
    let names = |file: &[u8]| {
        load(file)
            .unwrap()
            .exports
            .into_iter()
            .map(|(_, name)| name)
            .collect::<Vec<_>>()
    };
    assert_eq!(names(&file), ["good", "last"]);
    let directory = directories(false);
    // More names than the table has, and a table outside the image
    let table = 0x600 + 0x500;
    put(&mut file, table + 24, &[0xFFFF_FFFF]);
    assert_eq!(names(&file)[..2], ["good", "last"]);
    put(&mut file, table + 32, &[0xFFFF_FFF0]);
    assert!(names(&file).is_empty());
    put(&mut file, directory, &[0xFFFF_FFF0]);
    assert!(names(&file).is_empty());
}

#[test]
fn the_names_of_a_hostile_table_have_a_limit() {
    // A million entries that point to the same long name
    let mut file = pe(&["c3"]).build();
    let (image, count) = (32 << 20, 1 << 20);
    file.resize(image, 0);
    put(&mut file, OPTIONAL + 56, &[image as u32]);
    put(
        &mut file,
        sections(false) + 80 + 8,
        &[image as u32 - 0x3000, 0x3000, image as u32 - 0x3000, 0x3000],
    );
    let (functions, names, ordinals, text) = (0x10_0000, 0x20_0000, 0x80_0000, 0x1F_0000);
    put(&mut file, directories(false), &[0x3000, 0x40]);
    put(
        &mut file,
        0x3000 + 20,
        &[1, count, functions, names, ordinals],
    );
    put(&mut file, functions as usize, &[0x1000]);
    for index in 0..count as usize {
        put(&mut file, names as usize + 4 * index, &[text]);
    }
    file[text as usize..text as usize + 4000].fill(b'a');
    let exports = load(&file).unwrap().exports;
    assert_eq!(exports.len(), (64 << 20) / 4000);
}

#[test]
fn import_tables_are_read_with_care() {
    let good = pe(&["ff1500244000 c3"])
        .imports("Ext.dll", &["one", "two"])
        .build();
    let (data, descriptor) = (0x600, 0x600 + 0x200);
    let names = |file: &[u8]| -> Vec<_> {
        let imports = load(file).unwrap().imports;
        imports
            .into_iter()
            .map(|i| (i.dll, i.name, i.slot - BASE32))
            .collect()
    };
    let import = |dll: &str, name: &str, slot| (dll.to_string(), name.to_string(), slot);
    assert_eq!(
        names(&good),
        [
            import("ext.dll", "one", 0x2400),
            import("ext.dll", "two", 0x2404)
        ]
    );
    // The loader reads the table until it ends, whatever its size is in the headers
    let file = with(&good, &[(directories(false) + 12, 0)]);
    assert_eq!(names(&file), names(&good));
    // Without the copy, the slots themselves say what to import
    let mut file = good.clone();
    put(&mut file, descriptor, &[0]);
    put(&mut file, data + 0x400, &[0x8000_0011, 0x7700_1234]);
    assert_eq!(
        names(&file),
        [
            import("ext.dll", "17", 0x2400),
            import("ext.dll", "0x77001234", 0x2404)
        ]
    );
    // The name of the DLL is outside, and the functions still have one
    let mut file = good.clone();
    put(&mut file, descriptor + 12, &[0xFFFF_0000]);
    assert_eq!(names(&file)[0], import("?", "one", 0x2400));
    for (at, value) in [
        (directories(false) + 8, 0xFFFF_FFF0),
        (descriptor, 0xFFFF_FFF0),
        (descriptor + 16, 0xFFFF_FFF0),
        (descriptor + 16, 0x3FFC),
    ] {
        let mut file = good.clone();
        put(&mut file, at, &[value]);
        refused(&file, "the import table points outside the image");
    }
    // A table that never ends
    let mut file = good.clone();
    file.resize(0x40_0000, 0x11);
    put(&mut file, OPTIONAL + 56, &[0x40_0000]);
    put(
        &mut file,
        sections(false) + 80 + 8,
        &[0x3F_D000, 0x3000, 0x3F_D000, 0x3000],
    );
    put(&mut file, descriptor, &[0x4000, 0, 0, 0x23E0, 0x4000]);
    refused(&file, "more than 65536 imports");
}

#[test]
fn many_imports_have_an_address_each() {
    // More than the handlers that fit
    let mut file = pe(&["ff150c454000 c3"])
        .imports("ext.dll", &["one"])
        .build();
    file.resize(0x4_0000, 0);
    put(&mut file, OPTIONAL + 56, &[0x4_0000]);
    put(
        &mut file,
        sections(false) + 80 + 8,
        &[0x3_D000, 0x3000, 0x3_D000, 0x3000],
    );
    put(&mut file, 0x600 + 0x200, &[0x4000, 0, 0, 0x23E0, 0x4000]);
    for index in 0..20_000u32 {
        put(
            &mut file,
            0x4000 + 4 * index as usize,
            &[0x8000_0000 | index],
        );
    }
    let mut emu = Emu::new(load(&file).unwrap(), Options::default()).unwrap();
    has(
        &fault(&mut emu, &to(BASE32 + TEXT, &[])),
        "import ext.dll!323 was called from 0x401006",
    );
}

#[test]
fn thread_variables_outside_the_image_are_refused() {
    let sized = |fields: [u32; 5], size| {
        let raw: Vec<u8> = fields.iter().flat_map(|f| f.to_le_bytes()).collect();
        let mut pe = pe(&["c3"]).data(0, &raw);
        pe.tls = Some((DATA as u32, size));
        load(&pe.build())
    };
    let with = |fields| sized(fields, 24);
    let base = BASE32 as u32;
    // The loader takes them without a size too
    let image = sized([base, base + 8, base + 0x2040, 0, 0], 0).unwrap();
    assert_eq!(image.tls.unwrap().index, BASE32 + DATA + 0x40);
    for (start, end) in [
        (base + 8, base),
        (base - 4, base),
        (base, base + 0x4001),
        (0, 4),
    ] {
        has(
            &refusal(with([start, end, 0, 0, 0])),
            "the thread variables point outside the image",
        );
    }
    // The index can be anywhere, and more zeros than the heap has are refused with its own message
    let image = with([base, base + 4, 0xFFFF_FFFF, 0, 0xFFFF_FFFF]).unwrap();
    has(
        &refusal(Emu::new(image, Options::default())),
        "raise --heap",
    );
    assert!(Emu::new(with([0, 0, 0xFFFF_FFFF, 0, 0]).unwrap(), Options::default()).is_ok());
}

#[test]
fn sections_that_touch_are_one_part() {
    let good = pe(&["c3"]).build();
    let [data, reloc] = [40, 80].map(|at| sections(false) + at + FLAGS);
    let code = load(&with(&good, &[(data, 0x6000_0020)])).unwrap().code;
    assert_eq!(code, vec![BASE32 + TEXT..BASE32 + RELOC; 1]);
    let file = with(&good, &[(reloc, 0xC000_0040)]);
    let image = load(&file).unwrap();
    assert_eq!(image.writable, vec![BASE32 + DATA..BASE32 + 0x4000; 1]);
    let mut emu = Emu::new(image, Options::default()).unwrap();
    let id = emu.snapshot().unwrap();
    emu.write(BASE32 + RELOC - 2, &[1; 4]).unwrap();
    let changes = emu.changes(id, 40).unwrap().0;
    let places: Vec<_> = changes.iter().map(|change| change.at).collect();
    assert_eq!(places, [BASE32 + RELOC - 4, BASE32 + RELOC]);
}
