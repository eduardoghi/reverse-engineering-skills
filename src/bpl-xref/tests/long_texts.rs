#![forbid(unsafe_code)]

//! What a text past the limits costs. An answer only counts it, so the reading
//! of it grows with the file and not with the addresses that point inside. Only
//! when sections share bytes, and past the size of the file, does each address
//! read the bytes that tell that its text is too long.

#[path = "support/class_images.rs"]
mod class_images;

use bpl_xref::{Budget, ExportTable, PeView, flags_command, string_analysis};
use class_images::{BASE, Package, SECTION, SECTIONS, put32};

/// How many long texts `strings` and `flags` of a range count, and the work of
/// both.
fn read(data: &[u8], range: (u32, u32)) -> [(u64, u64); 2] {
    let run = |work: &dyn Fn(&PeView<'_>, &mut Budget) -> u64| {
        let mut budget = Budget::default();
        let image = PeView::parse(data, &mut budget).unwrap();
        let long = work(&image, &mut budget);
        (long, budget.used().work)
    };
    let range = Some((u64::from(range.0), u64::from(range.1)));
    [
        run(&|image, budget| {
            let exports = ExportTable::parse(image, budget).unwrap();
            let report = string_analysis(image, &exports, budget).unwrap();
            report.long_literals + report.long_pchars
        }),
        run(&|image, budget| {
            let report = flags_command(&mut Vec::new(), image, range, budget).unwrap();
            report.long_literals + report.long_pchars
        }),
    ]
}

/// `len` bytes of `unit`, then `end`, with `count` addresses in the first half.
fn pointed(unit: &[u8], end: &[u8], len: usize, count: usize) -> [(u64, u64); 2] {
    let mut package = Package::new("Long.bpl");
    package.align();
    let text = package.put(&unit.repeat(len / unit.len()));
    package.put(end);
    let step = len / 2 / count / 2 * 2;
    let inside: Vec<u32> = (0..count).map(|at| text + (at * step) as u32).collect();
    let first = package.table(&inside);
    let range = (first, package.here());
    read(&package.build(), range)
}

/// `text`, in one place of the file that `count` sections have, each with an
/// address `skip` bytes past its start.
fn shared(text: &[u8], skip: u32, count: usize) -> [(u64, u64); 2] {
    const FIRST: u32 = 0x100_0000;
    let mut package = Package::new("Long.bpl");
    package.align();
    package.more_sections = count as u32;
    let place = package.put(text) - BASE;
    let size = text.len() as u32;
    let rva = |at: usize| FIRST + at as u32 * size.next_multiple_of(0x1000);
    let inside: Vec<u32> = (0..count).map(|at| BASE + rva(at) + skip).collect();
    let first = package.table(&inside);
    let range = (first, package.here());
    let mut data = package.build();
    // The first section has the text, and that of the relocations is the second.
    let raw = place - 0x1000 + dword(&data, SECTIONS + 20);
    for at in 0..count {
        let header = SECTIONS + (2 + at) * SECTION;
        for (field, value) in [(8, size), (12, rva(at)), (16, size), (20, raw)] {
            put32(&mut data, header + field, value);
        }
    }
    put32(&mut data, IMAGE_SIZE, rva(count));
    // What is left of an odd size ends inside a wide character.
    if data.len().is_multiple_of(2) {
        data.push(0);
    }
    read(&data, range)
}

fn dword(data: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(data[at..at + 4].try_into().unwrap())
}

/// Where the size of the image is in the headers of a PE32.
const IMAGE_SIZE: usize = SECTIONS - 16 * 8 - 96 + 56;
const COUNT: usize = 40;

/// Checks that twice the text and twice the sections cost twice the work, and
/// gives how many texts each command counts in the first of the two files.
fn costs_the_file(text: impl Fn(usize) -> Vec<u8>, skip: u32) -> [u64; 2] {
    let once = shared(&text(1 << 18), skip, COUNT);
    let twice = shared(&text(1 << 19), skip, 2 * COUNT);
    [0, 1].map(|command| {
        let ((long, work), (_, more)) = (once[command], twice[command]);
        // A tenth is to spare.
        assert!(10 * more <= 21 * work, "{work} {more}");
        long
    })
}

/// Sections may have the same bytes of the file, each at addresses of its own. A
/// text there is read to its end once, and past the size of the file it counts
/// as long by its first bytes.
#[test]
fn a_long_text_that_many_sections_share_is_not_read_for_each_of_them() {
    let all = COUNT as u64;
    for (unit, end, long) in [
        (&b" "[..], &[0, 0, 0][..], all),
        (b" ", &[0xff], all - 1),
        (b"a\0", &[0, 0, 0], all),
        (b"a\0", &[0xff, 0xff], all - 1),
    ] {
        let text = |len: usize| [&unit.repeat(len / unit.len()), end].concat();
        assert_eq!(costs_the_file(text, 0), [long; 2], "{unit:?} {end:?}");
    }
}

/// Addresses inside one text find its end where the first of them left it,
/// whether a zero ends it or not.
#[test]
fn a_long_text_is_read_once_for_all_the_addresses_inside_it() {
    const LEN: usize = 1 << 16;
    for (unit, end, long) in [
        (&b" "[..], &[0, 0, 0][..], true),
        (b" ", &[0xff], false),
        (b"a\0", &[0, 0, 0], true),
        (b"a\0", &[0xff, 0xff], false),
    ] {
        let few = pointed(unit, end, LEN, 8);
        let many = pointed(unit, end, LEN, 512);
        let longer = pointed(unit, end, 4 * LEN, 8);
        for command in 0..2 {
            let ((some, work), (all, more), (_, size)) =
                (few[command], many[command], longer[command]);
            assert_eq!(
                (some, all),
                if long { (8, 512) } else { (0, 0) },
                "{unit:?}"
            );
            // What each address pays by itself.
            assert!(more - work < 504 * 512, "{unit:?} {end:?} {work} {more}");
            // What each byte pays, for the text and for its place in the file.
            assert!(
                size - work < 4 * 3 * LEN as u64,
                "{unit:?} {end:?} {work} {size}"
            );
        }
    }
}

/// The four bytes 0xff and any number after them look like the header of a
/// literal. The first byte that is not text ends the reading.
#[test]
fn a_false_length_costs_no_more_than_the_text_that_is_there() {
    const LENGTH: usize = 280_000;
    let work = |wide: bool, mark: u8| {
        let mut package = Package::new("Long.bpl");
        package.align();
        package.put(&[0, 0, 2, 0, mark, 0xff, 0xff, 0xff]);
        package.put(&(LENGTH as u32).to_le_bytes());
        let text = package.put(&[b'a', 0, 0, 0]);
        package.put(&vec![1; if wide { 2 * LENGTH } else { LENGTH } - 4]);
        package.put(&[0, 0]);
        let first = package.table(&[text]);
        read(&package.build(), (first, first + 4))
    };
    for wide in [false, true] {
        for (none, header) in work(wide, 0).into_iter().zip(work(wide, 0xff)) {
            assert_eq!((none.0, header.0), (0, 0));
            assert!(header.1 - none.1 < 1_024, "{wide} {none:?} {header:?}");
        }
    }
}

/// A literal past the limit is one text that is left out, and not a PChar too.
#[test]
fn a_long_literal_is_no_long_pchar() {
    let mut package = Package::new("Long.bpl");
    package.align();
    package.put(&[0xff; 4]);
    package.put(&70_000u32.to_le_bytes());
    let text = package.put(&[b' '; 70_000]);
    package.put(&[0; 4]);
    let first = package.table(&[text]);
    for (long, _) in read(&package.build(), (first, first + 4)) {
        assert_eq!(long, 1);
    }
}

/// A length without a zero byte takes 16 MiB, so only a file as large has a
/// header inside the text of another one.
#[test]
fn the_headers_inside_a_literal_do_not_read_it_again() {
    const LENGTH: usize = 0x0101_0101;
    let work = |mark: u8| {
        let mut package = Package::new("Long.bpl");
        package.align();
        let first = package.here();
        let headers = [mark, 0xff, 0xff, 0xff, 1, 1, 1, 1].repeat(4);
        package.put(&headers);
        package.put(&vec![b'a'; LENGTH + 8 - headers.len()]);
        package.put(&[0; 40]);
        let table = package.table(&[8, 16, 24, 32].map(|at| first + at));
        read(&package.build(), (table, package.here()))
    };
    for (none, header) in work(1).into_iter().zip(work(0xff)) {
        assert_eq!((none.0, header.0), (0, 1));
        // Once to list the literals and once to tell the PChar strings apart.
        let more = header.1 - none.1;
        assert!(more < 5 * LENGTH as u64 / 2, "{more}");
    }
}

/// The same for a literal, whose length alone tells that it is too long.
#[test]
fn a_long_literal_that_many_sections_share_is_not_read_for_each_of_them() {
    let all = COUNT as u64;
    for (wide, last, long) in [
        (false, &b"a"[..], all),
        (false, &[0x81], all - 1),
        (true, b"a\0", all),
        (true, &[0xff, 0xff], all - 1),
    ] {
        let unit = if wide { &b"a\0"[..] } else { b"a" };
        let text = |len: usize| {
            let letters = (len / unit.len() + 1) as u32;
            let head = [&[2, 0, 0xff, 0xff, 0xff, 0xff], &letters.to_le_bytes()[..]].concat();
            let start = if wide { 0 } else { 2 };
            let text = unit.repeat(len / unit.len());
            [&head[start..], &text, last, &[0; 4]].concat()
        };
        let skip = if wide { 10 } else { 8 };
        assert_eq!(costs_the_file(text, skip), [long; 2], "{wide} {last:?}");
    }
}
