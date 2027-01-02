#![forbid(unsafe_code)]

//! How `str` finds the literal or the string table that holds a match, and
//! what that search costs.

use bpl_xref::analysis::Analysis;
use bpl_xref::{Budget, PeView, str_command};

#[path = "support/string_table.rs"]
mod string_table;
use string_table::*;

/// The output of `str` and the work of the whole query.
fn run(data: &[u8], needle: &str) -> (String, u64) {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let mut out = Vec::new();
    str_command(&mut out, &mut analysis, &[needle.to_owned()]).unwrap();
    drop(analysis);
    (String::from_utf8(out).unwrap(), budget.used().work)
}

/// The work of `str` on `count` literals that all hold the needle, so that
/// each one has an occurrence to place among all of them.
fn work_with_holders(count: u32) -> u64 {
    let mut data = image(count as usize * 24 + 0x400);
    for index in 0..count {
        let text = format!("x-needle-{index:05}");
        ansi_literal(&mut data, RVA + 0x20 + 24 * index, text.as_bytes());
    }
    let (out, work) = run(&data, "needle");
    assert_eq!(out.matches(" in 'x-needle-").count(), count as usize);
    assert!(!out.contains(" (cp1252"), "an occurrence left its literal");
    work
}

#[test]
fn placing_each_occurrence_does_not_cost_one_unit_per_literal() {
    let (small, large) = (work_with_holders(256), work_with_holders(2048));
    // Eight times the literals and the occurrences. A unit per literal and
    // occurrence would add sixty-four times as much.
    assert!(large < 12 * small, "{small} {large}");
}

#[test]
fn only_an_occurrence_past_the_first_byte_of_a_literal_belongs_to_it() {
    let mut data = image(0x400);
    ansi_literal(&mut data, 0x1100, b"abcb");
    // A UTF-16 text whose first byte alone is also a terminated ANSI text.
    let offset = at(0x1200);
    data[offset - 10..offset - 8].copy_from_slice(&2u16.to_le_bytes());
    data[offset - 8..offset - 4].fill(0xff);
    put_u32(&mut data, offset - 4, 4);
    data[offset..offset + 8].copy_from_slice(b"e\0r\0r\0o\0");
    ansi_literal(&mut data, 0x1300, b"xy");
    let listed = |needle: &str, rva: u32| {
        run(&data, needle)
            .0
            .contains(&format!("(cp1252) at 0x{:08x}\n", va(rva)))
    };
    // The first byte of the literal is a match of its own.
    assert!(listed("e", 0x1200));
    assert!(!listed("r", 0x1202));
    // The second byte and the last one of a literal are inside it.
    assert!(!listed("y", 0x1301));
    assert!(!listed("b", 0x1103));
}

#[test]
fn a_match_inside_a_string_table_is_the_resourcestring_only() {
    // A table of one unit, between a ShortString before it and the same unit
    // after it.
    let mut data = table_image(b"\x01\0Q\0");
    data[at(0x1304)] = b'Q';
    data[at(0x12fe)] = 0x01;
    data[at(0x12ff)] = 0x01;
    let raw = |needle: &str, rva: u32| {
        run(&data, needle)
            .0
            .contains(&format!("(cp1252) at 0x{:08x}\n", va(rva)))
    };
    // The byte before the table and the byte after it are outside.
    assert!(
        run(&data, "\u{1}")
            .0
            .contains(&format!("ShortString) at 0x{:08x}\n", va(0x12ff)))
    );
    assert!(raw("Q", 0x1304));
    // The first and the last units of the table are inside.
    assert!(
        !run(&data, "\u{1}")
            .0
            .contains(&format!("at 0x{:08x}\n", va(0x1300)))
    );
    assert!(!raw("Q", 0x1302));
}

/// `str` searches the file in slices of 64 KiB, and a text that starts in one
/// and ends in the next is found like any other.
#[test]
fn a_text_across_two_slices_of_the_search_is_found() {
    const SLICE: usize = 1 << 16;
    let needle = "needle";
    // From the text that ends where the second slice starts to the one that
    // starts there.
    for before in 0..=needle.len() {
        let mut data = image(SLICE + 0x400);
        let offset = SLICE - before;
        data[offset..offset + needle.len()].copy_from_slice(needle.as_bytes());
        let rva = RVA + (offset - RAW) as u32;
        let out = run(&data, needle).0;
        assert!(
            out.contains(&format!("(cp1252) at 0x{:08x}\n", va(rva))),
            "{before} bytes before the slice: {out}"
        );
    }
}
