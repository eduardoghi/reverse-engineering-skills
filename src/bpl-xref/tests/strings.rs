#![forbid(unsafe_code)]

use bpl_xref::{Budget, Error, ExportTable, Limits, PeView, string_lines};

const OPTIONAL: usize = 0x98;
const RAW: usize = 0x200;
const BASE: u64 = 0x400000;
const TEXT_RVA: u32 = 0x1000;

fn put_u16(data: &mut [u8], offset: usize, value: u16) {
    data[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
}

fn put_u32(data: &mut [u8], offset: usize, value: u32) {
    data[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

fn image(raw_size: usize) -> Vec<u8> {
    let mut data = vec![0; RAW + raw_size];
    data[..2].copy_from_slice(b"MZ");
    put_u32(&mut data, 0x3c, 0x80);
    data[0x80..0x84].copy_from_slice(b"PE\0\0");
    put_u16(&mut data, 0x84, 0x14c);
    put_u16(&mut data, 0x86, 1);
    let section = OPTIONAL + 96 + 16 * 8;
    put_u16(&mut data, 0x94, (section - OPTIONAL) as u16);
    put_u16(&mut data, OPTIONAL, 0x10b);
    put_u32(&mut data, OPTIONAL + 28, BASE as u32);
    put_u32(&mut data, OPTIONAL + 32, 0x1000);
    put_u32(&mut data, OPTIONAL + 36, 0x200);
    put_u32(
        &mut data,
        OPTIONAL + 56,
        0x1000 + (raw_size as u32).next_multiple_of(0x1000),
    );
    put_u32(&mut data, OPTIONAL + 60, RAW as u32);
    put_u32(&mut data, OPTIONAL + 92, 16);
    data[section..section + 5].copy_from_slice(b".text");
    put_u32(&mut data, section + 8, raw_size as u32);
    put_u32(&mut data, section + 12, TEXT_RVA);
    put_u32(&mut data, section + 16, raw_size as u32);
    put_u32(&mut data, section + 20, RAW as u32);
    put_u32(&mut data, section + 36, 0x60000020);
    data
}

fn at(rva: u32) -> usize {
    RAW + (rva - TEXT_RVA) as usize
}

fn ansi_literal(data: &mut [u8], rva: u32, text: &[u8]) {
    let offset = at(rva);
    data[offset - 8..offset - 4].fill(0xff);
    put_u32(data, offset - 4, text.len() as u32);
    data[offset..offset + text.len()].copy_from_slice(text);
}

fn unicode_literal(data: &mut [u8], rva: u32, text: &[u16]) {
    let offset = at(rva);
    put_u16(data, offset - 10, 2);
    data[offset - 8..offset - 4].fill(0xff);
    put_u32(data, offset - 4, text.len() as u32);
    let mut at = offset;
    for unit in text {
        put_u16(data, at, *unit);
        at += 2;
    }
}

fn collect(data: &[u8]) -> Vec<String> {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let exports = ExportTable::parse(&view, &mut budget).unwrap();
    string_lines(&view, &exports, &mut budget).unwrap()
}

fn collect_with(data: &[u8], limits: Limits) -> Result<Vec<String>, Error> {
    let mut parse_budget = Budget::default();
    let view = PeView::parse(data, &mut parse_budget).unwrap();
    let exports = ExportTable::parse(&view, &mut parse_budget).unwrap();
    let mut budget = Budget::new(limits);
    string_lines(&view, &exports, &mut budget)
}

#[test]
fn finds_ansi_and_unicode_literals_without_relocations() {
    let mut data = image(0x400);
    ansi_literal(&mut data, 0x1200, b"ABC");
    unicode_literal(&mut data, 0x1300, &[b'X' as u16, b'Y' as u16, b'Z' as u16]);
    assert_eq!(collect(&data), ["ansi\t'ABC'", "unicode\t'XYZ'"]);
}

#[test]
fn rejects_an_undefined_cp1252_byte() {
    let mut data = image(0x400);
    ansi_literal(&mut data, 0x1200, b"a\x81b");
    assert!(collect(&data).is_empty());
}

#[test]
fn keeps_control_characters_and_escapes_them_for_the_line() {
    let mut data = image(0x400);
    ansi_literal(&mut data, 0x1200, b"\x07");
    assert_eq!(collect(&data), ["ansi\t'\\x07'"]);
}

#[test]
fn a_literal_that_claims_more_bytes_than_the_file_has_is_ignored() {
    let mut data = image(0x400);
    ansi_literal(&mut data, 0x1200, b"ABC");
    put_u32(&mut data, at(0x1200) - 4, u32::MAX);
    assert!(collect(&data).is_empty());
}

#[test]
fn exhausted_work_and_memory_budgets_stop_before_allocating_output() {
    let mut data = image(0x400);
    ansi_literal(&mut data, 0x1200, b"ABC");
    let work = Limits {
        work: 16,
        ..Limits::default()
    };
    assert!(matches!(
        collect_with(&data, work),
        Err(Error::Limit("work"))
    ));
    let memory = Limits {
        work: u64::MAX,
        memory_bytes: 1,
        ..Limits::default()
    };
    assert!(matches!(
        collect_with(&data, memory),
        Err(Error::Limit("memory"))
    ));
}
