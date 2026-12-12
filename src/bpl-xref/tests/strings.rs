#![forbid(unsafe_code)]

use bpl_xref::{
    Budget, Error, ExportTable, Limits, PeView, StringReport, TableIssue, TableState,
    flags_command, str_command, string_analysis,
};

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

fn adjacent_sections_image() -> Vec<u8> {
    let text_raw = 0x1000usize;
    let data_raw = 0x400usize;
    let mut data = vec![0; RAW + text_raw + data_raw];
    data[..2].copy_from_slice(b"MZ");
    put_u32(&mut data, 0x3c, 0x80);
    data[0x80..0x84].copy_from_slice(b"PE\0\0");
    put_u16(&mut data, 0x84, 0x14c);
    put_u16(&mut data, 0x86, 2);
    let section = OPTIONAL + 96 + 16 * 8;
    put_u16(&mut data, 0x94, (section - OPTIONAL) as u16);
    put_u16(&mut data, OPTIONAL, 0x10b);
    put_u32(&mut data, OPTIONAL + 28, BASE as u32);
    put_u32(&mut data, OPTIONAL + 32, 0x1000);
    put_u32(&mut data, OPTIONAL + 36, 0x200);
    put_u32(&mut data, OPTIONAL + 56, 0x3000);
    put_u32(&mut data, OPTIONAL + 60, RAW as u32);
    put_u32(&mut data, OPTIONAL + 92, 16);
    for (index, (name, rva, raw_size, raw_offset, flags)) in [
        (b".text".as_slice(), 0x1000u32, text_raw, RAW, 0x60000020u32),
        (
            b".data".as_slice(),
            0x2000u32,
            data_raw,
            RAW + 0x1000,
            0xc0000040u32,
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let header = section + index * 40;
        data[header..header + name.len()].copy_from_slice(name);
        put_u32(&mut data, header + 8, raw_size as u32);
        put_u32(&mut data, header + 12, rva);
        put_u32(&mut data, header + 16, raw_size as u32);
        put_u32(&mut data, header + 20, raw_offset as u32);
        put_u32(&mut data, header + 36, flags);
    }
    data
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

fn alias_sections_image() -> Vec<u8> {
    let raw_size = 0x400usize;
    let mut data = vec![0; RAW + raw_size];
    data[..2].copy_from_slice(b"MZ");
    put_u32(&mut data, 0x3c, 0x80);
    data[0x80..0x84].copy_from_slice(b"PE\0\0");
    put_u16(&mut data, 0x84, 0x14c);
    put_u16(&mut data, 0x86, 2);
    let section = OPTIONAL + 96 + 16 * 8;
    put_u16(&mut data, 0x94, (section - OPTIONAL) as u16);
    put_u16(&mut data, OPTIONAL, 0x10b);
    put_u32(&mut data, OPTIONAL + 28, BASE as u32);
    put_u32(&mut data, OPTIONAL + 32, 0x1000);
    put_u32(&mut data, OPTIONAL + 36, 0x200);
    put_u32(&mut data, OPTIONAL + 56, 0x3000);
    put_u32(&mut data, OPTIONAL + 60, RAW as u32);
    put_u32(&mut data, OPTIONAL + 92, 16);
    for (index, (name, rva, flags)) in [
        (b".text".as_slice(), 0x1000u32, 0x60000020u32),
        (b".data".as_slice(), 0x2000u32, 0xc0000040u32),
    ]
    .into_iter()
    .enumerate()
    {
        let header = section + index * 40;
        data[header..header + name.len()].copy_from_slice(name);
        put_u32(&mut data, header + 8, raw_size as u32);
        put_u32(&mut data, header + 12, rva);
        put_u32(&mut data, header + 16, raw_size as u32);
        put_u32(&mut data, header + 20, RAW as u32);
        put_u32(&mut data, header + 36, flags);
    }
    data
}

fn resource_image(directory_size: u32) -> Vec<u8> {
    let raw_size = 0x800usize;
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
    put_u32(&mut data, OPTIONAL + 56, 0x2000);
    put_u32(&mut data, OPTIONAL + 60, RAW as u32);
    put_u32(&mut data, OPTIONAL + 92, 16);
    put_u32(&mut data, OPTIONAL + 96 + 2 * 8, 0x1100);
    put_u32(&mut data, OPTIONAL + 96 + 2 * 8 + 4, directory_size);
    data[section..section + 5].copy_from_slice(b".data");
    put_u32(&mut data, section + 8, 0x1000);
    put_u32(&mut data, section + 12, 0x1000);
    put_u32(&mut data, section + 16, raw_size as u32);
    put_u32(&mut data, section + 20, RAW as u32);
    put_u32(&mut data, section + 36, 0xc0000040);

    let rva = |rva: u32| RAW + (rva - 0x1000) as usize;
    let root = rva(0x1100);
    put_u16(&mut data, root + 14, 1);
    put_u32(&mut data, root + 16, 6);
    put_u32(&mut data, root + 20, 0x8000_0000 | 0x30);
    let kind = rva(0x1130);
    put_u16(&mut data, kind + 14, 1);
    put_u32(&mut data, kind + 16, 4096);
    put_u32(&mut data, kind + 20, 0x8000_0000 | 0x50);
    let language = rva(0x1150);
    put_u16(&mut data, language + 14, 1);
    put_u32(&mut data, language + 16, 0x409);
    put_u32(&mut data, language + 20, 0x70);
    let entry = rva(0x1170);
    put_u32(&mut data, entry, 0x1300);
    put_u32(&mut data, entry + 4, 2 + 6);
    put_u16(&mut data, rva(0x1300), 3);
    let text = rva(0x1300) + 2;
    data[text..text + 6].copy_from_slice(&[b'A', 0, b'B', 0, b'C', 0]);
    data
}

fn report(data: &[u8]) -> StringReport {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let exports = ExportTable::parse(&view, &mut budget).unwrap();
    string_analysis(&view, &exports, &mut budget).unwrap()
}

fn collect(data: &[u8]) -> Vec<String> {
    report(data).lines
}

fn collect_with(data: &[u8], limits: Limits) -> Result<Vec<String>, Error> {
    let mut parse_budget = Budget::default();
    let view = PeView::parse(data, &mut parse_budget).unwrap();
    let exports = ExportTable::parse(&view, &mut parse_budget).unwrap();
    let mut budget = Budget::new(limits);
    string_analysis(&view, &exports, &mut budget).map(|report| report.lines)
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
fn a_literal_split_between_adjacent_sections_is_rejected() {
    let mut data = adjacent_sections_image();
    ansi_literal(&mut data, 0x1200, b"ABC");
    // The header is the last eight bytes of .text and the text starts .data.
    ansi_literal(&mut data, 0x2000, b"XYZ");
    assert_eq!(collect(&data), ["ansi\t'ABC'"]);
}

#[test]
fn partial_resource_recovery_is_kept_in_the_report() {
    let data = resource_image(0x20);
    let report = report(&data);
    assert_eq!(report.resources, TableState::Partial);
    assert!(
        report
            .resource_issues
            .iter()
            .any(|(issue, _)| *issue == TableIssue::ResourceOutsideSize)
    );
    assert_eq!(report.relocations, TableState::Absent);
}

#[test]
fn partial_resources_are_reported_on_stderr() {
    let data = resource_image(0x20);
    let path = std::env::temp_dir().join(format!(
        "bpl-strings-partial-{}-{}.exe",
        std::process::id(),
        line!()
    ));
    std::fs::write(&path, data).unwrap();
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_bpl-xref"))
        .arg("strings")
        .arg(&path)
        .output()
        .unwrap();
    std::fs::remove_file(path).unwrap();
    assert!(output.status.success());
    let stdout = String::from_utf8(output.stdout).unwrap();
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(stdout.contains("resourcestring"));
    assert!(stderr.contains("resources: partial"));
    assert!(stderr.contains("resource-outside-size"));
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

#[test]
fn shared_physical_regions_keep_every_rva() {
    let mut data = alias_sections_image();
    ansi_literal(&mut data, 0x1200, b"ABC");
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let exports = ExportTable::parse(&view, &mut budget).unwrap();
    let mut out = Vec::new();
    str_command(&mut out, &view, &exports, &["ABC".to_owned()], &mut budget).unwrap();
    let text = String::from_utf8(out).unwrap();
    assert!(text.contains("'ABC' (cp1252, AnsiString literal) at 0x00401200"));
    assert!(text.contains("'ABC' (cp1252, AnsiString literal) at 0x00402200"));
}

#[test]
fn flags_range_does_not_read_windows_across_section_regions() {
    let mut data = adjacent_sections_image();
    ansi_literal(&mut data, 0x2200, b"ABC");
    // This value starts at the last three bytes of .text and would only be
    // visible by reading four physically consecutive bytes into .data.
    put_u32(&mut data, at(0x1ffd), 0x00402200);
    put_u32(&mut data, at(0x21f0), 0x00402200);
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut out = Vec::new();
    let report = flags_command(&mut out, &view, Some((0x401ff0, 0x402000)), &mut budget).unwrap();
    assert_eq!(report.strings, 0);
    assert!(out.is_empty());

    let mut out = Vec::new();
    let report = flags_command(&mut out, &view, Some((0x4021f0, 0x402220)), &mut budget).unwrap();
    assert_eq!(report.strings, 1);
    assert_eq!(
        String::from_utf8(out).unwrap(),
        "f+ str.ABC 3 @ 0x00402200\n"
    );
}

#[test]
fn str_groups_holder_targets_without_relocations() {
    let mut data = image(0x400);
    ansi_literal(&mut data, 0x1200, b"ABC");
    ansi_literal(&mut data, 0x1300, b"DBC");
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let exports = ExportTable::parse(&view, &mut budget).unwrap();
    let mut out = Vec::new();
    let report = str_command(&mut out, &view, &exports, &["BC".to_owned()], &mut budget).unwrap();
    assert!(report.matched);
    let text = String::from_utf8(out).unwrap();
    assert!(text.contains("'BC' in 'ABC' at 0x00401200"));
    assert!(text.contains("'BC' in 'DBC' at 0x00401300"));
}

#[test]
fn str_and_flags_use_the_shared_literal_catalog() {
    let mut data = image(0x400);
    ansi_literal(&mut data, 0x1200, b"ABC");
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let exports = ExportTable::parse(&view, &mut budget).unwrap();
    let mut out = Vec::new();
    let report = str_command(&mut out, &view, &exports, &["ABC".to_owned()], &mut budget).unwrap();
    assert!(report.matched);
    let text = String::from_utf8(out).unwrap();
    assert!(text.contains("'ABC' (cp1252, AnsiString literal) at 0x00401200"));
    assert!(text.contains("no direct references"));

    let mut out = Vec::new();
    let report = flags_command(&mut out, &view, None, &mut budget).unwrap();
    assert_eq!((report.thunks, report.strings), (0, 1));
    assert_eq!(
        String::from_utf8(out).unwrap(),
        "f+ str.ABC 3 @ 0x00401200\n"
    );
}
