#![forbid(unsafe_code)]

use bpl_xref::{Budget, ImageBytes, PeView, Resources, TableIssue, TableState};

const OPTIONAL: usize = 0x98;
const RAW: usize = 0x200;
const BASE: u64 = 0x400000;
const DATA_RVA: u32 = 0x1000;
const RESOURCE_RVA: u32 = 0x1100;

fn put_u16(data: &mut [u8], offset: usize, value: u16) {
    data[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
}

fn put_u32(data: &mut [u8], offset: usize, value: u32) {
    data[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

fn image() -> Vec<u8> {
    let mut data = vec![0; RAW + 0x400];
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
    // Resource directory.
    put_u32(&mut data, OPTIONAL + 96 + 2 * 8, RESOURCE_RVA);
    put_u32(&mut data, OPTIONAL + 96 + 2 * 8 + 4, 0x90);
    data[section..section + 5].copy_from_slice(b".data");
    put_u32(&mut data, section + 8, 0x1000);
    put_u32(&mut data, section + 12, DATA_RVA);
    put_u32(&mut data, section + 16, 0x400);
    put_u32(&mut data, section + 20, RAW as u32);
    put_u32(&mut data, section + 36, 0xc0000040);
    data
}

fn at(rva: u32) -> usize {
    RAW + (rva - DATA_RVA) as usize
}

fn string_tree(data: &mut [u8]) {
    let root = at(RESOURCE_RVA);
    put_u16(data, root + 12, 0);
    put_u16(data, root + 14, 1);
    put_u32(data, root + 16, 6);
    put_u32(data, root + 20, 0x8000_0000 | 0x30);

    let kind = at(RESOURCE_RVA + 0x30);
    put_u16(data, kind + 14, 1);
    put_u32(data, kind + 16, 4096);
    put_u32(data, kind + 20, 0x8000_0000 | 0x50);

    let language = at(RESOURCE_RVA + 0x50);
    put_u16(data, language + 14, 1);
    put_u32(data, language + 16, 0x409);
    put_u32(data, language + 20, 0x70);

    let entry = at(RESOURCE_RVA + 0x70);
    put_u32(data, entry, 0x1300);
    put_u32(data, entry + 4, 2 + 6);
    put_u16(data, at(0x1300), 3);
    let text = at(0x1300) + 2;
    data[text..text + 6].copy_from_slice(&[b'A', 0, b'B', 0, b'C', 0]);
}

#[test]
fn walks_string_table_entries() {
    let mut data = image();
    string_tree(&mut data);
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut resources = Resources::parse(&view, &mut budget).unwrap();
    assert_eq!(resources.status().state(), TableState::Complete);
    let entries = resources.entries();
    assert_eq!(entries.len(), 1);
    assert_eq!(entries[0].type_id, 6);
    assert_eq!(entries[0].name_id, Some(4096));
    assert_eq!(entries[0].language, Some(0x409));
    let entry = entries[0];
    let body = resources.data(&view, &entry, &mut budget).unwrap().unwrap();
    assert_eq!(body.len(), 8);
}

/// A directory of size 0 is empty only when its root says so.
#[test]
fn a_directory_without_a_size_is_whole_when_its_root_is_empty() {
    let parse = |change: &dyn Fn(&mut Vec<u8>)| {
        let mut data = image();
        put_u32(&mut data, OPTIONAL + 96 + 2 * 8 + 4, 0);
        change(&mut data);
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let resources = Resources::parse(&view, &mut budget).unwrap();
        assert!(resources.entries().is_empty());
        let issues: Vec<_> = resources.status().issues().collect();
        (resources.status().state(), issues)
    };
    let damaged = (
        TableState::Invalid,
        vec![(TableIssue::ResourceDirectory, 1)],
    );
    assert_eq!(parse(&|_| ()), (TableState::Complete, vec![]));
    // An entry with a name and one with a number.
    for count in [12, 14] {
        assert_eq!(
            parse(&|data| put_u16(data, at(RESOURCE_RVA) + count, 1)),
            damaged
        );
    }
    // A root outside the image.
    let root = OPTIONAL + 96 + 2 * 8;
    assert_eq!(parse(&|data| put_u32(data, root, 0x7000_0000)), damaged);
}

#[test]
fn a_cyclic_directory_is_damaged_without_looping() {
    let mut data = image();
    string_tree(&mut data);
    // The type entry points back at the root directory.
    put_u32(&mut data, at(RESOURCE_RVA) + 20, 0x8000_0000);
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let resources = Resources::parse(&view, &mut budget).unwrap();
    assert!(resources.entries().is_empty());
    assert!(
        resources
            .status()
            .issues()
            .any(|(issue, _)| issue == TableIssue::ResourceCycle)
    );
}

#[test]
fn resource_data_outside_the_image_is_skipped() {
    let mut data = image();
    string_tree(&mut data);
    put_u32(&mut data, at(RESOURCE_RVA + 0x70), 0x7fff_0000);
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let resources = Resources::parse(&view, &mut budget).unwrap();
    assert!(resources.entries().is_empty());
    assert!(
        resources
            .status()
            .issues()
            .any(|(issue, _)| issue == TableIssue::ResourceData)
    );
}

#[test]
fn a_truncated_directory_keeps_only_the_available_entries() {
    let mut data = image();
    string_tree(&mut data);
    put_u16(&mut data, at(RESOURCE_RVA) + 14, 500);
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let resources = Resources::parse(&view, &mut budget).unwrap();
    assert!(
        resources
            .status()
            .issues()
            .any(|(issue, _)| issue == TableIssue::ResourceDirectory)
    );
}

#[test]
fn metadata_outside_the_declared_size_is_recovered_and_reported() {
    let mut data = image();
    string_tree(&mut data);
    // The root header and first entry fit, the type directory does not.
    put_u32(&mut data, OPTIONAL + 96 + 2 * 8 + 4, 0x20);
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let resources = Resources::parse(&view, &mut budget).unwrap();
    assert_eq!(resources.entries().len(), 1);
    assert_eq!(resources.status().state(), TableState::Partial);
    assert!(
        resources
            .status()
            .issues()
            .any(|(issue, _)| issue == TableIssue::ResourceOutsideSize)
    );
}

#[test]
fn a_payload_that_does_not_fit_marks_the_table_partial() {
    let mut data = image();
    string_tree(&mut data);
    put_u32(&mut data, at(RESOURCE_RVA + 0x70) + 4, 0x1000);
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut resources = Resources::parse(&view, &mut budget).unwrap();
    let entry = resources.entries()[0];
    assert!(
        resources
            .data(&view, &entry, &mut budget)
            .unwrap()
            .is_none()
    );
    assert_eq!(resources.status().state(), TableState::Partial);
    assert!(
        resources
            .status()
            .issues()
            .any(|(issue, _)| issue == TableIssue::ResourceData)
    );
}

#[test]
fn file_backed_image_bytes_are_not_needed_for_the_tree() {
    // Keep the helper honest about reading through the existing ImageBytes API.
    let path = std::env::temp_dir().join(format!("bpl-resources-{}", std::process::id()));
    let mut data = image();
    string_tree(&mut data);
    std::fs::write(&path, &data).unwrap();
    let mut budget = Budget::default();
    let file = ImageBytes::open(&path, &mut budget).unwrap();
    let view = PeView::parse(file.as_slice(), &mut budget).unwrap();
    assert_eq!(
        Resources::parse(&view, &mut budget)
            .unwrap()
            .entries()
            .len(),
        1
    );
    std::fs::remove_file(path).unwrap();
}

fn named_tree(data: &mut [u8], name_rva: u32, units: u16) {
    string_tree(data);
    // Name the RCDATA entry; the language entry still points at its data.
    put_u32(
        data,
        at(RESOURCE_RVA + 0x30) + 16,
        0x8000_0000 | (name_rva - RESOURCE_RVA),
    );
    put_u16(data, at(name_rva), units);
}

#[test]
fn named_resource_units_are_read_within_the_declared_region() {
    let mut data = image();
    named_tree(&mut data, 0x1280, 3);
    let text = at(0x1280) + 2;
    data[text..text + 6].copy_from_slice(&[b'A', 0, b'B', 0, b'C', 0]);
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut resources = Resources::parse(&view, &mut budget).unwrap();
    let entry = resources.entries()[0];
    assert!(entry.name_rva.is_some());
    let units = resources
        .name_units(&view, &entry, &mut budget)
        .unwrap()
        .unwrap();
    assert_eq!(units, &[b'A', 0, b'B', 0, b'C', 0]);
}

#[test]
fn named_resource_outside_the_declared_size_is_recovered_and_reported() {
    let mut data = image();
    named_tree(&mut data, 0x1280, 3);
    // Shrink the declared directory so the name lies outside it but the file
    // still holds the whole name.
    put_u32(&mut data, OPTIONAL + 96 + 2 * 8 + 4, 0x80);
    let text = at(0x1280) + 2;
    data[text..text + 6].copy_from_slice(&[b'A', 0, b'B', 0, b'C', 0]);
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut resources = Resources::parse(&view, &mut budget).unwrap();
    let entry = resources.entries()[0];
    let units = resources
        .name_units(&view, &entry, &mut budget)
        .unwrap()
        .unwrap();
    assert_eq!(units.len(), 6);
    assert_eq!(resources.status().state(), TableState::Partial);
    assert!(
        resources
            .status()
            .issues()
            .any(|(issue, _)| issue == TableIssue::ResourceOutsideSize)
    );
}

#[test]
fn a_named_resource_span_outside_the_image_is_damaged_and_skipped() {
    let mut data = image();
    // The length prefix sits in the last two mapped bytes; the text does not fit.
    named_tree(&mut data, 0x13fe, 4);
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut resources = Resources::parse(&view, &mut budget).unwrap();
    let entry = resources.entries()[0];
    assert!(
        resources
            .name_units(&view, &entry, &mut budget)
            .unwrap()
            .is_none()
    );
    assert!(
        resources
            .status()
            .issues()
            .any(|(issue, _)| issue == TableIssue::ResourceName)
    );
}
