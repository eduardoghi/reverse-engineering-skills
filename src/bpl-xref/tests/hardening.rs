#![forbid(unsafe_code)]

use bpl_xref::{
    Budget, ClassIndex, CodeIndex, ExportKind, ExportTable, ImportTable, PeView, ReferenceIndex,
    TableState, classify_export_name,
};

const BASE: u32 = 0x400000;

struct Sec {
    name: &'static str,
    rva: u32,
    vsize: u32,
    raw: Vec<u8>,
    flags: u32,
    ptr: Option<u32>,
}

fn put16(data: &mut [u8], offset: usize, value: u16) {
    data[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
}

fn put32(data: &mut [u8], offset: usize, value: u32) {
    data[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

fn image(sections: &[Sec], image_size: u32, dirs: &[(usize, u32, u32)]) -> Vec<u8> {
    let headers = 0x400usize;
    let mut total = headers;
    let mut pointers = Vec::new();
    for section in sections {
        let pointer = section.ptr.map_or(total, |value| value as usize);
        pointers.push(pointer);
        total = total.max(pointer + section.raw.len());
    }
    let mut data = vec![0u8; total];
    data[..2].copy_from_slice(b"MZ");
    put32(&mut data, 0x3c, 0x80);
    data[0x80..0x84].copy_from_slice(b"PE\0\0");
    put16(&mut data, 0x84, 0x14c);
    put16(&mut data, 0x86, sections.len() as u16);
    let optional = 0x98;
    let optional_size = 96 + 16 * 8;
    put16(&mut data, 0x94, optional_size as u16);
    put16(&mut data, optional, 0x10b);
    put32(&mut data, optional + 28, BASE);
    put32(&mut data, optional + 32, 0x1000);
    put32(&mut data, optional + 36, 0x200);
    put32(&mut data, optional + 56, image_size);
    put32(&mut data, optional + 60, headers as u32);
    put32(&mut data, optional + 92, 16);
    for &(index, rva, size) in dirs {
        put32(&mut data, optional + 96 + 8 * index, rva);
        put32(&mut data, optional + 100 + 8 * index, size);
    }
    let table = optional + optional_size;
    for (index, section) in sections.iter().enumerate() {
        let header = table + 40 * index;
        data[header..header + section.name.len()].copy_from_slice(section.name.as_bytes());
        put32(&mut data, header + 8, section.vsize);
        put32(&mut data, header + 12, section.rva);
        put32(&mut data, header + 16, section.raw.len() as u32);
        put32(
            &mut data,
            header + 20,
            if section.raw.is_empty() {
                0
            } else {
                pointers[index] as u32
            },
        );
        put32(&mut data, header + 36, section.flags);
        let start = pointers[index];
        data[start..start + section.raw.len()].copy_from_slice(&section.raw);
    }
    data
}

fn text() -> Sec {
    Sec {
        name: ".text",
        rva: 0x1000,
        vsize: 0x200,
        raw: vec![0x90; 0x200],
        flags: 0x6000_0020,
        ptr: Some(0x400),
    }
}

fn parses_without_error(data: &[u8]) -> (Vec<u8>, Budget) {
    (data.to_vec(), Budget::default())
}

#[test]
fn export_names_are_classified_without_promoting_data() {
    assert_eq!(
        classify_export_name(b"@Sysconst@_SUnknown"),
        ExportKind::Data
    );
    assert_eq!(
        classify_export_name(b"@Unit@_SetExternalLog$qqrv"),
        ExportKind::Function
    );
    assert_eq!(classify_export_name(b"@Unit@TClass@"), ExportKind::Data);
    assert_eq!(
        classify_export_name(b"@$xp$39Unit@TClass"),
        ExportKind::Data
    );
    assert_eq!(classify_export_name(b"Initialize"), ExportKind::Unknown);
}

#[test]
fn directory_overflow_becomes_state_instead_of_aborting() {
    let sections = || {
        vec![
            text(),
            Sec {
                name: ".rdata",
                rva: 0x2000,
                vsize: 0x200,
                raw: vec![0; 0x200],
                flags: 0x4000_0040,
                ptr: Some(0x600),
            },
        ]
    };
    for (directory, expected) in [(0usize, TableState::Invalid), (1, TableState::Invalid)] {
        let data = image(&sections(), 0x3000, &[(directory, 0xffff_f000, 0x2000)]);
        let (data, mut budget) = parses_without_error(&data);
        let view = PeView::parse(&data, &mut budget).unwrap();
        if directory == 0 {
            let exports = ExportTable::parse(&view, &mut budget).unwrap();
            assert_eq!(exports.status().state(), expected);
        } else {
            let imports = ImportTable::parse(&view, &mut budget).unwrap();
            assert_eq!(imports.status().state(), expected);
        }
    }

    let data = image(&sections(), 0x3000, &[(5, 0xffff_f000, 0x2000)]);
    let (data, mut budget) = parses_without_error(&data);
    let view = PeView::parse(&data, &mut budget).unwrap();
    let classes = ClassIndex::discover(&view, &mut budget).unwrap();
    assert_eq!(classes.relocation_state(), TableState::Invalid);
    let references = ReferenceIndex::build(&view, &mut budget).unwrap();
    assert_eq!(references.status().state(), TableState::Invalid);
}

#[test]
fn oversized_forwarder_ordinal_is_recoverable() {
    let mut rdata = vec![0u8; 0x200];
    put32(&mut rdata, 16, 1);
    put32(&mut rdata, 20, 1);
    put32(&mut rdata, 24, 0);
    put32(&mut rdata, 28, 0x2040);
    put32(&mut rdata, 0x40, 0x2060);
    rdata[0x60..0x68].copy_from_slice(b"A.#70000");
    let data = image(
        &[
            text(),
            Sec {
                name: ".rdata",
                rva: 0x2000,
                vsize: 0x200,
                raw: rdata,
                flags: 0x4000_0040,
                ptr: Some(0x600),
            },
        ],
        0x3000,
        &[(0, 0x2000, 0x80)],
    );
    let (data, mut budget) = parses_without_error(&data);
    let view = PeView::parse(&data, &mut budget).unwrap();
    let exports = ExportTable::parse(&view, &mut budget).unwrap();
    assert_ne!(exports.status().state(), TableState::Complete);
}

#[test]
fn overlapping_import_slots_keep_valid_records_and_partial_state() {
    let mut rdata = vec![0u8; 0x200];
    for (index, name, lookup) in [(0usize, 0x2100u32, 0x2080u32), (1, 0x2110, 0x2088)] {
        let offset = index * 20;
        put32(&mut rdata, offset, lookup);
        put32(&mut rdata, offset + 12, name);
        put32(&mut rdata, offset + 16, 0x2090);
    }
    put32(&mut rdata, 0x80, 0x20c0);
    put32(&mut rdata, 0x88, 0x20c8);
    put32(&mut rdata, 0x90, 0x20c0);
    rdata[0xc2..0xc6].copy_from_slice(b"Foo\0");
    rdata[0xca..0xce].copy_from_slice(b"Bar\0");
    rdata[0x100..0x108].copy_from_slice(b"A.dll\0\0\0");
    rdata[0x110..0x118].copy_from_slice(b"B.dll\0\0\0");
    let data = image(
        &[
            text(),
            Sec {
                name: ".rdata",
                rva: 0x2000,
                vsize: 0x200,
                raw: rdata,
                flags: 0x4000_0040,
                ptr: Some(0x600),
            },
        ],
        0x3000,
        &[(1, 0x2000, 0x28)],
    );
    let (data, mut budget) = parses_without_error(&data);
    let view = PeView::parse(&data, &mut budget).unwrap();
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    assert_eq!(imports.status().state(), TableState::Partial);
    assert!(
        imports
            .status()
            .issues()
            .any(|(issue, _)| issue.as_str() == "import-thunk")
    );
    // Both validated records remain visible. by_slot requires one exact start
    // with no overlap, so this ambiguous slot is not resolved to a symbol.
    assert_eq!(imports.entries().count(), 2);
    assert!(imports.by_slot(bpl_xref::Rva(0x2090)).is_none());
    assert_eq!(
        imports.slot_at(bpl_xref::Rva(0x2090)),
        bpl_xref::ImportSlot::Ambiguous
    );
    let targets: Vec<_> = imports
        .slot_entries(bpl_xref::Rva(0x2090))
        .map(|(_, import)| import.target)
        .collect();
    assert_eq!(targets.len(), 2);
    assert_ne!(targets[0], targets[1]);
    assert_eq!(
        bpl_xref::method_target(
            &view,
            &imports,
            bpl_xref::Va(BASE as u64 + 0x2090),
            &mut budget
        )
        .unwrap(),
        bpl_xref::MethodTarget::ImportSlot
    );
}

#[test]
fn partial_import_overlap_is_ambiguous() {
    let mut rdata = vec![0u8; 0x200];
    put32(&mut rdata, 0, 0x2080);
    put32(&mut rdata, 12, 0x2100);
    put32(&mut rdata, 16, 0x2090);
    put32(&mut rdata, 20, 0x2088);
    put32(&mut rdata, 32, 0x2110);
    put32(&mut rdata, 36, 0x2092);
    put32(&mut rdata, 0x80, 0x20c0);
    put32(&mut rdata, 0x88, 0x20c8);
    put32(&mut rdata, 0x90, 0x20c0);
    put32(&mut rdata, 0x92, 0x20c8);
    rdata[0xc2..0xc6].copy_from_slice(b"Foo\0");
    rdata[0xca..0xce].copy_from_slice(b"Bar\0");
    rdata[0x100..0x108].copy_from_slice(b"A.dll\0\0\0");
    rdata[0x110..0x118].copy_from_slice(b"B.dll\0\0\0");
    let data = image(
        &[
            text(),
            Sec {
                name: ".rdata",
                rva: 0x2000,
                vsize: 0x200,
                raw: rdata,
                flags: 0x4000_0040,
                ptr: Some(0x600),
            },
        ],
        0x3000,
        &[(1, 0x2000, 0x2c)],
    );
    let (data, mut budget) = parses_without_error(&data);
    let view = PeView::parse(&data, &mut budget).unwrap();
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    assert!(matches!(
        imports.slot_at(bpl_xref::Rva(0x2090)),
        bpl_xref::ImportSlot::Unambiguous(_, _)
    ));
    assert_eq!(
        imports.slot_at(bpl_xref::Rva(0x2092)),
        bpl_xref::ImportSlot::Ambiguous
    );
    assert!(matches!(
        imports.slot_at(bpl_xref::Rva(0x2091)),
        bpl_xref::ImportSlot::Unambiguous(_, _)
    ));
    assert!(imports.by_slot(bpl_xref::Rva(0x2090)).is_none());
    assert!(imports.by_slot(bpl_xref::Rva(0x2091)).is_none());
    assert!(imports.by_slot(bpl_xref::Rva(0x2092)).is_none());
    assert_eq!(
        bpl_xref::method_target(
            &view,
            &imports,
            bpl_xref::Va(BASE as u64 + 0x2091),
            &mut budget
        )
        .unwrap(),
        bpl_xref::MethodTarget::ImportSlot
    );
    assert!(matches!(
        imports.slot_at(bpl_xref::Rva(0x2094)),
        bpl_xref::ImportSlot::Unambiguous(_, _)
    ));
}

#[test]
fn identical_import_entries_are_still_ambiguous() {
    let mut rdata = vec![0u8; 0x200];
    for index in 0..2 {
        let offset = index * 20;
        put32(&mut rdata, offset, 0x2080);
        put32(&mut rdata, offset + 12, 0x2100 + index as u32 * 0x10);
        put32(&mut rdata, offset + 16, 0x2090);
    }
    put32(&mut rdata, 0x80, 0x20c0);
    put32(&mut rdata, 0x90, 0x20c0);
    rdata[0xc2..0xc6].copy_from_slice(b"Foo\0");
    rdata[0x100..0x108].copy_from_slice(b"A.dll\0\0\0");
    rdata[0x110..0x118].copy_from_slice(b"B.dll\0\0\0");
    let data = image(
        &[
            text(),
            Sec {
                name: ".rdata",
                rva: 0x2000,
                vsize: 0x200,
                raw: rdata,
                flags: 0x4000_0040,
                ptr: Some(0x600),
            },
        ],
        0x3000,
        &[(1, 0x2000, 0x28)],
    );
    let (data, mut budget) = parses_without_error(&data);
    let view = PeView::parse(&data, &mut budget).unwrap();
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    assert_eq!(
        imports.slot_at(bpl_xref::Rva(0x2090)),
        bpl_xref::ImportSlot::Ambiguous
    );
    assert_eq!(imports.slot_entries(bpl_xref::Rva(0x2090)).count(), 2);
}

#[test]
fn export_ordinal_range_overflow_is_recoverable() {
    let mut rdata = vec![0u8; 0x200];
    put32(&mut rdata, 16, 0xffff_fff0);
    put32(&mut rdata, 20, 0x20);
    put32(&mut rdata, 24, 0);
    put32(&mut rdata, 28, 0x2040);
    let data = image(
        &[
            text(),
            Sec {
                name: ".rdata",
                rva: 0x2000,
                vsize: 0x200,
                raw: rdata,
                flags: 0x4000_0040,
                ptr: Some(0x600),
            },
        ],
        0x3000,
        &[(0, 0x2000, 0x100)],
    );
    let (data, mut budget) = parses_without_error(&data);
    let view = PeView::parse(&data, &mut budget).unwrap();
    let exports = ExportTable::parse(&view, &mut budget).unwrap();
    assert_ne!(exports.status().state(), TableState::Complete);
    assert_eq!(exports.slot_count(), 0x20);
}

#[test]
fn unaligned_rtti_scan_uses_the_peview_mapping() {
    let rva_to_raw = |rva: u32| (rva - 0x2000 - 0x80) as usize;
    let mut raw = vec![0u8; 0x1000];
    let vmt = 0x2400u32;
    put32(&mut raw, rva_to_raw(vmt - 0x4c), BASE + vmt);
    put32(&mut raw, rva_to_raw(vmt - 0x2c), BASE + 0x2600);
    let name = rva_to_raw(0x2600);
    raw[name..name + 7].copy_from_slice(b"\x06TFirst");
    let data = image(
        &[
            text(),
            Sec {
                name: ".data",
                rva: 0x2000,
                vsize: 0x1000,
                raw,
                flags: 0xc000_0040,
                ptr: Some(0x680),
            },
        ],
        0x3000,
        &[],
    );
    let (data, mut budget) = parses_without_error(&data);
    let view = PeView::parse(&data, &mut budget).unwrap();
    assert_eq!(
        view.code_class(bpl_xref::Va(0x401010)),
        bpl_xref::CodeClass::Code
    );
    let classes = ClassIndex::discover(&view, &mut budget).unwrap();
    assert_eq!(classes.classes().len(), 1);
}

#[test]
fn code_index_propagates_partial_import_state() {
    let mut rdata = vec![0u8; 0x200];
    for (index, name) in [0x2100u32, 0x2110].into_iter().enumerate() {
        let offset = index * 20;
        put32(&mut rdata, offset, 0x2080);
        put32(&mut rdata, offset + 12, name);
        put32(&mut rdata, offset + 16, 0x2090);
    }
    put32(&mut rdata, 0x80, 0x20c0);
    put32(&mut rdata, 0x88, 0x20c8);
    put32(&mut rdata, 0x90, 0x20c0);
    rdata[0xc2..0xc6].copy_from_slice(b"Foo\0");
    rdata[0xca..0xce].copy_from_slice(b"Bar\0");
    rdata[0x100..0x108].copy_from_slice(b"A.dll\0\0\0");
    rdata[0x110..0x118].copy_from_slice(b"B.dll\0\0\0");
    let data = image(
        &[
            text(),
            Sec {
                name: ".rdata",
                rva: 0x2000,
                vsize: 0x200,
                raw: rdata,
                flags: 0x4000_0040,
                ptr: Some(0x600),
            },
        ],
        0x3000,
        &[(1, 0x2000, 0x28)],
    );
    let (data, mut budget) = parses_without_error(&data);
    let view = PeView::parse(&data, &mut budget).unwrap();
    let exports = ExportTable::parse(&view, &mut budget).unwrap();
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    let classes = ClassIndex::discover(&view, &mut budget).unwrap();
    let index = CodeIndex::build(&view, &exports, &imports, &classes, &mut budget).unwrap();
    assert_eq!(index.state().import_state, TableState::Partial);
    assert!(
        index
            .state()
            .import_issues
            .iter()
            .any(|(issue, _)| issue.as_str() == "import-thunk")
    );
}
