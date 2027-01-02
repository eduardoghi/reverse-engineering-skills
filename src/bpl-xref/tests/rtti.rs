#![forbid(unsafe_code)]

use bpl_xref::{
    Budget, ClassIndex, ImportTable, Limits, MethodTarget, Parent, PeView, TableIssue, TableState,
    Va, VmtLayout, VmtOptions, enum_command, method_target, vmt_command,
};

const OPTIONAL: usize = 0x98;
const HEADERS: usize = 0x400;
const RAW: usize = 0x200;
const BASE: u64 = 0x400000;
const TEXT_RVA: u32 = 0x1000;
const RELOC_RVA: u32 = 0x2000;

fn put_u16(data: &mut [u8], offset: usize, value: u16) {
    data[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
}

fn put_u32(data: &mut [u8], offset: usize, value: u32) {
    data[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

fn content_offset(offset: usize) -> u32 {
    TEXT_RVA + offset as u32
}

fn relocations(rvas: &[u32]) -> Vec<u8> {
    let mut pages: Vec<(u32, Vec<u16>)> = Vec::new();
    for &rva in rvas {
        let page = rva & !0xFFF;
        let offset = (rva & 0xFFF) as u16;
        match pages.iter_mut().find(|(p, _)| *p == page) {
            Some((_, entries)) => entries.push(offset),
            None => pages.push((page, vec![offset])),
        }
    }
    let mut body = Vec::new();
    for (page, mut entries) in pages {
        entries.sort_unstable();
        if !entries.len().is_multiple_of(2) {
            entries.push(0);
        }
        let size = 8 + 2 * entries.len() as u32;
        body.extend_from_slice(&page.to_le_bytes());
        body.extend_from_slice(&size.to_le_bytes());
        for entry in entries {
            body.extend_from_slice(&((3u16 << 12) | entry).to_le_bytes());
        }
    }
    body
}

fn image(content: &[u8], reloc_rvas: &[u32], directories: &[(usize, u32, u32)]) -> Vec<u8> {
    let reloc = relocations(reloc_rvas);
    // After the content, when that one passes the usual address.
    let reloc_rva = RELOC_RVA.max((TEXT_RVA + content.len() as u32).next_multiple_of(0x1000));
    let mut sections: Vec<(&[u8], u32, &[u8], u32)> =
        vec![(b".text", TEXT_RVA, content, 0x60000020)];
    if !reloc.is_empty() {
        sections.push((b".reloc", reloc_rva, &reloc, 0x42000040));
    }
    let mut raw_offsets = Vec::new();
    let mut raw_size = HEADERS;
    for (_, _, body, _) in &sections {
        raw_offsets.push(raw_size);
        raw_size += body.len().div_ceil(RAW) * RAW;
    }
    let mut data = vec![0u8; raw_size];
    data[..2].copy_from_slice(b"MZ");
    put_u32(&mut data, 0x3c, 0x80);
    data[0x80..0x84].copy_from_slice(b"PE\0\0");
    put_u16(&mut data, 0x84, 0x14c);
    put_u16(&mut data, 0x86, sections.len() as u16);
    let section_table = OPTIONAL + 96 + 16 * 8;
    put_u16(&mut data, 0x94, (section_table - OPTIONAL) as u16);
    put_u16(&mut data, OPTIONAL, 0x10b);
    put_u32(&mut data, OPTIONAL + 28, BASE as u32);
    put_u32(&mut data, OPTIONAL + 32, 0x1000);
    put_u32(&mut data, OPTIONAL + 36, RAW as u32);
    let mut end = TEXT_RVA + content.len() as u32;
    for (_, rva, body, _) in &sections[1..] {
        end = end.max(rva + body.len() as u32);
    }
    let size_of_image = end.next_multiple_of(0x1000);
    put_u32(&mut data, OPTIONAL + 56, size_of_image);
    put_u32(&mut data, OPTIONAL + 60, HEADERS as u32);
    put_u32(&mut data, OPTIONAL + 92, 16);
    for &(index, rva, size) in directories {
        put_u32(&mut data, OPTIONAL + 96 + index * 8, rva);
        put_u32(&mut data, OPTIONAL + 96 + index * 8 + 4, size);
    }
    if !reloc.is_empty() {
        put_u32(&mut data, OPTIONAL + 96 + 5 * 8, reloc_rva);
        put_u32(&mut data, OPTIONAL + 96 + 5 * 8 + 4, reloc.len() as u32);
    }
    for (index, (name, rva, body, characteristics)) in sections.iter().enumerate() {
        let header = section_table + index * 40;
        data[header..header + name.len()].copy_from_slice(name);
        put_u32(&mut data, header + 8, body.len() as u32);
        put_u32(&mut data, header + 12, *rva);
        put_u32(&mut data, header + 16, body.len() as u32);
        put_u32(&mut data, header + 20, raw_offsets[index] as u32);
        put_u32(&mut data, header + 36, *characteristics);
        let start = raw_offsets[index];
        data[start..start + body.len()].copy_from_slice(body);
    }
    data
}

#[derive(Default)]
struct Section {
    body: Vec<u8>,
    relocs: Vec<u32>,
}

impl Section {
    fn va(&self) -> u64 {
        BASE + u64::from(content_offset(self.body.len()))
    }

    fn align(&mut self, units: usize) {
        while !self.body.len().is_multiple_of(units) {
            self.body.push(0);
        }
    }

    fn put(&mut self, raw: &[u8]) -> u64 {
        let va = self.va();
        self.body.extend_from_slice(raw);
        va
    }

    fn u16(&mut self, value: u16) -> u64 {
        self.put(&value.to_le_bytes())
    }

    fn u32(&mut self, value: u32) -> u64 {
        self.put(&value.to_le_bytes())
    }

    fn ptr(&mut self, va: u64) -> u64 {
        if va != 0 {
            self.relocs.push(content_offset(self.body.len()));
        }
        self.u32(va as u32)
    }

    fn short_string(&mut self, text: &str) -> u64 {
        let raw = text.as_bytes();
        let mut encoded = Vec::with_capacity(raw.len() + 1);
        encoded.push(raw.len() as u8);
        encoded.extend_from_slice(raw);
        self.put(&encoded)
    }

    fn patch_u32(&mut self, at: usize, value: u32) {
        put_u32(&mut self.body, at, value);
    }
}

struct Vmt {
    vmt: u64,
    cell: u64,
}

#[allow(clippy::too_many_arguments)]
fn vmt(
    section: &mut Section,
    class: &str,
    slot_count: usize,
    parent_cell: u64,
    method_table: u64,
    field_table: u64,
    interface_table: u64,
    virtuals: &[u64],
) -> Vmt {
    let name = section.short_string(class);
    section.align(4);
    let cell = section.va();
    let vmt = cell + 4 * slot_count as u64;
    let mut slots = vec![0u64; slot_count];
    slots[0] = vmt;
    slots[1] = interface_table;
    slots[5] = field_table;
    slots[6] = method_table;
    slots[8] = name;
    slots[9] = 0x3B0;
    slots[10] = parent_cell;
    for slot in slots {
        section.ptr(slot);
    }
    for &target in virtuals {
        section.ptr(target);
    }
    if virtuals.is_empty() {
        section.u32(0);
    }
    Vmt { vmt, cell }
}

fn method_table(section: &mut Section, methods: &[(&str, u64)]) -> u64 {
    section.align(4);
    let at = section.u16(methods.len() as u16);
    for (name, code) in methods {
        section.u16((7 + name.len()) as u16);
        section.ptr(*code);
        section.short_string(name);
    }
    at
}

fn field_table(section: &mut Section, fields: &[(u32, u16, &str)], types: &[u64]) -> u64 {
    section.align(4);
    let class_table = section.u16(types.len() as u16);
    for &cell in types {
        section.ptr(cell);
    }
    let table = section.u16(fields.len() as u16);
    section.ptr(class_table);
    for &(offset, index, name) in fields {
        section.u32(offset);
        section.u16(index);
        section.short_string(name);
    }
    table
}

fn parse(data: &[u8]) -> (PeView<'_>, Budget) {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    (view, budget)
}

#[test]
fn discovers_old_and_modern_layouts_without_relocations() {
    for (slot_count, expected) in [
        (19, VmtLayout::Delphi2To2007),
        (22, VmtLayout::Delphi2009OrLater),
    ] {
        let mut text = Section::default();
        vmt(&mut text, "TOldStyle", slot_count, 0, 0, 0, 0, &[]);
        let data = image(&text.body, &[], &[]);
        let (view, mut budget) = parse(&data);
        let index = ClassIndex::discover(&view, &mut budget).unwrap();
        assert_eq!(index.layout(), expected);
        assert_eq!(index.classes().len(), 1);
        assert_eq!(index.classes()[0].name, b"TOldStyle");
    }
}

#[test]
fn an_unreadable_relocation_directory_is_not_treated_as_absent() {
    let mut text = Section::default();
    vmt(&mut text, "TFallback", 19, 0, 0, 0, 0, &[]);
    let data = image(&text.body, &[], &[(5, 0x7FFF_0000, 8)]);
    let (view, mut budget) = parse(&data);
    let index = ClassIndex::discover(&view, &mut budget).unwrap();
    assert!(index.classes().is_empty());
    assert_eq!(index.relocation_state(), TableState::Invalid);
    assert!(
        index
            .relocation_issues()
            .iter()
            .any(|(issue, _)| *issue == TableIssue::Directory)
    );
}

#[test]
fn rejects_self_pointer_without_a_printable_name() {
    let mut text = Section::default();
    let name = text.put(&[4, b'B', b'a', b'd', 0x01]);
    text.align(4);
    let cell = text.va();
    let vmt = cell + 0x4C;
    let mut slot = |value| text.ptr(value);
    slot(vmt);
    for _ in 1..19 {
        slot(0);
    }
    text.patch_u32(
        (cell + 0x20 - BASE - u64::from(TEXT_RVA)) as usize,
        name as u32,
    );
    let data = image(&text.body, &[], &[]);
    let (view, mut budget) = parse(&data);
    let index = ClassIndex::discover(&view, &mut budget).unwrap();
    assert!(index.is_empty());
}

#[test]
fn reads_published_methods_fields_and_ancestry() {
    let mut text = Section::default();
    let old_code = text.va();
    text.put(b"\x55\x8b\xec\x5d\xc3");
    let new_code = text.va();
    text.put(b"\x55\x8b\xec\x5d\xc3");
    let helper = vmt(&mut text, "THelper", 19, 0, 0, 0, 0, &[]);
    let methods = method_table(&mut text, &[("Run", old_code), ("Stop", new_code)]);
    let fields = field_table(
        &mut text,
        &[(0x40, 0, "Pet"), (0x44, 1, "Owner")],
        &[helper.cell, helper.cell],
    );
    let base = vmt(&mut text, "TBase", 19, 0, 0, 0, 0, &[]);
    let derived = vmt(
        &mut text,
        "TDerived",
        19,
        base.cell,
        methods,
        fields,
        0,
        &[old_code, new_code],
    );
    let data = image(&text.body, &text.relocs, &[]);
    let (view, mut budget) = parse(&data);
    let index = ClassIndex::discover(&view, &mut budget).unwrap();
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    assert_eq!(index.classes().len(), 3);
    let methods = index
        .published_methods(&view, Va(derived.vmt), &mut budget)
        .unwrap();
    assert_eq!(methods.methods.len(), 2);
    assert_eq!(methods.methods[0].name, b"Run");
    assert_eq!(methods.methods[0].code, Va(old_code));
    let fields = index
        .published_fields(&view, &imports, Va(derived.vmt), &mut budget)
        .unwrap();
    assert_eq!(fields.fields[0].offset, 0x40);
    assert_eq!(fields.fields[0].name, b"Pet");
    assert_eq!(fields.fields[0].class, b"THelper");
    let ancestry = index
        .ancestry(&view, &imports, Va(derived.vmt), &mut budget)
        .unwrap();
    assert_eq!(ancestry.chain, [Va(derived.vmt), Va(base.vmt)]);
    assert!(ancestry.imported.is_none());
    assert!(matches!(
        index
            .parent(&view, &imports, Va(derived.vmt), &mut budget)
            .unwrap(),
        Parent::Local(vmt) if vmt.0 == base.vmt
    ));
}

#[test]
fn an_interface_entry_keeps_its_guid_and_where_its_pointer_comes_from() {
    let mut text = Section::default();
    let code = text.va();
    text.put(b"\xc3");
    text.align(4);
    let methods = text.ptr(code);
    let guid: Vec<u8> = (1..=16).collect();
    let table = text.u32(3);
    for (guid, methods, ioffset, getter) in [
        (&guid[..], methods, 8, 0),
        (&[0; 16], methods, 12, 0xff00_0010),
        (&guid, 0, 16, 0xff00_0020),
    ] {
        text.put(guid);
        text.ptr(methods);
        text.u32(ioffset);
        text.u32(getter);
    }
    let holder = vmt(&mut text, "THolder", 19, 0, 0, 0, table, &[]);
    let data = image(&text.body, &text.relocs, &[]);
    let (view, mut budget) = parse(&data);
    let index = ClassIndex::discover(&view, &mut budget).unwrap();
    let class = index.class(Va(holder.vmt)).unwrap();
    let entries: Vec<_> = class
        .interfaces()
        .iter()
        .map(|entry| (entry.guid, entry.vtable, entry.ioffset, entry.getter))
        .collect();
    let guid = guid.try_into().unwrap();
    // The entry without a method table is left out.
    assert_eq!(
        entries,
        [
            (Some(guid), Va(methods), 8, 0),
            (None, Va(methods), 12, 0xff00_0010)
        ]
    );
}

/// Two classes of one name are told apart by the cell of each field, and an
/// entry of the class table that is not there gives none.
#[test]
fn a_published_field_keeps_the_cell_of_its_class() {
    let mut text = Section::default();
    let (import_rva, import_size, slots) = imports(&mut text, "lib.bpl", &["@Lib@TItem@"]);
    let near = vmt(&mut text, "TItem", 19, 0, 0, 0, 0, &[]);
    let fields = field_table(
        &mut text,
        &[
            (4, 1, "Near"),
            (8, 0, "Far"),
            (12, 2, "Zero"),
            (16, 3, "Past"),
        ],
        &[slots[0], near.cell, 0],
    );
    let holder = vmt(&mut text, "THolder", 19, 0, 0, fields, 0, &[]);
    let data = image(&text.body, &text.relocs, &[(1, import_rva, import_size)]);
    let (view, mut budget) = parse(&data);
    let index = ClassIndex::discover(&view, &mut budget).unwrap();
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    let table = index
        .published_fields(&view, &imports, Va(holder.vmt), &mut budget)
        .unwrap();
    let seen: Vec<_> = table
        .fields
        .iter()
        .map(|field| (field.offset, field.class.as_slice(), field.class_cell()))
        .collect();
    assert_eq!(
        seen,
        [
            (4, &b"TItem"[..], Some(Va(near.cell))),
            (8, b"TItem", Some(Va(slots[0]))),
            (12, b"?", None),
            (16, b"?", None),
        ]
    );
}

#[test]
fn ancestry_stops_at_a_cycle() {
    let mut text = Section::default();
    let a = vmt(&mut text, "TA", 19, 0, 0, 0, 0, &[]);
    let b = vmt(&mut text, "TB", 19, a.cell, 0, 0, 0, &[]);
    let a_vmt_offset = (a.vmt - BASE - u64::from(TEXT_RVA)) as usize;
    let a_cell_offset = (a.cell - BASE - u64::from(TEXT_RVA)) as usize;
    text.patch_u32(a_cell_offset + 10 * 4, b.cell as u32);
    let _ = a_vmt_offset;
    let data = image(&text.body, &text.relocs, &[]);
    let (view, mut budget) = parse(&data);
    let index = ClassIndex::discover(&view, &mut budget).unwrap();
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    let ancestry = index
        .ancestry(&view, &imports, Va(a.vmt), &mut budget)
        .unwrap();
    assert_eq!(ancestry.chain, [Va(a.vmt), Va(b.vmt)]);
    assert_eq!(ancestry.status.state(), TableState::Partial);
}

#[test]
fn virtual_slots_stop_at_the_next_structure() {
    let mut text = Section::default();
    let code_a = text.va();
    text.put(b"\x55\x8b\xec\x5d\xc3");
    let code_b = text.va();
    text.put(b"\x55\x8b\xec\x5d\xc3");
    text.align(4);
    let name = text.short_string("TA");
    text.align(4);
    let cell = text.va();
    let vmt = cell + 0x4C;
    // TA's slots, then TB's class cell immediately after TA's third virtual slot.
    let mut slots = vec![0u64; 19];
    slots[0] = vmt;
    slots[8] = name;
    slots[9] = 0x3B0;
    for value in slots {
        text.ptr(value);
    }
    for target in [code_a, code_b, code_a] {
        text.ptr(target);
    }
    let next_name = text.short_string("TB");
    let next_cell = text.va();
    let next_vmt = next_cell + 0x4C;
    let mut next_slots = vec![0u64; 19];
    next_slots[0] = next_vmt;
    next_slots[8] = next_name;
    for value in next_slots {
        text.ptr(value);
    }
    let data = image(&text.body, &text.relocs, &[]);
    let (view, mut budget) = parse(&data);
    let index = ClassIndex::discover(&view, &mut budget).unwrap();
    assert_eq!(index.vmt_end(Va(vmt)), Some(Va(next_name)));
    assert_eq!(
        index.virtual_slot(&view, Va(vmt), 0, &mut budget).unwrap(),
        Some(Va(code_a))
    );
    assert_eq!(
        index.virtual_slot(&view, Va(vmt), 4, &mut budget).unwrap(),
        Some(Va(code_b))
    );
    assert_eq!(
        index.virtual_slot(&view, Va(vmt), 8, &mut budget).unwrap(),
        Some(Va(code_a))
    );
    assert_eq!(
        index.virtual_slot(&view, Va(vmt), 12, &mut budget).unwrap(),
        None
    );
}

#[test]
fn truncated_method_and_field_tables_keep_what_is_readable() {
    let mut text = Section::default();
    let code = text.va();
    text.put(b"\x55\x8b\xec\x5d\xc3");
    let _helper = vmt(&mut text, "THelper", 19, 0, 0, 0, 0, &[]);
    text.align(4);
    let methods = text.u16(10);
    text.u16(11);
    text.ptr(code);
    text.put(&[3, b'R', b'u', b'n']);
    let main = vmt(&mut text, "TMain", 19, 0, methods, 0, 0, &[]);
    let fields = text.u16(5);
    text.ptr(0x7FFF_0000);
    text.u32(0x40);
    text.u16(0);
    text.put(&[3, b'P', b'e', b't']);
    text.put(&[9, b'X']);
    let cell_offset = (main.cell - BASE - u64::from(TEXT_RVA)) as usize;
    text.patch_u32(cell_offset + 5 * 4, fields as u32);
    let data = image(&text.body, &text.relocs, &[]);
    let (view, mut budget) = parse(&data);
    let index = ClassIndex::discover(&view, &mut budget).unwrap();
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    let methods = index
        .published_methods(&view, Va(main.vmt), &mut budget)
        .unwrap();
    assert!(!methods.methods.is_empty());
    assert_eq!(methods.methods[0].name, b"Run");
    assert_eq!(methods.status.state(), TableState::Partial);
    assert!(
        methods
            .status
            .issues()
            .any(|(issue, _)| issue == TableIssue::MethodTable)
    );
    let fields = index
        .published_fields(&view, &imports, Va(main.vmt), &mut budget)
        .unwrap();
    assert!(!fields.fields.is_empty());
    assert_eq!(fields.fields[0].name, b"Pet");
    assert_eq!(fields.fields[0].class, b"?");
    assert_eq!(fields.status.state(), TableState::Partial);
    assert!(
        fields
            .status
            .issues()
            .any(|(issue, _)| issue == TableIssue::FieldTable)
    );
    assert_eq!(fields.class_status.state(), TableState::Invalid);
    assert!(
        fields
            .class_status
            .issues()
            .any(|(issue, _)| issue == TableIssue::FieldClassTable)
    );
    let mut out = Vec::new();
    let report = vmt_command(
        &mut out,
        &view,
        &imports,
        &VmtOptions {
            classes: vec!["TMain".to_owned()],
            names: false,
        },
        &mut budget,
    )
    .unwrap();
    assert_eq!(report.methods.state, TableState::Partial);
    assert_eq!(report.fields.state, TableState::Partial);
    assert_eq!(report.field_types.state, TableState::Invalid);
}

fn imports(section: &mut Section, dll: &str, names: &[&str]) -> (u32, u32, Vec<u64>) {
    let mut hints = Vec::new();
    for name in names {
        section.align(2);
        let at = section.va();
        section.u16(0);
        section.put(name.as_bytes());
        section.put(&[0]);
        hints.push(at as u32 - BASE as u32);
    }
    let dll_va = section.va();
    section.put(dll.as_bytes());
    section.put(&[0]);
    section.align(4);
    let lookup = section.va();
    for hint in &hints {
        section.u32(*hint);
    }
    section.u32(0);
    let iat = section.va();
    let mut slots = Vec::new();
    for hint in &hints {
        slots.push(section.va());
        section.u32(*hint);
    }
    section.u32(0);
    let descriptor = section.va();
    section.u32(lookup as u32 - BASE as u32);
    section.u32(0);
    section.u32(0);
    section.u32(dll_va as u32 - BASE as u32);
    section.u32(iat as u32 - BASE as u32);
    section.put(&[0; 20]);
    (descriptor as u32 - BASE as u32, 40, slots)
}

#[test]
fn imported_parent_and_field_class_are_named() {
    let mut text = Section::default();
    let (import_rva, import_size, slots) = imports(
        &mut text,
        "vcl70.bpl",
        &["@Forms@TForm@", "@Stdctrls@TButton@"],
    );
    let methods = method_table(&mut text, &[]);
    let fields = field_table(&mut text, &[(0x40, 0, "Btn")], &[slots[1]]);
    let base = vmt(&mut text, "TBase", 19, slots[0], 0, 0, 0, &[]);
    let main = vmt(&mut text, "TMain", 19, slots[0], methods, fields, 0, &[]);
    let data = image(&text.body, &text.relocs, &[(1, import_rva, import_size)]);
    let (view, mut budget) = parse(&data);
    let index = ClassIndex::discover(&view, &mut budget).unwrap();
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    assert_eq!(imports.status().state(), TableState::Complete);
    let parent = index
        .parent(&view, &imports, Va(main.vmt), &mut budget)
        .unwrap();
    assert!(matches!(
        parent,
        Parent::Imported { module, name } if module == b"vcl70.bpl" && name == b"@Forms@TForm@"
    ));
    let fields = index
        .published_fields(&view, &imports, Va(main.vmt), &mut budget)
        .unwrap();
    assert_eq!(fields.fields[0].class, b"TButton");
    let ancestry = index
        .ancestry(&view, &imports, Va(main.vmt), &mut budget)
        .unwrap();
    assert_eq!(ancestry.chain, [Va(main.vmt)]);
    assert_eq!(
        ancestry.imported,
        Some((b"vcl70.bpl".to_vec(), b"@Forms@TForm@".to_vec()))
    );
    let _ = base;
}

#[test]
fn enumerations_and_class_qualified_names() {
    let mut text = Section::default();
    let color = text.va();
    text.put(&[3]);
    text.short_string("TColorish");
    text.put(&[1]);
    text.u32(0);
    text.u32(2);
    let base_cell = text.va();
    text.u32(0);
    for name in ["clRed", "clGreen", "clBlue"] {
        text.short_string(name);
    }
    text.align(4);
    let cell = text.ptr(color);
    text.patch_u32(
        (base_cell - BASE - u64::from(TEXT_RVA)) as usize,
        cell as u32,
    );
    let _warm = text.va();
    text.put(&[3]);
    text.short_string("TWarm");
    text.put(&[1]);
    text.u32(0);
    text.u32(1);
    text.ptr(cell);
    text.put(&[0; 8]);
    let _owned = text.va();
    text.put(&[3]);
    text.short_string("TOwner.TKind");
    text.put(&[1]);
    text.u32(0);
    text.u32(1);
    let owned_cell = text.va();
    text.u32(0);
    text.short_string("kFirst");
    text.short_string("kSecond");
    text.patch_u32(
        (owned_cell - BASE - u64::from(TEXT_RVA)) as usize,
        text.va() as u32,
    );
    let data = image(&text.body, &text.relocs, &[]);
    let (view, mut budget) = parse(&data);
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    let queries = [
        b"tcolorish".to_vec(),
        b"TWarm".to_vec(),
        b"towner.tkind".to_vec(),
        b"TKind".to_vec(),
        b"Missing".to_vec(),
    ];
    let scan = bpl_xref::enumerated_types(&view, &imports, &queries, &mut budget).unwrap();
    let found = &scan.types;
    assert_eq!(found[0].len(), 1);
    assert_eq!(found[0][0].name, b"TColorish");
    match &found[0][0].values {
        bpl_xref::EnumValues::Names(values) => assert_eq!(values[2], b"clBlue"),
        other => panic!("expected names, got {other:?}"),
    }
    match &found[1][0].values {
        bpl_xref::EnumValues::Subrange(base) => assert_eq!(base, "TColorish"),
        other => panic!("expected subrange, got {other:?}"),
    }
    assert_eq!(found[2][0].name, b"TOwner.TKind");
    assert_eq!(found[3][0].name, b"TOwner.TKind");
    assert!(found[4].is_empty());
}

/// Bytes that look like a type but whose name has other characters than
/// letters are data, also when a query is equal to them.
#[test]
fn a_name_outside_ascii_that_is_no_name_does_not_count() {
    for (name, unread) in [("TÉtat", 1), ("T\u{20ac}tat", 0), ("\u{20ac}", 0)] {
        let mut text = Section::default();
        text.put(&[3]);
        text.short_string(name);
        text.put(&[1]);
        text.u32(0);
        text.u32(2);
        text.put(&[0; 16]);
        let data = image(&text.body, &[], &[]);
        let (view, mut budget) = parse(&data);
        let imports = ImportTable::parse(&view, &mut budget).unwrap();
        let queries = [name.as_bytes().to_vec()];
        let scan = bpl_xref::enumerated_types(&view, &imports, &queries, &mut budget).unwrap();
        assert!(scan.types[0].is_empty());
        assert_eq!(scan.unread, unread, "{name}");
    }
}

/// Many bytes look like a type with letters outside ASCII. Only the numbers after
/// the name of one are read, however long it is, and the letters only when those
/// numbers are of a type.
#[test]
fn a_name_outside_ascii_costs_more_only_in_what_looks_like_a_type() {
    const COUNT: usize = 500;
    let work = |letters: &str, length: usize, kind: u8| {
        let mut text = Section::default();
        for _ in 0..COUNT {
            text.put(&[3, length as u8]);
            text.put(letters.repeat(length / letters.len()).as_bytes());
            text.put(&[kind]);
            text.u32(0);
            text.u32(1);
            text.u32(0);
        }
        let data = image(&text.body, &[], &[]);
        let (view, mut budget) = parse(&data);
        let imports = ImportTable::parse(&view, &mut budget).unwrap();
        let before = budget.used().work;
        let query = [b"Missing".to_vec()];
        bpl_xref::enumerated_types(&view, &imports, &query, &mut budget).unwrap();
        (budget.used().work - before) as usize
    };
    for length in [8, 80, 240] {
        // A name that ASCII letters cannot make either.
        let none = work("!!", length, 9);
        assert_eq!(work("é", length, 9) - none, 13 * COUNT);
        let read = work("é", length, 1) - none;
        assert!(
            read > 13 * COUNT && read <= COUNT * (4 * length + 40),
            "{length} {read}"
        );
    }
}

#[test]
fn enum_scan_charges_the_file_and_fails_under_a_tight_budget() {
    let mut text = Section::default();
    text.put(&[0; 64]);
    let data = image(&text.body, &[], &[]);
    let (view, _) = parse(&data);
    let mut budget = Budget::new(Limits {
        work: 8,
        ..Limits::default()
    });
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    let error =
        bpl_xref::enumerated_types(&view, &imports, &[b"T".to_vec()], &mut budget).unwrap_err();
    assert!(matches!(error, bpl_xref::Error::Limit("work")));
}

#[test]
fn vmt_command_lists_names_and_details() {
    let mut text = Section::default();
    let code = text.va();
    text.put(b"\x55\x8b\xec\x5d\xc3");
    let methods = method_table(&mut text, &[("Run", code)]);
    let fields = field_table(&mut text, &[(0x40, 0, "Pet")], &[]);
    let base = vmt(&mut text, "TBase", 19, 0, methods, fields, 0, &[]);
    let data = image(&text.body, &text.relocs, &[]);
    let (view, mut budget) = parse(&data);
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    let mut out = Vec::new();
    let options = VmtOptions {
        classes: Vec::new(),
        names: false,
    };
    vmt_command(&mut out, &view, &imports, &options, &mut budget).unwrap();
    let text = String::from_utf8(out).unwrap();
    assert!(text.contains(&format!(
        "0x{:08x} TBase < -  1 methods  1 fields",
        base.vmt
    )));

    let mut out = Vec::new();
    let options = VmtOptions {
        classes: vec!["tbase".to_owned()],
        names: false,
    };
    vmt_command(&mut out, &view, &imports, &options, &mut budget).unwrap();
    let text = String::from_utf8(out).unwrap();
    assert!(text.contains(&format!("    0x{code:08x} Run")));
    assert!(text.contains("    +0x40 Pet: ?"));

    let mut out = Vec::new();
    let options = VmtOptions {
        classes: vec!["TBASE".to_owned()],
        names: true,
    };
    vmt_command(&mut out, &view, &imports, &options, &mut budget).unwrap();
    assert_eq!(
        String::from_utf8(out).unwrap(),
        format!("0x{code:08x} TBase.Run\n")
    );
}

/// Two units can have a class of the same name, and `vmt` answers about each.
#[test]
fn vmt_command_answers_about_every_class_of_a_name() {
    let mut text = Section::default();
    let run = text.va();
    text.put(b"\x55\x8b\xec\x5d\xc3");
    let stop = text.va();
    text.put(b"\x55\x8b\xec\x5d\xc3");
    let base = vmt(&mut text, "TBase", 19, 0, 0, 0, 0, &[]);
    let methods = method_table(&mut text, &[("Run", run)]);
    let first = vmt(&mut text, "TSame", 19, 0, methods, 0, 0, &[]);
    let methods = method_table(&mut text, &[("Stop", stop)]);
    let second = vmt(&mut text, "TSame", 19, base.cell, methods, 0, 0, &[]);
    let data = image(&text.body, &text.relocs, &[]);
    let (view, mut budget) = parse(&data);
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    let mut out = Vec::new();
    let options = VmtOptions {
        classes: vec!["TSame".to_owned()],
        names: false,
    };
    vmt_command(&mut out, &view, &imports, &options, &mut budget).unwrap();
    assert_eq!(
        String::from_utf8(out).unwrap(),
        format!(
            "0x{:08x} TSame\n  TSame\n    0x{run:08x} Run\n0x{:08x} TSame < TBase\n  TSame\n    0x{stop:08x} Stop\n",
            first.vmt, second.vmt
        )
    );
}

/// A file with a copy of its types at its end has each one twice. The look for
/// the ones of the copy grows with the file, and not with the pairs of types.
#[test]
fn the_types_of_a_copy_after_the_image_cost_as_much_as_their_bytes() {
    let work = |count: usize, copied: usize| {
        let mut text = Section::default();
        for at in 0..count {
            text.put(&[3]);
            text.short_string("TKind");
            text.put(&[1]);
            text.u32(0);
            text.u32(0);
            text.u32(0);
            text.short_string(&format!("kValue{at:05}"));
        }
        let mut data = image(&text.body, &[], &[]);
        assert_eq!(text.body.len(), 32 * count);
        data.extend_from_slice(&text.body[..32 * copied]);
        let (view, mut budget) = parse(&data);
        let imports = ImportTable::parse(&view, &mut budget).unwrap();
        let before = budget.used().work;
        let query = [b"TKind".to_vec()];
        let scan = bpl_xref::enumerated_types(&view, &imports, &query, &mut budget).unwrap();
        assert_eq!((scan.types[0].len(), scan.unmapped), (count, 0));
        budget.used().work - before
    };
    let (once, twice) = (work(1_000, 1_000), work(2_000, 2_000));
    // Twice the types are less than twice the file, and a tenth is to spare.
    assert!(10 * twice <= 21 * once, "{once} {twice}");
    // One type of the copy has each one of the image read, once for its hash
    // and once more for the one that is equal to it.
    let read = |count: usize| work(count, 1) - work(count, 0);
    assert_eq!(read(2_000) - read(1_000), 1_000 * 2 * (32 + 1));
}

/// An enumeration has at most 4096 values.
#[test]
fn an_enum_is_read_up_to_4096_values() {
    for (count, read) in [(4095u32, true), (4096, true), (4097, false)] {
        let mut text = Section::default();
        let at = text.va();
        // The kind, the name, a word for each value and the range.
        text.put(&[3]);
        text.short_string("TBig");
        text.put(&[3]);
        text.u32(0);
        text.u32(count - 1);
        let base_cell = text.va();
        text.u32(0);
        for value in 0..count {
            text.short_string(&format!("v{value}"));
        }
        text.align(4);
        let cell = text.ptr(at);
        text.patch_u32(
            (base_cell - BASE - u64::from(TEXT_RVA)) as usize,
            cell as u32,
        );
        let data = image(&text.body, &text.relocs, &[]);
        let (view, mut budget) = parse(&data);
        let imports = ImportTable::parse(&view, &mut budget).unwrap();
        let mut out = Vec::new();
        let report = enum_command(&mut out, &view, &imports, &["TBig".to_owned()], &mut budget);
        let out = String::from_utf8(out).unwrap();
        assert_eq!(report.is_ok(), read, "{count}");
        if read {
            assert!(
                out.starts_with(&format!("0x{at:08x} TBig (0..{})\n", count - 1)),
                "{count}"
            );
            assert_eq!(out.lines().count(), count as usize + 1, "{count}");
        } else {
            assert_eq!(out, "", "{count}");
        }
    }
}

#[test]
fn enum_command_prints_values_and_subranges() {
    let mut text = Section::default();
    let color = text.va();
    text.put(&[3]);
    text.short_string("TColor");
    text.put(&[1]);
    text.u32(0);
    text.u32(1);
    let base_cell = text.va();
    text.u32(0);
    text.short_string("clRed");
    text.short_string("clBlue");
    text.align(4);
    let cell = text.ptr(color);
    text.patch_u32(
        (base_cell - BASE - u64::from(TEXT_RVA)) as usize,
        cell as u32,
    );
    let warm = text.va();
    text.put(&[3]);
    text.short_string("TWarm");
    text.put(&[1]);
    text.u32(0);
    text.u32(0);
    text.ptr(cell);
    text.put(&[0; 8]);
    let data = image(&text.body, &text.relocs, &[]);
    let (view, mut budget) = parse(&data);
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    let mut out = Vec::new();
    enum_command(
        &mut out,
        &view,
        &imports,
        &["TColor".to_owned(), "TWarm".to_owned()],
        &mut budget,
    )
    .unwrap();
    let text = String::from_utf8(out).unwrap();
    assert!(text.contains(&format!("0x{color:08x} TColor (0..1)")));
    assert!(text.contains("    0 clRed\n    1 clBlue"));
    assert!(text.contains(&format!("0x{warm:08x} TWarm (0..0)")));
    assert!(text.contains("subrange of TColor"));
}

#[test]
fn import_table_is_absent_without_a_directory() {
    let mut text = Section::default();
    vmt(&mut text, "TOnly", 19, 0, 0, 0, 0, &[]);
    let data = image(&text.body, &text.relocs, &[]);
    let (view, mut budget) = parse(&data);
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    assert_eq!(imports.status().state(), TableState::Absent);
}

fn two_section_image(first: &[u8], second: &[u8], second_raw: usize) -> Vec<u8> {
    const RAW0: usize = 0x400;
    const RAW_SIZE: usize = 0x200;
    let file_len = (second_raw + RAW_SIZE).max(RAW0 + RAW_SIZE);
    let mut data = vec![0u8; file_len];
    data[..2].copy_from_slice(b"MZ");
    put_u32(&mut data, 0x3c, 0x80);
    data[0x80..0x84].copy_from_slice(b"PE\0\0");
    put_u16(&mut data, 0x84, 0x14c);
    put_u16(&mut data, 0x86, 2);
    let section_table = OPTIONAL + 96 + 16 * 8;
    put_u16(&mut data, 0x94, (section_table - OPTIONAL) as u16);
    put_u16(&mut data, OPTIONAL, 0x10b);
    put_u32(&mut data, OPTIONAL + 28, BASE as u32);
    put_u32(&mut data, OPTIONAL + 32, 0x1000);
    put_u32(&mut data, OPTIONAL + 36, 0x200);
    put_u32(&mut data, OPTIONAL + 56, 0x3000);
    put_u32(&mut data, OPTIONAL + 60, 0x400);
    put_u32(&mut data, OPTIONAL + 92, 16);
    for (index, (name, rva, raw, characteristics)) in [
        (b".text".as_slice(), TEXT_RVA, RAW0, 0x60000020u32),
        (b".data".as_slice(), 0x2000u32, second_raw, 0xc0000040u32),
    ]
    .into_iter()
    .enumerate()
    {
        let header = section_table + index * 40;
        data[header..header + name.len()].copy_from_slice(name);
        put_u32(&mut data, header + 8, RAW_SIZE as u32);
        put_u32(&mut data, header + 12, rva);
        put_u32(&mut data, header + 16, RAW_SIZE as u32);
        put_u32(&mut data, header + 20, raw as u32);
        put_u32(&mut data, header + 36, characteristics);
    }
    data[RAW0..RAW0 + first.len().min(RAW_SIZE)]
        .copy_from_slice(&first[..first.len().min(RAW_SIZE)]);
    data[second_raw..second_raw + second.len().min(RAW_SIZE)]
        .copy_from_slice(&second[..second.len().min(RAW_SIZE)]);
    data
}

#[test]
fn a_short_string_crossing_a_section_boundary_is_rejected() {
    let mut first = vec![0u8; 0x200];
    let vmt = BASE + 0x1000 + 0x4C;
    put_u32(&mut first, 0, vmt as u32);
    put_u32(&mut first, 6 * 4, BASE as u32 + 0x11ff);
    first[0x1ff] = 3;
    let mut second = vec![0u8; 0x200];
    second[..3].copy_from_slice(b"Foo");
    let data = two_section_image(&first, &second, 0x600);
    let (view, mut budget) = parse(&data);
    let index = ClassIndex::discover(&view, &mut budget).unwrap();
    assert!(index.is_empty());
}

#[test]
fn an_offset_with_two_rvas_is_reported_as_ambiguous() {
    let mut body = vec![0u8; 0x200];
    body[0] = 3;
    body[1] = 6;
    body[2..8].copy_from_slice(b"TAmbig");
    body[8] = 1;
    put_u32(&mut body, 9, 0);
    put_u32(&mut body, 13, 0);
    put_u32(&mut body, 17, 0);
    body[21] = 4;
    body[22..26].copy_from_slice(b"kOne");
    let data = two_section_image(&body, &body, 0x400);
    let (view, mut budget) = parse(&data);
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    let scan =
        bpl_xref::enumerated_types(&view, &imports, &[b"TAmbig".to_vec()], &mut budget).unwrap();
    assert_eq!(scan.ambiguous, 1);
    assert!(scan.types[0].is_empty());
}

#[test]
fn a_truncated_method_name_is_not_reported() {
    let mut text = Section::default();
    let code = text.va();
    text.put(b"\x55\x8b\xec\x5d\xc3");
    let main = vmt(&mut text, "TMain", 19, 0, 0, 0, 0, &[]);
    let methods = text.va();
    text.u16(1);
    text.u16(15);
    text.ptr(code);
    text.put(&[10, b'R', b'u', b'n']);
    let cell_offset = (main.cell - BASE - u64::from(TEXT_RVA)) as usize;
    text.patch_u32(cell_offset + 6 * 4, methods as u32);
    let data = image(&text.body, &text.relocs, &[]);
    let (view, mut budget) = parse(&data);
    let index = ClassIndex::discover(&view, &mut budget).unwrap();
    let methods = index
        .published_methods(&view, Va(main.vmt), &mut budget)
        .unwrap();
    assert!(methods.methods.is_empty());
    assert_eq!(methods.status.state(), TableState::Invalid);
}

#[test]
fn a_method_record_shorter_than_its_fields_is_not_reported() {
    let mut text = Section::default();
    let main = vmt(&mut text, "TMain", 19, 0, 0, 0, 0, &[]);
    let methods = text.va();
    text.u16(1);
    text.u16(5);
    text.put(&[0; 8]);
    let cell_offset = (main.cell - BASE - u64::from(TEXT_RVA)) as usize;
    text.patch_u32(cell_offset + 6 * 4, methods as u32);
    let data = image(&text.body, &text.relocs, &[]);
    let (view, mut budget) = parse(&data);
    let index = ClassIndex::discover(&view, &mut budget).unwrap();
    let methods = index
        .published_methods(&view, Va(main.vmt), &mut budget)
        .unwrap();
    assert!(methods.methods.is_empty());
    assert_eq!(methods.status.state(), TableState::Invalid);
}

#[test]
fn vmt_names_skips_methods_whose_address_is_not_code() {
    let mut text = Section::default();
    let code = text.va();
    text.put(b"\x55\x8b\xec\x5d\xc3");
    let methods = method_table(&mut text, &[("Good", code), ("Forged", 0x7FFF_0000)]);
    let _main = vmt(&mut text, "TMain", 19, 0, methods, 0, 0, &[]);
    let data = image(&text.body, &text.relocs, &[]);
    let (view, mut budget) = parse(&data);
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    let mut out = Vec::new();
    let report = vmt_command(
        &mut out,
        &view,
        &imports,
        &VmtOptions {
            classes: vec!["TMain".to_owned()],
            names: true,
        },
        &mut budget,
    )
    .unwrap();
    assert_eq!(report.skipped_methods, 1);
    assert_eq!(
        String::from_utf8(out).unwrap(),
        format!("0x{code:08x} TMain.Good\n")
    );
}

#[test]
fn an_enum_without_names_or_a_valid_base_is_unrecovered() {
    let mut text = Section::default();
    let type_info = text.va();
    text.put(&[3]);
    text.short_string("TBroken");
    text.put(&[1]);
    text.u32(0);
    text.u32(0);
    let cell = text.va();
    text.u32(0);
    text.put(&[0]);
    text.patch_u32(
        (cell - BASE - u64::from(TEXT_RVA)) as usize,
        type_info as u32,
    );
    let data = image(&text.body, &text.relocs, &[]);
    let (view, mut budget) = parse(&data);
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    let scan =
        bpl_xref::enumerated_types(&view, &imports, &[b"TBroken".to_vec()], &mut budget).unwrap();
    assert_eq!(scan.unrecovered, 1);
    assert!(matches!(
        scan.types[0][0].values,
        bpl_xref::EnumValues::Unrecovered
    ));
}

#[test]
fn ancestry_charges_growth_and_fails_under_a_tight_budget() {
    let mut text = Section::default();
    let a = vmt(&mut text, "TA", 19, 0, 0, 0, 0, &[]);
    let b = vmt(&mut text, "TB", 19, a.cell, 0, 0, 0, &[]);
    let data = image(&text.body, &text.relocs, &[]);
    let (view, mut budget) = parse(&data);
    let index = ClassIndex::discover(&view, &mut budget).unwrap();
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    let mut tight = Budget::new(Limits {
        work: 8,
        ..Limits::default()
    });
    assert!(
        index
            .ancestry(&view, &imports, Va(b.vmt), &mut tight)
            .is_err()
    );
}

#[test]
fn a_shared_method_table_is_charged_on_every_read() {
    let mut text = Section::default();
    let code = text.va();
    text.put(b"\x55\x8b\xec\x5d\xc3");
    let methods = method_table(&mut text, &[("Run", code)]);
    let first = vmt(&mut text, "TFirst", 19, 0, methods, 0, 0, &[]);
    let second = vmt(&mut text, "TSecond", 19, 0, methods, 0, 0, &[]);
    let data = image(&text.body, &text.relocs, &[]);
    let (view, mut budget) = parse(&data);
    let index = ClassIndex::discover(&view, &mut budget).unwrap();
    assert_eq!(
        index
            .published_methods(&view, Va(first.vmt), &mut budget)
            .unwrap()
            .methods
            .len(),
        1
    );
    assert_eq!(
        index
            .published_methods(&view, Va(second.vmt), &mut budget)
            .unwrap()
            .methods
            .len(),
        1
    );
    let mut tight = Budget::new(Limits {
        work: 3,
        ..Limits::default()
    });
    assert!(
        index
            .published_methods(&view, Va(second.vmt), &mut tight)
            .is_err()
    );
}

#[test]
fn a_long_class_name_is_charged_before_it_is_kept() {
    let mut text = Section::default();
    let name: String = "T".repeat(200);
    vmt(&mut text, &name, 19, 0, 0, 0, 0, &[]);
    let data = image(&text.body, &text.relocs, &[]);
    let (view, _parse_budget) = parse(&data);
    let mut tight = Budget::new(Limits {
        memory_bytes: 64,
        ..Limits::default()
    });
    assert!(matches!(
        ClassIndex::discover(&view, &mut tight),
        Err(bpl_xref::Error::Limit("memory"))
    ));
}

#[test]
fn an_import_slot_is_not_a_direct_code_target() {
    let mut text = Section::default();
    let (import_rva, import_size, slots) = imports(&mut text, "vcl70.bpl", &["@Forms@TForm@"]);
    let data = image(&text.body, &text.relocs, &[(1, import_rva, import_size)]);
    let (view, mut budget) = parse(&data);
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    assert_eq!(
        method_target(&view, &imports, Va(slots[0]), &mut budget).unwrap(),
        MethodTarget::ImportSlot
    );
}

#[test]
fn a_code_target_in_zero_fill_is_not_exported() {
    let mut text = Section::default();
    let methods = method_table(&mut text, &[("Zero", 0)]);
    let _main = vmt(&mut text, "TMain", 19, 0, methods, 0, 0, &[]);
    let target = BASE + u64::from(TEXT_RVA) + text.body.len() as u64 + 0x10;
    let entry = (methods - BASE - u64::from(TEXT_RVA)) as usize;
    text.patch_u32(entry + 4, target as u32);
    let virtual_size = text.body.len() as u32 + 0x20;
    let mut data = image(&text.body, &text.relocs, &[]);
    let section = OPTIONAL + 96 + 16 * 8;
    put_u32(&mut data, section + 8, virtual_size);
    let (view, mut budget) = parse(&data);
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    assert_eq!(
        method_target(&view, &imports, Va(target), &mut budget).unwrap(),
        MethodTarget::UnbackedCode
    );
    let mut out = Vec::new();
    let report = vmt_command(
        &mut out,
        &view,
        &imports,
        &VmtOptions {
            classes: vec!["TMain".to_owned()],
            names: true,
        },
        &mut budget,
    )
    .unwrap();
    assert_eq!(report.skipped_methods, 1);
    assert!(out.is_empty());
}

#[test]
fn a_subrange_outside_its_base_is_not_confirmed() {
    let mut text = Section::default();
    let base = text.va();
    text.put(&[3]);
    text.short_string("TBaseVals");
    text.put(&[1]);
    text.u32(0);
    text.u32(2);
    let base_cell = text.va();
    text.u32(0);
    for name in ["kZero", "kOne", "kTwo"] {
        text.short_string(name);
    }
    text.align(4);
    let cell = text.ptr(base);
    text.patch_u32(
        (base_cell - BASE - u64::from(TEXT_RVA)) as usize,
        cell as u32,
    );
    text.align(4);
    text.put(&[3]);
    text.short_string("TBadRange");
    text.put(&[1]);
    text.u32(1);
    text.u32(5);
    text.ptr(cell);
    text.put(&[0; 8]);
    let data = image(&text.body, &text.relocs, &[]);
    let (view, mut budget) = parse(&data);
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    let scan =
        bpl_xref::enumerated_types(&view, &imports, &[b"TBadRange".to_vec()], &mut budget).unwrap();
    assert_eq!(scan.unrecovered, 1);
    assert!(matches!(
        scan.types[0][0].values,
        bpl_xref::EnumValues::Unrecovered
    ));
}

#[test]
fn an_imported_enum_base_is_external_and_not_validated() {
    let mut text = Section::default();
    let (import_rva, import_size, slots) =
        imports(&mut text, "rtl.bpl", &["@System@TExternalEnum@"]);
    text.put(&[3]);
    text.short_string("TExternalSubrange");
    text.put(&[1]);
    text.u32(0);
    text.u32(1);
    text.ptr(slots[0]);
    text.put(&[0; 8]);
    let data = image(&text.body, &text.relocs, &[(1, import_rva, import_size)]);
    let (view, mut budget) = parse(&data);
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    let scan = bpl_xref::enumerated_types(
        &view,
        &imports,
        &[b"TExternalSubrange".to_vec()],
        &mut budget,
    )
    .unwrap();
    match &scan.types[0][0].values {
        bpl_xref::EnumValues::ExternalSubrange(base) => assert_eq!(base, "@System@TExternalEnum@"),
        other => panic!("expected external subrange, got {other:?}"),
    }
}

#[test]
fn an_interface_table_that_is_truncated_is_invalid() {
    let mut text = Section::default();
    let main = vmt(&mut text, "TMain", 19, 0, 0, 0, 0, &[]);
    let table = text.va();
    text.u32(1);
    text.put(&[0; 10]);
    let cell_offset = (main.cell - BASE - u64::from(TEXT_RVA)) as usize;
    text.patch_u32(cell_offset + 4, table as u32);
    let data = image(&text.body, &text.relocs, &[]);
    let (view, mut budget) = parse(&data);
    let index = ClassIndex::discover(&view, &mut budget).unwrap();
    let class = index.class(Va(main.vmt)).unwrap();
    assert_eq!(class.interface_status().state(), TableState::Invalid);
    assert!(
        class
            .interface_status()
            .issues()
            .any(|(issue, _)| issue == TableIssue::InterfaceTable)
    );
}

#[test]
fn a_local_base_needs_valid_value_names() {
    let mut text = Section::default();
    let base = text.va();
    text.put(&[3]);
    text.short_string("TBaseBadNames");
    text.put(&[1]);
    text.u32(0);
    text.u32(1);
    let base_cell = text.va();
    text.u32(0);
    text.put(&[0, 0]);
    text.align(4);
    let cell = text.va();
    text.ptr(base);
    text.patch_u32(
        (base_cell - BASE - u64::from(TEXT_RVA)) as usize,
        cell as u32,
    );
    text.align(4);
    text.put(&[3]);
    text.short_string("TChildOfBadNames");
    text.put(&[1]);
    text.u32(0);
    text.u32(1);
    text.ptr(cell);
    text.put(&[0; 8]);
    let data = image(&text.body, &text.relocs, &[]);
    let (view, mut budget) = parse(&data);
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    let scan = bpl_xref::enumerated_types(
        &view,
        &imports,
        &[b"TChildOfBadNames".to_vec()],
        &mut budget,
    )
    .unwrap();
    assert_eq!(scan.unrecovered, 1);
}

#[test]
fn unknown_and_corrupt_field_class_references_are_distinct() {
    let mut text = Section::default();
    let unknown_cell = text.va();
    text.u32(0x1234_5678);
    let fields_unknown = field_table(&mut text, &[(0x40, 0, "Pet")], &[unknown_cell]);
    let unknown = vmt(&mut text, "TUnknown", 19, 0, 0, fields_unknown, 0, &[]);
    let fields_corrupt = field_table(&mut text, &[(0x40, 1, "Pet")], &[0x7FFF_0000]);
    let corrupt = vmt(&mut text, "TCorrupt", 19, 0, 0, fields_corrupt, 0, &[]);
    let data = image(&text.body, &text.relocs, &[]);
    let (view, mut budget) = parse(&data);
    let index = ClassIndex::discover(&view, &mut budget).unwrap();
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    let unknown_fields = index
        .published_fields(&view, &imports, Va(unknown.vmt), &mut budget)
        .unwrap();
    assert_eq!(unknown_fields.fields[0].class, b"?");
    assert_eq!(unknown_fields.class_status.state(), TableState::Complete);
    assert!(
        !unknown_fields
            .class_status
            .issues()
            .any(|(issue, _)| issue == TableIssue::FieldClassTable)
    );
    let corrupt_fields = index
        .published_fields(&view, &imports, Va(corrupt.vmt), &mut budget)
        .unwrap();
    assert_eq!(corrupt_fields.fields[0].class, b"?");
    assert_eq!(corrupt_fields.class_status.state(), TableState::Partial);
    assert!(
        corrupt_fields
            .class_status
            .issues()
            .any(|(issue, _)| issue == TableIssue::FieldClassTable)
    );
}

#[test]
fn an_invalid_parent_is_reported_in_the_listing() {
    let mut text = Section::default();
    let main = vmt(&mut text, "TMain", 19, 0x7FFF_0000, 0, 0, 0, &[]);
    let data = image(&text.body, &text.relocs, &[]);
    let (view, mut budget) = parse(&data);
    let index = ClassIndex::discover(&view, &mut budget).unwrap();
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    assert!(matches!(
        index
            .parent(&view, &imports, Va(main.vmt), &mut budget)
            .unwrap(),
        Parent::Invalid
    ));
    let ancestry = index
        .ancestry(&view, &imports, Va(main.vmt), &mut budget)
        .unwrap();
    assert_eq!(ancestry.status.state(), TableState::Partial);
    let mut out = Vec::new();
    let report = vmt_command(
        &mut out,
        &view,
        &imports,
        &VmtOptions {
            classes: Vec::new(),
            names: false,
        },
        &mut budget,
    )
    .unwrap();
    assert_eq!(report.ancestry.state, TableState::Partial);
    assert!(
        report
            .ancestry
            .issues
            .iter()
            .any(|(issue, _)| *issue == TableIssue::Ancestry)
    );
}
