#![forbid(unsafe_code)]

use bpl_xref::{
    AddressRegion, Budget, Error, ExportTable, ExportTarget, FileOffset, ForwarderTarget,
    ImageBytes, ImportTable, ImportTarget, Limits, PeKind, PeView, Relocations, Rva, Va,
};

const OPTIONAL: usize = 0x98;
const RAW: usize = 0x200;
const VA_BASE_32: u64 = 0x400000;
const VA_BASE_64: u64 = 0x140000000;

fn put_u16(data: &mut [u8], offset: usize, value: u16) {
    data[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
}

fn put_u32(data: &mut [u8], offset: usize, value: u32) {
    data[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

fn put_u64(data: &mut [u8], offset: usize, value: u64) {
    data[offset..offset + 8].copy_from_slice(&value.to_le_bytes());
}

fn dirs(is_64: bool) -> usize {
    OPTIONAL + if is_64 { 112 } else { 96 }
}

fn directory(data: &mut [u8], is_64: bool, index: usize, rva: u32, size: u32) {
    let offset = dirs(is_64) + 8 * index;
    put_u32(data, offset, rva);
    put_u32(data, offset + 4, size);
}

fn image(is_64: bool, raw_size: usize, virtual_size: u32) -> Vec<u8> {
    let mut d = vec![0; RAW + raw_size];
    d[..2].copy_from_slice(b"MZ");
    put_u32(&mut d, 0x3c, 0x80);
    d[0x80..0x84].copy_from_slice(b"PE\0\0");
    put_u16(&mut d, 0x84, if is_64 { 0x8664 } else { 0x14c });
    put_u16(&mut d, 0x86, 1);
    let section = dirs(is_64) + 16 * 8;
    put_u16(&mut d, 0x94, (section - OPTIONAL) as u16);
    put_u16(&mut d, OPTIONAL, if is_64 { 0x20b } else { 0x10b });
    if is_64 {
        put_u64(&mut d, OPTIONAL + 24, VA_BASE_64);
    } else {
        put_u32(&mut d, OPTIONAL + 28, VA_BASE_32 as u32);
    }
    put_u32(&mut d, OPTIONAL + 32, 0x1000);
    put_u32(&mut d, OPTIONAL + 36, 0x200);
    put_u32(
        &mut d,
        OPTIONAL + 56,
        0x1000 + virtual_size.max(raw_size as u32).next_multiple_of(0x1000),
    );
    put_u32(&mut d, OPTIONAL + 60, RAW as u32);
    put_u32(&mut d, dirs(is_64) - 4, 16);
    d[section..section + 5].copy_from_slice(b".data");
    put_u32(&mut d, section + 8, virtual_size);
    put_u32(&mut d, section + 12, 0x1000);
    put_u32(&mut d, section + 16, raw_size as u32);
    put_u32(&mut d, section + 20, RAW as u32);
    put_u32(&mut d, section + 36, 0x60000020);
    d
}

fn export_header(
    data: &mut [u8],
    rva: u32,
    functions: u32,
    names: u32,
    eat: u32,
    pointers: u32,
    ordinals: u32,
) {
    directory(data, false, 0, rva, 40);
    let at = RAW + (rva - 0x1000) as usize;
    for (index, field) in [0, 7, functions, names, eat, pointers, ordinals]
        .into_iter()
        .enumerate()
    {
        put_u32(data, at + 12 + index * 4, field);
    }
}

fn exports_fixture() -> Vec<u8> {
    let mut d = image(false, 0x400, 0x400);
    export_header(&mut d, 0x1100, 5, 4, 0x1000, 0x1020, 0x1040);
    directory(&mut d, false, 0, 0x1100, 0x60);
    for (i, v) in [0x1300, 0, 0x1130, 0x1140, 0x1300].into_iter().enumerate() {
        put_u32(&mut d, RAW + 4 * i, v);
    }
    for (i, (name, ordinal)) in [("One", 0), ("Alias", 0), ("Fwd", 2), ("Another", 3)]
        .into_iter()
        .enumerate()
    {
        let name_rva = 0x1060 + i as u32 * 16;
        put_u32(&mut d, RAW + 0x20 + i * 4, name_rva);
        put_u16(&mut d, RAW + 0x40 + i * 2, ordinal);
        let at = RAW + (name_rva - 0x1000) as usize;
        d[at..at + name.len()].copy_from_slice(name.as_bytes());
    }
    d[RAW + 0x130..RAW + 0x13e].copy_from_slice(b"SYSTEM.Target\0");
    d[RAW + 0x140..RAW + 0x14b].copy_from_slice(b"SYSTEM.#42\0");
    d
}

#[test]
fn layouts_and_region_boundaries() {
    for is_64 in [false, true] {
        let mut data = image(is_64, 0x200, 0x300);
        data.truncate(0x380);
        let mut b = Budget::default();
        let pe = PeView::parse(&data, &mut b).unwrap();
        let kind = if is_64 {
            PeKind::Pe32Plus
        } else {
            PeKind::Pe32
        };
        assert_eq!(pe.kind(), kind);
        let base = if is_64 { VA_BASE_64 } else { VA_BASE_32 };
        assert_eq!(pe.image_base(), Va(base));
        assert_eq!(pe.rva_to_va(Rva(0x1000)), Some(Va(base + 0x1000)));
        assert_eq!(pe.va_to_rva(Va(base - 1)), None);
        assert_eq!(pe.rva_to_va(Rva(u32::MAX)), None);
        assert_eq!(pe.rva_to_offset(Rva(0x1000)), Some(FileOffset(0x200)));
        assert_eq!(pe.offset_to_rva(FileOffset(0x37f)), Some(Rva(0x117f)));
        assert_eq!(pe.offset_to_rva(FileOffset(0x380)), None);
        assert_eq!(pe.rva_to_offset(Rva(0x1ff)), Some(FileOffset(0x1ff)));
        assert_eq!(
            pe.region(Rva(0x1180)),
            Some(AddressRegion::Truncated { missing: 0x80 })
        );
        assert_eq!(
            pe.region(Rva(0x1200)),
            Some(AddressRegion::ZeroFill { available: 0x100 })
        );
        assert_eq!(pe.region(Rva(0x1300)), None);
        assert!(pe.read(Rva(0x117f), 2, &mut b).is_err());
        assert!(pe.read(Rva(0x1ff), 2, &mut b).is_err());
    }
}

#[test]
fn ambiguous_and_out_of_bounds_headers() {
    let mut d = image(false, 0x200, 0x200);
    let mut b = Budget::default();
    let section = dirs(false) + 16 * 8;
    let copy = d[section..section + 40].to_vec();
    d[section + 40..section + 80].copy_from_slice(&copy);
    put_u16(&mut d, 0x86, 2);
    assert!(matches!(
        PeView::parse(&d, &mut b),
        Err(Error::Malformed("overlapping section RVAs"))
    ));
    put_u32(&mut d, OPTIONAL + 56, 0x3000);
    put_u32(&mut d, section + 52, 0x2000);
    assert!(matches!(
        PeView::parse(&d, &mut b),
        Err(Error::Malformed("overlapping section file offsets"))
    ));
    put_u32(&mut d, dirs(false) - 4, u32::MAX);
    assert!(matches!(
        PeView::parse(&d, &mut b),
        Err(Error::Malformed("data directories"))
    ));
    put_u32(&mut d, 0x3c, u32::MAX);
    assert!(matches!(
        PeView::parse(&d, &mut b),
        Err(Error::Malformed("PE header offset"))
    ));
}

#[test]
fn export_aliases_holes_and_forwarders() {
    let d = exports_fixture();
    let mut b = Budget::default();
    let image = PeView::parse(&d, &mut b).unwrap();
    let exp = ExportTable::parse(&image, &mut b).unwrap();
    assert_eq!(exp.slot_count(), 5);
    assert_eq!(exp.names().len(), 4);
    assert_eq!(exp.by_name(b"Alias", &mut b).unwrap().unwrap().ordinal, 7);
    assert_eq!(exp.by_name(b"One", &mut b).unwrap().unwrap().ordinal, 7);
    assert_eq!(exp.by_name(b"one", &mut b).unwrap(), None);
    assert_eq!(exp.by_ordinal(8), Some(ExportTarget::Hole));
    let Some(ExportTarget::Forwarder(forwarder)) = exp.by_ordinal(9) else {
        panic!("expected named forwarder")
    };
    assert_eq!(forwarder.target, ForwarderTarget::Name(b"Target"));
    assert_eq!(forwarder.module, b"SYSTEM");
    let Some(ExportTarget::Forwarder(forwarder)) = exp.by_ordinal(10) else {
        panic!("expected ordinal forwarder")
    };
    assert_eq!(forwarder.target, ForwarderTarget::Ordinal(42));
    assert_eq!(exp.ordinals_at(Rva(0x1300)).collect::<Vec<_>>(), [7, 11]);
    assert_eq!(exp.slots().nth(2), Some((9, exp.by_ordinal(9).unwrap())));
}

#[test]
fn high_unsigned_ordinals_and_hostile_array_count() {
    let eat_count = 32769;
    let mut d = image(false, 0x24000, 0x24000);
    export_header(&mut d, 0x1100, eat_count, 1, 0x2000, 0x1060, 0x1070);
    put_u32(&mut d, RAW + 0x60, 0x1080);
    put_u16(&mut d, RAW + 0x70, 32768);
    d[RAW + 0x80..RAW + 0x85].copy_from_slice(b"High\0");
    put_u32(&mut d, RAW + 0x1000 + 32768 * 4, 0x1200);
    let mut b = Budget::default();
    let pe = PeView::parse(&d, &mut b).unwrap();
    let table = ExportTable::parse(&pe, &mut b).unwrap();
    assert_eq!(
        table.by_name(b"High", &mut b).unwrap().unwrap().ordinal,
        32775
    );
    assert_eq!(
        table.by_ordinal(32775),
        Some(ExportTarget::Address(Rva(0x1200)))
    );
    put_u32(&mut d, RAW + 0x100 + 20, u32::MAX - 7);
    let pe = PeView::parse(&d, &mut b).unwrap();
    let before = b.used().memory_bytes;
    assert!(matches!(
        ExportTable::parse(&pe, &mut b),
        Err(Error::Malformed("export address table"))
    ));
    assert_eq!(b.used().memory_bytes, before);
}

fn imports_fixture(is_64: bool) -> Vec<u8> {
    let mut d = image(is_64, 0x400, 0x400);
    directory(&mut d, is_64, 1, 0x1000, 0);
    put_u32(&mut d, RAW + 12, 0x1050);
    put_u32(&mut d, RAW + 16, 0x1060);
    d[RAW + 0x50..RAW + 0x56].copy_from_slice(b"X.dll\0");
    put_u16(&mut d, RAW + 0xa0, 17);
    d[RAW + 0xa2..RAW + 0xa8].copy_from_slice(b"Name%\0");
    if is_64 {
        put_u64(&mut d, RAW + 0x60, 0x10a0);
        put_u64(&mut d, RAW + 0x68, (1 << 63) | 42);
    } else {
        put_u32(&mut d, RAW + 0x60, 0x10a0);
        put_u32(&mut d, RAW + 0x64, (1 << 31) | 42);
    }
    d
}

#[test]
fn imports_with_fallback_lookup_and_zero_directory_size() {
    for is_64 in [false, true] {
        let d = imports_fixture(is_64);
        let mut b = Budget::default();
        let pe = PeView::parse(&d, &mut b).unwrap();
        let imports = ImportTable::parse(&pe, &mut b).unwrap();
        assert_eq!(imports.modules(), &[b"X.dll"]);
        assert_eq!(imports.entries().count(), 2);
        assert_eq!(
            imports.by_slot(Rva(0x1060)).unwrap().1.target,
            ImportTarget::Name {
                hint: 17,
                name: b"Name%"
            }
        );
        assert_eq!(
            imports
                .by_slot(Rva(if is_64 { 0x1068 } else { 0x1064 }))
                .unwrap()
                .1
                .target,
            ImportTarget::Ordinal(42)
        );
    }
}

#[test]
fn unterminated_import_descriptor_and_reserved_thunk_bits() {
    let mut d = imports_fixture(true);
    put_u64(&mut d, RAW + 0x68, (1 << 63) | (1 << 32) | 42);
    let mut b = Budget::default();
    let pe = PeView::parse(&d, &mut b).unwrap();
    assert!(matches!(
        ImportTable::parse(&pe, &mut b),
        Err(Error::Malformed("reserved bits in ordinal thunk"))
    ));
    put_u64(&mut d, RAW + 0x68, (1 << 63) | 42);
    directory(&mut d, true, 1, 0x1000, 20);
    let pe = PeView::parse(&d, &mut b).unwrap();
    assert!(matches!(
        ImportTable::parse(&pe, &mut b),
        Err(Error::Malformed("missing import descriptor terminator"))
    ));
}

#[test]
fn relocation_types_padding_and_highadj_pair() {
    let mut d = image(true, 0x200, 0x200);
    directory(&mut d, true, 5, 0x1000, 16);
    put_u32(&mut d, RAW, 0x1000);
    put_u32(&mut d, RAW + 4, 16);
    for (i, v) in [0x3050, 0x4060, 0xf876, 0xa080].into_iter().enumerate() {
        put_u16(&mut d, RAW + 8 + i * 2, v);
    }
    let mut b = Budget::default();
    let pe = PeView::parse(&d, &mut b).unwrap();
    let reloc = Relocations::parse(&pe, &mut b).unwrap();
    assert!(reloc.present);
    assert_eq!(reloc.highlow().collect::<Vec<_>>(), [Rva(0x1050)]);
    assert_eq!(reloc.entries()[1].highadj_addend(), Some(0xf876u16 as i16));
    assert_eq!(reloc.entries()[2].kind, 10);
    put_u32(&mut d, RAW + 4, 14);
    let pe = PeView::parse(&d, &mut b).unwrap();
    assert!(matches!(
        Relocations::parse(&pe, &mut b),
        Err(Error::Malformed("base relocation block span or alignment"))
    ));
    put_u32(&mut d, RAW + 4, 16);
    put_u16(&mut d, RAW + 14, 0x4080);
    let pe = PeView::parse(&d, &mut b).unwrap();
    assert!(matches!(
        Relocations::parse(&pe, &mut b),
        Err(Error::Malformed("missing HIGHADJ addend"))
    ));
}

#[test]
fn cumulative_budgets_charge_before_allocating_or_reading() {
    let d = exports_fixture();
    let mut tiny = Budget::new(Limits {
        file_bytes: 10,
        ..Limits::default()
    });
    assert!(matches!(
        PeView::parse(&d, &mut tiny),
        Err(Error::Limit("file size"))
    ));
    let clean = Budget::default();
    assert_eq!(clean.used().memory_bytes, 0);
    let mut bounded = Budget::new(Limits {
        work: 4,
        ..Limits::default()
    });
    assert!(matches!(
        PeView::parse(&d, &mut bounded),
        Err(Error::Limit("work"))
    ));
    let mut no_index = Budget::new(Limits {
        memory_bytes: 80,
        ..Limits::default()
    });
    let pe = PeView::parse(&d, &mut no_index).unwrap();
    assert!(matches!(
        ExportTable::parse(&pe, &mut no_index),
        Err(Error::Limit("memory"))
    ));
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("Cargo.lock");
    let size = path.metadata().unwrap().len();
    let mut read = Budget::new(Limits {
        read_bytes: 2 * size + 1,
        ..Limits::default()
    });
    assert_eq!(
        ImageBytes::open(&path, &mut read).unwrap().as_slice().len() as u64,
        size
    );
    let before = read.used().memory_bytes;
    assert!(matches!(
        ImageBytes::open(&path, &mut read),
        Err(Error::Limit("read"))
    ));
    assert_eq!(read.used().memory_bytes, before);
}

#[test]
fn repeated_name_references_are_charged_by_bytes_searched() {
    let mut d = image(false, 0x1800, 0x1800);
    export_header(&mut d, 0x1100, 1, 32, 0x1000, 0x1200, 0x1280);
    put_u32(&mut d, RAW, 0x1300);
    for i in 0..32 {
        put_u32(&mut d, RAW + 0x200 + i * 4, 0x1400);
    }
    d[RAW + 0x400..RAW + 0x500].fill(b'x');
    let mut b = Budget::new(Limits {
        work: 2048,
        ..Limits::for_input_bytes(d.len() as u64)
    });
    let pe = PeView::parse(&d, &mut b).unwrap();
    assert!(matches!(
        ExportTable::parse(&pe, &mut b),
        Err(Error::Limit("work"))
    ));
    assert!(b.used().work <= 2048);

    let mut b = Budget::default();
    let names = ExportTable::parse(&pe, &mut b).unwrap();
    assert_eq!(names.names().len(), 32);
    assert_eq!(
        names
            .by_name(&[b'x'; 256], &mut b)
            .unwrap()
            .unwrap()
            .ordinal,
        7
    );
}

#[test]
fn scaled_limits_keep_absolute_ceilings() {
    let small = Limits::for_input_bytes(4096);
    let large = Limits::for_input_bytes(u64::MAX);
    assert!(small.read_bytes < large.read_bytes);
    assert!(small.memory_bytes < large.memory_bytes);
    assert!(small.work < large.work);
    assert_eq!(large.memory_bytes, Limits::default().memory_bytes);
    assert_eq!(large.work, Limits::default().work);
}
