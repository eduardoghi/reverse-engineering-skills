#![forbid(unsafe_code)]

use bpl_xref::{
    AddressRegion, Budget, Error, ExportTable, ExportTarget, FileOffset, ForwarderTarget, Highlow,
    ImageBytes, ImportTable, ImportTarget, Limits, PeKind, PeView, ReferenceIndex, ReferenceSource,
    Relocations, Rva, TableIssue, TableState, Va,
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
        let mut offsets = Vec::new();
        pe.visit_offset_rvas(FileOffset(0x37f), &mut b, |rva| offsets.push(rva))
            .unwrap();
        pe.visit_offset_rvas(FileOffset(0x380), &mut b, |_| panic!("unexpected mapping"))
            .unwrap();
        assert_eq!(offsets, [Rva(0x117f)]);
        assert_eq!(pe.rva_to_offset(Rva(0x1ff)), Some(FileOffset(0x1ff)));
        assert_eq!(
            pe.region(Rva(0x1180)),
            Some(AddressRegion::Truncated { missing: 0x80 })
        );
        assert_eq!(
            pe.region(Rva(0x1200)),
            Some(AddressRegion::ZeroFill { available: 0x100 })
        );
        assert_eq!(
            pe.region(Rva(0x1300)),
            Some(AddressRegion::Padding {
                offset: None,
                available: 0xd00
            })
        );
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
        Err(Error::Malformed("ambiguous overlapping section RVAs"))
    ));
    put_u32(&mut d, OPTIONAL + 56, 0x2200);
    put_u32(&mut d, section + 52, 0x2000);
    let pe = PeView::parse(&d, &mut b).unwrap();
    assert_eq!(
        (pe.declared_image_size(), pe.image_size()),
        (0x2200, 0x3000)
    );
    let mut aliases = Vec::new();
    pe.visit_offset_rvas(FileOffset(0x240), &mut b, |rva| aliases.push(rva))
        .unwrap();
    assert_eq!(aliases, [Rva(0x1040), Rva(0x2040)]);
    assert_eq!(pe.rva_to_offset(Rva(0x2040)), Some(FileOffset(0x240)));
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
    assert_eq!(exp.status().state(), TableState::Complete);
    let names: Vec<_> = exp
        .names()
        .iter()
        .map(|entry| (entry.name, entry.ordinal))
        .collect();
    assert_eq!(
        names,
        [
            (b"One".as_slice(), 7),
            (b"Alias", 7),
            (b"Fwd", 9),
            (b"Another", 10)
        ]
    );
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
    let table = ExportTable::parse(&pe, &mut b).unwrap();
    assert_eq!(table.status().state(), TableState::Invalid);
    assert_eq!(table.slot_count(), 0);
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
fn short_import_directory_and_reserved_thunk_bits() {
    let mut d = imports_fixture(true);
    put_u64(&mut d, RAW + 0x68, (1 << 63) | (1 << 32) | 42);
    let mut b = Budget::default();
    let pe = PeView::parse(&d, &mut b).unwrap();
    let imports = ImportTable::parse(&pe, &mut b).unwrap();
    assert_eq!(imports.status().state(), TableState::Partial);
    assert_eq!(imports.entries().count(), 1);
    assert!(
        imports
            .status()
            .issues()
            .any(|(issue, _)| issue == TableIssue::ImportThunk)
    );
    put_u64(&mut d, RAW + 0x68, (1 << 63) | 42);
    directory(&mut d, true, 1, 0x1000, 20);
    let pe = PeView::parse(&d, &mut b).unwrap();
    let imports = ImportTable::parse(&pe, &mut b).unwrap();
    assert_eq!(imports.status().state(), TableState::Complete);
    assert_eq!(
        imports.status().issues().collect::<Vec<_>>(),
        [(TableIssue::DeclaredImportSize, 1)]
    );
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
    let Highlow::Complete(entries) = reloc.highlow() else {
        panic!("expected complete relocation data")
    };
    assert_eq!(entries.collect::<Vec<_>>(), [Rva(0x1050)]);
    assert_eq!(
        reloc.validated_entries()[1].highadj_addend(),
        Some(0xf876u16 as i16)
    );
    assert_eq!(reloc.validated_entries()[2].kind, 10);
    put_u32(&mut d, RAW + 4, 14);
    let pe = PeView::parse(&d, &mut b).unwrap();
    let reloc = Relocations::parse(&pe, &mut b).unwrap();
    assert!(matches!(reloc.highlow(), Highlow::Invalid));
    assert_eq!(
        reloc.status().issues().collect::<Vec<_>>(),
        [(TableIssue::RelocationBlock, 1)]
    );
    put_u32(&mut d, RAW + 4, 16);
    put_u16(&mut d, RAW + 14, 0x4080);
    let pe = PeView::parse(&d, &mut b).unwrap();
    let reloc = Relocations::parse(&pe, &mut b).unwrap();
    assert!(matches!(reloc.highlow(), Highlow::Partial(_)));
    assert_eq!(
        reloc.status().issues().collect::<Vec<_>>(),
        [(TableIssue::RelocationAddend, 1)]
    );
}

#[test]
fn scanning_highlow_reports_the_same_state_and_targets() {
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
    let Highlow::Complete(entries) = reloc.highlow() else {
        panic!("expected complete relocation data")
    };
    let expected: Vec<_> = entries.collect();
    let mut seen = Vec::new();
    let state = Relocations::scan_highlow(&pe, &mut b, |_, patched| {
        seen.push(patched.rva);
        Ok(())
    })
    .unwrap()
    .state();
    assert_eq!(state, TableState::Complete);
    assert_eq!(seen, expected);

    put_u32(&mut d, RAW + 4, 14);
    let pe = PeView::parse(&d, &mut b).unwrap();
    let mut seen = Vec::new();
    let state = Relocations::scan_highlow(&pe, &mut b, |_, patched| {
        seen.push(patched.rva);
        Ok(())
    })
    .unwrap()
    .state();
    assert_eq!(state, TableState::Invalid);
    assert!(seen.is_empty());

    put_u32(&mut d, RAW + 4, 16);
    put_u16(&mut d, RAW + 14, 0x4080);
    let pe = PeView::parse(&d, &mut b).unwrap();
    let mut seen = Vec::new();
    let state = Relocations::scan_highlow(&pe, &mut b, |_, patched| {
        seen.push(patched.rva);
        Ok(())
    })
    .unwrap()
    .state();
    assert_eq!(state, TableState::Partial);
    assert_eq!(seen, [Rva(0x1050)]);
}

#[test]
fn reference_index_uses_relocations_and_code_scan_fallbacks() {
    let mut d = image(false, 0x400, 0x400);
    directory(&mut d, false, 5, 0x1000, 12);
    put_u32(&mut d, RAW, 0x1000);
    put_u32(&mut d, RAW + 4, 12);
    put_u16(&mut d, RAW + 8, 0x3050);
    let target = 0x401234u32;
    put_u32(&mut d, RAW + 0x50, target);
    let mut b = Budget::default();
    let pe = PeView::parse(&d, &mut b).unwrap();
    let mut index = ReferenceIndex::build(&pe, &mut b).unwrap();
    assert_eq!(index.source(), ReferenceSource::Relocation);
    assert_eq!(
        index
            .references(&pe, &[Va(u64::from(target))], &mut b)
            .unwrap(),
        [(Va(0x401050), Va(u64::from(target)))]
    );

    let mut d = image(false, 0x400, 0x400);
    let target = 0x401234u32;
    let second = 0x401256u32;
    put_u32(&mut d, RAW + 0x40, target);
    put_u32(&mut d, RAW + 0x48, second);
    let mut b = Budget::default();
    let pe = PeView::parse(&d, &mut b).unwrap();
    let mut index = ReferenceIndex::build(&pe, &mut b).unwrap();
    assert_eq!(index.source(), ReferenceSource::CodeScan);
    index
        .prepare_targets(&pe, &[Va(u64::from(second)), Va(u64::from(target))], &mut b)
        .unwrap();
    assert_eq!(
        index
            .references(&pe, &[Va(u64::from(target))], &mut b)
            .unwrap(),
        [(Va(0x401040), Va(u64::from(target)))]
    );
    assert_eq!(
        index
            .references(&pe, &[Va(u64::from(second))], &mut b)
            .unwrap(),
        [(Va(0x401048), Va(u64::from(second)))]
    );
}

/// A quota that ends anywhere leaves the cache in order, and the next question
/// has the whole answer.
#[test]
fn a_refused_preparation_leaves_the_cache_in_order() {
    let mut d = image(false, 0x400, 0x400);
    let targets: Vec<Va> = (0..24u32)
        .map(|index| {
            let target = 0x402000 + (index * 7 % 24) * 0x10;
            put_u32(&mut d, RAW + 0x40 + index as usize * 8, target);
            Va(u64::from(target))
        })
        .collect();
    let mut free = Budget::default();
    let pe = PeView::parse(&d, &mut free).unwrap();
    // The new targets go before, between and after those of the cache.
    let (new, known) = targets.split_at(12);
    let run = |limits: Limits| {
        let mut free = Budget::default();
        let mut index = ReferenceIndex::build(&pe, &mut free).unwrap();
        index.prepare_targets(&pe, known, &mut free).unwrap();
        let mut budget = Budget::new(limits);
        let done = index.prepare_targets(&pe, new, &mut budget).is_ok();
        assert!(index.cache_is_sorted());
        assert!(new.iter().all(|&target| index.is_cached(target) == done));
        assert_eq!(
            index.references(&pe, &targets, &mut free).unwrap().len(),
            24
        );
        (done, budget.used())
    };
    let (done, used) = run(Limits::default());
    assert!(done);
    for memory_bytes in 0..used.memory_bytes {
        let limits = Limits {
            memory_bytes,
            ..Limits::default()
        };
        assert!(!run(limits).0, "{memory_bytes}");
    }
    let work = used.work - 1;
    assert!(
        !run(Limits {
            work,
            ..Limits::default()
        })
        .0
    );
}

#[test]
fn failed_cache_preparation_keeps_previous_results() {
    let mut d = image(false, 0x400, 0x400);
    let first = 0x401234u32;
    put_u32(&mut d, RAW + 0x40, first);
    let new_targets: Vec<Va> = (0..8)
        .map(|index| {
            let target = 0x402000 + index * 0x100;
            put_u32(&mut d, RAW + 0x48 + index as usize * 8, target);
            Va(u64::from(target))
        })
        .collect();
    let first_target = Va(u64::from(first));

    let mut rehearsal_build = Budget::default();
    let pe = PeView::parse(&d, &mut rehearsal_build).unwrap();
    let mut rehearsal = ReferenceIndex::build(&pe, &mut rehearsal_build).unwrap();
    rehearsal
        .prepare_targets(&pe, &[first_target], &mut rehearsal_build)
        .unwrap();
    let mut measure = Budget::new(Limits {
        memory_bytes: u64::MAX,
        work: u64::MAX,
        ..Limits::default()
    });
    rehearsal
        .prepare_targets(&pe, &new_targets, &mut measure)
        .unwrap();
    let total_work = measure.used().work;

    let mut index_build = Budget::default();
    let mut index = ReferenceIndex::build(&pe, &mut index_build).unwrap();
    index
        .prepare_targets(&pe, &[first_target], &mut index_build)
        .unwrap();
    let mut tight = Budget::new(Limits {
        memory_bytes: u64::MAX,
        work: total_work - 1,
        ..Limits::default()
    });
    assert!(matches!(
        index.prepare_targets(&pe, &new_targets, &mut tight),
        Err(Error::Limit("work"))
    ));
    assert!(index.cache_is_sorted());
    assert!(index.is_cached(first_target));
    assert!(new_targets.iter().all(|target| !index.is_cached(*target)));

    let mut query = Budget::default();
    assert_eq!(
        index.references(&pe, &[first_target], &mut query).unwrap(),
        [(Va(0x401040), first_target)]
    );
}

#[test]
fn reference_index_keeps_partial_and_invalid_relocation_states() {
    let mut d = image(false, 0x200, 0x200);
    directory(&mut d, false, 5, 0x1000, 12);
    put_u32(&mut d, RAW, 0x1000);
    put_u32(&mut d, RAW + 4, 12);
    put_u16(&mut d, RAW + 8, 0x3050);
    put_u16(&mut d, RAW + 10, 0x4060);
    let target = 0x401234u32;
    put_u32(&mut d, RAW + 0x50, target);
    let mut b = Budget::default();
    let pe = PeView::parse(&d, &mut b).unwrap();
    let mut index = ReferenceIndex::build(&pe, &mut b).unwrap();
    assert_eq!(index.source(), ReferenceSource::Relocation);
    assert_eq!(index.status().state(), TableState::Partial);
    assert_eq!(
        index
            .references(&pe, &[Va(u64::from(target))], &mut b)
            .unwrap(),
        [(Va(0x401050), Va(u64::from(target)))]
    );

    put_u32(&mut d, RAW + 4, 14);
    let pe = PeView::parse(&d, &mut b).unwrap();
    let mut index = ReferenceIndex::build(&pe, &mut b).unwrap();
    assert_eq!(index.source(), ReferenceSource::Relocation);
    assert_eq!(index.status().state(), TableState::Invalid);
    assert!(
        index
            .references(&pe, &[Va(u64::from(target))], &mut b)
            .unwrap()
            .is_empty()
    );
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
    let mut header_budget = Budget::default();
    PeView::parse(&d, &mut header_budget).unwrap();
    let mut no_index = Budget::new(Limits {
        memory_bytes: header_budget.used().memory_bytes + 1,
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
        Err(Error::Limit("file I/O"))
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
    let mut parse_budget = Budget::default();
    let pe = PeView::parse(&d, &mut parse_budget).unwrap();
    let mut b = Budget::new(Limits {
        work: 2048,
        ..Limits::for_input_bytes(d.len() as u64)
    });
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

#[test]
fn alignment_distinguishes_bodies_raw_padding_and_excess() {
    let mut d = image(false, 0x1200, 0x100);
    let section = dirs(false) + 16 * 8;
    let copy = d[section..section + 40].to_vec();
    d[section + 40..section + 80].copy_from_slice(&copy);
    put_u16(&mut d, 0x86, 2);
    put_u32(&mut d, section + 52, 0x2000);
    put_u32(&mut d, section + 56, 0x200);
    put_u32(&mut d, section + 60, 0x1200);

    let mut budget = Budget::default();
    let pe = PeView::parse(&d, &mut budget).unwrap();
    assert_eq!(pe.sections()[0].virtual_size, 0x100);
    assert_eq!(pe.sections()[0].mapped_size, 0x1000);
    assert_eq!(pe.sections()[0].raw_size, 0x1200);
    assert_eq!(pe.sections()[0].available_raw_bytes(), 0x1200);
    assert_eq!(pe.sections()[0].available_mapped_bytes(), 0x1000);
    assert_eq!(
        pe.region(Rva(0x1100)),
        Some(AddressRegion::Padding {
            offset: Some(FileOffset(0x300)),
            available: 0xf00,
        })
    );
    assert_eq!(pe.rva_to_offset(Rva(0x2000)), Some(FileOffset(0x1200)));
}

#[test]
fn low_alignment_and_zero_virtual_size() {
    let mut d = image(false, 0x200, 0);
    let section = dirs(false) + 16 * 8;
    let mut budget = Budget::default();
    let pe = PeView::parse(&d, &mut budget).unwrap();
    assert_eq!(pe.sections()[0].virtual_size, 0);
    assert_eq!(pe.sections()[0].mapped_size, 0x1000);
    assert_eq!(
        pe.region(Rva(0x1000)),
        Some(AddressRegion::File {
            offset: FileOffset(0x200),
            available: 0x200,
        })
    );
    put_u32(&mut d, OPTIONAL + 32, 0x200);
    put_u32(&mut d, OPTIONAL + 56, 0x400);
    put_u32(&mut d, section + 12, 0x200);
    let pe = PeView::parse(&d, &mut budget).unwrap();
    assert_eq!(
        (pe.section_alignment(), pe.file_alignment()),
        (0x200, 0x200)
    );
    assert_eq!(pe.sections()[0].mapped_size, 0x200);
    assert_eq!(pe.rva_to_offset(Rva(0x201)), Some(FileOffset(0x201)));
    put_u32(&mut d, section + 20, 0x400);
    assert!(matches!(
        PeView::parse(&d, &mut budget),
        Err(Error::Malformed(
            "non-flat file offset in low-alignment image"
        ))
    ));
}

#[test]
fn import_size_does_not_bound_descriptors_and_other_tables_survive() {
    for size in [0, 20, 40, 60] {
        let mut d = imports_fixture(false);
        directory(&mut d, false, 1, 0x1000, size);
        put_u32(&mut d, RAW + 20 + 12, 0x10c0);
        put_u32(&mut d, RAW + 20 + 16, 0x10d0);
        d[RAW + 0xc0..RAW + 0xc6].copy_from_slice(b"Y.dll\0");
        put_u32(&mut d, RAW + 0xd0, (1 << 31) | 10);
        directory(&mut d, false, 5, 0, 60);
        let mut b = Budget::default();
        let pe = PeView::parse(&d, &mut b).unwrap();
        let imports = ImportTable::parse(&pe, &mut b).unwrap();
        assert_eq!(imports.modules(), &[b"X.dll", b"Y.dll"]);
        assert_eq!(imports.entries().count(), 3);
        assert_eq!(imports.status().state(), TableState::Complete);
        assert_eq!(
            imports.status().issues().next(),
            (size < 60).then_some((TableIssue::DeclaredImportSize, 1))
        );
        assert!(matches!(
            Relocations::parse(&pe, &mut b).unwrap().highlow(),
            Highlow::Invalid
        ));
        assert_eq!(
            ExportTable::parse(&pe, &mut b).unwrap().status().state(),
            TableState::Absent
        );
    }
}

#[test]
fn broken_export_associations_do_not_hide_other_aliases() {
    let mut d = exports_fixture();
    put_u16(&mut d, RAW + 0x40 + 2 * 2, 1);
    put_u16(&mut d, RAW + 0x40 + 3 * 2, 99);
    put_u32(&mut d, RAW + 4 * 4, 0x7fff0000);
    let mut b = Budget::default();
    let image = PeView::parse(&d, &mut b).unwrap();
    let exports = ExportTable::parse(&image, &mut b).unwrap();
    assert_eq!(exports.status().state(), TableState::Partial);
    assert_eq!(
        exports.status().issues().collect::<Vec<_>>(),
        [
            (TableIssue::ExportNameAssociation, 2),
            (TableIssue::ExportTarget, 1)
        ]
    );
    assert_eq!(
        exports
            .names()
            .iter()
            .map(|entry| entry.name)
            .collect::<Vec<_>>(),
        [b"One".as_slice(), b"Alias"]
    );
    assert_eq!(
        exports.by_ordinal(11),
        Some(ExportTarget::Invalid(Rva(0x7fff0000)))
    );
    assert_eq!(exports.ordinals_at(Rva(0x7fff0000)).count(), 0);
}

#[test]
fn relocation_recovery_keeps_only_confirmed_entries() {
    let mut d = image(false, 0x400, 0x400);
    directory(&mut d, false, 5, 0x1000, 70);
    for (i, (page, word)) in [
        (0x1000, 0x3040),
        (0x1004, 0x3070),
        (0x9000, 0x3080),
        (0x1000, 0x3090),
    ]
    .into_iter()
    .enumerate()
    {
        let block = RAW + 12 * i;
        put_u32(&mut d, block, page);
        put_u32(&mut d, block + 4, 12);
        put_u16(&mut d, block + 8, word);
    }
    put_u32(&mut d, RAW + 48, 0x1000);
    put_u32(&mut d, RAW + 52, 24);
    let mut b = Budget::default();
    let pe = PeView::parse(&d, &mut b).unwrap();
    let reloc = Relocations::parse(&pe, &mut b).unwrap();
    let Highlow::Partial(entries) = reloc.highlow() else {
        panic!("expected partial HIGHLOW")
    };
    assert_eq!(entries.collect::<Vec<_>>(), [Rva(0x1040), Rva(0x1090)]);
    assert_eq!(
        reloc.status().issues().collect::<Vec<_>>(),
        [
            (TableIssue::RelocationBlock, 1),
            (TableIssue::RelocationPage, 1),
            (TableIssue::RelocationTarget, 1)
        ]
    );
}

#[test]
fn planning_a_shared_io_budget_checks_each_file_and_the_total() {
    let caps = Limits::default();
    assert!(matches!(
        Limits::for_inputs([caps.file_bytes + 1]),
        Err(Error::Limit("file size"))
    ));
    assert!(matches!(
        Limits::for_inputs([caps.file_bytes, caps.file_bytes]),
        Err(Error::Limit("file I/O"))
    ));
    assert!(
        Limits::for_inputs([0x1000, 0x1000]).unwrap().read_bytes
            > Limits::for_inputs([0x1000]).unwrap().read_bytes
    );
}

#[test]
fn import_directory_cannot_search_past_file_backing() {
    let mut d = imports_fixture(false);
    d.copy_within(RAW..RAW + 20, RAW + 0x3ec);
    directory(&mut d, false, 1, 0x13ec, 20);
    let mut b = Budget::default();
    let pe = PeView::parse(&d, &mut b).unwrap();
    let imports = ImportTable::parse(&pe, &mut b).unwrap();
    assert_eq!(imports.entries().count(), 2);
    assert_eq!(imports.status().state(), TableState::Partial);
    assert_eq!(
        imports.status().issues().collect::<Vec<_>>(),
        [(TableIssue::ImportTerminator, 1)]
    );
}

/// In both layouts, and whether or not the headers say that the relocations
/// were stripped, a directory of size 0 is none and one too short for a block
/// is damage.
#[test]
fn only_a_relocation_directory_of_size_zero_is_absent() {
    for is_64 in [false, true] {
        for characteristics in [0, 1] {
            let mut d = image(is_64, 0x200, 0x200);
            put_u16(&mut d, 0x96, characteristics);
            for size in [0, 1, 4, 7] {
                directory(&mut d, is_64, 5, 0x1000, size);
                let mut b = Budget::default();
                let pe = PeView::parse(&d, &mut b).unwrap();
                let relocations = Relocations::parse(&pe, &mut b).unwrap();
                let expected = match size {
                    0 => TableState::Absent,
                    _ => TableState::Invalid,
                };
                let state = relocations.status().state();
                assert_eq!(state, expected, "{is_64} {characteristics} {size}");
            }
        }
    }
}

#[test]
fn absent_relocations_differ_from_a_complete_table_with_no_highlow() {
    let mut d = image(false, 0x200, 0x200);
    let mut b = Budget::default();
    let pe = PeView::parse(&d, &mut b).unwrap();
    assert!(matches!(
        Relocations::parse(&pe, &mut b).unwrap().highlow(),
        Highlow::Absent
    ));
    directory(&mut d, false, 5, 0x1000, 12);
    put_u32(&mut d, RAW, 0x1000);
    put_u32(&mut d, RAW + 4, 12);
    let pe = PeView::parse(&d, &mut b).unwrap();
    let relocations = Relocations::parse(&pe, &mut b).unwrap();
    let Highlow::Complete(entries) = relocations.highlow() else {
        panic!("expected a complete relocation table")
    };
    assert_eq!(entries.count(), 0);
}
