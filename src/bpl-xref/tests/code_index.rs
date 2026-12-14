#![forbid(unsafe_code)]

use bpl_xref::{
    Budget, ClassIndex, CodeIndex, ExportTable, Limits, PeView, StartEvidence, TableIssue,
    TableState, Va, boundary,
};

const OPTIONAL: usize = 0x98;
const HEADERS: usize = 0x400;
const BASE: u64 = 0x400000;
const TEXT_RVA: u32 = 0x1000;
const DATA_RVA: u32 = 0x2000;
const EXPORT_RVA: u32 = 0x2100;
const EAT_RVA: u32 = 0x2180;
const NAME_POINTERS_RVA: u32 = 0x21A0;
const NAME_ORDINALS_RVA: u32 = 0x21C0;
const NAMES_RVA: u32 = 0x2200;
const VMT_RVA: u32 = 0x2400;
const VMT_NAME_RVA: u32 = 0x2600;
const METHOD_TABLE_RVA: u32 = 0x2700;
const INTF_RVA: u32 = 0x2800;
const BAD_VMT_RVA: u32 = 0x2A00;
const BAD_VMT_NAME_RVA: u32 = 0x2C00;
const BAD_METHOD_TABLE_RVA: u32 = 0x2D00;
const BAD_INTF_RVA: u32 = 0x2E00;

fn put_u16(data: &mut [u8], offset: usize, value: u16) {
    data[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
}

fn put_u32(data: &mut [u8], offset: usize, value: u32) {
    data[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

struct Fixture {
    data: Vec<u8>,
    text_raw: u32,
    data_raw: u32,
}

impl Fixture {
    fn new(text_raw: u32) -> Self {
        let data_raw = HEADERS as u32 + text_raw;
        let mut data = vec![0u8; data_raw as usize + 0x1000];
        data[..2].copy_from_slice(b"MZ");
        put_u32(&mut data, 0x3c, 0x80);
        data[0x80..0x84].copy_from_slice(b"PE\0\0");
        put_u16(&mut data, 0x84, 0x14c);
        put_u16(&mut data, 0x86, 2);
        let table = OPTIONAL + 96 + 16 * 8;
        put_u16(&mut data, 0x94, (table - OPTIONAL) as u16);
        put_u16(&mut data, OPTIONAL, 0x10b);
        put_u32(&mut data, OPTIONAL + 28, BASE as u32);
        put_u32(&mut data, OPTIONAL + 32, 0x1000);
        put_u32(&mut data, OPTIONAL + 36, 0x200);
        put_u32(&mut data, OPTIONAL + 56, 0x3000);
        put_u32(&mut data, OPTIONAL + 60, HEADERS as u32);
        put_u32(&mut data, OPTIONAL + 92, 16);
        put_u32(&mut data, OPTIONAL + 96, EXPORT_RVA);
        put_u32(&mut data, OPTIONAL + 100, 0x40);

        let text = table;
        data[text..text + 5].copy_from_slice(b".text");
        put_u32(&mut data, text + 8, 0x1000);
        put_u32(&mut data, text + 12, TEXT_RVA);
        put_u32(&mut data, text + 16, text_raw);
        put_u32(&mut data, text + 20, HEADERS as u32);
        put_u32(&mut data, text + 36, 0x60000020);

        let data_header = table + 40;
        data[data_header..data_header + 5].copy_from_slice(b".data");
        put_u32(&mut data, data_header + 8, 0x1000);
        put_u32(&mut data, data_header + 12, DATA_RVA);
        put_u32(&mut data, data_header + 16, 0x1000);
        put_u32(&mut data, data_header + 20, data_raw);
        put_u32(&mut data, data_header + 36, 0xc0000040);

        Self {
            data,
            text_raw,
            data_raw,
        }
    }

    fn text_offset(&self, rva: u32) -> usize {
        assert!(rva >= TEXT_RVA && rva < TEXT_RVA + self.text_raw);
        HEADERS + (rva - TEXT_RVA) as usize
    }

    fn data_offset(&self, rva: u32) -> usize {
        assert!((DATA_RVA..DATA_RVA + 0x1000).contains(&rva));
        self.data_raw as usize + (rva - DATA_RVA) as usize
    }

    fn text(&mut self, rva: u32, bytes: &[u8]) {
        let offset = self.text_offset(rva);
        self.data[offset..offset + bytes.len()].copy_from_slice(bytes);
    }

    fn data(&mut self, rva: u32, bytes: &[u8]) {
        let offset = self.data_offset(rva);
        self.data[offset..offset + bytes.len()].copy_from_slice(bytes);
    }

    fn u32_at(&mut self, rva: u32, value: u32) {
        let offset = self.data_offset(rva);
        put_u32(&mut self.data, offset, value);
    }

    fn export_header(&mut self) {
        let at = self.data_offset(EXPORT_RVA);
        put_u32(&mut self.data, at + 16, 1);
        put_u32(&mut self.data, at + 20, 5);
        put_u32(&mut self.data, at + 24, 5);
        put_u32(&mut self.data, at + 28, EAT_RVA);
        put_u32(&mut self.data, at + 32, NAME_POINTERS_RVA);
        put_u32(&mut self.data, at + 36, NAME_ORDINALS_RVA);
        for (index, target) in [0x1010, 0x1050, 0x1020, 0x1040, 0x1030]
            .into_iter()
            .enumerate()
        {
            self.u32_at(EAT_RVA + index as u32 * 4, target);
        }
        let names = [
            (0u16, "Unit.Func"),
            (0, "Alias"),
            (1, "Unit.Proc"),
            (2, "@$xp$Type"),
            (3, "@Unit@TClass@"),
        ];
        let mut position = NAMES_RVA;
        for (index, (ordinal, name)) in names.into_iter().enumerate() {
            self.u32_at(NAME_POINTERS_RVA + index as u32 * 4, position);
            let offset = self.data_offset(NAME_ORDINALS_RVA + index as u32 * 2);
            put_u16(&mut self.data, offset, ordinal);
            self.data(position, name.as_bytes());
            self.data(position + name.len() as u32, b"\0");
            position += name.len() as u32 + 1;
        }
    }

    fn method_table(&mut self, rva: u32, entries: &[(u16, u32, &[u8])]) {
        let offset = self.data_offset(rva);
        put_u16(&mut self.data, offset, entries.len() as u16);
        let mut position = rva + 2;
        for (size, code, name) in entries {
            let at = self.data_offset(position);
            put_u16(&mut self.data, at, *size);
            put_u32(&mut self.data, at + 2, *code);
            self.data[at + 6] = name.len() as u8;
            self.data[at + 7..at + 7 + name.len()].copy_from_slice(name);
            position += u32::from(*size);
        }
    }

    fn classes(&mut self) {
        self.u32_at(VMT_RVA - 0x4c, BASE as u32 + VMT_RVA);
        self.u32_at(VMT_RVA - 0x48, BASE as u32 + INTF_RVA);
        self.u32_at(VMT_RVA - 0x34, BASE as u32 + METHOD_TABLE_RVA);
        self.u32_at(VMT_RVA - 0x2c, BASE as u32 + VMT_NAME_RVA);
        self.u32_at(VMT_RVA, BASE as u32 + 0x1040);
        self.u32_at(VMT_RVA + 4, BASE as u32 + 0x1041);
        self.u32_at(VMT_RVA + 8, 0x500000);
        self.data(VMT_NAME_RVA, b"\x06TFirst");
        self.method_table(
            METHOD_TABLE_RVA,
            &[(10, BASE as u32 + 0x1020, b"Pub"), (7, 0x500000, b"")],
        );

        self.u32_at(BAD_VMT_RVA - 0x4c, BASE as u32 + BAD_VMT_RVA);
        self.u32_at(BAD_VMT_RVA - 0x48, BASE as u32 + BAD_INTF_RVA);
        self.u32_at(BAD_VMT_RVA - 0x34, BASE as u32 + BAD_METHOD_TABLE_RVA);
        self.u32_at(BAD_VMT_RVA - 0x2c, BASE as u32 + BAD_VMT_NAME_RVA);
        self.data(BAD_VMT_NAME_RVA, b"\x07TSecond");
        self.method_table(
            BAD_METHOD_TABLE_RVA,
            &[(10, BASE as u32 + 0x1060, b"Bad"), (1, 0, b"")],
        );
    }

    fn code(&mut self) {
        self.text(0x1000, &[0xe8, 0x2b, 0x00, 0x00, 0x00]);
        self.text(0x1008, &[0xe8, 0x34, 0x00, 0x00, 0x00]);
        self.text(0x100d, &[0xc3, 0x90, 0x90]);
        self.text(0x1010, &[0x90]);
        self.text(0x101d, &[0xc3, 0x90, 0x90]);
        self.text(0x1020, &[0x90]);
        self.text(0x102d, &[0xc3, 0x90, 0x90]);
        self.text(0x1030, &[0x90]);
        self.text(0x103d, &[0xc3, 0x90, 0x90]);
        self.text(0x1040, &[0x90, 0x90]);
        self.text(0x104d, &[0xc3, 0x90, 0x90]);
        self.text(0x1050, &[0x55, 0x8b, 0xec]);
        self.text(0x105e, &[0xc3, 0x90, 0x90]);
        self.text(0x1061, &[0x55, 0x8b, 0xec]);
        self.text(0x1070, &[0xe8, 0x8b, 0x0f, 0x00, 0x00]);
        self.text(0x1080, &[0xe8, 0x1b, 0x00, 0x00, 0x00]);
        self.text(0x1090, &[0xe8, 0x1b, 0x00, 0x00, 0x00]);
        self.text(0x109d, &[0x00, 0x00, 0x00]);
        self.text(0x10ad, &[0x11, 0x22, 0x33]);
        self.text(0x10bd, &[0xc3, 0x90, 0x90]);
        self.text(0x10c0, &[0x55, 0x8b, 0xec]);
        // The E8 at 0x10d1 is the immediate of `mov eax, 0x1ae8`, not a call.
        self.text(0x10d0, &[0xb8, 0xe8, 0x1a, 0x00, 0x00]);
        self.text(0x10ed, &[0xc3, 0x90, 0x90]);
        self.text(0x10f0, &[0x90]);
        self.text(0x10a0, &[0x90]);
        self.text(0x10b0, &[0x90]);
        self.text(0x1060, &[0x90]);
        // Bytes in .data are not executable and must never be scanned.
        self.data(0x2050, &[0xe8, 0x00, 0x00, 0x00, 0x00]);
        self.data(0x2058, &[0x55, 0x8b, 0xec]);
    }

    fn finish(mut self) -> Vec<u8> {
        self.export_header();
        self.classes();
        self.code();
        self.data
    }
}

fn parse(data: &[u8]) -> (PeView<'_>, Budget) {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    (view, budget)
}

fn index(data: &[u8]) -> (PeView<'_>, ExportTable<'_>, ClassIndex, CodeIndex<'_>) {
    let (view, mut budget) = parse(data);
    let exports = ExportTable::parse(&view, &mut budget).unwrap();
    let classes = ClassIndex::discover(&view, &mut budget).unwrap();
    let index = CodeIndex::build(&view, &exports, &classes, &mut budget).unwrap();
    (view, exports, classes, index)
}

#[test]
fn exports_and_published_methods_keep_metadata_evidence() {
    let data = Fixture::new(0x1000).finish();
    let (_view, _exports, _classes, index) = index(&data);
    let start = index.start(Va(BASE + 0x1010)).unwrap();
    assert!(start.evidence.contains(StartEvidence::EXPORT));
    assert!(start.boundary);
    assert_eq!(index.exports().len(), 3);
    assert_eq!(index.exports()[0].name, b"Alias");
    assert_eq!(index.exports()[1].name, b"Unit.Func");

    let published = index.start(Va(BASE + 0x1020)).unwrap();
    assert!(published.evidence.contains(StartEvidence::PUBLISHED_METHOD));
    assert!(
        index
            .start(Va(BASE + 0x1040))
            .unwrap()
            .evidence
            .contains(StartEvidence::VMT_SLOT)
    );
    assert!(
        index
            .start(Va(BASE + 0x1041))
            .unwrap()
            .evidence
            .contains(StartEvidence::VMT_SLOT)
    );
    assert!(!index.contains(Va(0x400000 + 0x500000)));
}

#[test]
fn aliases_merge_into_one_start_with_multiple_evidence() {
    let data = Fixture::new(0x1000).finish();
    let (_view, _exports, _classes, index) = index(&data);
    let start = index.start(Va(BASE + 0x1050)).unwrap();
    assert!(start.evidence.contains(StartEvidence::EXPORT));
    assert!(start.evidence.contains(StartEvidence::PROLOGUE));
    assert_eq!(
        index.metadata_starts().filter(|s| s.va == start.va).count(),
        1
    );
}

#[test]
fn direct_calls_and_prologues_are_candidates_with_boundary() {
    let data = Fixture::new(0x1000).finish();
    let (_view, _exports, _classes, index) = index(&data);
    assert!(
        index
            .start(Va(BASE + 0x1030))
            .unwrap()
            .evidence
            .contains(StartEvidence::DIRECT_CALL)
    );
    assert!(
        index
            .start(Va(BASE + 0x1050))
            .unwrap()
            .evidence
            .contains(StartEvidence::PROLOGUE)
    );
    assert!(index.start(Va(BASE + 0x10a0)).is_some());
    assert!(!index.start(Va(BASE + 0x1041)).unwrap().boundary);
    assert!(index.start(Va(BASE + 0x1061)).is_none());
    assert!(index.start(Va(BASE + 0x10b0)).is_none());
    let inside = index.start(Va(BASE + 0x10f0)).unwrap();
    assert!(inside.evidence.contains(StartEvidence::DIRECT_CALL));
    assert!(inside.is_candidate());
    assert!(!inside.is_metadata());
    let counts = index.candidates();
    assert!(counts.direct_calls >= 5);
    assert!(counts.prologues >= 3);
    assert!(counts.accepted >= 4);
    assert!(counts.outside_code >= 1);
    assert!(counts.no_boundary >= 1);
}

#[test]
fn data_bytes_are_not_scanned_for_calls_or_prologues() {
    let data = Fixture::new(0x1000).finish();
    let (_view, _exports, _classes, index) = index(&data);
    assert!(
        index
            .starts()
            .iter()
            .all(|start| start.va.0 < BASE + 0x2000)
    );
}

#[test]
fn zero_fill_and_outside_code_targets_are_rejected() {
    let mut fixture = Fixture::new(0x800);
    fixture.code();
    fixture.export_header();
    fixture.classes();
    fixture.text(0x1100, &[0xe8, 0xfb, 0x07, 0x00, 0x00]);
    fixture.text(0x1110, &[0xe8, 0xeb, 0x0e, 0x00, 0x00]);
    let data = fixture.finish();
    let (_view, _exports, _classes, index) = index(&data);
    assert!(index.start(Va(BASE + 0x1100)).is_none());
    assert!(index.start(Va(BASE + 0x1110)).is_none());
    let counts = index.candidates();
    assert!(counts.no_file_byte >= 1);
    assert!(counts.outside_code >= 1);
}

#[test]
fn published_method_table_partial_state_is_preserved() {
    let data = Fixture::new(0x1000).finish();
    let (_view, _exports, _classes, index) = index(&data);
    assert!(index.start(Va(BASE + 0x1060)).is_some());
    assert_eq!(index.state().published_methods.partial, 1);
    assert_eq!(index.state().published_methods.complete, 1);
}

#[test]
fn invalid_export_table_state_is_preserved() {
    let mut data = Fixture::new(0x1000).finish();
    put_u32(&mut data, OPTIONAL + 100, 0x10);
    let (view, mut budget) = parse(&data);
    let exports = ExportTable::parse(&view, &mut budget).unwrap();
    let classes = ClassIndex::discover(&view, &mut budget).unwrap();
    let index = CodeIndex::build(&view, &exports, &classes, &mut budget).unwrap();
    assert_eq!(index.state().export_state, TableState::Invalid);
    assert!(
        index
            .state()
            .export_issues
            .iter()
            .any(|(issue, _)| *issue == TableIssue::Directory)
    );
    assert!(index.exports().is_empty());
}

#[test]
fn truncated_executable_section_is_reported_without_panicking() {
    let mut data = Fixture::new(0x1000).finish();
    data.truncate(0x1200);
    let (view, mut budget) = parse(&data);
    let exports = ExportTable::parse(&view, &mut budget).unwrap();
    let classes = ClassIndex::discover(&view, &mut budget).unwrap();
    let index = CodeIndex::build(&view, &exports, &classes, &mut budget).unwrap();
    assert_eq!(index.state().scan.truncated_sections, 1);
    assert!(index.state().scan.sections >= 1);
}

#[test]
fn ordered_queries_return_previous_and_next_starts() {
    let data = Fixture::new(0x1000).finish();
    let (_view, _exports, _classes, index) = index(&data);
    let starts = index.starts();
    assert!(starts.windows(2).all(|pair| pair[0].va < pair[1].va));
    let va = Va(BASE + 0x1038);
    assert_eq!(index.previous_start(va).unwrap().va, Va(BASE + 0x1030));
    assert_eq!(index.next_start(va).unwrap().va, Va(BASE + 0x1040));
    assert!(index.start(Va(BASE + 0x1038)).is_none());
}

#[test]
fn boundary_checks_alignment_file_bytes_and_patterns() {
    let data = Fixture::new(0x1000).finish();
    let (view, mut budget) = parse(&data);
    assert!(boundary(&view, Va(BASE + 0x1030), &mut budget).unwrap());
    assert!(!boundary(&view, Va(BASE + 0x1041), &mut budget).unwrap());
    assert!(!boundary(&view, Va(BASE + 0x10b0), &mut budget).unwrap());
    assert!(!boundary(&view, Va(BASE + 0x5000), &mut budget).unwrap());
}

#[test]
fn adversarial_mutations_do_not_panic() {
    let source = Fixture::new(0x1000).finish();
    let mut state = 0x9e37_79b9u32;
    for _ in 0..200 {
        let mut data = source.clone();
        for _ in 0..4 {
            state ^= state << 13;
            state ^= state >> 17;
            state ^= state << 5;
            let offset = HEADERS + (state as usize % (data.len() - HEADERS));
            data[offset] = state as u8;
        }
        let mut budget = Budget::default();
        if let Ok(view) = PeView::parse(&data, &mut budget)
            && let Ok(exports) = ExportTable::parse(&view, &mut budget)
            && let Ok(classes) = ClassIndex::discover(&view, &mut budget)
        {
            let _ = CodeIndex::build(&view, &exports, &classes, &mut budget);
        }
    }
}

#[test]
fn budget_exhaustion_is_reported() {
    let data = Fixture::new(0x1000).finish();
    let (view, _) = parse(&data);
    let mut probe = Budget::default();
    let _ = ExportTable::parse(&view, &mut probe).unwrap();
    let _ = ClassIndex::discover(&view, &mut probe).unwrap();
    let used = probe.used().work;

    let mut budget = Budget::new(Limits {
        work: used + 1,
        memory_bytes: u64::MAX,
        ..Limits::default()
    });
    let exports = ExportTable::parse(&view, &mut budget).unwrap();
    let classes = ClassIndex::discover(&view, &mut budget).unwrap();
    assert!(CodeIndex::build(&view, &exports, &classes, &mut budget).is_err());
}
