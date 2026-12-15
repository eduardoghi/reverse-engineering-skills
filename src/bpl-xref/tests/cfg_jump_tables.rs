#![forbid(unsafe_code)]

//! Jump tables recovered with `include_jump_tables`, on synthetic images.

use bpl_xref::cfg::{
    BasicBlock, BuildKind, CfgBudget, CfgLimits, CfgResource, DataKind, DataRange, EDGE_TABLE_CASE,
    Edge, FlowMetrics, FlowOptions, FlowStatus, JumpTable, PartialReason, UnresolvedEdge,
    UnresolvedReason,
};
use bpl_xref::{Budget, ClassIndex, CodeIndex, ExportTable, ImportTable, PeView, Va};

const BASE: u32 = 0x40_0000;
const TEXT_RVA: u32 = 0x1000;
const TEXT_RAW: usize = 0x1000;
const RELOC_RVA: u32 = 0x3000;
const RELOC_RAW: usize = 0x200;
const HEADERS: usize = 0x400;
const OPTIONAL: usize = 0x98;

fn put16(data: &mut [u8], offset: usize, value: u16) {
    data[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
}

fn put32(data: &mut [u8], offset: usize, value: u32) {
    data[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

/// Code assembled at increasing RVAs of `.text`.
struct Text {
    bytes: Vec<u8>,
}

impl Text {
    fn new() -> Self {
        Self {
            bytes: vec![0xcc; TEXT_RAW],
        }
    }

    fn at(&mut self, rva: u32, bytes: &[u8]) {
        let offset = (rva - TEXT_RVA) as usize;
        self.bytes[offset..offset + bytes.len()].copy_from_slice(bytes);
    }

    fn dword(&mut self, rva: u32, value: u32) {
        self.at(rva, &value.to_le_bytes());
    }

    /// `jcc rel8` or `jmp rel8` from `rva` to `target`.
    fn short(&mut self, rva: u32, opcode: u8, target: u32) {
        let delta = i64::from(target) - i64::from(rva + 2);
        self.at(rva, &[opcode, i8::try_from(delta).unwrap() as u8]);
    }

    /// `jmp [index*4+table]`, 7 bytes. `sib` selects the index register
    /// (0x85 for eax, 0x8d for ecx).
    fn table_jump(&mut self, rva: u32, sib: u8, table: u32) {
        let mut bytes = vec![0xff, 0x24, sib];
        bytes.extend_from_slice(&(BASE + table).to_le_bytes());
        self.at(rva, &bytes);
    }

    fn table(&mut self, rva: u32, targets: &[u32]) {
        for (position, &target) in targets.iter().enumerate() {
            self.dword(rva + 4 * position as u32, BASE + target);
        }
    }
}

/// A PE with `.text` and, when `relocations` is given, a `.reloc` section
/// with one HIGHLOW entry per listed RVA.
fn image(text: &Text, relocations: Option<&[u32]>) -> Vec<u8> {
    let sections = if relocations.is_some() { 2 } else { 1 };
    let mut data = vec![0u8; HEADERS + TEXT_RAW + RELOC_RAW];
    data[..2].copy_from_slice(b"MZ");
    put32(&mut data, 0x3c, 0x80);
    data[0x80..0x84].copy_from_slice(b"PE\0\0");
    put16(&mut data, 0x84, 0x14c);
    put16(&mut data, 0x86, sections);
    let table = OPTIONAL + 96 + 16 * 8;
    put16(&mut data, 0x94, (table - OPTIONAL) as u16);
    put16(&mut data, OPTIONAL, 0x10b);
    put32(&mut data, OPTIONAL + 28, BASE);
    put32(&mut data, OPTIONAL + 32, 0x1000);
    put32(&mut data, OPTIONAL + 36, 0x200);
    put32(&mut data, OPTIONAL + 56, 0x4000);
    put32(&mut data, OPTIONAL + 60, HEADERS as u32);
    put32(&mut data, OPTIONAL + 92, 16);
    data[table..table + 5].copy_from_slice(b".text");
    put32(&mut data, table + 8, TEXT_RAW as u32);
    put32(&mut data, table + 12, TEXT_RVA);
    put32(&mut data, table + 16, TEXT_RAW as u32);
    put32(&mut data, table + 20, HEADERS as u32);
    put32(&mut data, table + 36, 0x6000_0020);
    data[HEADERS..HEADERS + TEXT_RAW].copy_from_slice(&text.bytes);
    if let Some(relocations) = relocations {
        let header = table + 40;
        data[header..header + 6].copy_from_slice(b".reloc");
        put32(&mut data, header + 8, RELOC_RAW as u32);
        put32(&mut data, header + 12, RELOC_RVA);
        put32(&mut data, header + 16, RELOC_RAW as u32);
        put32(&mut data, header + 20, (HEADERS + TEXT_RAW) as u32);
        put32(&mut data, header + 36, 0x4200_0040);
        // One block per page, each entry `3 << 12 | offset`, padded to 4.
        let mut directory = Vec::new();
        let mut pages: Vec<u32> = relocations.iter().map(|rva| rva & !0xfff).collect();
        pages.dedup();
        for page in pages {
            let mut words: Vec<u16> = relocations
                .iter()
                .filter(|rva| *rva & !0xfff == page)
                .map(|rva| 0x3000 | (rva & 0xfff) as u16)
                .collect();
            if words.len() % 2 == 1 {
                words.push(0);
            }
            directory.extend_from_slice(&page.to_le_bytes());
            directory.extend_from_slice(&(8 + 2 * words.len() as u32).to_le_bytes());
            for word in words {
                directory.extend_from_slice(&word.to_le_bytes());
            }
        }
        let offset = HEADERS + TEXT_RAW;
        data[offset..offset + directory.len()].copy_from_slice(&directory);
        put32(&mut data, OPTIONAL + 96 + 5 * 8, RELOC_RVA);
        put32(&mut data, OPTIONAL + 96 + 5 * 8 + 4, directory.len() as u32);
    }
    data
}

#[derive(Debug)]
struct Out {
    status: FlowStatus,
    blocks: Vec<BasicBlock>,
    edges: Vec<Edge>,
    unresolved: Vec<UnresolvedEdge>,
    jump_tables: Vec<JumpTable>,
    data_ranges: Vec<DataRange>,
    metrics: FlowMetrics,
}

impl Out {
    fn block_starts(&self) -> Vec<u32> {
        self.blocks.iter().map(|block| block.start_rva).collect()
    }

    fn case_targets(&self, site: u32) -> Vec<u32> {
        let block = self
            .blocks
            .iter()
            .find(|block| block.start_rva <= site && site < block.start_rva + u32::from(block.len))
            .expect("site in a block");
        let first = block.edge_first as usize;
        let mut targets: Vec<u32> = self.edges[first..first + usize::from(block.edge_count)]
            .iter()
            .filter(|edge| edge.kind == EDGE_TABLE_CASE)
            .map(|edge| edge.target_rva)
            .collect();
        targets.sort_unstable();
        targets
    }

    fn reasons(&self) -> Vec<UnresolvedReason> {
        self.unresolved.iter().map(|edge| edge.reason).collect()
    }

    /// No block intersects table data, and every table edge comes from a
    /// table site.
    fn check(&self) {
        for range in &self.data_ranges {
            let end = range.start_rva + range.len;
            for block in &self.blocks {
                let block_end = block.start_rva + u32::from(block.len);
                assert!(
                    !(block.start_rva < end && range.start_rva < block_end),
                    "block {:#x} overlaps {range:?}",
                    block.start_rva
                );
            }
        }
        for block in &self.blocks {
            let first = block.edge_first as usize;
            let edges = &self.edges[first..first + usize::from(block.edge_count)];
            if edges.iter().any(|edge| edge.kind == EDGE_TABLE_CASE) {
                let end = block.start_rva + u32::from(block.len);
                assert!(
                    self.jump_tables
                        .iter()
                        .any(|table| block.start_rva <= table.site_rva && table.site_rva < end),
                    "table edge without a table in block {:#x}",
                    block.start_rva
                );
            }
        }
    }
}

fn build_with(data: &[u8], start: u32, options: FlowOptions, limits: Option<CfgLimits>) -> Out {
    let mut parent = Budget::default();
    let view = PeView::parse(data, &mut parent).unwrap();
    let exports = ExportTable::parse(&view, &mut parent).unwrap();
    let imports = ImportTable::parse(&view, &mut parent).unwrap();
    let classes = ClassIndex::discover(&view, &mut parent).unwrap();
    let index = CodeIndex::build(&view, &exports, &imports, &classes, &mut parent).unwrap();
    let limits = limits.unwrap_or_else(|| CfgLimits::for_budget(&parent, TEXT_RAW as u64));
    let mut budget = CfgBudget::new(&mut parent, limits);
    let lease = budget
        .build_flow(
            &view,
            &index,
            &imports,
            Va(u64::from(BASE + start)),
            options,
            BuildKind::InitialDecode,
        )
        .unwrap();
    let out = Out {
        status: lease.status,
        blocks: lease.blocks.clone(),
        edges: lease.edges.clone(),
        unresolved: lease.unresolved.clone(),
        jump_tables: lease.jump_tables.clone(),
        data_ranges: lease.data_ranges.clone(),
        metrics: lease.metrics,
    };
    assert_eq!(budget.temp_bytes(), 0, "temporary bytes leak");
    assert_eq!(budget.retained_bytes(), lease.live_bytes);
    drop(lease);
    assert_eq!(budget.retained_bytes(), 0);
    out
}

fn tables_on() -> FlowOptions {
    FlowOptions {
        include_jump_tables: true,
        ..FlowOptions::default()
    }
}

fn build(data: &[u8], tables: bool) -> Out {
    let options = if tables {
        tables_on()
    } else {
        FlowOptions::default()
    };
    let out = build_with(data, TEXT_RVA, options, None);
    out.check();
    out
}

/// `cmp eax, imm8; ja default; jmp [eax*4+T]` with `T` right after the jump
/// and one `ret` per case after the table.
fn dense(compare: u8, jcc: u8, cases: u32) -> (Text, u32) {
    let mut text = Text::new();
    text.at(0x1000, &[0x83, 0xf8, compare]);
    text.short(0x1003, jcc, 0x1078);
    text.table_jump(0x1005, 0x85, 0x100c);
    let bodies: Vec<u32> = (0..cases).map(|case| 0x1080 + case).collect();
    text.table(0x100c, &bodies);
    for &body in &bodies {
        text.at(body, &[0xc3]);
    }
    text.at(0x1078, &[0xc3]);
    (text, 0x1005)
}

#[test]
fn dense_table_with_ja_bound_adds_one_edge_per_distinct_target() {
    let (text, site) = dense(3, 0x77, 4);
    let data = image(&text, None);
    let flow = build(&data, true);
    assert_eq!(flow.status, FlowStatus::Complete, "{flow:?}");
    assert_eq!(
        flow.jump_tables,
        vec![JumpTable {
            site_rva: site,
            table_rva: 0x100c,
            index_table_rva: 0,
            bound: 4,
            entries: 4,
            default_rva: 0x1078,
        }]
    );
    assert_eq!(
        flow.case_targets(site),
        vec![0x1080, 0x1081, 0x1082, 0x1083]
    );
    assert_eq!(
        flow.data_ranges,
        vec![DataRange {
            start_rva: 0x100c,
            len: 16,
            kind: DataKind::AddressTable,
        }]
    );
    assert!(flow.unresolved.is_empty());
    assert_eq!(flow.metrics.table_sites, 1);
    assert_eq!(flow.metrics.jump_tables, 1);
    assert!(flow.metrics.recovery_rounds >= 2);
}

#[test]
fn options_off_keeps_the_indirect_branch_and_counts_the_site() {
    let (text, site) = dense(3, 0x77, 4);
    let data = image(&text, None);
    let flow = build(&data, false);
    assert_eq!(flow.status, FlowStatus::Complete);
    assert!(flow.jump_tables.is_empty() && flow.data_ranges.is_empty());
    assert_eq!(flow.reasons(), vec![UnresolvedReason::IndirectBranch]);
    assert!(!flow.block_starts().contains(&0x1080));
    assert_eq!(flow.metrics.table_sites, 1);
    assert_eq!(flow.metrics.recovery_rounds, 0);
    assert!(flow.case_targets(site).is_empty());
}

#[test]
fn repeated_entries_share_one_edge() {
    let mut text = Text::new();
    text.at(0x1000, &[0x83, 0xf8, 0x03]);
    text.short(0x1003, 0x77, 0x1078);
    text.table_jump(0x1005, 0x85, 0x100c);
    text.table(0x100c, &[0x1080, 0x1078, 0x1080, 0x1081]);
    text.at(0x1080, &[0xc3, 0xc3]);
    text.at(0x1078, &[0xc3]);
    let data = image(&text, None);
    let flow = build(&data, true);
    assert_eq!(flow.status, FlowStatus::Complete);
    assert_eq!(flow.case_targets(0x1005), vec![0x1078, 0x1080, 0x1081]);
}

#[test]
fn jae_bound_counts_the_immediate() {
    let (text, _) = dense(4, 0x73, 4);
    let data = image(&text, None);
    let flow = build(&data, true);
    assert_eq!(flow.status, FlowStatus::Complete, "{flow:?}");
    assert_eq!(flow.jump_tables[0].bound, 4);
}

#[test]
fn signed_bound_is_ambiguous() {
    let (text, _) = dense(3, 0x7f, 4);
    let data = image(&text, None);
    let flow = build(&data, true);
    assert_eq!(
        flow.reasons(),
        vec![UnresolvedReason::JumpTableAmbiguousBound]
    );
    assert_eq!(
        flow.status,
        FlowStatus::Partial(PartialReason::UnresolvedTarget)
    );
    assert!(flow.jump_tables.is_empty() && flow.data_ranges.is_empty());
}

#[test]
fn flag_write_between_compare_and_branch_is_ambiguous() {
    let mut text = Text::new();
    text.at(0x1000, &[0x83, 0xf8, 0x03, 0x83, 0xc1, 0x01]);
    text.short(0x1006, 0x77, 0x1078);
    text.table_jump(0x1008, 0x85, 0x100f);
    text.table(0x100f, &[0x1080, 0x1081, 0x1082, 0x1083]);
    text.at(0x1080, &[0xc3; 4]);
    text.at(0x1078, &[0xc3]);
    let data = image(&text, None);
    let flow = build(&data, true);
    assert_eq!(
        flow.reasons(),
        vec![UnresolvedReason::JumpTableAmbiguousBound]
    );
}

#[test]
fn selector_changed_after_the_branch_is_ambiguous() {
    let mut text = Text::new();
    text.at(0x1000, &[0x83, 0xf8, 0x03]);
    text.short(0x1003, 0x77, 0x1078);
    text.at(0x1005, &[0x83, 0xc0, 0x01]);
    text.table_jump(0x1008, 0x85, 0x100f);
    text.table(0x100f, &[0x1080, 0x1081, 0x1082, 0x1083]);
    text.at(0x1080, &[0xc3; 4]);
    text.at(0x1078, &[0xc3]);
    let data = image(&text, None);
    let flow = build(&data, true);
    assert_eq!(
        flow.reasons(),
        vec![UnresolvedReason::JumpTableAmbiguousBound]
    );
}

#[test]
fn copied_selector_and_preceding_adjustment_keep_the_bound() {
    // sub eax, 5; cmp eax, 3; ja; mov ecx, eax; jmp [ecx*4+T]
    let mut text = Text::new();
    text.at(0x1000, &[0x83, 0xe8, 0x05, 0x83, 0xf8, 0x03]);
    text.short(0x1006, 0x77, 0x1078);
    text.at(0x1008, &[0x89, 0xc1]);
    text.table_jump(0x100a, 0x8d, 0x1011);
    text.table(0x1011, &[0x1080, 0x1081, 0x1082, 0x1083]);
    text.at(0x1080, &[0xc3; 4]);
    text.at(0x1078, &[0xc3]);
    let data = image(&text, None);
    let flow = build(&data, true);
    assert_eq!(flow.status, FlowStatus::Complete, "{flow:?}");
    assert_eq!(flow.jump_tables[0].entries, 4);
}

#[test]
fn branch_into_the_chain_breaks_dominance() {
    // jz to the jump itself skips the bound check.
    let mut text = Text::new();
    text.short(0x1000, 0x74, 0x1007);
    text.at(0x1002, &[0x83, 0xf8, 0x03]);
    text.short(0x1005, 0x77, 0x1078);
    text.table_jump(0x1007, 0x85, 0x100e);
    text.table(0x100e, &[0x1080, 0x1081, 0x1082, 0x1083]);
    text.at(0x1080, &[0xc3; 4]);
    text.at(0x1078, &[0xc3]);
    let data = image(&text, None);
    let flow = build(&data, true);
    assert_eq!(
        flow.reasons(),
        vec![UnresolvedReason::JumpTableAmbiguousBound]
    );
}

#[test]
fn narrow_compare_without_widening_is_rejected() {
    // cmp al, 3 bounds only al.
    let mut text = Text::new();
    text.at(0x1000, &[0x3c, 0x03]);
    text.short(0x1002, 0x77, 0x1078);
    text.table_jump(0x1004, 0x85, 0x100b);
    text.table(0x100b, &[0x1080, 0x1081, 0x1082, 0x1083]);
    text.at(0x1080, &[0xc3; 4]);
    text.at(0x1078, &[0xc3]);
    let data = image(&text, None);
    let flow = build(&data, true);
    assert_eq!(
        flow.reasons(),
        vec![UnresolvedReason::JumpTableAmbiguousBound]
    );
}

#[test]
fn narrow_compare_widened_after_the_branch_is_bounded() {
    // cmp cl, 3; ja; mov al, 1 (other half); movzx eax, cl is not the case
    // here, the jump uses movzx ecx, cl.
    let mut text = Text::new();
    text.at(0x1000, &[0x80, 0xf9, 0x03]);
    text.short(0x1003, 0x77, 0x1078);
    text.at(0x1005, &[0xb5, 0x01, 0x0f, 0xb6, 0xc9]);
    text.table_jump(0x100a, 0x8d, 0x1011);
    text.table(0x1011, &[0x1080, 0x1081, 0x1082, 0x1083]);
    text.at(0x1080, &[0xc3; 4]);
    text.at(0x1078, &[0xc3]);
    let data = image(&text, None);
    let flow = build(&data, true);
    assert_eq!(flow.status, FlowStatus::Complete, "{flow:?}");
    assert_eq!(flow.jump_tables[0].bound, 4);
}

#[test]
fn two_level_table_reads_max_index_plus_one_entries() {
    // cmp eax, 5; ja; movzx eax, byte [eax+B]; jmp [eax*4+T]
    let mut text = Text::new();
    text.at(0x1000, &[0x83, 0xf8, 0x05]);
    text.short(0x1003, 0x77, 0x1078);
    let mut load = vec![0x0f, 0xb6, 0x80];
    load.extend_from_slice(&(BASE + 0x1013).to_le_bytes());
    text.at(0x1005, &load);
    text.table_jump(0x100c, 0x85, 0x101c);
    text.at(0x1013, &[0, 2, 1, 2, 0, 2]);
    text.table(0x101c, &[0x1080, 0x1081, 0x1082]);
    text.at(0x1080, &[0xc3; 3]);
    text.at(0x1078, &[0xc3]);
    let data = image(&text, None);
    let flow = build(&data, true);
    assert_eq!(flow.status, FlowStatus::Complete, "{flow:?}");
    let table = flow.jump_tables[0];
    assert_eq!(
        (table.bound, table.entries, table.index_table_rva),
        (6, 3, 0x1013)
    );
    assert_eq!(flow.case_targets(0x100c), vec![0x1080, 0x1081, 0x1082]);
    assert_eq!(
        flow.data_ranges,
        vec![
            DataRange {
                start_rva: 0x1013,
                len: 6,
                kind: DataKind::IndexTable,
            },
            DataRange {
                start_rva: 0x101c,
                len: 12,
                kind: DataKind::AddressTable,
            },
        ]
    );
}

#[test]
fn slot_no_index_byte_names_is_not_a_successor() {
    // Index bytes 1 and 2 only. Slot 0 belongs to the table extent but no
    // selector value reaches it.
    let mut text = Text::new();
    text.at(0x1000, &[0x83, 0xf8, 0x02]);
    text.short(0x1003, 0x77, 0x1078);
    let mut load = vec![0x0f, 0xb6, 0x80];
    load.extend_from_slice(&(BASE + 0x1013).to_le_bytes());
    text.at(0x1005, &load);
    text.table_jump(0x100c, 0x85, 0x1018);
    text.at(0x1013, &[1, 2, 1]);
    text.table(0x1018, &[0x1070, 0x1080, 0x1081]);
    text.at(0x1070, &[0xc3]);
    text.at(0x1078, &[0xc3]);
    text.at(0x1080, &[0xc3; 2]);
    let data = image(&text, None);
    let flow = build(&data, true);
    assert_eq!(flow.status, FlowStatus::Complete, "{flow:?}");
    assert_eq!(flow.jump_tables[0].entries, 3);
    assert_eq!(flow.case_targets(0x100c), vec![0x1080, 0x1081]);
    assert!(!flow.block_starts().contains(&0x1070));
}

#[test]
fn mask_bound_covers_a_power_of_two() {
    let mut text = Text::new();
    text.at(0x1000, &[0x83, 0xe0, 0x03]);
    text.table_jump(0x1003, 0x85, 0x100a);
    text.table(0x100a, &[0x1080, 0x1081, 0x1082, 0x1083]);
    text.at(0x1080, &[0xc3; 4]);
    let data = image(&text, None);
    let flow = build(&data, true);
    assert_eq!(flow.status, FlowStatus::Complete, "{flow:?}");
    assert_eq!(
        (flow.jump_tables[0].entries, flow.jump_tables[0].default_rva),
        (4, 0)
    );
}

#[test]
fn other_masks_are_ambiguous() {
    let mut text = Text::new();
    text.at(0x1000, &[0x83, 0xe0, 0x05]);
    text.table_jump(0x1003, 0x85, 0x100a);
    text.table(0x100a, &[0x1080, 0x1081, 0x1082, 0x1083, 0x1080, 0x1081]);
    text.at(0x1080, &[0xc3; 4]);
    let data = image(&text, None);
    let flow = build(&data, true);
    assert_eq!(
        flow.reasons(),
        vec![UnresolvedReason::JumpTableAmbiguousBound]
    );
}

#[test]
fn missing_bound_is_reported() {
    let mut text = Text::new();
    text.table_jump(0x1000, 0x85, 0x1007);
    text.table(0x1007, &[0x1080]);
    text.at(0x1080, &[0xc3]);
    let data = image(&text, None);
    let flow = build(&data, true);
    assert_eq!(flow.reasons(), vec![UnresolvedReason::JumpTableNoBound]);
}

#[test]
fn bound_above_the_limit_is_too_large() {
    let mut text = Text::new();
    text.at(0x1000, &[0x3d]);
    text.dword(0x1001, 0x2000);
    text.short(0x1005, 0x77, 0x1078);
    text.table_jump(0x1007, 0x85, 0x100e);
    text.at(0x1078, &[0xc3]);
    let data = image(&text, None);
    let flow = build(&data, true);
    assert_eq!(flow.reasons(), vec![UnresolvedReason::JumpTableTooLarge]);
}

#[test]
fn table_past_the_section_is_truncated() {
    let mut text = Text::new();
    text.at(0x1000, &[0x83, 0xf8, 0x7f]);
    text.short(0x1003, 0x77, 0x1078);
    text.table_jump(0x1005, 0x85, 0x1ff0);
    text.at(0x1078, &[0xc3]);
    let data = image(&text, None);
    let flow = build(&data, true);
    assert_eq!(flow.reasons(), vec![UnresolvedReason::JumpTableTruncated]);
}

#[test]
fn relocated_image_requires_relocated_entries() {
    let (text, _) = dense(3, 0x77, 4);
    // The displacement of the jump starts 3 bytes into it.
    let complete = [0x1008, 0x100c, 0x1010, 0x1014, 0x1018];
    let flow = build(&image(&text, Some(&complete)), true);
    assert_eq!(flow.status, FlowStatus::Complete, "{flow:?}");
    assert_eq!(flow.jump_tables.len(), 1);

    let missing_entry = [0x1008, 0x100c, 0x1010, 0x1018];
    let flow = build(&image(&text, Some(&missing_entry)), true);
    assert_eq!(flow.reasons(), vec![UnresolvedReason::JumpTableUnrelocated]);

    let missing_disp = [0x100c, 0x1010, 0x1014, 0x1018];
    let flow = build(&image(&text, Some(&missing_disp)), true);
    assert_eq!(flow.reasons(), vec![UnresolvedReason::JumpTableUnrelocated]);
}

#[test]
fn entry_inside_a_kept_instruction_rejects_the_table() {
    let mut text = Text::new();
    text.at(0x1000, &[0x83, 0xf8, 0x01]);
    text.short(0x1003, 0x77, 0x1078);
    text.table_jump(0x1005, 0x85, 0x100c);
    // The second entry points into the `cmp` of the entry.
    text.table(0x100c, &[0x1080, 0x1001]);
    text.at(0x1080, &[0xc3]);
    text.at(0x1078, &[0xc3]);
    let data = image(&text, None);
    let flow = build(&data, true);
    assert_eq!(
        flow.reasons(),
        vec![UnresolvedReason::JumpTableTargetInvalid]
    );
    assert!(flow.jump_tables.is_empty());
}

#[test]
fn entry_outside_code_rejects_the_table() {
    let mut text = Text::new();
    text.at(0x1000, &[0x83, 0xf8, 0x01]);
    text.short(0x1003, 0x77, 0x1078);
    text.table_jump(0x1005, 0x85, 0x100c);
    text.table(0x100c, &[0x1080, 0x9000]);
    text.at(0x1080, &[0xc3]);
    text.at(0x1078, &[0xc3]);
    let data = image(&text, None);
    let flow = build(&data, true);
    assert_eq!(
        flow.reasons(),
        vec![UnresolvedReason::JumpTableTargetInvalid]
    );
}

#[test]
fn table_over_an_instruction_the_site_depends_on_is_rejected() {
    // mov edx, imm32 at the entry. Its immediate is a valid entry, and the
    // one-entry table starts inside it. The site is reached only through
    // that instruction, so the table loses.
    let mut text = Text::new();
    text.at(0x1000, &[0xba]);
    text.dword(0x1001, BASE + 0x1080);
    text.at(0x1005, &[0x83, 0xf8, 0x00]);
    text.short(0x1008, 0x77, 0x1078);
    text.table_jump(0x100a, 0x85, 0x1001);
    text.at(0x1078, &[0xc3]);
    text.at(0x1080, &[0xc3]);
    let data = image(&text, None);
    let flow = build(&data, true);
    assert_eq!(flow.reasons(), vec![UnresolvedReason::JumpTableOverlap]);
    assert_eq!(
        flow.status,
        FlowStatus::Partial(PartialReason::StructuralConflict)
    );
    assert!(flow.block_starts().contains(&0x1000));
}

#[test]
fn branch_into_table_data_loses_to_the_table() {
    // A branch decodes bytes inside the table. The site stays reachable
    // without that instruction, so the instruction is rejected.
    let mut text = Text::new();
    text.short(0x1000, 0x74, 0x1010);
    text.at(0x1002, &[0x83, 0xf8, 0x03]);
    text.short(0x1005, 0x77, 0x1078);
    text.table_jump(0x1007, 0x85, 0x100e);
    text.table(0x100e, &[0x1080, 0x1081, 0x1082, 0x1083]);
    text.at(0x1080, &[0xc3; 4]);
    text.at(0x1078, &[0xc3]);
    let data = image(&text, None);
    let flow = build(&data, true);
    assert_eq!(flow.jump_tables.len(), 1, "{flow:?}");
    assert_eq!(
        flow.case_targets(0x1007),
        vec![0x1080, 0x1081, 0x1082, 0x1083]
    );
    assert!(
        flow.unresolved
            .iter()
            .any(|edge| edge.site_rva == 0x1000 && edge.target() == Some(0x1010))
    );
    assert!(!flow.block_starts().contains(&0x1010));
}

#[test]
fn shared_table_has_one_range_with_the_larger_extent() {
    // Two sites with the same table base and bounds 2 and 4.
    let mut text = Text::new();
    text.short(0x1000, 0x74, 0x1040);
    text.at(0x1002, &[0x83, 0xf8, 0x01]);
    text.short(0x1005, 0x77, 0x1078);
    text.table_jump(0x1007, 0x85, 0x1060);
    text.at(0x1040, &[0x83, 0xf8, 0x03]);
    text.short(0x1043, 0x77, 0x1078);
    text.table_jump(0x1045, 0x85, 0x1060);
    text.table(0x1060, &[0x1080, 0x1081, 0x1082, 0x1083]);
    text.at(0x1080, &[0xc3; 4]);
    text.at(0x1078, &[0xc3]);
    let data = image(&text, None);
    let flow = build(&data, true);
    assert_eq!(flow.status, FlowStatus::Complete, "{flow:?}");
    assert_eq!(flow.jump_tables.len(), 2);
    assert_eq!(
        flow.data_ranges,
        vec![DataRange {
            start_rva: 0x1060,
            len: 16,
            kind: DataKind::AddressTable,
        }]
    );
    assert_eq!(flow.case_targets(0x1007), vec![0x1080, 0x1081]);
}

#[test]
fn overlapping_tables_with_different_bases_reject_both() {
    let mut text = Text::new();
    text.short(0x1000, 0x74, 0x1040);
    text.at(0x1002, &[0x83, 0xf8, 0x03]);
    text.short(0x1005, 0x77, 0x1078);
    text.table_jump(0x1007, 0x85, 0x1060);
    text.at(0x1040, &[0x83, 0xf8, 0x03]);
    text.short(0x1043, 0x77, 0x1078);
    text.table_jump(0x1045, 0x85, 0x1064);
    text.table(0x1060, &[0x1080, 0x1081, 0x1082, 0x1083, 0x1080]);
    text.at(0x1080, &[0xc3; 4]);
    text.at(0x1078, &[0xc3]);
    let data = image(&text, None);
    let flow = build(&data, true);
    assert!(flow.jump_tables.is_empty(), "{flow:?}");
    assert_eq!(
        flow.reasons(),
        vec![
            UnresolvedReason::JumpTableOverlap,
            UnresolvedReason::JumpTableOverlap
        ]
    );
    assert_eq!(
        flow.status,
        FlowStatus::Partial(PartialReason::StructuralConflict)
    );
}

#[test]
fn oscillating_tables_are_left_unsettled() {
    // A mask table whose extent covers the start of a second table that is
    // reached only through the first one. Rejecting both removes the second
    // site, which brings the first table back.
    let mut text = Text::new();
    text.at(0x1000, &[0x83, 0xe0, 0x03]);
    text.table_jump(0x1003, 0x85, 0x1200);
    text.table(0x1200, &[0x1080, 0x1080, 0x1300, 0x1300]);
    text.at(0x1080, &[0x83, 0xf8, 0x01]);
    text.short(0x1083, 0x77, 0x1078);
    text.table_jump(0x1085, 0x85, 0x1208);
    text.table(0x1208, &[0x1300, 0x1301]);
    text.at(0x1078, &[0xc3]);
    text.at(0x1300, &[0xc3, 0xc3]);
    let data = image(&text, None);
    let flow = build(&data, true);
    assert_eq!(
        flow.status,
        FlowStatus::Partial(PartialReason::Resource(CfgResource::RecoveryRounds)),
        "{flow:?}"
    );
    assert!(flow.jump_tables.is_empty());
    assert!(
        flow.reasons()
            .contains(&UnresolvedReason::StructureUnsettled)
    );
}

#[test]
fn table_target_outside_the_span_is_unresolved() {
    let (text, _) = dense(3, 0x77, 4);
    let data = image(&text, None);
    let options = FlowOptions {
        max_span: 0x40,
        ..tables_on()
    };
    let flow = build_with(&data, TEXT_RVA, options, None);
    flow.check();
    assert_eq!(flow.jump_tables.len(), 1, "{flow:?}");
    let outside: Vec<u32> = flow
        .unresolved
        .iter()
        .filter(|edge| edge.site_rva == 0x1005 && edge.reason == UnresolvedReason::OutsideSpan)
        .filter_map(|edge| edge.target())
        .collect();
    assert_eq!(outside, vec![0x1080, 0x1081, 0x1082, 0x1083]);
    assert!(matches!(flow.status, FlowStatus::Partial(_)));
}

#[test]
fn every_work_quota_ends_with_a_coherent_flow_and_no_leak() {
    let (text, _) = dense(3, 0x77, 4);
    let data = image(&text, Some(&[0x1008, 0x100c, 0x1010, 0x1014, 0x1018]));
    let parent = Budget::default();
    let full = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    let complete = build_with(&data, TEXT_RVA, tables_on(), None);
    let mut outcomes = std::collections::BTreeSet::new();
    for flow_work in (0..20_000).step_by(97) {
        let limits = CfgLimits { flow_work, ..full };
        let flow = build_with(&data, TEXT_RVA, tables_on(), Some(limits));
        flow.check();
        if flow.status == FlowStatus::Complete {
            assert_eq!(flow.jump_tables, complete.jump_tables);
            assert_eq!(flow.edges, complete.edges);
        }
        outcomes.insert(format!("{:?}", flow.status));
    }
    assert!(outcomes.contains("Complete"));
    assert!(outcomes.len() > 1, "{outcomes:?}");
}

#[test]
fn every_temporary_quota_ends_with_a_coherent_flow_and_no_leak() {
    let mut text = Text::new();
    text.at(0x1000, &[0x83, 0xf8, 0x05]);
    text.short(0x1003, 0x77, 0x1078);
    let mut load = vec![0x0f, 0xb6, 0x80];
    load.extend_from_slice(&(BASE + 0x1013).to_le_bytes());
    text.at(0x1005, &load);
    text.table_jump(0x100c, 0x85, 0x101c);
    text.at(0x1013, &[0, 2, 1, 2, 0, 2]);
    text.table(0x101c, &[0x1080, 0x1081, 0x1082]);
    text.at(0x1080, &[0xc3; 3]);
    text.at(0x1078, &[0xc3]);
    let data = image(&text, None);
    let parent = Budget::default();
    let full = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    for temp in (0..12_000).step_by(61) {
        let limits = CfgLimits {
            temp_live_bytes: temp,
            ..full
        };
        let flow = build_with(&data, TEXT_RVA, tables_on(), Some(limits));
        flow.check();
    }
}

#[test]
fn kept_instruction_crossing_a_table_start_is_found_past_other_candidates() {
    // A five-byte jump at 0x1020 crosses the table start 0x1022. A second
    // branch decodes a candidate at 0x1021, between the two starts.
    let mut text = Text::new();
    text.at(0x1000, &[0x83, 0xf8, 0x03]);
    text.short(0x1003, 0x77, 0x1010);
    text.table_jump(0x1005, 0x85, 0x1022);
    text.short(0x1010, 0x74, 0x1020);
    text.short(0x1012, 0xeb, 0x1021);
    text.at(0x1020, &[0xe9, 0x90]);
    text.table(0x1022, &[0x1040, 0x1041, 0x1042, 0x1043]);
    text.at(0x1040, &[0xc3; 4]);
    let data = image(&text, None);
    let flow = build(&data, true);
    assert_eq!(flow.jump_tables.len(), 1, "{flow:?}");
    assert!(!flow.block_starts().contains(&0x1020));
}

#[test]
fn index_table_at_the_start_of_another_address_table_rejects_both() {
    // Site A has a direct table at 0x1100. Site B reads its index bytes from
    // the same 0x1100 and its addresses from 0x1400.
    let mut text = Text::new();
    text.short(0x1000, 0x74, 0x1040);
    text.at(0x1002, &[0x83, 0xf8, 0x03]);
    text.short(0x1005, 0x77, 0x1078);
    text.table_jump(0x1007, 0x85, 0x1100);
    text.at(0x1040, &[0x83, 0xf9, 0x03]);
    text.short(0x1043, 0x77, 0x1078);
    let mut load = vec![0x0f, 0xb6, 0x91];
    load.extend_from_slice(&(BASE + 0x1100).to_le_bytes());
    text.at(0x1045, &load);
    text.table_jump(0x104c, 0x95, 0x1400);
    text.at(0x1078, &[0xc3]);
    text.table(0x1100, &[0x1200, 0x1201, 0x1202, 0x1203]);
    text.at(0x1200, &[0xc3; 4]);
    let entries: Vec<u32> = (0..0x41).map(|_| 0x1200).collect();
    text.table(0x1400, &entries);
    let data = image(&text, None);
    let flow = build(&data, true);
    assert!(flow.jump_tables.is_empty(), "{flow:?}");
    assert!(flow.data_ranges.is_empty());
    assert_eq!(
        flow.reasons(),
        vec![
            UnresolvedReason::JumpTableOverlap,
            UnresolvedReason::JumpTableOverlap
        ]
    );
}

#[test]
fn declared_relocation_size_past_the_file_is_not_reserved() {
    let (text, _) = dense(3, 0x77, 4);
    let mut data = image(&text, Some(&[0x1008, 0x100c, 0x1010, 0x1014, 0x1018]));
    put32(&mut data, OPTIONAL + 96 + 5 * 8 + 4, 0x4000_0000);
    let flow = build(&data, true);
    assert_eq!(flow.reasons(), vec![UnresolvedReason::JumpTableUnrelocated]);
    assert_eq!(
        flow.status,
        FlowStatus::Partial(PartialReason::UnresolvedTarget)
    );
}

#[test]
fn bound_chain_holds_at_most_max_bound_chain_instructions() {
    // cmp, ja, n nops and the jump.
    let chain = |nops: u32| {
        let mut text = Text::new();
        text.at(0x1000, &[0x83, 0xf8, 0x01]);
        let ja = 0x1003;
        let jump = ja + 2 + nops;
        text.short(ja, 0x77, 0x1078);
        for nop in 0..nops {
            text.at(ja + 2 + nop, &[0x90]);
        }
        text.table_jump(jump, 0x85, jump + 7);
        text.table(jump + 7, &[0x1080, 0x1081]);
        text.at(0x1078, &[0xc3]);
        text.at(0x1080, &[0xc3; 2]);
        build(&image(&text, None), true)
    };
    let limit = bpl_xref::cfg::MAX_BOUND_CHAIN;
    assert_eq!(chain(limit - 3).jump_tables.len(), 1);
    assert_eq!(
        chain(limit - 2).reasons(),
        vec![UnresolvedReason::JumpTableNoBound]
    );
}

#[test]
fn chain_stopped_without_bound_evidence_has_no_bound() {
    let reason = |prefix: &[u8]| {
        let mut text = Text::new();
        text.at(0x1000, prefix);
        let jump = 0x1000 + prefix.len() as u32;
        text.table_jump(jump, 0x85, jump + 7);
        text.table(jump + 7, &[0x1080, 0x1081]);
        text.at(0x1078, &[0xc3]);
        text.at(0x1080, &[0xc3; 2]);
        build(&image(&text, None), true).reasons()
    };
    let call = [0xe8, 0x73, 0x00, 0x00, 0x00];
    // call; movzx eax, byte [ebx+4]
    let mut loaded = call.to_vec();
    loaded.extend_from_slice(&[0x0f, 0xb6, 0x43, 0x04]);
    assert_eq!(reason(&loaded), vec![UnresolvedReason::JumpTableNoBound]);
    // add eax, edx
    assert_eq!(
        reason(&[0x01, 0xd0]),
        vec![UnresolvedReason::JumpTableNoBound]
    );
    // xor eax, eax; mov al, [esi+4]
    assert_eq!(
        reason(&[0x31, 0xc0, 0x8a, 0x46, 0x04]),
        vec![UnresolvedReason::JumpTableNoBound]
    );
}

#[test]
fn chain_stopped_after_bound_evidence_is_ambiguous() {
    let reason = |prefix: &[u8]| {
        let mut text = Text::new();
        text.at(0x1000, prefix);
        let jump = 0x1000 + prefix.len() as u32;
        text.table_jump(jump, 0x85, jump + 7);
        text.table(jump + 7, &[0x1080, 0x1081]);
        text.at(0x1078, &[0xc3]);
        text.at(0x1080, &[0xc3; 2]);
        build(&image(&text, None), true).reasons()
    };
    // cmp ebx, 3; call; movzx eax, byte [ebx+4]
    assert_eq!(
        reason(&[
            0x83, 0xfb, 0x03, 0xe8, 0x70, 0x00, 0x00, 0x00, 0x0f, 0xb6, 0x43, 0x04
        ]),
        vec![UnresolvedReason::JumpTableAmbiguousBound]
    );
    // test eax, eax; add eax, edx
    assert_eq!(
        reason(&[0x85, 0xc0, 0x01, 0xd0]),
        vec![UnresolvedReason::JumpTableAmbiguousBound]
    );
    // cmp eax, 0x20; jg +0; shr eax, 1
    assert_eq!(
        reason(&[0x83, 0xf8, 0x20, 0x7f, 0x00, 0xd1, 0xe8]),
        vec![UnresolvedReason::JumpTableAmbiguousBound]
    );
}
