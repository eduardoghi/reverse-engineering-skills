#![forbid(unsafe_code)]

//! Jump tables recovered with `include_jump_tables`, on synthetic images.

use bpl_xref::cfg::{
    BasicBlock, BuildKind, CfgBudget, CfgLimits, CfgResource, DataKind, DataRange, EDGE_TABLE_CASE,
    Edge, FlowMetrics, FlowOptions, FlowStatus, JumpTable, PartialReason, UnresolvedEdge,
    UnresolvedReason,
};
use bpl_xref::x86::Register;
use bpl_xref::{Budget, ClassIndex, CodeIndex, ExportTable, ImportTable, PeView, Va};

#[path = "support/table_images.rs"]
mod table_images;
use table_images::*;

#[derive(Debug)]
struct Out {
    status: FlowStatus,
    limit: Option<CfgResource>,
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
        limit: lease.first_limit(),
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
            chain_rva: 0x1000,
            selector: Register::EAX,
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
    // The chain starts at the comparison, after the adjustment, and the
    // selector is the compared register, not the copy that indexes the table.
    assert_eq!(
        (flow.jump_tables[0].chain_rva, flow.jump_tables[0].selector),
        (0x1003, Register::EAX)
    );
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
    // The selector is the narrow register that the comparison bounds.
    assert_eq!(
        (flow.jump_tables[0].chain_rva, flow.jump_tables[0].selector),
        (0x1000, Register::CL)
    );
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
    assert_eq!(
        (flow.jump_tables[0].chain_rva, flow.jump_tables[0].selector),
        (0x1000, Register::EAX)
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
    assert_eq!(flow.limit, Some(CfgResource::TableEntries));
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
    assert_eq!(flow.limit, None);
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
fn a_table_that_crosses_one_of_another_base_is_rejected() {
    // Three sites, each with the first entry of its table and how many it has.
    let kept = |tables: [(u32, u8); 3]| {
        let mut text = Text::new();
        text.short(0x1000, 0x74, 0x1020);
        text.short(0x1002, 0x78, 0x1040);
        for (at, (table, entries)) in [0x1004, 0x1020, 0x1040].into_iter().zip(tables) {
            text.at(at, &[0x83, 0xf8, entries - 1]);
            text.short(at + 3, 0x77, 0x1058);
            text.table_jump(at + 5, 0x85, table);
        }
        text.at(0x1058, &[0xc3]);
        text.table(0x1060, &[0x1080; 8]);
        text.at(0x1080, &[0xc3]);
        let flow = build(&image(&text, None), true);
        let sites: Vec<u32> = flow
            .jump_tables
            .iter()
            .map(|table| table.site_rva)
            .collect();
        let rejected = vec![UnresolvedReason::JumpTableOverlap; 3 - sites.len()];
        assert_eq!(flow.reasons(), rejected, "{flow:?}");
        sites
    };
    // The last table is inside the longer of the two that share a base, and
    // past the shorter one.
    assert_eq!(kept([(0x1060, 2), (0x1060, 8), (0x1070, 2)]), [0x1009]);
    // The first table reaches both of the two that share a base.
    assert_eq!(kept([(0x1060, 4), (0x1068, 4), (0x1068, 6)]), []);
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
    // The state that comes back ends the search.
    assert_eq!(flow.metrics.recovery_rounds, 3);
}

/// The last instruction of the section takes bytes after its end, which no span has.
#[test]
fn an_instruction_past_the_end_of_the_section_is_under_no_limit() {
    let end = TEXT_RAW as u32 - 0x10;
    let mut text = Text::new();
    // test eax, eax; je <the last byte>; ret
    text.at(TEXT_RVA, &[0x85, 0xc0, 0x0f, 0x84]);
    text.at(TEXT_RVA + 4, &(end - 1 - 8).to_le_bytes());
    text.at(TEXT_RVA + 8, &[0xc3]);
    text.at(TEXT_RVA + end - 1, &[0xb8; 0x10]);
    let mut data = image(&text, None);
    put32(&mut data, OPTIONAL + 96 + 16 * 8 + 8, end);
    let flow = build(&data, true);
    assert_eq!(flow.reasons(), vec![UnresolvedReason::InvalidInstruction]);
    assert_eq!(flow.limit, None);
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
    assert_eq!(flow.limit, Some(CfgResource::Span));
    // `jmp` to below the start, which no span reaches.
    let mut text = Text::new();
    text.at(0x1000, &[0xc3]);
    text.at(0x1010, &[0xeb, 0xee]);
    let below = build_with(&image(&text, None), 0x1010, options, None);
    assert_eq!(below.reasons(), vec![UnresolvedReason::OutsideSpan]);
    assert_eq!(below.limit, None);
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
    let whole = chain(limit - 3);
    assert_eq!((whole.jump_tables.len(), whole.limit), (1, None));
    let cut = chain(limit - 2);
    assert_eq!(cut.reasons(), vec![UnresolvedReason::JumpTableNoBound]);
    assert_eq!(cut.limit, Some(CfgResource::BoundSearch));
    // `count` instructions from the entry, none of which bounds the jump that ends them.
    let bare = |count: u32, last: &[u8]| {
        let mut text = Text::new();
        for at in 0..count {
            text.at(0x1000 + at, &[0x90]);
        }
        text.at(0x1000 + count - last.len() as u32, last);
        let jump = 0x1000 + count;
        text.table_jump(jump, 0x85, jump + 7);
        text.table(jump + 7, &[0x1080, 0x1081]);
        text.at(0x1080, &[0xc3; 2]);
        let flow = build(&image(&text, None), true);
        (flow.unresolved[0].reason, flow.unresolved[0].limit)
    };
    let without = UnresolvedReason::JumpTableNoBound;
    assert_eq!(bare(limit - 1, &[]), (without, None), "nothing above");
    assert_eq!(bare(limit, &[]), (without, Some(CfgResource::BoundSearch)));
    // add eax, edx, which ends the search before the limit
    assert_eq!(bare(limit + 8, &[0x01, 0xd0]), (without, None));
}

/// A mask bounds the jump only when the entry is in reach of the search above it.
#[test]
fn a_mask_too_far_from_the_entry_tells_the_limit() {
    let masked = |nops: u32| {
        let mut text = Text::new();
        for at in 0..nops {
            text.at(0x1000 + at, &[0x90]);
        }
        text.at(0x1000 + nops, &[0x83, 0xe0, 0x01]); // and eax, 1
        let jump = 0x1003 + nops;
        text.table_jump(jump, 0x85, jump + 7);
        text.table(jump + 7, &[0x1080, 0x1081]);
        text.at(0x1080, &[0xc3; 2]);
        build(&image(&text, None), true)
    };
    let limit = bpl_xref::cfg::MAX_BOUND_CHAIN;
    assert_eq!(masked(limit - 2).jump_tables.len(), 1);
    let edge = masked(limit - 1).unresolved[0];
    assert_eq!(edge.reason, UnresolvedReason::JumpTableAmbiguousBound);
    assert_eq!(edge.limit, Some(CfgResource::BoundSearch));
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
