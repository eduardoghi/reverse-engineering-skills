#![forbid(unsafe_code)]

use std::mem::size_of;

use bpl_xref::cfg::{
    BasicBlock, BuildKind, CallKind, CallRef, CfgBudget, CfgError, CfgLimits, CfgResource,
    EDGE_CONDITIONAL_FALSE, EDGE_CONDITIONAL_TRUE, EDGE_NEXT, EDGE_UNCONDITIONAL, Edge, FlowCache,
    FlowOptions, FlowStatus, PartialReason, UnresolvedEdge, UnresolvedReason,
};
use bpl_xref::code_index::StartEvidence;
use bpl_xref::{Budget, ClassIndex, CodeIndex, ExportTable, ImportTable, Limits, PeView, Rva, Va};

#[path = "support/held_addresses.rs"]
mod held_addresses;

const BASE: u64 = 0x400000;
const TEXT_RVA: u32 = 0x1000;
const DATA_RVA: u32 = 0x3000;
const TEXT_RAW: usize = 0x2000;
const DATA_RAW: usize = 0x1000;
const HEADERS: usize = 0x400;
const OPTIONAL: usize = 0x98;
const EXPORT_RVA: u32 = 0x3100;
const EAT_RVA: u32 = 0x3180;
const NAME_POINTERS_RVA: u32 = 0x31c0;
const NAME_ORDINALS_RVA: u32 = 0x31e0;
const NAMES_RVA: u32 = 0x3200;
const IMPORT_DIR_RVA: u32 = 0x3300;
const IMPORT_LOOKUP_RVA: u32 = 0x3340;
const IMPORT_MODULE_RVA: u32 = 0x3360;
const IMPORT_IAT_RVA: u32 = 0x1f00;
const IMPORT_HINT_RVA: u32 = 0x33c0;

fn put16(data: &mut [u8], offset: usize, value: u16) {
    data[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
}

fn put32(data: &mut [u8], offset: usize, value: u32) {
    data[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

struct Fixture {
    data: Vec<u8>,
}

impl Fixture {
    fn new(base: u64) -> Self {
        let data_raw = HEADERS + TEXT_RAW;
        let mut data = vec![0u8; data_raw + DATA_RAW];
        data[..2].copy_from_slice(b"MZ");
        put32(&mut data, 0x3c, 0x80);
        data[0x80..0x84].copy_from_slice(b"PE\0\0");
        put16(&mut data, 0x84, 0x14c);
        put16(&mut data, 0x86, 2);
        let table = OPTIONAL + 96 + 16 * 8;
        put16(&mut data, 0x94, (table - OPTIONAL) as u16);
        put16(&mut data, OPTIONAL, 0x10b);
        put32(&mut data, OPTIONAL + 28, base as u32);
        put32(&mut data, OPTIONAL + 32, 0x1000);
        put32(&mut data, OPTIONAL + 36, 0x200);
        put32(&mut data, OPTIONAL + 56, 0x4000);
        put32(&mut data, OPTIONAL + 60, HEADERS as u32);
        put32(&mut data, OPTIONAL + 92, 16);
        put32(&mut data, OPTIONAL + 96, EXPORT_RVA);
        put32(&mut data, OPTIONAL + 100, 0x40);
        put32(&mut data, OPTIONAL + 104, IMPORT_DIR_RVA);
        put32(&mut data, OPTIONAL + 108, 40);

        let text = table;
        data[text..text + 5].copy_from_slice(b".text");
        put32(&mut data, text + 8, TEXT_RAW as u32);
        put32(&mut data, text + 12, TEXT_RVA);
        put32(&mut data, text + 16, TEXT_RAW as u32);
        put32(&mut data, text + 20, HEADERS as u32);
        put32(&mut data, text + 36, 0x60000020);

        let data_header = table + 40;
        data[data_header..data_header + 5].copy_from_slice(b".data");
        put32(&mut data, data_header + 8, DATA_RAW as u32);
        put32(&mut data, data_header + 12, DATA_RVA);
        put32(&mut data, data_header + 16, DATA_RAW as u32);
        put32(&mut data, data_header + 20, data_raw as u32);
        put32(&mut data, data_header + 36, 0xc0000040);

        let _ = base;
        Self { data }
    }

    fn text_offset(&self, rva: u32) -> usize {
        assert!((TEXT_RVA..TEXT_RVA + TEXT_RAW as u32).contains(&rva));
        HEADERS + (rva - TEXT_RVA) as usize
    }

    fn data_offset(&self, rva: u32) -> usize {
        assert!((DATA_RVA..DATA_RVA + DATA_RAW as u32).contains(&rva));
        HEADERS + TEXT_RAW + (rva - DATA_RVA) as usize
    }

    fn text(&mut self, rva: u32, bytes: &[u8]) {
        let offset = self.text_offset(rva);
        self.data[offset..offset + bytes.len()].copy_from_slice(bytes);
    }

    fn data_bytes(&mut self, rva: u32, bytes: &[u8]) {
        let offset = self.data_offset(rva);
        self.data[offset..offset + bytes.len()].copy_from_slice(bytes);
    }

    fn u32_at(&mut self, rva: u32, value: u32) {
        let offset = self.data_offset(rva);
        put32(&mut self.data, offset, value);
    }

    fn export(&mut self, name: &str, target_rva: u32) {
        let header = self.data_offset(EXPORT_RVA);
        put32(&mut self.data, header + 16, 1);
        put32(&mut self.data, header + 20, 1);
        put32(&mut self.data, header + 24, 1);
        put32(&mut self.data, header + 28, EAT_RVA);
        put32(&mut self.data, header + 32, NAME_POINTERS_RVA);
        put32(&mut self.data, header + 36, NAME_ORDINALS_RVA);
        self.u32_at(EAT_RVA, target_rva);
        self.u32_at(NAME_POINTERS_RVA, NAMES_RVA);
        let ord = self.data_offset(NAME_ORDINALS_RVA);
        put16(&mut self.data, ord, 0);
        self.data_bytes(NAMES_RVA, name.as_bytes());
        self.data_bytes(NAMES_RVA + name.len() as u32, b"\0");
    }

    fn import(&mut self, name: &str) {
        self.u32_at(IMPORT_DIR_RVA, IMPORT_LOOKUP_RVA);
        self.u32_at(IMPORT_DIR_RVA + 12, IMPORT_MODULE_RVA);
        self.u32_at(IMPORT_DIR_RVA + 16, IMPORT_IAT_RVA);
        self.u32_at(IMPORT_LOOKUP_RVA, IMPORT_HINT_RVA);
        let offset = self.text_offset(IMPORT_IAT_RVA);
        put32(&mut self.data, offset, IMPORT_HINT_RVA);
        put32(&mut self.data, offset + 4, 0);
        self.data_bytes(IMPORT_MODULE_RVA, b"KERNEL32.dll\0");
        let hint = self.data_offset(IMPORT_HINT_RVA);
        put16(&mut self.data, hint, 0);
        self.data_bytes(IMPORT_HINT_RVA + 2, name.as_bytes());
        self.data_bytes(IMPORT_HINT_RVA + 2 + name.len() as u32, b"\0");
    }
}

fn parse_fixture(
    fixture: &Fixture,
) -> (
    PeView<'_>,
    ExportTable<'_>,
    ImportTable<'_>,
    ClassIndex,
    CodeIndex<'_>,
) {
    let mut budget = Budget::default();
    let view = PeView::parse(&fixture.data, &mut budget).unwrap();
    let exports = ExportTable::parse(&view, &mut budget).unwrap();
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    let classes = ClassIndex::discover(&view, &mut budget).unwrap();
    let index = CodeIndex::build(&view, &exports, &imports, &classes, &mut budget).unwrap();
    (view, exports, imports, classes, index)
}

fn image(text: &[u8]) -> Vec<u8> {
    let mut fixture = Fixture::new(BASE);
    fixture.text(TEXT_RVA, text);
    fixture.data
}

fn indexes(
    data: &[u8],
) -> (
    PeView<'_>,
    ExportTable<'_>,
    ImportTable<'_>,
    ClassIndex,
    CodeIndex<'_>,
) {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let exports = ExportTable::parse(&view, &mut budget).unwrap();
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    let classes = ClassIndex::discover(&view, &mut budget).unwrap();
    let index = CodeIndex::build(&view, &exports, &imports, &classes, &mut budget).unwrap();
    (view, exports, imports, classes, index)
}

#[derive(Clone, Debug, PartialEq)]
struct Snapshot {
    status: FlowStatus,
    blocks: Vec<BasicBlock>,
    edges: Vec<Edge>,
    calls: Vec<CallRef>,
    unresolved: Vec<UnresolvedEdge>,
    block_index: Vec<u32>,
    live_bytes: u64,
    metrics: bpl_xref::cfg::FlowMetrics,
}

impl Snapshot {
    fn from_flow(flow: &bpl_xref::cfg::Flow) -> Self {
        Self {
            status: flow.status,
            blocks: flow.blocks.clone(),
            edges: flow.edges.clone(),
            calls: flow.calls.clone(),
            unresolved: flow.unresolved.clone(),
            block_index: flow.block_starts().to_vec(),
            live_bytes: flow.live_bytes,
            metrics: flow.metrics,
        }
    }

    fn block_starts(&self) -> &[u32] {
        &self.block_index
    }

    fn block_at(&self, rva: Rva) -> Option<&BasicBlock> {
        let index = self.block_index.partition_point(|&start| start <= rva.0);
        let index = index.checked_sub(1)?;
        let block = &self.blocks[index];
        (rva.0 < block.start_rva + u32::from(block.len)).then_some(block)
    }
}

trait FlowView {
    fn blocks(&self) -> &[BasicBlock];
    fn edges(&self) -> &[Edge];
    fn calls(&self) -> &[CallRef];
    fn unresolved(&self) -> &[UnresolvedEdge];
    fn block_index(&self) -> &[u32];
    fn metrics(&self) -> bpl_xref::cfg::FlowMetrics;
    fn block_at(&self, rva: Rva) -> Option<&BasicBlock>;
    fn status(&self) -> FlowStatus;
}

impl FlowView for bpl_xref::cfg::Flow {
    fn blocks(&self) -> &[BasicBlock] {
        &self.blocks
    }
    fn edges(&self) -> &[Edge] {
        &self.edges
    }
    fn calls(&self) -> &[CallRef] {
        &self.calls
    }
    fn unresolved(&self) -> &[UnresolvedEdge] {
        &self.unresolved
    }
    fn block_index(&self) -> &[u32] {
        bpl_xref::cfg::Flow::block_starts(self)
    }
    fn metrics(&self) -> bpl_xref::cfg::FlowMetrics {
        self.metrics
    }
    fn block_at(&self, rva: Rva) -> Option<&BasicBlock> {
        bpl_xref::cfg::Flow::block_at(self, rva)
    }
    fn status(&self) -> FlowStatus {
        self.status
    }
}

impl FlowView for bpl_xref::cfg::FlowLease {
    fn blocks(&self) -> &[BasicBlock] {
        &self.blocks
    }
    fn edges(&self) -> &[Edge] {
        &self.edges
    }
    fn calls(&self) -> &[CallRef] {
        &self.calls
    }
    fn unresolved(&self) -> &[UnresolvedEdge] {
        &self.unresolved
    }
    fn block_index(&self) -> &[u32] {
        bpl_xref::cfg::Flow::block_starts(self)
    }
    fn metrics(&self) -> bpl_xref::cfg::FlowMetrics {
        self.metrics
    }
    fn block_at(&self, rva: Rva) -> Option<&BasicBlock> {
        bpl_xref::cfg::Flow::block_at(self, rva)
    }
    fn status(&self) -> FlowStatus {
        self.status
    }
}

impl FlowView for Snapshot {
    fn blocks(&self) -> &[BasicBlock] {
        &self.blocks
    }
    fn edges(&self) -> &[Edge] {
        &self.edges
    }
    fn calls(&self) -> &[CallRef] {
        &self.calls
    }
    fn unresolved(&self) -> &[UnresolvedEdge] {
        &self.unresolved
    }
    fn block_index(&self) -> &[u32] {
        &self.block_index
    }
    fn metrics(&self) -> bpl_xref::cfg::FlowMetrics {
        self.metrics
    }
    fn block_at(&self, rva: Rva) -> Option<&BasicBlock> {
        Snapshot::block_at(self, rva)
    }
    fn status(&self) -> FlowStatus {
        self.status
    }
}

fn build_owned(
    view: &PeView<'_>,
    index: &CodeIndex<'_>,
    imports: &ImportTable<'_>,
    start: u32,
) -> Snapshot {
    let mut parent = Budget::default();
    let limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let lease = budget
        .build_flow(
            view,
            index,
            imports,
            Va(BASE + u64::from(start)),
            FlowOptions::default(),
            bpl_xref::cfg::BuildKind::InitialDecode,
        )
        .unwrap();
    Snapshot::from_flow(&lease)
}

fn check_invariants(flow: &impl FlowView) {
    let starts = flow.block_index();
    assert_eq!(starts.len(), flow.blocks().len());
    assert!(starts.windows(2).all(|pair| pair[0] < pair[1]));
    let mut previous_end = None;
    for (index, block) in flow.blocks().iter().enumerate() {
        assert_eq!(starts[index], block.start_rva);
        assert!(block.len > 0);
        let end = block.start_rva + u32::from(block.len);
        if let Some(previous) = previous_end {
            assert!(
                block.start_rva >= previous,
                "blocks overlap at {:#x}",
                block.start_rva
            );
        }
        previous_end = Some(end);
        let first = block.edge_first as usize;
        let edge_end = first + usize::from(block.edge_count);
        assert!(edge_end <= flow.edges().len());
        for edge in &flow.edges()[first..edge_end] {
            assert!(
                flow.block_at(Rva(edge.target_rva))
                    .is_some_and(|target| target.start_rva == edge.target_rva),
                "edge target {:#x} must be exactly a block start",
                edge.target_rva
            );
        }
    }
    let mut reachable = std::collections::BTreeSet::new();
    let mut queue = std::collections::VecDeque::new();
    if let Some(first) = flow.blocks().first() {
        reachable.insert(first.start_rva);
        queue.push_back(first.start_rva);
    }
    while let Some(start) = queue.pop_front() {
        let block = flow.blocks().iter().find(|block| block.start_rva == start);
        let Some(block) = block else { continue };
        let first = block.edge_first as usize;
        let end = first + usize::from(block.edge_count);
        for edge in &flow.edges()[first..end] {
            if reachable.insert(edge.target_rva) {
                queue.push_back(edge.target_rva);
            }
        }
    }
    for block in flow.blocks() {
        assert!(
            reachable.contains(&block.start_rva),
            "block {:#x} must be reachable from the entry",
            block.start_rva
        );
    }
    let instruction_total: u32 = flow
        .blocks()
        .iter()
        .map(|block| u32::from(block.instruction_count))
        .sum();
    assert_eq!(flow.metrics().instructions, instruction_total);
    assert_eq!(
        flow.metrics().decoded_bytes,
        flow.blocks()
            .iter()
            .map(|block| u32::from(block.len))
            .sum::<u32>()
    );
    let in_blocks = |site: u32| {
        flow.blocks()
            .iter()
            .any(|block| site >= block.start_rva && site < block.start_rva + u32::from(block.len))
    };
    for call in flow.calls() {
        assert!(
            in_blocks(call.site_rva),
            "call site {:#x} must be in a block",
            call.site_rva
        );
    }
    for edge in flow.unresolved() {
        assert!(
            in_blocks(edge.site_rva),
            "unresolved site {:#x} must be in a block",
            edge.site_rva
        );
    }
}

/// Structural invariants plus checks against the real instruction stream.
///
/// Every block is re-decoded linearly with the public decoder. Blocks must end
/// on an instruction boundary with the recorded count, only the last
/// instruction of a block may transfer control, every reference must start at
/// a real instruction of the flow, and every required successor of a block
/// end must be an edge or an unresolved reference of that site. An
/// `InsideInstruction` target must lie strictly inside a kept instruction, a
/// `Deferred` target must not be a kept instruction, and a complete flow has no
/// reference that makes it partial.
fn check_snapshot(view: &PeView<'_>, flow: &impl FlowView) {
    use bpl_xref::x86::{Decoder, FlowControl, OperandKind};
    check_invariants(flow);
    let base = view.image_base().0;
    let mut decode_budget = Budget::default();
    let mut decoder = Decoder::new(view, &mut decode_budget).unwrap();
    let mut extents = std::collections::BTreeMap::new();
    for block in flow.blocks() {
        let end = block.start_rva + u32::from(block.len);
        let mut pc = block.start_rva;
        let mut count = 0u16;
        let mut last = None;
        while pc < end {
            let instruction = decoder
                .decode(Va(base + u64::from(pc)), &mut decode_budget)
                .unwrap_or_else(|error| {
                    panic!("block {:#x} decodes {error:?} at {pc:#x}", block.start_rva)
                });
            if let Some((_, previous)) = last {
                assert!(
                    matches!(
                        previous,
                        FlowControl::Next
                            | FlowControl::Call
                            | FlowControl::IndirectCall
                            | FlowControl::XbeginXabortXend
                    ),
                    "transfer before the end of block {:#x}",
                    block.start_rva
                );
            }
            extents.insert(pc, u32::from(instruction.len));
            last = Some((pc, instruction.flow));
            pc += u32::from(instruction.len);
            count += 1;
        }
        assert_eq!(
            pc, end,
            "block {:#x} ends inside an instruction",
            block.start_rva
        );
        assert_eq!(count, block.instruction_count);
        let (site, _) = last.unwrap();
        let instruction = decoder
            .decode(Va(base + u64::from(site)), &mut decode_budget)
            .unwrap();
        let next = site + u32::from(instruction.len);
        let target = instruction
            .operands()
            .iter()
            .find_map(|operand| match operand.kind {
                OperandKind::NearBranch { target, .. } => {
                    view.va_to_rva(Va(u64::from(target))).map(|rva| rva.0)
                }
                _ => None,
            });
        let first = block.edge_first as usize;
        let edges = &flow.edges()[first..first + usize::from(block.edge_count)];
        let covered = |required: u32| {
            edges.iter().any(|edge| edge.target_rva == required)
                || flow
                    .unresolved()
                    .iter()
                    .any(|edge| edge.site_rva == site && edge.target() == Some(required))
        };
        let has_issue = flow.unresolved().iter().any(|edge| edge.site_rva == site);
        match instruction.flow {
            FlowControl::ConditionalBranch => {
                assert!(covered(next), "fallthrough of {site:#x} is lost");
                if let Some(target) = target {
                    assert!(covered(target) || has_issue, "target of {site:#x} is lost");
                }
            }
            FlowControl::UnconditionalBranch => {
                if let Some(target) = target {
                    assert!(covered(target) || has_issue, "target of {site:#x} is lost");
                } else {
                    assert!(has_issue);
                }
            }
            FlowControl::Next
            | FlowControl::Call
            | FlowControl::IndirectCall
            | FlowControl::XbeginXabortXend => {
                assert!(covered(next), "fallthrough of {site:#x} is lost");
            }
            FlowControl::IndirectBranch => assert!(has_issue),
            FlowControl::Return | FlowControl::Interrupt | FlowControl::Exception => {
                assert!(edges.is_empty());
            }
        }
        for edge in edges {
            let expected = match edge.kind {
                EDGE_CONDITIONAL_FALSE | EDGE_NEXT => next,
                _ => target.expect("branch edge without a direct target"),
            };
            assert_eq!(
                edge.target_rva, expected,
                "edge of {site:#x} has a wrong target"
            );
        }
    }
    for call in flow.calls() {
        assert!(
            extents.contains_key(&call.site_rva),
            "call site {:#x} is not an instruction",
            call.site_rva
        );
    }
    let inside = |rva: u32| {
        extents
            .range(..rva)
            .next_back()
            .is_some_and(|(&start, &len)| rva < start + len)
    };
    for edge in flow.unresolved() {
        assert!(
            extents.contains_key(&edge.site_rva),
            "unresolved site {:#x} is not an instruction",
            edge.site_rva
        );
        match edge.reason {
            UnresolvedReason::InsideInstruction => {
                assert!(
                    inside(edge.target_rva),
                    "{edge:?} is not inside a kept instruction"
                );
            }
            UnresolvedReason::Deferred => {
                assert!(
                    !extents.contains_key(&edge.target_rva),
                    "{edge:?} was decoded"
                );
            }
            _ => {}
        }
        if flow.status() == FlowStatus::Complete {
            assert!(
                matches!(
                    edge.reason,
                    UnresolvedReason::TargetFunction
                        | UnresolvedReason::FarBranch
                        | UnresolvedReason::IndirectBranch
                ) || flow
                    .calls()
                    .iter()
                    .any(|call| call.site_rva == edge.site_rva),
                "complete flow keeps {edge:?}"
            );
        }
    }
}

#[test]
fn builds_conditional_blocks_and_edges() {
    let mut text = vec![0u8; 0x20];
    text[0..2].copy_from_slice(&[0x74, 0x03]);
    text[2] = 0x90;
    text[3] = 0xc3;
    text[5] = 0xc3;
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let flow = build_owned(&view, &index, &imports, TEXT_RVA);
    assert_eq!(flow.status, FlowStatus::Complete);
    assert_eq!(flow.block_starts(), &[0x1000, 0x1002, 0x1005]);
    assert!(
        flow.edges
            .iter()
            .any(|edge| edge.target_rva == 0x1005 && edge.kind == EDGE_CONDITIONAL_TRUE)
    );
    assert!(
        flow.edges
            .iter()
            .any(|edge| edge.target_rva == 0x1002 && edge.kind == EDGE_CONDITIONAL_FALSE)
    );
    assert!(flow.block_at(Rva(0x1003)).is_some());
    check_snapshot(&view, &flow);
}

#[test]
fn self_loop_is_a_complete_block_edge() {
    let data = image(&[0xeb, 0xfe, 0xc3]);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let flow = build_owned(&view, &index, &imports, TEXT_RVA);
    assert_eq!(flow.status, FlowStatus::Complete);
    assert_eq!(flow.blocks.len(), 1);
    assert_eq!(flow.edges[0].target_rva, 0x1000);
    assert_eq!(flow.edges[0].kind, EDGE_UNCONDITIONAL);
}

#[test]
fn overlap_example_is_deterministic_and_never_keeps_overlapping_blocks() {
    let text = [0x74, 0x03, 0xb8, 0x00, 0x00, 0xc3, 0x00, 0xc3];
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let first = build_owned(&view, &index, &imports, TEXT_RVA);
    let second = build_owned(&view, &index, &imports, TEXT_RVA);
    assert_eq!(first.block_starts(), second.block_starts());
    assert_eq!(first.edges, second.edges);
    assert_eq!(
        first.status,
        FlowStatus::Partial(PartialReason::StructuralConflict)
    );
    assert_eq!(first.block_starts(), &[0x1000, 0x1002]);
    assert!(
        first
            .unresolved
            .iter()
            .any(|edge| edge.reason == UnresolvedReason::InsideInstruction)
    );
    check_snapshot(&view, &first);
    check_snapshot(&view, &second);
}

#[test]
fn late_branch_target_splits_an_existing_block() {
    let mut text = vec![0u8; 0x20];
    text[0..2].copy_from_slice(&[0x74, 0x08]);
    text[2..7].copy_from_slice(&[0xb8, 1, 0, 0, 0]);
    text[7] = 0xc3;
    text[0x0a..0x0c].copy_from_slice(&[0xeb, 0xfb]);
    text[0x0c] = 0xc3;
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let flow = build_owned(&view, &index, &imports, TEXT_RVA);
    assert_eq!(flow.status, FlowStatus::Complete);
    assert_eq!(flow.block_starts(), &[0x1000, 0x1002, 0x1007, 0x100a]);
    check_snapshot(&view, &flow);
}

#[test]
fn repeated_calls_to_one_target_keep_distinct_sites() {
    let mut text = vec![0u8; 0x30];
    text[0..5].copy_from_slice(&[0xe8, 0x0b, 0, 0, 0]);
    text[5..10].copy_from_slice(&[0xe8, 0x06, 0, 0, 0]);
    text[0x0a] = 0xc3;
    text[0x10] = 0xc3;
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let flow = build_owned(&view, &index, &imports, TEXT_RVA);
    assert_eq!(flow.calls.len(), 2);
    assert_eq!(flow.calls[0].site_rva, 0x1000);
    assert_eq!(flow.calls[1].site_rva, 0x1005);
    assert!(flow.calls.iter().all(|call| call.target() == Some(0x1010)));
    assert!(flow.calls.iter().all(|call| call.kind == CallKind::Local));
    assert!(!flow.block_starts().contains(&0x1010));
    check_snapshot(&view, &flow);
}

#[test]
fn bytes_that_look_like_a_call_do_not_create_a_call() {
    let mut text = vec![0u8; 0x10];
    text[0..5].copy_from_slice(&[0xb8, 0xe8, 0, 0, 0]);
    text[5] = 0xc3;
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let flow = build_owned(&view, &index, &imports, TEXT_RVA);
    assert!(flow.calls.is_empty());
}

#[test]
fn near16_unmapped_is_unresolved_but_mapped_is_followed() {
    let data = image(&[0x66, 0xe9, 0xfc, 0xff, 0xc3]);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let flow = build_owned(&view, &index, &imports, TEXT_RVA);
    assert_eq!(
        flow.status,
        FlowStatus::Partial(PartialReason::UnresolvedTarget)
    );
    assert!(
        flow.unresolved
            .iter()
            .any(|edge| edge.reason == UnresolvedReason::Near16)
    );

    let mut fixture = Fixture::new(0);
    fixture.text(TEXT_RVA, &[0x66, 0xe9, 0xfc, 0xff, 0xc3]);
    let (view, _exports, imports, _classes, index) = parse_fixture(&fixture);
    let flow = build_owned_with_base(&view, &index, &imports, TEXT_RVA, 0);
    assert_eq!(flow.status, FlowStatus::Complete);
    assert!(
        flow.edges
            .iter()
            .any(|edge| edge.target_rva == 0x1000 && edge.kind == EDGE_UNCONDITIONAL)
    );
}

fn build_owned_with_base(
    view: &PeView<'_>,
    index: &CodeIndex<'_>,
    imports: &ImportTable<'_>,
    start: u32,
    base: u64,
) -> Snapshot {
    let mut parent = Budget::default();
    let limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let lease = budget
        .build_flow(
            view,
            index,
            imports,
            Va(base + u64::from(start)),
            FlowOptions::default(),
            bpl_xref::cfg::BuildKind::InitialDecode,
        )
        .unwrap();
    Snapshot::from_flow(&lease)
}

#[test]
fn conditional_invalid_target_preserves_fallthrough() {
    let mut text = vec![0u8; 0x10];
    text[0..6].copy_from_slice(&[0x0f, 0x84, 0xfa, 0xff, 0xff, 0x7f]);
    text[6] = 0xc3;
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let flow = build_owned(&view, &index, &imports, TEXT_RVA);
    assert_eq!(
        flow.status,
        FlowStatus::Partial(PartialReason::UnresolvedTarget)
    );
    assert!(flow.block_starts().contains(&0x1006));
    assert!(flow.edges.iter().any(|edge| edge.target_rva == 0x1006));
    assert!(flow.unresolved.iter().any(|edge| matches!(
        edge.reason,
        UnresolvedReason::OutsideSpan | UnresolvedReason::OutsideCode
    )));
    check_snapshot(&view, &flow);
}

#[test]
fn indirect_branch_records_scope_limitation_without_partial() {
    let data = image(&[0xff, 0xe0, 0xc3]);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let flow = build_owned(&view, &index, &imports, TEXT_RVA);
    assert_eq!(flow.status, FlowStatus::Complete);
    assert!(
        flow.unresolved
            .iter()
            .any(|edge| edge.reason == UnresolvedReason::IndirectBranch)
    );
    assert_eq!(flow.blocks.len(), 1);
}

#[test]
fn indirect_call_through_iat_slot_is_resolved() {
    let mut fixture = Fixture::new(BASE);
    fixture.import("Func");
    // call dword ptr [0x401f00]
    fixture.text(TEXT_RVA, &[0xff, 0x15, 0x00, 0x1f, 0x40, 0x00, 0xc3]);
    let (view, _exports, imports, _classes, index) = parse_fixture(&fixture);
    let flow = build_owned(&view, &index, &imports, TEXT_RVA);
    assert_eq!(flow.calls.len(), 1);
    assert_eq!(flow.calls[0].target(), Some(IMPORT_IAT_RVA));
    assert_eq!(flow.calls[0].kind, CallKind::ImportUnambiguous);
    check_snapshot(&view, &flow);
}

#[test]
fn indirect_call_through_register_stays_unresolved() {
    let data = image(&[0xff, 0xd0, 0xc3]);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let flow = build_owned(&view, &index, &imports, TEXT_RVA);
    assert_eq!(flow.calls.len(), 1);
    assert_eq!(flow.calls[0].target(), None);
    assert_eq!(
        flow.calls[0].kind,
        CallKind::Unresolved(UnresolvedReason::Indirect)
    );
    assert_eq!(flow.status, FlowStatus::Complete);
}

#[test]
fn evidence_categories_do_not_stop_internal_branch_targets() {
    // PROLOGUE candidate at 0x1020.
    let mut fixture = Fixture::new(BASE);
    fixture.text(0x1000, &[0xeb, 0x1e]);
    fixture.text(0x101f, &[0xc3]);
    fixture.text(0x1020, &[0x55, 0x8b, 0xec, 0xc3]);
    let (view, _e, imports, _c, index) = parse_fixture(&fixture);
    let start = index.start(Va(BASE + 0x1020)).unwrap();
    assert!(start.evidence.contains(StartEvidence::PROLOGUE));
    let flow = build_owned(&view, &index, &imports, TEXT_RVA);
    assert!(flow.block_starts().contains(&0x1020));
    assert_eq!(flow.status, FlowStatus::Complete);

    // DIRECT_CALL candidate at 0x1010 from an unreached E8 at 0x1020.
    let mut fixture = Fixture::new(BASE);
    fixture.text(0x1000, &[0xeb, 0x0e]);
    fixture.text(0x100f, &[0xc3]);
    fixture.text(0x1010, &[0xc3]);
    fixture.text(0x1020, &[0xe8, 0xeb, 0xff, 0xff, 0xff]);
    let (view, _e, imports, _c, index) = parse_fixture(&fixture);
    let start = index.start(Va(BASE + 0x1010)).unwrap();
    assert!(start.evidence.contains(StartEvidence::DIRECT_CALL));
    let flow = build_owned(&view, &index, &imports, TEXT_RVA);
    assert!(flow.block_starts().contains(&0x1010));
    assert_eq!(flow.status, FlowStatus::Complete);

    // SECTION_START at the flow entry does not become a function boundary.
    let mut fixture = Fixture::new(BASE);
    fixture.text(0x1000, &[0xeb, 0xfe]);
    fixture.text(0x1010, &[0xe8, 0xeb, 0xff, 0xff, 0xff]);
    let (view, _e, imports, _c, index) = parse_fixture(&fixture);
    let start = index.start(Va(BASE + 0x1000)).unwrap();
    assert!(start.evidence.contains(StartEvidence::SECTION_START));
    let flow = build_owned(&view, &index, &imports, 0x1000);
    assert_eq!(flow.block_starts(), &[0x1000]);
    assert_eq!(flow.status, FlowStatus::Complete);

    // EXPORT_UNKNOWN at 0x1010.
    let mut fixture = Fixture::new(BASE);
    fixture.text(0x1000, &[0xeb, 0x0e]);
    fixture.text(0x100f, &[0xc3]);
    fixture.text(0x1010, &[0xc3]);
    fixture.export("Foo", 0x1010);
    let (view, _e, imports, _c, index) = parse_fixture(&fixture);
    let start = index.start(Va(BASE + 0x1010)).unwrap();
    assert!(start.evidence.contains(StartEvidence::EXPORT_UNKNOWN));
    let flow = build_owned(&view, &index, &imports, TEXT_RVA);
    assert!(flow.block_starts().contains(&0x1010));
    assert_eq!(flow.status, FlowStatus::Complete);
}

#[test]
fn exported_function_target_is_an_exit_not_an_inline_body() {
    let mut fixture = Fixture::new(BASE);
    fixture.text(0x1000, &[0xeb, 0x0e]);
    fixture.text(0x100f, &[0xc3]);
    fixture.text(0x1010, &[0xc3]);
    fixture.export("Foo$bar", 0x1010);
    let (view, _e, imports, _c, index) = parse_fixture(&fixture);
    let start = index.start(Va(BASE + 0x1010)).unwrap();
    assert!(start.evidence.contains(StartEvidence::EXPORT));
    let flow = build_owned(&view, &index, &imports, TEXT_RVA);
    assert!(!flow.block_starts().contains(&0x1010));
    assert!(
        flow.unresolved
            .iter()
            .any(|edge| edge.reason == UnresolvedReason::TargetFunction)
    );
    assert_eq!(flow.status, FlowStatus::Complete);
}

#[test]
fn very_large_block_splits_on_instruction_count() {
    let mut text = vec![0x90u8; 5_001];
    text[5_000] = 0xc3;
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let flow = build_owned(&view, &index, &imports, TEXT_RVA);
    assert_eq!(flow.status, FlowStatus::Complete);
    assert_eq!(flow.blocks.len(), 2);
    assert_eq!(flow.blocks[0].instruction_count, 4_096);
    assert_eq!(flow.blocks[1].instruction_count, 905);
    check_snapshot(&view, &flow);
}

#[test]
fn budget_exhaustion_is_a_partial_flow() {
    let data = image(&[0x90, 0xc3]);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits {
        flow_work: 1,
        session_work: 1,
        ..CfgLimits::default()
    };
    let mut budget = CfgBudget::new(&mut parent, limits);
    let lease = budget
        .build_flow(
            &view,
            &index,
            &imports,
            Va(BASE + u64::from(TEXT_RVA)),
            FlowOptions::default(),
            bpl_xref::cfg::BuildKind::InitialDecode,
        )
        .unwrap();
    assert!(matches!(
        lease.status,
        FlowStatus::Partial(PartialReason::Resource(
            CfgResource::FlowWork | CfgResource::SessionWork
        ))
    ));
}

#[test]
fn exhausted_parent_budget_returns_a_partial_flow() {
    let data = image(&[0x90, 0xc3]);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let limits = Limits {
        work: 1,
        ..Limits::default()
    };
    let mut parent = Budget::new(limits);
    let cfg_limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    let mut budget = CfgBudget::new(&mut parent, cfg_limits);
    let lease = budget
        .build_flow(
            &view,
            &index,
            &imports,
            Va(BASE + u64::from(TEXT_RVA)),
            FlowOptions::default(),
            bpl_xref::cfg::BuildKind::InitialDecode,
        )
        .unwrap();
    assert!(matches!(
        lease.status,
        FlowStatus::Partial(PartialReason::Resource(
            CfgResource::FlowWork | CfgResource::SessionWork
        ))
    ));
}

#[test]
fn flow_lease_accounts_retained_memory_and_releases_on_drop() {
    let data = image(&[0x90, 0xc3]);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let start = Va(BASE + u64::from(TEXT_RVA));
    {
        let lease = budget
            .build_flow(
                &view,
                &index,
                &imports,
                start,
                FlowOptions::default(),
                bpl_xref::cfg::BuildKind::InitialDecode,
            )
            .unwrap();
        assert_eq!(lease.status, FlowStatus::Complete);
        assert!(lease.live_bytes > 0);
        assert_eq!(budget.retained_bytes(), lease.live_bytes);
        assert_eq!(
            budget.live_bytes(),
            lease.live_bytes + budget.session_bytes()
        );
        let first_released = budget.retained_bytes();
        let second = budget
            .build_flow(
                &view,
                &index,
                &imports,
                Va(BASE + u64::from(TEXT_RVA)),
                FlowOptions::default(),
                bpl_xref::cfg::BuildKind::InitialDecode,
            )
            .unwrap();
        assert_eq!(budget.retained_bytes(), first_released + second.live_bytes);
        let total_before = budget.cumulative_bytes();
        drop(second);
        assert_eq!(budget.retained_bytes(), first_released);
        drop(lease);
        assert_eq!(budget.retained_bytes(), 0);
        assert_eq!(budget.live_bytes(), budget.session_bytes());
        assert!(budget.cumulative_bytes() >= total_before);
    }
}

#[test]
fn single_flow_limit_is_applied_during_construction() {
    let mut text = vec![0u8; 0x100];
    for offset in (0..0x100).step_by(2) {
        text[offset] = 0x74;
        text[offset + 1] = 0x00;
    }
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits {
        single_flow_bytes: 128,
        cache_live_bytes: 1024,
        temp_live_bytes: 1 << 20,
        total_live_bytes: 2 << 20,
        ..CfgLimits::default()
    };
    let mut budget = CfgBudget::new(&mut parent, limits);
    let lease = budget
        .build_flow(
            &view,
            &index,
            &imports,
            Va(BASE + u64::from(TEXT_RVA)),
            FlowOptions::default(),
            bpl_xref::cfg::BuildKind::InitialDecode,
        )
        .unwrap();
    assert!(matches!(
        lease.status,
        FlowStatus::Partial(PartialReason::Resource(CfgResource::SingleFlow))
    ));
    assert!(lease.live_bytes <= 128);
    check_snapshot(&view, &lease);
}

#[test]
fn cached_flow_and_budget_are_borrowed_independently() {
    let data = image(&[0x90, 0xc3]);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    let start = Va(BASE + u64::from(TEXT_RVA));
    let flow = cache
        .get(
            &view,
            &index,
            &imports,
            start,
            FlowOptions::default(),
            &mut budget,
        )
        .unwrap();
    // The flow is still held while the budget is read and charged again.
    let work = budget.session_work();
    let _ = budget.build_flow(
        &view,
        &index,
        &imports,
        start,
        FlowOptions::default(),
        BuildKind::InitialDecode,
    );
    assert!(budget.session_work() > work);
    assert_eq!(flow.status, FlowStatus::Complete);
    assert_eq!(flow.block_starts(), &[TEXT_RVA]);
}

#[test]
fn cache_hit_and_clear_release_live_memory_not_work() {
    let data = image(&[0x90, 0xc3]);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    let start = Va(BASE + u64::from(TEXT_RVA));
    {
        let flow = cache
            .get(
                &view,
                &index,
                &imports,
                start,
                FlowOptions::default(),
                &mut budget,
            )
            .unwrap();
        assert_eq!(flow.status, FlowStatus::Complete);
    }
    assert_eq!(cache.len(), 1);
    let used_work = budget.session_work();
    assert!(used_work > 0);
    let retained = budget.retained_bytes();
    {
        let flow = cache
            .get(
                &view,
                &index,
                &imports,
                start,
                FlowOptions::default(),
                &mut budget,
            )
            .unwrap();
        assert_eq!(flow.status, FlowStatus::Complete);
    }
    assert_eq!(cache.stats.hits, 1);
    assert_eq!(cache.len(), 1);
    assert_eq!(budget.retained_bytes(), retained);
    cache.clear(&mut budget).unwrap();
    assert_eq!(cache.len(), 0);
    assert_eq!(budget.live_bytes(), budget.session_bytes());
    assert_eq!(budget.retained_bytes(), 0);
    assert!(budget.session_work() >= used_work);
}

#[test]
fn cache_preserves_partial_when_retained_quota_is_tight() {
    let data = image(&[0x90, 0xc3]);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits {
        cache_live_bytes: 64,
        temp_live_bytes: 1 << 20,
        total_live_bytes: 2 << 20,
        single_flow_bytes: 64,
        ..CfgLimits::default()
    };
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    let flow = cache
        .get(
            &view,
            &index,
            &imports,
            Va(BASE + u64::from(TEXT_RVA)),
            FlowOptions::default(),
            &mut budget,
        )
        .unwrap();
    // The result is either complete or partial, never a fatal cache error.
    assert!(matches!(
        flow.status,
        FlowStatus::Complete | FlowStatus::Partial(_)
    ));
    assert!(flow.live_bytes <= 64);
    check_snapshot(&view, flow);
}

#[test]
fn cache_eviction_releases_live_memory_but_not_work() {
    let mut text = vec![0xc3u8; 33 * 0x10];
    for offset in (0..text.len()).step_by(0x10) {
        text[offset] = 0xc3;
    }
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    for step in 0..33u32 {
        let start = Va(BASE + u64::from(TEXT_RVA + step * 0x10));
        let flow = cache
            .get(
                &view,
                &index,
                &imports,
                start,
                FlowOptions::default(),
                &mut budget,
            )
            .unwrap();
        assert_eq!(flow.status, FlowStatus::Complete);
    }
    assert_eq!(cache.len(), 32);
    assert_eq!(cache.stats.evictions, 1);
    let work = budget.session_work();
    assert!(work > 0);
    assert!(budget.retained_bytes() > 0);
    assert!(budget.retained_bytes() < budget.cumulative_bytes());
    cache.clear(&mut budget).unwrap();
    assert_eq!(budget.live_bytes(), budget.session_bytes());
    assert_eq!(budget.session_work(), work);
}

#[test]
fn distinct_flows_are_not_reported_as_reconstructions() {
    let mut text = vec![0xc3u8; 70 * 0x10];
    for offset in (0..text.len()).step_by(0x10) {
        text[offset] = 0xc3;
    }
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    for step in 0..70u32 {
        let start = Va(BASE + u64::from(TEXT_RVA + step * 0x10));
        cache
            .get(
                &view,
                &index,
                &imports,
                start,
                FlowOptions::default(),
                &mut budget,
            )
            .unwrap();
    }
    assert_eq!(cache.stats.reconstructions, 0);
    assert_eq!(cache.stats.misses, 70);
    assert_eq!(cache.len(), 32);
    assert!(cache.stats.evictions >= 38);
    let evicted = Va(BASE + u64::from(TEXT_RVA));
    cache
        .get(
            &view,
            &index,
            &imports,
            evicted,
            FlowOptions::default(),
            &mut budget,
        )
        .unwrap();
    assert_eq!(cache.stats.reconstructions, 1);
}

#[test]
fn repeated_queries_hit_without_rebuilding() {
    let mut text = vec![0u8; 0x100];
    text[0..5].copy_from_slice(&[0xb8, 7, 0, 0, 0]);
    for byte in text.iter_mut().skip(5).take(0xfa) {
        *byte = 0x90;
    }
    text[0xff] = 0xc3;
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    let start = Va(BASE + u64::from(TEXT_RVA));
    for _ in 0..100 {
        let flow = cache
            .get(
                &view,
                &index,
                &imports,
                start,
                FlowOptions::default(),
                &mut budget,
            )
            .unwrap();
        assert_eq!(flow.status, FlowStatus::Complete);
    }
    assert_eq!(cache.stats.hits, 99);
    assert_eq!(cache.stats.misses, 1);
    assert_eq!(cache.stats.reconstructions, 0);
}

#[test]
fn decode_quota_exhaustion_keeps_finish_space_and_invariants() {
    let mut text = vec![0x90u8; 0x400];
    text[0x3ff] = 0xc3;
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits {
        flow_work: 2_000,
        session_work: 4_000,
        ..CfgLimits::default()
    };
    let mut budget = CfgBudget::new(&mut parent, limits);
    let lease = budget
        .build_flow(
            &view,
            &index,
            &imports,
            Va(BASE + u64::from(TEXT_RVA)),
            FlowOptions::default(),
            bpl_xref::cfg::BuildKind::InitialDecode,
        )
        .unwrap();
    assert!(matches!(
        lease.status,
        FlowStatus::Partial(PartialReason::Resource(
            CfgResource::FlowWork | CfgResource::SessionWork
        ))
    ));
    assert!(budget.session_work() <= 4_000);
    check_snapshot(&view, &lease);
}

#[test]
fn image_identity_is_rejected() {
    let left = image(&[0xc3]);
    let right = image(&[0xc3, 0x90]);
    let (left_view, _le, _li, _lc, left_index) = indexes(&left);
    let (right_view, _re, right_imports, _rc, _right_index) = indexes(&right);
    let mut parent = Budget::default();
    let limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    let error = cache
        .get(
            &left_view,
            &left_index,
            &right_imports,
            Va(BASE + u64::from(TEXT_RVA)),
            FlowOptions::default(),
            &mut budget,
        )
        .unwrap_err();
    assert!(matches!(error, CfgError::ImageMismatch));
    let _ = right_view;
}

#[test]
fn compact_records_keep_expected_sizes() {
    assert_eq!(size_of::<BasicBlock>(), 16);
    assert_eq!(size_of::<Edge>(), 8);
    assert_eq!(size_of::<CallRef>(), 12);
    assert_eq!(size_of::<UnresolvedEdge>(), 12);
}

#[test]
fn adversarial_code_keeps_invariants_and_quota() {
    let mut state = 0x243f_6a88u32;
    for _ in 0..120 {
        let mut text = vec![0u8; 0x200];
        for byte in &mut text {
            state ^= state << 13;
            state ^= state >> 17;
            state ^= state << 5;
            *byte = state as u8;
        }
        let data = image(&text);
        let (view, _exports, imports, _classes, index) = indexes(&data);
        let mut parent = Budget::default();
        let limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
        let mut budget = CfgBudget::new(&mut parent, limits);
        for _ in 0..6 {
            state ^= state << 13;
            state ^= state >> 17;
            state ^= state << 5;
            let start = TEXT_RVA + state % text.len() as u32;
            let lease = budget
                .build_flow(
                    &view,
                    &index,
                    &imports,
                    Va(BASE + u64::from(start)),
                    FlowOptions::default(),
                    bpl_xref::cfg::BuildKind::InitialDecode,
                )
                .unwrap();
            assert!(!matches!(lease.status, FlowStatus::Failed(_)));
            check_snapshot(&view, &lease);
            drop(lease);
            assert_eq!(budget.live_bytes(), budget.session_bytes());
            assert!(budget.session_work() <= budget.limits.session_work);
        }
    }
}

#[test]
fn redecode_quota_exhaustion_returns_partial_flows() {
    let mut text = vec![0xc3u8; 40 * 0x10];
    for offset in (0..text.len()).step_by(0x10) {
        text[offset] = 0xc3;
    }
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits {
        redecode_work: 1_200,
        session_work: 80_000,
        flow_work: 8_000,
        ..CfgLimits::default()
    };
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    let mut saw_redecode = false;
    for round in 0..4 {
        for step in 0..40u32 {
            let start = Va(BASE + u64::from(TEXT_RVA + step * 0x10));
            match cache.get(
                &view,
                &index,
                &imports,
                start,
                FlowOptions::default(),
                &mut budget,
            ) {
                Ok(flow) => {
                    if matches!(
                        flow.status,
                        FlowStatus::Partial(PartialReason::Resource(CfgResource::Redecode))
                    ) {
                        saw_redecode = true;
                        check_snapshot(&view, flow);
                    }
                }
                Err(CfgError::Exhausted(_)) => {
                    panic!("cache must not fail with a resource error");
                }
                Err(error) => panic!("unexpected error {error:?}"),
            }
        }
        if round > 0 && saw_redecode {
            break;
        }
    }
    assert!(saw_redecode);
    assert!(budget.redecode_work() <= budget.limits.redecode_work);
    assert!(budget.session_work() <= budget.limits.session_work);
}

#[test]
fn cache_memory_quota_evicts_and_keeps_accounting() {
    let mut text = vec![0xc3u8; 6 * 0x10];
    for offset in (0..text.len()).step_by(0x10) {
        text[offset] = 0xc3;
    }
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits {
        cache_live_bytes: 512,
        temp_live_bytes: 64 * 1024,
        total_live_bytes: 128 * 1024,
        single_flow_bytes: 512,
        ..CfgLimits::default()
    };
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    for step in 0..6u32 {
        let start = Va(BASE + u64::from(TEXT_RVA + step * 0x10));
        let flow = cache
            .get(
                &view,
                &index,
                &imports,
                start,
                FlowOptions::default(),
                &mut budget,
            )
            .unwrap();
        assert!(matches!(
            flow.status,
            FlowStatus::Complete | FlowStatus::Partial(_)
        ));
    }
    assert!(budget.retained_bytes() <= 512);
    assert!(cache.len() <= 6);
    cache.clear(&mut budget).unwrap();
    assert_eq!(budget.live_bytes(), budget.session_bytes());
}

#[test]
fn reconstruction_outside_history_is_counted_as_initial_with_global_limits() {
    let mut text = vec![0xc3u8; 180 * 0x10];
    for offset in (0..text.len()).step_by(0x10) {
        text[offset] = 0xc3;
    }
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    for step in 0..180u32 {
        let start = Va(BASE + u64::from(TEXT_RVA + step * 0x10));
        cache
            .get(
                &view,
                &index,
                &imports,
                start,
                FlowOptions::default(),
                &mut budget,
            )
            .unwrap();
    }
    assert_eq!(cache.stats.reconstructions, 0);
    let oldest = Va(BASE + u64::from(TEXT_RVA));
    cache
        .get(
            &view,
            &index,
            &imports,
            oldest,
            FlowOptions::default(),
            &mut budget,
        )
        .unwrap();
    assert_eq!(cache.stats.reconstructions, 0);
    assert!(budget.session_work() > 0);
}

#[test]
fn reconstruction_metrics_distinguish_rebuild_work() {
    let mut text = vec![0xc3u8; 34 * 0x10];
    for offset in (0..text.len()).step_by(0x10) {
        text[offset] = 0xc3;
    }
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    for step in 0..33u32 {
        let start = Va(BASE + u64::from(TEXT_RVA + step * 0x10));
        cache
            .get(
                &view,
                &index,
                &imports,
                start,
                FlowOptions::default(),
                &mut budget,
            )
            .unwrap();
    }
    let start = Va(BASE + u64::from(TEXT_RVA));
    let (reconstruction, initial) = {
        let flow = cache
            .get(
                &view,
                &index,
                &imports,
                start,
                FlowOptions::default(),
                &mut budget,
            )
            .unwrap();
        (
            flow.metrics.reconstruction_work,
            flow.metrics.initial_decode_work,
        )
    };
    assert_eq!(cache.stats.reconstructions, 1);
    assert!(reconstruction > 0);
    assert_eq!(initial, 0);
}

#[test]
fn fallthrough_at_section_end_is_partial_and_keeps_pending_target() {
    let mut fixture = Fixture::new(BASE);
    fixture.text(0x2ffe, &[0x90, 0x90]);
    let (view, _e, imports, _c, index) = parse_fixture(&fixture);
    let flow = build_owned(&view, &index, &imports, 0x2ffe);
    assert_eq!(
        flow.status,
        FlowStatus::Partial(PartialReason::UnresolvedTarget)
    );
    assert!(
        flow.unresolved
            .iter()
            .any(|edge| edge.target() == Some(0x3000))
    );
    check_snapshot(&view, &flow);
}

#[test]
fn span_end_fallthrough_is_partial_with_span_reason() {
    let mut text = vec![0x90u8; 0x20];
    text[0x1f] = 0xc3;
    let data = image(&text);
    let (view, _e, imports, _c, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let options = FlowOptions {
        max_span: 4,
        ..FlowOptions::default()
    };
    let lease = budget
        .build_flow(
            &view,
            &index,
            &imports,
            Va(BASE + u64::from(TEXT_RVA)),
            options,
            bpl_xref::cfg::BuildKind::InitialDecode,
        )
        .unwrap();
    assert!(matches!(
        lease.status,
        FlowStatus::Partial(PartialReason::Resource(CfgResource::Span))
    ));
    assert!(
        lease
            .unresolved
            .iter()
            .any(|edge| edge.target() == Some(0x1004))
    );
    check_snapshot(&view, &lease);
}

#[test]
fn direct_call_to_iat_slot_address_is_not_an_import_call() {
    let mut fixture = Fixture::new(BASE);
    fixture.import("Func");
    // e8 fb 0e 00 00 -> target RVA 0x1f00, the IAT slot address itself.
    fixture.text(TEXT_RVA, &[0xe8, 0xfb, 0x0e, 0x00, 0x00, 0xc3]);
    let (view, _e, imports, _c, index) = parse_fixture(&fixture);
    let flow = build_owned(&view, &index, &imports, TEXT_RVA);
    assert_eq!(flow.calls.len(), 1);
    assert_eq!(flow.calls[0].target(), Some(IMPORT_IAT_RVA));
    assert_eq!(flow.calls[0].kind, CallKind::Local);
}

#[test]
fn indirect_call_requires_a_32_bit_slot_operand() {
    let mut fixture = Fixture::new(BASE);
    fixture.import("Func");
    // 66 ff 15 00 1f 40 00 -> call word ptr [0x401f00]
    fixture.text(TEXT_RVA, &[0x66, 0xff, 0x15, 0x00, 0x1f, 0x40, 0x00, 0xc3]);
    let (view, _e, imports, _c, index) = parse_fixture(&fixture);
    let flow = build_owned(&view, &index, &imports, TEXT_RVA);
    assert_eq!(flow.calls.len(), 1);
    assert_eq!(flow.calls[0].target(), None);
    assert_eq!(
        flow.calls[0].kind,
        CallKind::Unresolved(UnresolvedReason::Indirect)
    );
}

#[test]
fn far_branch_is_recorded_without_following_a_target() {
    // jmp far 0x0008:0x00001234
    let data = image(&[0xea, 0x34, 0x12, 0x00, 0x00, 0x08, 0x00]);
    let (view, _e, imports, _c, index) = indexes(&data);
    let flow = build_owned(&view, &index, &imports, TEXT_RVA);
    assert_eq!(flow.status, FlowStatus::Complete);
    assert!(
        flow.unresolved
            .iter()
            .any(|edge| edge.reason == UnresolvedReason::FarBranch)
    );
}

#[test]
fn a_far_pointer_into_the_flow_is_not_a_target() {
    // nop / call far 0x23:0x401000 / jmp far 0x23:0x401001
    let pointer = |opcode: u8, low: u8| [opcode, low, 0x10, 0x40, 0x00, 0x23, 0x00];
    let code = [&[0x90], &pointer(0x9a, 0x00)[..], &pointer(0xea, 0x01)].concat();
    let data = image(&code);
    let (view, _e, imports, _c, index) = indexes(&data);
    let flow = build_owned(&view, &index, &imports, TEXT_RVA);
    assert_eq!(flow.status, FlowStatus::Complete);
    assert_eq!(flow.calls.len(), 1);
    assert_eq!(flow.calls[0].target(), None);
    let far = CallKind::Unresolved(UnresolvedReason::FarBranch);
    assert_eq!(flow.calls[0].kind, far);
    assert_eq!(flow.unresolved.len(), 2);
    for edge in &flow.unresolved {
        assert_eq!(
            (edge.reason, edge.target()),
            (UnresolvedReason::FarBranch, None)
        );
    }
}

/// Where [`beside_a_mov`] puts its code.
const BESIDE: u32 = 0x1010;

/// `test edx, edx / jne BESIDE / mov edi, 0x90909090 / ret`, with the `mov` at
/// 0x1004, and `code` at `BESIDE`.
fn beside_a_mov(code: &[u8]) -> Fixture {
    let mut fixture = Fixture::new(BASE);
    fixture.text(TEXT_RVA, &[0xcc; 0x40]);
    fixture.text(TEXT_RVA, &[0x85, 0xd2, 0x75, 0x0c, 0xbf]);
    fixture.text(0x1005, &[0x90, 0x90, 0x90, 0x90, 0xc3]);
    fixture.text(BESIDE, code);
    fixture
}

/// Code at `BESIDE` that holds `address`, by its text.
fn beside_that_hold(address: u32) -> Vec<(&'static str, Vec<u8>)> {
    let absolute = BASE as u32 + address;
    let relative = address.wrapping_sub(BESIDE + 5);
    let mut shapes = held_addresses::holders(absolute);
    let call = [&[0xe8], &relative.to_le_bytes()[..], &[0xc3]].concat();
    let far = [&[0xea], &absolute.to_le_bytes()[..], &[0x23, 0x00]].concat();
    shapes.extend([("call address / ret", call), ("jmp 0x23:address", far)]);
    shapes
}

fn inside_instructions(flow: &Snapshot) -> Vec<&UnresolvedEdge> {
    let inside = |edge: &&UnresolvedEdge| edge.reason == UnresolvedReason::InsideInstruction;
    flow.unresolved.iter().filter(inside).collect()
}

#[test]
fn an_address_inside_an_instruction_leaves_the_flow_in_conflict() {
    // Each address, and whether it is inside the `test`, the `jne` or the
    // `mov`. The others start an instruction or are in none.
    let addresses = [
        (0x1000, false),
        (0x1001, true),
        (0x1002, false),
        (0x1003, true),
        (0x1004, false),
        (0x1005, true),
        (0x1006, true),
        (0x1007, true),
        (0x1008, true),
        (0x1009, false),
        (0x100a, false),
        (0x100f, false),
        (0x1030, false),
    ];
    for (address, inside) in addresses {
        for (text, code) in beside_that_hold(address) {
            let data = beside_a_mov(&code).data;
            let (view, _e, imports, _c, index) = indexes(&data);
            let flow = build_owned(&view, &index, &imports, TEXT_RVA);
            check_snapshot(&view, &flow);
            let found = inside_instructions(&flow);
            if !inside {
                assert_eq!(flow.status, FlowStatus::Complete, "{address:x} {text}");
                assert!(found.is_empty(), "{address:x} {text}");
                continue;
            }
            let conflict = FlowStatus::Partial(PartialReason::StructuralConflict);
            assert_eq!(flow.status, conflict, "{address:x} {text}");
            assert_eq!(found.len(), 1, "{address:x} {text}");
            assert_eq!(found[0].target(), Some(address), "{address:x} {text}");
            assert!(found[0].site_rva >= BESIDE, "{address:x} {text}");
            // It stands for the reference that a far pointer leaves. The call
            // itself says what it is.
            let far = UnresolvedReason::FarBranch;
            assert!(flow.unresolved.iter().all(|edge| edge.reason != far));
            if text == "call 0x23:address / ret" {
                assert_eq!(flow.calls[0].kind, CallKind::Unresolved(far));
                assert_eq!(flow.calls[0].target(), None);
            }
        }
    }
}

#[test]
fn an_address_that_a_register_completes_is_not_held() {
    // 0x401006 is inside the `mov`, and each one adds a register to it. The
    // address of a table is not an RVA either, which 0x1006 would be.
    let shapes: [(&str, &[u8], &[u8]); 4] = [
        ("mov edx, [ebx + address] / ret", &[0x8b, 0x93], &[0xc3]),
        (
            "mov edx, [ebx*4 + address] / ret",
            &[0x8b, 0x14, 0x9d],
            &[0xc3],
        ),
        (
            "lea edx, [ebx*4 + address] / ret",
            &[0x8d, 0x14, 0x9d],
            &[0xc3],
        ),
        ("jmp [ebx*4 + address]", &[0xff, 0x24, 0x9d], &[]),
    ];
    for (text, before, after) in shapes {
        for address in [BASE as u32 + 0x1006, 0x1006] {
            let code = [before, &address.to_le_bytes(), after].concat();
            let data = beside_a_mov(&code).data;
            let (view, _e, imports, _c, index) = indexes(&data);
            let flow = build_owned(&view, &index, &imports, TEXT_RVA);
            assert!(inside_instructions(&flow).is_empty(), "{address:x} {text}");
        }
    }
}

#[test]
fn a_jump_to_a_function_inside_an_instruction_leaves_the_flow_in_conflict() {
    // jmp address, and je address / ret
    for code in [vec![0xeb, 0xf4], vec![0x74, 0xf4, 0xc3]] {
        for (start, inside) in [(None, true), (Some(0x1006), true), (Some(0x1004), false)] {
            let mut fixture = beside_a_mov(&code);
            if let Some(start) = start {
                fixture.export("@Unit@Inner$qqrv", start);
                fixture.text(BESIDE + 1, &[(start.wrapping_sub(BESIDE + 2)) as u8]);
            }
            let (view, _e, imports, _c, index) = indexes(&fixture.data);
            let flow = build_owned(&view, &index, &imports, TEXT_RVA);
            check_snapshot(&view, &flow);
            let conflict = FlowStatus::Partial(PartialReason::StructuralConflict);
            let expected = if inside {
                conflict
            } else {
                FlowStatus::Complete
            };
            assert_eq!(flow.status, expected, "{code:x?} {start:x?}");
            let [edge] = &flow.unresolved[..] else {
                panic!("one reference expected in {flow:?}");
            };
            let reason = if inside {
                UnresolvedReason::InsideInstruction
            } else {
                UnresolvedReason::TargetFunction
            };
            let target = start.unwrap_or(0x1006);
            assert_eq!((edge.reason, edge.target()), (reason, Some(target)));
        }
    }
}

#[test]
fn interrupt_and_invalid_terminators_do_not_fall_through() {
    for bytes in [vec![0xcc, 0xc3], vec![0x0f, 0x0b, 0xc3]] {
        let data = image(&bytes);
        let (view, _e, imports, _c, index) = indexes(&data);
        let flow = build_owned(&view, &index, &imports, TEXT_RVA);
        assert_eq!(flow.status, FlowStatus::Complete);
        assert_eq!(flow.block_starts(), &[0x1000]);
        assert!(flow.edges.is_empty());
    }
}

#[test]
fn partial_flow_keeps_deferred_mandatory_edges() {
    let mut text = vec![0u8; 0x20];
    text[0..2].copy_from_slice(&[0x74, 0x04]);
    text[2] = 0xc3;
    text[6] = 0xc3;
    let data = image(&text);
    let (view, _e, imports, _c, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits {
        flow_work: 300,
        session_work: 600,
        ..CfgLimits::default()
    };
    let mut budget = CfgBudget::new(&mut parent, limits);
    let lease = budget
        .build_flow(
            &view,
            &index,
            &imports,
            Va(BASE + u64::from(TEXT_RVA)),
            FlowOptions::default(),
            bpl_xref::cfg::BuildKind::InitialDecode,
        )
        .unwrap();
    assert!(matches!(lease.status, FlowStatus::Partial(_)));
    assert!(lease.unresolved.iter().any(|edge| {
        edge.reason == UnresolvedReason::Deferred
            && (edge.target() == Some(0x1006) || edge.target() == Some(0x1002))
    }));
    check_snapshot(&view, &lease);
}

#[test]
fn quota_smaller_than_decoder_scratch_or_instruction_is_partial_without_panic() {
    let data = image(&[0x90, 0xc3]);
    let (view, _e, imports, _c, index) = indexes(&data);
    // The decoder scratch is session memory, limited by the total live quota.
    // A temporary quota that cannot hold one instruction stops decoding.
    for (temp, total, expected) in [
        (1 << 20, 16, CfgResource::LiveMemory),
        (16, 1 << 20, CfgResource::TempMemory),
    ] {
        let mut parent = Budget::default();
        let limits = CfgLimits {
            temp_live_bytes: temp,
            cache_live_bytes: 64,
            total_live_bytes: total,
            ..CfgLimits::default()
        };
        let mut budget = CfgBudget::new(&mut parent, limits);
        let lease = budget
            .build_flow(
                &view,
                &index,
                &imports,
                Va(BASE + u64::from(TEXT_RVA)),
                FlowOptions::default(),
                bpl_xref::cfg::BuildKind::InitialDecode,
            )
            .unwrap();
        assert_eq!(
            lease.status,
            FlowStatus::Partial(PartialReason::Resource(expected))
        );
        assert!(lease.live_bytes <= 64);
        check_snapshot(&view, &lease);
    }
}

#[test]
fn cache_rejects_incompatible_budget_and_drop_releases_accounting() {
    let mut text = vec![0xc3u8; 4 * 0x10];
    for offset in (0..text.len()).step_by(0x10) {
        text[offset] = 0xc3;
    }
    let data = image(&text);
    let (view, _e, imports, _c, index) = indexes(&data);
    let mut parent_one = Budget::default();
    let limits_one = CfgLimits::for_budget(&parent_one, TEXT_RAW as u64);
    let mut budget_one = CfgBudget::new(&mut parent_one, limits_one);
    let mut cache = FlowCache::new();
    let start = Va(BASE + u64::from(TEXT_RVA));
    cache
        .get(
            &view,
            &index,
            &imports,
            start,
            FlowOptions::default(),
            &mut budget_one,
        )
        .unwrap();
    assert!(budget_one.retained_bytes() > 0);
    let mut parent_two = Budget::default();
    let limits_two = CfgLimits::for_budget(&parent_two, TEXT_RAW as u64);
    let mut budget_two = CfgBudget::new(&mut parent_two, limits_two);
    assert!(matches!(
        cache.get(
            &view,
            &index,
            &imports,
            start,
            FlowOptions::default(),
            &mut budget_two
        ),
        Err(CfgError::SessionMismatch)
    ));
    assert!(matches!(
        cache.clear(&mut budget_two),
        Err(CfgError::SessionMismatch)
    ));
    assert!(budget_two.retained_bytes() == 0);
    drop(cache);
    assert_eq!(budget_one.retained_bytes(), 0);
    assert_eq!(budget_one.live_bytes(), budget_one.session_bytes());
}

#[test]
fn tight_cache_history_and_capacity_keep_accounting() {
    let mut text = vec![0xc3u8; 120 * 0x10];
    for offset in (0..text.len()).step_by(0x10) {
        text[offset] = 0xc3;
    }
    let data = image(&text);
    let (view, _e, imports, _c, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits {
        cache_live_bytes: 20_000,
        temp_live_bytes: 1 << 20,
        total_live_bytes: 2 << 20,
        single_flow_bytes: 20_000,
        ..CfgLimits::default()
    };
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    for step in 0..120u32 {
        let start = Va(BASE + u64::from(TEXT_RVA + step * 0x10));
        let flow = cache
            .get(
                &view,
                &index,
                &imports,
                start,
                FlowOptions::default(),
                &mut budget,
            )
            .unwrap();
        assert!(matches!(
            flow.status,
            FlowStatus::Complete | FlowStatus::Partial(_)
        ));
        assert!(budget.retained_bytes() <= 20_000);
    }
    assert!(cache.stats.evictions > 0);
    assert!(budget.retained_bytes() > 0);
    cache.clear(&mut budget).unwrap();
    assert_eq!(budget.retained_bytes(), 0);
    assert_eq!(budget.live_bytes(), budget.session_bytes());
}

#[test]
fn finalization_block_limit_stays_coherent() {
    let mut text = vec![0x90u8; 0x100];
    text[0xff] = 0xc3;
    let data = image(&text);
    let (view, _e, imports, _c, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let options = FlowOptions {
        max_blocks: 0,
        ..FlowOptions::default()
    };
    let lease = budget
        .build_flow(
            &view,
            &index,
            &imports,
            Va(BASE + u64::from(TEXT_RVA)),
            options,
            bpl_xref::cfg::BuildKind::InitialDecode,
        )
        .unwrap();
    assert!(matches!(
        lease.status,
        FlowStatus::Partial(PartialReason::Resource(CfgResource::Blocks))
    ));
    check_snapshot(&view, &lease);
    drop(lease);
    assert_eq!(budget.live_bytes(), budget.session_bytes());
    assert_eq!(budget.temp_bytes(), 0);
}

#[test]
fn history_reservation_failure_keeps_cache_coherent() {
    let mut text = vec![0xc3u8; 60 * 0x10];
    for offset in (0..text.len()).step_by(0x10) {
        text[offset] = 0xc3;
    }
    let data = image(&text);
    let (view, _e, imports, _c, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits {
        cache_live_bytes: 900,
        temp_live_bytes: 1 << 20,
        total_live_bytes: 2 << 20,
        single_flow_bytes: 900,
        ..CfgLimits::default()
    };
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    for step in 0..60u32 {
        let start = Va(BASE + u64::from(TEXT_RVA + step * 0x10));
        let flow = cache
            .get(
                &view,
                &index,
                &imports,
                start,
                FlowOptions::default(),
                &mut budget,
            )
            .unwrap();
        assert!(matches!(
            flow.status,
            FlowStatus::Complete | FlowStatus::Partial(_)
        ));
        assert!(budget.retained_bytes() <= 900);
    }
    drop(cache);
    assert_eq!(budget.retained_bytes(), 0);
    assert_eq!(budget.live_bytes(), budget.session_bytes());
}

#[test]
fn cache_count_limit_holds_under_tight_work() {
    let mut text = vec![0xc3u8; 40 * 0x10];
    for offset in (0..text.len()).step_by(0x10) {
        text[offset] = 0xc3;
    }
    let data = image(&text);
    let (view, _e, imports, _c, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits {
        flow_work: 160,
        session_work: 1_000_000,
        ..CfgLimits::default()
    };
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    for step in 0..40u32 {
        let address = Va(BASE + u64::from(TEXT_RVA + step * 0x10));
        let flow = cache
            .get(
                &view,
                &index,
                &imports,
                address,
                FlowOptions::default(),
                &mut budget,
            )
            .unwrap();
        assert!(matches!(
            flow.status,
            FlowStatus::Complete | FlowStatus::Partial(_)
        ));
        assert!(cache.len() <= 32);
    }
    assert!(cache.len() <= 32);
    let retained = budget.retained_bytes();
    drop(cache);
    assert_eq!(budget.retained_bytes(), 0);
    assert!(retained > 0);
}

#[test]
fn cache_admin_covers_inline_key_and_flow_storage() {
    let data = image(&[0x90, 0xc3]);
    let (view, _e, imports, _c, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    let start = Va(BASE + u64::from(TEXT_RVA));
    let flow_live = {
        let flow = cache
            .get(
                &view,
                &index,
                &imports,
                start,
                FlowOptions::default(),
                &mut budget,
            )
            .unwrap();
        flow.live_bytes
    };
    let minimum = flow_live
        + size_of::<bpl_xref::cfg::FlowKey>() as u64
        + size_of::<bpl_xref::cfg::Flow>() as u64;
    assert!(budget.retained_bytes() >= minimum);
    drop(cache);
    assert_eq!(budget.retained_bytes(), 0);
}

fn text_image(layout: &[(u32, &[u8])]) -> Vec<u8> {
    let mut fixture = Fixture::new(BASE);
    for (offset, bytes) in layout {
        fixture.text(TEXT_RVA + offset, bytes);
    }
    fixture.data
}

fn lease_for(
    budget: &mut CfgBudget<'_>,
    view: &PeView<'_>,
    index: &CodeIndex<'_>,
    imports: &ImportTable<'_>,
    start: u32,
) -> bpl_xref::cfg::FlowLease {
    budget
        .build_flow(
            view,
            index,
            imports,
            Va(BASE + u64::from(start)),
            FlowOptions::default(),
            bpl_xref::cfg::BuildKind::InitialDecode,
        )
        .unwrap()
}

// The call at 0x1006 belongs to an instruction that
// overlap resolution rejects, and no block is pruned afterwards.
#[test]
fn rejected_instruction_leaves_no_call_or_reference() {
    let data = text_image(&[
        (0x00, &[0x74, 0x1e]),
        (0x02, &[0xeb, 0x02]),
        (0x05, &[0xb8]),
        (0x06, &[0xe8, 0x10, 0x00, 0x00, 0x90]),
        (0x0b, &[0xc3]),
        (0x20, &[0xeb, 0xe3]),
    ]);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let flow = build_owned(&view, &index, &imports, TEXT_RVA);
    check_snapshot(&view, &flow);
    assert_eq!(
        flow.status,
        FlowStatus::Partial(PartialReason::StructuralConflict)
    );
    assert_eq!(flow.block_starts(), &[0x1000, 0x1002, 0x1005, 0x1020]);
    assert!(flow.calls.is_empty());
    assert_eq!(flow.unresolved.len(), 1);
    assert_eq!(flow.unresolved[0].site_rva, 0x1002);
    assert_eq!(flow.unresolved[0].target(), Some(0x1006));
    assert_eq!(
        flow.unresolved[0].reason,
        UnresolvedReason::InsideInstruction
    );
}

// A target queued by a rejected instruction must not
// reject the reachable ret at 0x1031.
#[test]
fn target_queued_by_a_rejected_instruction_does_not_block_reachable_code() {
    let data = text_image(&[
        (0x00, &[0x74, 0x1e]),
        (0x02, &[0xeb, 0x02]),
        (0x05, &[0xb8]),
        (0x06, &[0xeb, 0x28]),
        (0x08, &[0x00, 0x00]),
        (0x0a, &[0xeb, 0x25]),
        (0x20, &[0xeb, 0xe3]),
        (0x30, &[0xb0, 0xc3]),
        (0x32, &[0xc3]),
    ]);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let flow = build_owned(&view, &index, &imports, TEXT_RVA);
    check_snapshot(&view, &flow);
    assert_eq!(
        flow.block_starts(),
        &[0x1000, 0x1002, 0x1005, 0x1020, 0x1031]
    );
    assert!(
        flow.edges
            .iter()
            .any(|edge| edge.target_rva == 0x1031 && edge.kind == EDGE_UNCONDITIONAL)
    );
    assert!(
        flow.block_at(Rva(0x1030))
            .is_none_or(|block| block.start_rva == 0x1031)
    );
}

// An invalid target ends only its own path, in both
// directions, and is reported once.
#[test]
fn invalid_target_keeps_independent_paths_in_both_directions() {
    for layout in [
        vec![
            (0x00u32, &[0xeb, 0x0e][..]),
            (0x08, &[0xff, 0xff][..]),
            (0x10, &[0x74, 0xf6][..]),
            (0x12, &[0x90, 0xc3][..]),
        ],
        vec![
            (0x00, &[0xeb, 0x0e][..]),
            (0x10, &[0x74, 0x1e][..]),
            (0x12, &[0x90, 0xc3][..]),
            (0x30, &[0xff, 0xff][..]),
        ],
    ] {
        let data = text_image(&layout);
        let (view, _e, imports, _c, index) = indexes(&data);
        let flow = build_owned(&view, &index, &imports, TEXT_RVA);
        check_snapshot(&view, &flow);
        assert_eq!(
            flow.status,
            FlowStatus::Partial(PartialReason::InvalidInstruction)
        );
        assert_eq!(flow.block_starts(), &[0x1000, 0x1010, 0x1012]);
        assert_eq!(flow.unresolved.len(), 1);
        assert_eq!(
            flow.unresolved[0].reason,
            UnresolvedReason::InvalidInstruction
        );
    }
}

// An invalid instruction in one arm does not stop a later, independent arm.
#[test]
fn invalid_arm_does_not_stop_other_arms() {
    let data = text_image(&[
        (0x00, &[0x74, 0x10]), // jz 0x1012 (invalid)
        (0x02, &[0x75, 0x1e]), // jnz 0x1022
        (0x04, &[0xc3]),
        (0x12, &[0xff, 0xff]),
        (0x22, &[0x90, 0xc3]),
    ]);
    let (view, _e, imports, _c, index) = indexes(&data);
    let flow = build_owned(&view, &index, &imports, TEXT_RVA);
    check_snapshot(&view, &flow);
    assert_eq!(flow.block_starts(), &[0x1000, 0x1002, 0x1004, 0x1022]);
    assert_eq!(
        flow.status,
        FlowStatus::Partial(PartialReason::InvalidInstruction)
    );
}

// Parent exhaustion keeps the parent counter that
// refused the charge.
#[test]
fn parent_exhaustion_reports_parent_memory_or_parent_work() {
    let data = image(&[0x90, 0xc3]);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    for (limits, expected) in [
        (
            Limits {
                memory_bytes: 64 << 10,
                ..Limits::default()
            },
            CfgResource::ParentMemory,
        ),
        (
            Limits {
                work: 50_000,
                ..Limits::default()
            },
            CfgResource::ParentWork,
        ),
    ] {
        let mut parent = Budget::new(limits);
        // CFG quotas larger than the parent, so the parent refuses first.
        let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
        let mut status = FlowStatus::Complete;
        // The parent pays for live memory, so the leases are kept until the
        // retained flows no longer fit.
        let mut leases = Vec::new();
        for _ in 0..100_000 {
            let lease = lease_for(&mut budget, &view, &index, &imports, TEXT_RVA);
            check_snapshot(&view, &lease);
            if lease.status != FlowStatus::Complete {
                status = lease.status;
                break;
            }
            leases.push(lease);
        }
        assert_eq!(
            status,
            FlowStatus::Partial(PartialReason::Resource(expected))
        );
        assert!(budget.session_work() < budget.limits.session_work);
    }
}

/// Released memory is reused before the parent is charged again, so a
/// session that drops each flow builds without growing the parent charge.
#[test]
fn repeated_builds_reuse_the_parent_charge() {
    let data = image(&[0x90, 0xc3]);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let mut parent = Budget::new(Limits {
        memory_bytes: 64 << 10,
        ..Limits::default()
    });
    let before = parent.used().memory_bytes;
    let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
    let first = lease_for(&mut budget, &view, &index, &imports, TEXT_RVA);
    drop(first);
    let charged = budget.parent_used_memory();
    assert_eq!(charged - before, budget.parent_charged_bytes());
    assert_eq!(budget.parent_charged_bytes(), budget.peak_live_bytes());
    for _ in 0..20_000 {
        let lease = lease_for(&mut budget, &view, &index, &imports, TEXT_RVA);
        assert_eq!(lease.status, FlowStatus::Complete);
    }
    assert_eq!(budget.parent_used_memory(), charged);
    // Reservations keep their volume even though the parent pays the peak.
    assert!(budget.cumulative_bytes() > 100 * budget.parent_charged_bytes());
    assert_eq!(
        budget.reusable_bytes(),
        budget.parent_charged_bytes() - budget.live_bytes()
    );
}

// A hit with the parent exhausted returns an empty
// partial flow and leaves the stored complete flow and its LRU position alone.
#[test]
fn cache_query_without_work_is_partial_and_keeps_the_stored_flow() {
    let data = image(&[0x90, 0xc3, 0xc3]);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    let start = Va(BASE + u64::from(TEXT_RVA));
    let first = cache
        .get(
            &view,
            &index,
            &imports,
            start,
            FlowOptions::default(),
            &mut budget,
        )
        .unwrap();
    assert_eq!(first.status, FlowStatus::Complete);
    let stored = Snapshot::from_flow(first);
    let stored_bytes = stored.live_bytes;
    let retained = budget.retained_bytes();
    let remaining = budget.parent_mut().remaining_work();
    budget.parent_mut().work(remaining).unwrap();
    let refused = cache
        .get(
            &view,
            &index,
            &imports,
            start,
            FlowOptions::default(),
            &mut budget,
        )
        .unwrap();
    assert_eq!(
        refused.status,
        FlowStatus::Partial(PartialReason::Resource(CfgResource::ParentWork))
    );
    assert!(refused.blocks.is_empty());
    assert_eq!(refused.live_bytes, 0);
    assert_eq!(cache.len(), 1);
    assert_eq!(cache.stats.exhausted_queries, 1);
    assert_eq!(cache.stats.hits, 0);
    assert_eq!(budget.retained_bytes(), retained);
    assert_eq!(cache.retained_bytes(), retained);
    // The stored entry keeps its retained bytes, so it was not replaced.
    assert!(cache.retained_bytes() >= stored_bytes + cache.admin_bytes());
}

// Thousands of insertions and evictions keep the
// retained bytes equal to what the cache really holds, while cumulative
// accounting keeps growing.
#[test]
fn long_cache_regime_keeps_retained_memory_stable() {
    let text = vec![0xc3u8; 0x100];
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    let mut samples = Vec::new();
    for offset in 0..6_000u32 {
        let flow = cache
            .get(
                &view,
                &index,
                &imports,
                // A cycle of 100 starts exceeds the 32 entries, so every
                // query misses, and stays inside the 128-key history, so
                // misses are reconstructions.
                Va(BASE + u64::from(TEXT_RVA + offset % 100)),
                FlowOptions::default(),
                &mut budget,
            )
            .unwrap();
        assert_eq!(flow.status, FlowStatus::Complete);
        assert_eq!(budget.retained_bytes(), cache.retained_bytes());
        assert_eq!(budget.temp_bytes(), 0);
        if offset % 1_000 == 999 {
            samples.push((
                budget.retained_bytes(),
                cache.admin_bytes(),
                budget.cumulative_bytes(),
            ));
        }
    }
    assert!(cache.stats.evictions > 5_900);
    assert!(cache.stats.reconstructions > 5_800);
    let first = samples[0];
    for sample in &samples {
        assert_eq!(sample.0, first.0, "retained bytes drift: {samples:?}");
        assert_eq!(sample.1, first.1, "administrative bytes drift: {samples:?}");
    }
    assert!(samples.windows(2).all(|pair| pair[1].2 > pair[0].2));
    drop(cache);
    assert_eq!(budget.retained_bytes(), 0);
    assert_eq!(budget.live_bytes(), budget.session_bytes());
}

// The fallthrough of a call that was not decoded
// because of a quota stays as a deferred reference.
#[test]
fn call_fallthrough_stopped_by_quota_is_deferred() {
    let mut text = Vec::new();
    for _ in 0..40 {
        text.extend_from_slice(&[0xe8, 0, 0, 0, 0]);
    }
    text.push(0xc3);
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    for flow_work in [400u64, 1_000, 2_000] {
        let mut parent = Budget::default();
        let limits = CfgLimits {
            flow_work,
            session_work: 1 << 20,
            ..CfgLimits::default()
        };
        let mut budget = CfgBudget::new(&mut parent, limits);
        let lease = lease_for(&mut budget, &view, &index, &imports, TEXT_RVA);
        check_snapshot(&view, &lease);
        assert_eq!(
            lease.status,
            FlowStatus::Partial(PartialReason::Resource(CfgResource::FlowWork))
        );
        let block = lease.blocks.last().unwrap();
        let next = block.start_rva + u32::from(block.len);
        let last_call = lease.calls.last().unwrap().site_rva;
        assert!(
            lease
                .unresolved
                .iter()
                .any(|edge| edge.site_rva == last_call
                    && edge.target() == Some(next)
                    && edge.reason == UnresolvedReason::Deferred)
        );
    }
}

// Retained and temporary quota failures keep their
// own reasons and never become SingleFlow.
#[test]
fn retained_and_temporary_quota_failures_keep_their_reasons() {
    let data = image(&[0x90, 0xc3]);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits {
        cache_live_bytes: 100,
        ..CfgLimits::default()
    };
    let mut budget = CfgBudget::new(&mut parent, limits);
    let first = lease_for(&mut budget, &view, &index, &imports, TEXT_RVA);
    assert_eq!(first.status, FlowStatus::Complete);
    let second = lease_for(&mut budget, &view, &index, &imports, TEXT_RVA);
    assert_eq!(
        second.status,
        FlowStatus::Partial(PartialReason::Resource(CfgResource::RetainedMemory))
    );
    drop((first, second));
    let mut statuses = std::collections::BTreeSet::new();
    for temp in 0..1_200u64 {
        let mut parent = Budget::default();
        let limits = CfgLimits {
            temp_live_bytes: temp,
            ..CfgLimits::default()
        };
        let mut budget = CfgBudget::new(&mut parent, limits);
        let lease = lease_for(&mut budget, &view, &index, &imports, TEXT_RVA);
        check_snapshot(&view, &lease);
        statuses.insert(format!("{:?}", lease.status));
    }
    assert!(
        statuses
            .iter()
            .all(|status| status == "Complete" || status == "Partial(Resource(TempMemory))")
    );
    assert!(statuses.contains("Partial(Resource(TempMemory))"));
}

// A strong function start is an exit on either side of
// the entry. A backward jump to a start without strong metadata stays outside
// the span instead of becoming a presumed tail call.
#[test]
fn strong_targets_are_exits_in_both_directions_only_with_strong_metadata() {
    for (jump_at, export_at, bytes, strong) in [
        (0x20u32, 0x00u32, [0xeb, 0xde], true),
        (0x00, 0x20, [0xeb, 0x1e], true),
        (0x20, 0x00, [0xeb, 0xde], false),
    ] {
        let mut fixture = Fixture::new(BASE);
        fixture.text(TEXT_RVA + export_at, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
        fixture.text(TEXT_RVA + jump_at, &bytes);
        if strong {
            fixture.export("Foo$bar", TEXT_RVA + export_at);
        }
        let (view, _exports, imports, _classes, index) = parse_fixture(&fixture);
        let flow = build_owned(&view, &index, &imports, TEXT_RVA + jump_at);
        check_snapshot(&view, &flow);
        let target = TEXT_RVA + export_at;
        if strong {
            assert_eq!(flow.status, FlowStatus::Complete);
            assert!(
                flow.unresolved
                    .iter()
                    .any(|edge| edge.target() == Some(target)
                        && edge.reason == UnresolvedReason::TargetFunction)
            );
        } else {
            assert_eq!(
                flow.status,
                FlowStatus::Partial(PartialReason::UnresolvedTarget)
            );
            assert!(
                flow.unresolved
                    .iter()
                    .any(|edge| edge.target() == Some(target)
                        && edge.reason == UnresolvedReason::OutsideSpan)
            );
        }
    }
}

// Fallthrough policy. A fallthrough is not a transfer and does not consult
// function metadata, so it continues into a following strong start.
#[test]
fn fallthrough_into_a_strong_start_continues_inline() {
    let mut fixture = Fixture::new(BASE);
    fixture.text(TEXT_RVA, &[0xe8, 0x0b, 0x00, 0x00, 0x00]);
    fixture.text(TEXT_RVA + 5, &[0x90, 0x90, 0x90]);
    fixture.text(TEXT_RVA + 8, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    fixture.text(TEXT_RVA + 0x10, &[0xc3]);
    fixture.export("Foo$bar", TEXT_RVA + 8);
    let (view, _exports, imports, _classes, index) = parse_fixture(&fixture);
    assert!(
        index
            .start(Va(BASE + u64::from(TEXT_RVA + 8)))
            .unwrap()
            .evidence
            .contains(StartEvidence::EXPORT)
    );
    let flow = build_owned(&view, &index, &imports, TEXT_RVA);
    check_snapshot(&view, &flow);
    assert_eq!(flow.status, FlowStatus::Complete);
    assert_eq!(flow.block_starts(), &[0x1000]);
    assert_eq!(flow.metrics.instructions, 8);
    assert!(flow.unresolved.is_empty());
}

// Random cache queries and leases under combinations of small quotas.
#[test]
fn random_cache_and_lease_sequences_keep_accounting() {
    let mut text = vec![0xc3u8; 0x800];
    for function in 0..64usize {
        let base = function * 0x20;
        for offset in 0..(function % 24) {
            text[base + offset] = 0x90;
        }
        text[base + function % 24] = 0xc3;
    }
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let mut seed = 0x1234_5678u64;
    let mut next = || {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (seed >> 33) as usize
    };
    for cache_limit in [0u64, 64, 200, 600, 2_000, 8_000, 1 << 20] {
        for work_limit in [200u64, 2_000, 20_000, 1 << 20] {
            for temp_limit in [300u64, 4_000, 1 << 20] {
                let mut parent = Budget::default();
                let mut limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
                limits.cache_live_bytes = cache_limit;
                limits.temp_live_bytes = temp_limit;
                limits.session_work = work_limit;
                limits.redecode_work = work_limit / 3;
                limits.single_flow_bytes = cache_limit.min(limits.single_flow_bytes);
                let mut budget = CfgBudget::new(&mut parent, limits);
                let mut cache = FlowCache::new();
                let mut leases = Vec::new();
                for _ in 0..200 {
                    let start = TEXT_RVA + (next() % 64) as u32 * 0x20;
                    match next() % 5 {
                        0 => {
                            let lease = lease_for(&mut budget, &view, &index, &imports, start);
                            check_snapshot(&view, &lease);
                            leases.push(lease);
                        }
                        1 => {
                            if !leases.is_empty() {
                                let position = next() % leases.len();
                                leases.swap_remove(position);
                            }
                        }
                        _ => {
                            let flow = cache
                                .get(
                                    &view,
                                    &index,
                                    &imports,
                                    Va(BASE + u64::from(start)),
                                    FlowOptions::default(),
                                    &mut budget,
                                )
                                .unwrap();
                            check_snapshot(&view, &Snapshot::from_flow(flow));
                        }
                    }
                    let leased: u64 = leases.iter().map(|lease| lease.live_bytes).sum();
                    assert_eq!(budget.temp_bytes(), 0);
                    assert_eq!(budget.retained_bytes(), leased + cache.retained_bytes());
                    assert!(budget.retained_bytes() <= cache_limit);
                    assert!(cache.len() <= 32);
                }
                drop(leases);
                drop(cache);
                assert_eq!(budget.retained_bytes(), 0);
                assert_eq!(budget.live_bytes(), budget.session_bytes());
            }
        }
    }
}

fn cache_query(
    cache: &mut FlowCache,
    budget: &mut CfgBudget<'_>,
    view: &PeView<'_>,
    index: &CodeIndex<'_>,
    imports: &ImportTable<'_>,
    start: u32,
) -> Snapshot {
    let flow = cache
        .get(
            view,
            index,
            imports,
            Va(BASE + u64::from(start)),
            FlowOptions::default(),
            budget,
        )
        .unwrap();
    let snapshot = Snapshot::from_flow(flow);
    check_snapshot(view, &snapshot);
    snapshot
}

/// A small function at 0x1000 and a 400-instruction function at 0x1100.
fn small_and_large_functions() -> Vec<u8> {
    let mut text = vec![0x90u8; 0x400];
    text[0x00] = 0x90;
    text[0x01] = 0xc3;
    text[0x100 + 400] = 0xc3;
    image(&text)
}

// A query does not inherit the per-flow construction work of the flow
// built before it, whatever residue that build left.
#[test]
fn query_after_a_flow_that_exhausted_flow_work_is_not_refused() {
    let data = small_and_large_functions();
    let (view, _exports, imports, _classes, index) = indexes(&data);
    for flow_work in 3_000..3_200u64 {
        let mut parent = Budget::default();
        let limits = CfgLimits {
            flow_work,
            ..CfgLimits::for_budget(&parent, TEXT_RAW as u64)
        };
        let mut budget = CfgBudget::new(&mut parent, limits);
        let mut cache = FlowCache::new();
        let large = cache_query(
            &mut cache,
            &mut budget,
            &view,
            &index,
            &imports,
            TEXT_RVA + 0x100,
        );
        assert_eq!(
            large.status,
            FlowStatus::Partial(PartialReason::Resource(CfgResource::FlowWork))
        );
        let small = cache_query(&mut cache, &mut budget, &view, &index, &imports, TEXT_RVA);
        assert_eq!(small.status, FlowStatus::Complete, "flow_work {flow_work}");
        assert_eq!(cache.stats.exhausted_queries, 0);
    }
}

// A hit after a construction stopped by FlowWork, and many repeated hits,
// are limited only by the session and parent work.
#[test]
fn cache_hits_are_not_limited_by_flow_work() {
    let data = small_and_large_functions();
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits {
        flow_work: 4_000,
        ..CfgLimits::for_budget(&parent, TEXT_RAW as u64)
    };
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    let small = cache_query(&mut cache, &mut budget, &view, &index, &imports, TEXT_RVA);
    assert_eq!(small.status, FlowStatus::Complete);
    let large = cache_query(
        &mut cache,
        &mut budget,
        &view,
        &index,
        &imports,
        TEXT_RVA + 0x100,
    );
    assert_eq!(
        large.status,
        FlowStatus::Partial(PartialReason::Resource(CfgResource::FlowWork))
    );
    let session_before = budget.session_work();
    for _ in 0..5_000 {
        let hit = cache_query(&mut cache, &mut budget, &view, &index, &imports, TEXT_RVA);
        assert_eq!(hit.status, FlowStatus::Complete);
    }
    assert_eq!(cache.stats.hits, 5_000);
    assert_eq!(cache.stats.exhausted_queries, 0);
    // Query work still accumulates in the session.
    assert!(budget.session_work() > session_before + 5_000 * 4);
}

// Session and parent work still bound the queries.
#[test]
fn queries_stop_on_session_or_parent_work() {
    let data = small_and_large_functions();
    let (view, _exports, imports, _classes, index) = indexes(&data);
    for parent_limit in [None, Some(200_000u64)] {
        let mut parent = Budget::new(Limits {
            work: parent_limit.unwrap_or(Limits::default().work),
            ..Limits::default()
        });
        let used = parent.used().work;
        let limits = CfgLimits {
            session_work: if parent_limit.is_some() {
                1 << 30
            } else {
                used + 20_000
            },
            flow_work: 4_000,
            ..CfgLimits::default()
        };
        let mut budget = CfgBudget::new(&mut parent, limits);
        let mut cache = FlowCache::new();
        let mut last = FlowStatus::Complete;
        for _ in 0..100_000 {
            let flow = cache_query(&mut cache, &mut budget, &view, &index, &imports, TEXT_RVA);
            if flow.status != FlowStatus::Complete {
                last = flow.status;
                break;
            }
        }
        let expected = if parent_limit.is_some() {
            CfgResource::ParentWork
        } else {
            CfgResource::SessionWork
        };
        assert_eq!(last, FlowStatus::Partial(PartialReason::Resource(expected)));
        assert_eq!(cache.stats.exhausted_queries, 1);
        assert_eq!(cache.len(), 1);
    }
}

// An edge quota that cuts a block's mandatory successors must not leave
// blocks without them.
#[test]
fn edge_quota_never_leaves_blocks_without_successors() {
    let data = image(&[0x74, 0x01, 0xc3, 0xc3]);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    for max_edges in [0u32, 1, 2] {
        let mut parent = Budget::default();
        let limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
        let mut budget = CfgBudget::new(&mut parent, limits);
        let lease = budget
            .build_flow(
                &view,
                &index,
                &imports,
                Va(BASE + u64::from(TEXT_RVA)),
                FlowOptions {
                    max_edges,
                    ..FlowOptions::default()
                },
                bpl_xref::cfg::BuildKind::InitialDecode,
            )
            .unwrap();
        check_snapshot(&view, &lease);
        if max_edges < 2 {
            assert_eq!(
                lease.status,
                FlowStatus::Partial(PartialReason::Resource(CfgResource::Edges))
            );
            assert!(lease.blocks.is_empty());
            assert_eq!(lease.live_bytes, 0);
        } else {
            assert_eq!(lease.status, FlowStatus::Complete);
        }
    }
}

// Every temporary quota that fails during finalization leaves either a
// complete flow or a coherent one, and the block index always matches the
// blocks.
#[test]
fn finalization_failures_at_every_temporary_quota_stay_coherent() {
    let mut text = Vec::new();
    for _ in 0..12 {
        text.extend_from_slice(&[0xe8, 0, 0, 0, 0, 0x74, 0x01, 0xc3, 0xff, 0xd0]);
    }
    text.push(0xc3);
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let mut reasons = std::collections::BTreeSet::new();
    for temp in (0..60_000u64).step_by(11) {
        let mut parent = Budget::default();
        let limits = CfgLimits {
            temp_live_bytes: temp,
            ..CfgLimits::default()
        };
        let mut budget = CfgBudget::new(&mut parent, limits);
        let lease = lease_for(&mut budget, &view, &index, &imports, TEXT_RVA);
        check_snapshot(&view, &lease);
        assert_eq!(lease.block_starts().len(), lease.blocks.len());
        reasons.insert(format!("{:?}", lease.status));
    }
    assert!(reasons.contains("Complete"));
    assert!(reasons.contains("Partial(Resource(TempMemory))"));
}

// A work quota that runs out while calls, references or edges are being
// generated leaves no block without its successors.
#[test]
fn finalization_work_failures_stay_coherent() {
    let mut text = Vec::new();
    for _ in 0..12 {
        text.extend_from_slice(&[0xe8, 0, 0, 0, 0, 0x74, 0x01, 0xc3, 0xff, 0xd0]);
    }
    text.push(0xc3);
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let mut reasons = std::collections::BTreeSet::new();
    let mut nonempty_partial = 0;
    for flow_work in (0..40_000u64).step_by(5) {
        let mut parent = Budget::default();
        let limits = CfgLimits {
            flow_work,
            ..CfgLimits::default()
        };
        let mut budget = CfgBudget::new(&mut parent, limits);
        let lease = lease_for(&mut budget, &view, &index, &imports, TEXT_RVA);
        check_snapshot(&view, &lease);
        assert_eq!(lease.block_starts().len(), lease.blocks.len());
        if lease.status != FlowStatus::Complete && !lease.blocks.is_empty() {
            nonempty_partial += 1;
        }
        reasons.insert(format!("{:?}", lease.status));
    }
    assert!(reasons.contains("Complete"));
    assert!(reasons.contains("Partial(Resource(FlowWork))"));
    assert!(nonempty_partial > 0);
}

/// `jz 0x1020; jmp 0x1006`, where 0x1006 lies inside `mov eax, imm32` at
/// 0x1005, plus paths that keep the block list longer than three blocks.
fn target_inside_a_late_instruction() -> Vec<u8> {
    let mut text = vec![0u8; 0x40];
    text[0x00..0x02].copy_from_slice(&[0x74, 0x1e]);
    text[0x02..0x04].copy_from_slice(&[0xeb, 0x02]);
    text[0x05] = 0xb8;
    text[0x06..0x08].copy_from_slice(&[0xeb, 0x28]);
    text[0x0a..0x0c].copy_from_slice(&[0xeb, 0x25]);
    text[0x20..0x22].copy_from_slice(&[0xeb, 0xe3]);
    text[0x30..0x32].copy_from_slice(&[0xb0, 0xc3]);
    text[0x32] = 0xc3;
    text
}

fn build_with_max_blocks(data: &[u8], max_blocks: u32) -> Snapshot {
    let (view, _exports, imports, _classes, index) = indexes(data);
    let mut parent = Budget::default();
    let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
    let lease = budget
        .build_flow(
            &view,
            &index,
            &imports,
            Va(BASE + u64::from(TEXT_RVA)),
            FlowOptions {
                max_blocks,
                ..FlowOptions::default()
            },
            BuildKind::InitialDecode,
        )
        .unwrap();
    check_snapshot(&view, &lease);
    Snapshot::from_flow(&lease)
}

// A target inside an instruction is InsideInstruction only while that
// instruction is in a block of the flow. When the block quota leaves it out,
// the target is Deferred and the flow is partial by Blocks.
#[test]
fn inside_instruction_target_is_deferred_when_its_instruction_has_no_block() {
    let data = image(&target_inside_a_late_instruction());
    let full = build_with_max_blocks(&data, 100);
    assert!(full.block_index.contains(&0x1005));
    assert!(full.unresolved.iter().any(|edge| {
        edge.site_rva == 0x1002
            && edge.target_rva == 0x1006
            && edge.reason == UnresolvedReason::InsideInstruction
    }));

    let cut = build_with_max_blocks(&data, 3);
    assert_eq!(
        cut.status,
        FlowStatus::Partial(PartialReason::Resource(CfgResource::Blocks))
    );
    assert!(!cut.block_index.contains(&0x1005));
    assert!(
        cut.unresolved
            .iter()
            .all(|edge| edge.reason != UnresolvedReason::InsideInstruction)
    );
    assert!(cut.unresolved.iter().any(|edge| {
        edge.site_rva == 0x1002
            && edge.target_rva == 0x1006
            && edge.reason == UnresolvedReason::Deferred
    }));
}

// The same for an address that is no branch target.
#[test]
fn a_held_address_is_deferred_when_the_instruction_around_it_has_no_block() {
    // push 0x401011 / je 0x1010 / nop / ret, and mov edi, 0x90909090 / ret at
    // 0x1010.
    let mut text = vec![0x68, 0x11, 0x10, 0x40, 0x00, 0x74, 0x09, 0x90, 0xc3];
    text.resize(0x10, 0xcc);
    text.extend_from_slice(&[0xbf, 0x90, 0x90, 0x90, 0x90, 0xc3]);
    let data = image(&text);
    let blocks = PartialReason::Resource(CfgResource::Blocks);
    for (max_blocks, status, reason) in [
        (
            100,
            PartialReason::StructuralConflict,
            UnresolvedReason::InsideInstruction,
        ),
        (2, blocks, UnresolvedReason::Deferred),
    ] {
        let flow = build_with_max_blocks(&data, max_blocks);
        assert_eq!(flow.status, FlowStatus::Partial(status));
        let held = |edge: &&UnresolvedEdge| edge.site_rva == 0x1000;
        let found: Vec<&UnresolvedEdge> = flow.unresolved.iter().filter(held).collect();
        assert_eq!(found.len(), 1);
        assert_eq!((found[0].target_rva, found[0].reason), (0x1011, reason));
    }
}

// Every block quota over overlapping code keeps InsideInstruction targets
// inside an instruction of the flow (checked by check_snapshot).
#[test]
fn block_quota_over_overlapping_code_keeps_references_checkable() {
    let mut texts = vec![target_inside_a_late_instruction()];
    let mut dense = Vec::new();
    for step in 0..24u8 {
        dense.extend_from_slice(&[0x74, 0x03 + step % 3, 0xb8, 0xeb, 0xfb, 0x90, 0x90]);
    }
    dense.push(0xc3);
    texts.push(dense);
    let mut deferred = 0;
    for text in texts {
        let data = image(&text);
        for max_blocks in 0..64 {
            let flow = build_with_max_blocks(&data, max_blocks);
            if flow.status == FlowStatus::Partial(PartialReason::Resource(CfgResource::Blocks))
                && flow
                    .unresolved
                    .iter()
                    .any(|edge| edge.reason == UnresolvedReason::Deferred)
            {
                deferred += 1;
            }
        }
    }
    assert!(deferred > 0);
}

// Both kinds that can start a flow are charged to the per-flow quota while
// decoding, so the flow stops with a coherent prefix.
#[test]
fn every_build_kind_is_bounded_by_flow_work() {
    let mut text = vec![0x90u8; 0x1800];
    text.push(0xc3);
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    for kind in [BuildKind::InitialDecode, BuildKind::Reconstruction] {
        let mut parent = Budget::default();
        let limits = CfgLimits {
            flow_work: 20_000,
            session_work: 1 << 30,
            redecode_work: 1 << 30,
            ..CfgLimits::for_budget(&parent, TEXT_RAW as u64)
        };
        let mut budget = CfgBudget::new(&mut parent, limits);
        let lease = budget
            .build_flow(
                &view,
                &index,
                &imports,
                Va(BASE + u64::from(TEXT_RVA)),
                FlowOptions::default(),
                kind,
            )
            .unwrap();
        check_snapshot(&view, &lease);
        assert_eq!(
            lease.status,
            FlowStatus::Partial(PartialReason::Resource(CfgResource::FlowWork))
        );
        assert!(!lease.blocks.is_empty(), "{kind:?}");
        assert!(budget.flow_work() <= 20_000, "{kind:?}");
        assert!(budget.session_work() <= 20_000, "{kind:?}");
    }
}

// With equal session and flow quotas the session quota is reported, at the
// check before a charge and at the record after it.
#[test]
fn equal_session_and_flow_quotas_report_session_work() {
    let mut text = vec![0x90u8; 0x1800];
    text.push(0xc3);
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    for quota in (2_000..20_000u64).step_by(997) {
        let mut parent = Budget::default();
        let limits = CfgLimits {
            flow_work: quota,
            session_work: quota,
            ..CfgLimits::for_budget(&parent, TEXT_RAW as u64)
        };
        let mut budget = CfgBudget::new(&mut parent, limits);
        let lease = lease_for(&mut budget, &view, &index, &imports, TEXT_RVA);
        check_snapshot(&view, &lease);
        assert_eq!(
            lease.status,
            FlowStatus::Partial(PartialReason::Resource(CfgResource::SessionWork)),
            "quota {quota}"
        );
    }
}
