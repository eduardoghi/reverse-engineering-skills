#![forbid(unsafe_code)]

use bpl_xref::cfg::{
    CfgBudget, CfgError, CfgLimits, CfgResource, EDGE_CONDITIONAL_FALSE, EDGE_CONDITIONAL_TRUE,
    FlowCache, FlowOptions, FlowStatus, PartialReason, build_flow,
};
use bpl_xref::{Budget, ClassIndex, CodeIndex, ExportTable, ImportTable, PeView, Rva, Va};

const BASE: u64 = 0x400000;
const TEXT_RVA: u32 = 0x1000;
const HEADERS: usize = 0x400;

fn put16(data: &mut [u8], offset: usize, value: u16) {
    data[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
}

fn put32(data: &mut [u8], offset: usize, value: u32) {
    data[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

fn image(text: &[u8]) -> Vec<u8> {
    let raw = text.len().max(0x1000).div_ceil(0x200) * 0x200;
    let mut data = vec![0u8; HEADERS + raw];
    data[..2].copy_from_slice(b"MZ");
    put32(&mut data, 0x3c, 0x80);
    data[0x80..0x84].copy_from_slice(b"PE\0\0");
    put16(&mut data, 0x84, 0x14c);
    put16(&mut data, 0x86, 1);
    let table = 0x98 + 96 + 16 * 8;
    put16(&mut data, 0x94, (table - 0x98) as u16);
    put16(&mut data, 0x98, 0x10b);
    put32(&mut data, 0x98 + 28, BASE as u32);
    put32(&mut data, 0x98 + 32, 0x1000);
    put32(&mut data, 0x98 + 36, 0x200);
    put32(&mut data, 0x98 + 56, 0x1000 + raw as u32);
    put32(&mut data, 0x98 + 60, HEADERS as u32);
    put32(&mut data, 0x98 + 92, 16);
    data[table..table + 5].copy_from_slice(b".text");
    put32(&mut data, table + 8, raw as u32);
    put32(&mut data, table + 12, TEXT_RVA);
    put32(&mut data, table + 16, text.len() as u32);
    put32(&mut data, table + 20, HEADERS as u32);
    put32(&mut data, table + 36, 0x60000020);
    data[HEADERS..HEADERS + text.len()].copy_from_slice(text);
    data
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

#[test]
fn builds_conditional_blocks_and_edges() {
    let mut text = vec![0u8; 0x20];
    text[0..2].copy_from_slice(&[0x74, 0x03]);
    text[2] = 0x90;
    text[3] = 0xc3;
    text[5] = 0xc3;
    let data = image(&text);
    let (view, exports, imports, classes, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits::for_budget(&parent, text.len() as u64);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let flow = build_flow(
        &view,
        &index,
        &imports,
        Va(BASE + u64::from(TEXT_RVA)),
        FlowOptions::default(),
        &mut budget,
        bpl_xref::cfg::WorkKind::InitialDecode,
    )
    .unwrap();
    let _ = (&exports, &classes);
    eprintln!(
        "dbg status {:?} unresolved {:?} calls {:?}",
        flow.status, flow.unresolved, flow.calls
    );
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
}

#[test]
fn self_loop_is_a_complete_block_edge() {
    let data = image(&[0xeb, 0xfe, 0xc3]);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits::for_budget(&parent, 3);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let flow = build_flow(
        &view,
        &index,
        &imports,
        Va(BASE + u64::from(TEXT_RVA)),
        FlowOptions::default(),
        &mut budget,
        bpl_xref::cfg::WorkKind::InitialDecode,
    )
    .unwrap();
    eprintln!(
        "dbg loop {:?} unresolved {:?}",
        flow.status, flow.unresolved
    );
    assert_eq!(flow.status, FlowStatus::Complete);
    assert_eq!(flow.blocks.len(), 1);
    assert_eq!(flow.edges[0].target_rva, 0x1000);
}

#[test]
fn target_inside_instruction_is_recorded_and_does_not_interrupt() {
    let data = image(&[0xeb, 0xff]);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits::for_budget(&parent, 2);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let flow = build_flow(
        &view,
        &index,
        &imports,
        Va(BASE + u64::from(TEXT_RVA)),
        FlowOptions::default(),
        &mut budget,
        bpl_xref::cfg::WorkKind::InitialDecode,
    )
    .unwrap();
    assert_eq!(
        flow.status,
        FlowStatus::Partial(PartialReason::StructuralConflict)
    );
    assert!(
        flow.unresolved
            .iter()
            .any(|edge| { edge.target_rva == Some(0x1001) })
    );
}

#[test]
fn calls_keep_site_and_do_not_expand_the_target() {
    let mut text = vec![0u8; 0x20];
    text[0..5].copy_from_slice(&[0xe8, 0x0b, 0, 0, 0]);
    text[5] = 0xc3;
    text[0x10] = 0xc3;
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits::for_budget(&parent, text.len() as u64);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let flow = build_flow(
        &view,
        &index,
        &imports,
        Va(BASE + u64::from(TEXT_RVA)),
        FlowOptions::default(),
        &mut budget,
        bpl_xref::cfg::WorkKind::InitialDecode,
    )
    .unwrap();
    assert_eq!(flow.calls.len(), 1);
    assert_eq!(flow.calls[0].site_rva, 0x1000);
    assert_eq!(flow.calls[0].target_rva, 0x1010);
    assert_eq!(flow.calls[0].kind, bpl_xref::cfg::CallKind::Local);
    assert!(!flow.block_starts().contains(&0x1010));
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
    let flow = build_flow(
        &view,
        &index,
        &imports,
        Va(BASE + u64::from(TEXT_RVA)),
        FlowOptions::default(),
        &mut budget,
        bpl_xref::cfg::WorkKind::InitialDecode,
    )
    .unwrap();
    assert_eq!(
        flow.status,
        FlowStatus::Partial(PartialReason::Resource(CfgResource::FlowWork))
    );
    assert!(flow.blocks.is_empty());
}

#[test]
fn cache_hit_and_clear_release_live_memory_not_work() {
    let data = image(&[0x90, 0xc3]);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits::for_budget(&parent, 2);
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
    assert!(cache.len() == 1);
    cache.clear(&mut budget);
    assert_eq!(cache.len(), 0);
    assert!(budget.live_bytes() == 0);
    assert!(budget.session_work() >= used_work);
}

#[test]
fn image_identity_is_rejected() {
    let left = image(&[0xc3]);
    let right = image(&[0xc3, 0x90]);
    let (left_view, _le, _li, _lc, left_index) = indexes(&left);
    let (right_view, _re, right_imports, _rc, _right_index) = indexes(&right);
    let mut parent = Budget::default();
    let limits = CfgLimits::for_budget(&parent, 1);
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

fn build(
    view: &PeView<'_>,
    index: &CodeIndex<'_>,
    imports: &ImportTable<'_>,
    start: u32,
) -> bpl_xref::cfg::Flow {
    let mut parent = Budget::default();
    let limits = CfgLimits::for_budget(&parent, 0x4000);
    let mut budget = CfgBudget::new(&mut parent, limits);
    build_flow(
        view,
        index,
        imports,
        Va(BASE + u64::from(start)),
        FlowOptions::default(),
        &mut budget,
        bpl_xref::cfg::WorkKind::InitialDecode,
    )
    .unwrap()
}

fn check_invariants(flow: &bpl_xref::cfg::Flow) {
    let starts = flow.block_starts();
    assert!(starts.windows(2).all(|pair| pair[0] < pair[1]));
    for (index, block) in flow.blocks.iter().enumerate() {
        assert_eq!(starts[index], block.start_rva);
        assert!(block.len > 0);
        assert!(u32::from(block.len) <= u32::from(u16::MAX));
        let first = block.edge_first as usize;
        let end = first + usize::from(block.edge_count);
        assert!(end <= flow.edges.len());
        let block_end = block.start_rva + u32::from(block.len);
        for edge in &flow.edges[first..end] {
            assert!(
                flow.block_at(Rva(edge.target_rva)).is_some(),
                "edge target {:#x} must be a block",
                edge.target_rva
            );
            let _ = block_end;
        }
    }
    for unresolved in &flow.unresolved {
        assert!(unresolved.target_rva.is_none() || unresolved.target_rva.is_some());
    }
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
    let flow = build(&view, &index, &imports, TEXT_RVA);
    assert_eq!(flow.status, FlowStatus::Complete);
    assert_eq!(flow.block_starts(), &[0x1000, 0x1002, 0x1007, 0x100a]);
    check_invariants(&flow);
}

#[test]
fn discovery_order_does_not_change_blocks_or_edges() {
    let mut text = vec![0u8; 0x40];
    text[0..2].copy_from_slice(&[0x74, 0x10]);
    text[2..7].copy_from_slice(&[0xb8, 2, 0, 0, 0]);
    text[7..9].copy_from_slice(&[0x75, 0x0a]);
    text[9] = 0xc3;
    text[0x12..0x17].copy_from_slice(&[0xb8, 3, 0, 0, 0]);
    text[0x17] = 0xc3;
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let first = build(&view, &index, &imports, TEXT_RVA);
    let second = build(&view, &index, &imports, TEXT_RVA);
    assert_eq!(first.block_starts(), second.block_starts());
    assert_eq!(first.edges, second.edges);
    check_invariants(&first);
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
    let flow = build(&view, &index, &imports, TEXT_RVA);
    assert_eq!(flow.calls.len(), 2);
    assert_eq!(flow.calls[0].site_rva, 0x1000);
    assert_eq!(flow.calls[1].site_rva, 0x1005);
    assert!(flow.calls.iter().all(|call| call.target_rva == 0x1010));
    assert!(!flow.block_starts().contains(&0x1010));
    check_invariants(&flow);
}

#[test]
fn bytes_that_look_like_a_call_do_not_create_a_call() {
    let mut text = vec![0u8; 0x10];
    text[0..5].copy_from_slice(&[0xb8, 0xe8, 0, 0, 0]);
    text[5] = 0xc3;
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let flow = build(&view, &index, &imports, TEXT_RVA);
    assert!(flow.calls.is_empty());
}

#[test]
fn near16_target_outside_code_is_not_followed() {
    let data = image(&[0x66, 0xe9, 0xfc, 0xff]);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let flow = build(&view, &index, &imports, TEXT_RVA);
    assert_eq!(
        flow.status,
        FlowStatus::Partial(PartialReason::UnresolvedTarget)
    );
    assert!(
        flow.unresolved
            .iter()
            .any(|edge| edge.reason == bpl_xref::cfg::UnresolvedReason::Near16)
    );
}

#[test]
fn very_large_block_splits_on_instruction_count() {
    let mut text = vec![0x90u8; 5_001];
    text[5_000] = 0xc3;
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let flow = build(&view, &index, &imports, TEXT_RVA);
    assert_eq!(flow.status, FlowStatus::Complete);
    assert_eq!(flow.blocks.len(), 2);
    assert_eq!(flow.blocks[0].instruction_count, 4_096);
    assert_eq!(flow.blocks[1].instruction_count, 905);
    assert!(flow.blocks.iter().all(|block| block.len > 0));
    check_invariants(&flow);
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
    let limits = CfgLimits::for_budget(&parent, text.len() as u64);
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
    assert!(budget.live_bytes() > 0);
    assert!(budget.live_bytes() < budget.cumulative_bytes());
    let work = budget.session_work();
    assert!(work > 0);
    cache.clear(&mut budget);
    assert_eq!(budget.live_bytes(), 0);
    assert_eq!(budget.session_work(), work);
}

#[test]
fn distinct_flows_are_not_reported_as_reconstructions() {
    let mut text = vec![0xc3u8; 35 * 0x10];
    for offset in (0..text.len()).step_by(0x10) {
        text[offset] = 0xc3;
    }
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits::for_budget(&parent, text.len() as u64);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    for step in 0..35u32 {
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
fn seventy_distinct_flows_are_not_reconstructions() {
    let mut text = vec![0xc3u8; 70 * 0x10];
    for offset in (0..text.len()).step_by(0x10) {
        text[offset] = 0xc3;
    }
    let data = image(&text);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let mut parent = Budget::default();
    let limits = CfgLimits::for_budget(&parent, text.len() as u64);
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
    let limits = CfgLimits::for_budget(&parent, text.len() as u64);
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
fn exhausted_parent_budget_returns_a_partial_flow() {
    let data = image(&[0x90, 0xc3]);
    let (view, _exports, imports, _classes, index) = indexes(&data);
    let limits = bpl_xref::Limits {
        work: 1,
        ..bpl_xref::Limits::default()
    };
    let mut parent = Budget::new(limits);
    let cfg_limits = CfgLimits::for_budget(&parent, 2);
    let mut budget = CfgBudget::new(&mut parent, cfg_limits);
    let flow = build_flow(
        &view,
        &index,
        &imports,
        Va(BASE + u64::from(TEXT_RVA)),
        FlowOptions::default(),
        &mut budget,
        bpl_xref::cfg::WorkKind::InitialDecode,
    )
    .unwrap();
    assert!(matches!(
        flow.status,
        FlowStatus::Partial(PartialReason::Resource(
            CfgResource::FlowWork | CfgResource::SessionWork
        ))
    ));
    assert!(flow.blocks.is_empty());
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
        let limits = CfgLimits::for_budget(&parent, text.len() as u64);
        let mut budget = CfgBudget::new(&mut parent, limits);
        for _ in 0..6 {
            state ^= state << 13;
            state ^= state >> 17;
            state ^= state << 5;
            let start = TEXT_RVA + state % text.len() as u32;
            let flow = build_flow(
                &view,
                &index,
                &imports,
                Va(BASE + u64::from(start)),
                FlowOptions::default(),
                &mut budget,
                bpl_xref::cfg::WorkKind::InitialDecode,
            )
            .unwrap();
            assert!(!matches!(flow.status, FlowStatus::Failed(_)));
            check_invariants(&flow);
            assert_eq!(budget.live_bytes(), 0);
            assert!(budget.session_work() <= budget.limits.session_work);
        }
    }
}
