#![forbid(unsafe_code)]

//! Accounted re-decoding of flow blocks.

use bpl_xref::cfg::{
    CfgBudget, CfgError, CfgLimits, CfgResource, FlowCache, FlowOptions, FlowStatus, InstructionAt,
    MAX_BLOCK_INSTRUCTIONS, RedecodeKind, Visit,
};
use bpl_xref::{Budget, ClassIndex, CodeIndex, ExportTable, ImportTable, PeView, Va};

const BASE: u64 = 0x40_0000;
const HEADERS: usize = 0x400;
const OPTIONAL: usize = 0x98;
const TEXT_RVA: u32 = 0x1000;
const TEXT_RAW: usize = 0x2000;
const DATA_RVA: u32 = 0x4000;
const DATA_RAW: usize = 0x1000;
const IMAGE_SIZE: u32 = 0x5000;
const EXPORT_RVA: u32 = 0x4100;
const IMPORT_RVA: u32 = 0x4800;

fn put16(data: &mut [u8], offset: usize, value: u16) {
    data[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
}

fn put32(data: &mut [u8], offset: usize, value: u32) {
    data[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

/// A PE32 image with one executable section, one data section, any number
/// of named exports and at most one import.
struct Pe {
    text: Vec<u8>,
    /// Virtual size of the executable section. Above `TEXT_RAW`, the tail
    /// has no file bytes.
    text_virtual: u32,
    data: Vec<u8>,
    exports: Vec<(String, u32)>,
    /// Imported name and the RVA of its IAT slot.
    import: Option<(String, u32)>,
}

impl Pe {
    fn new() -> Self {
        Self {
            text: vec![0xcc; TEXT_RAW],
            text_virtual: TEXT_RAW as u32,
            data: vec![0; DATA_RAW],
            exports: Vec::new(),
            import: None,
        }
    }

    fn code(&mut self, rva: u32, bytes: &[u8]) -> &mut Self {
        let offset = (rva - TEXT_RVA) as usize;
        self.text[offset..offset + bytes.len()].copy_from_slice(bytes);
        self
    }

    fn build(&self) -> Vec<u8> {
        let mut data = vec![0u8; HEADERS + TEXT_RAW + DATA_RAW];
        data[..2].copy_from_slice(b"MZ");
        put32(&mut data, 0x3c, 0x80);
        data[0x80..0x84].copy_from_slice(b"PE\0\0");
        put16(&mut data, 0x84, 0x14c);
        put16(&mut data, 0x86, 2);
        let table = OPTIONAL + 96 + 16 * 8;
        put16(&mut data, 0x94, (table - OPTIONAL) as u16);
        put16(&mut data, 0x96, 0x2102);
        put16(&mut data, OPTIONAL, 0x10b);
        put32(&mut data, OPTIONAL + 28, BASE as u32);
        put32(&mut data, OPTIONAL + 32, 0x1000);
        put32(&mut data, OPTIONAL + 36, 0x200);
        put32(&mut data, OPTIONAL + 56, IMAGE_SIZE);
        put32(&mut data, OPTIONAL + 60, HEADERS as u32);
        put32(&mut data, OPTIONAL + 92, 16);
        let text = table;
        data[text..text + 5].copy_from_slice(b".text");
        put32(&mut data, text + 8, self.text_virtual);
        put32(&mut data, text + 12, TEXT_RVA);
        put32(&mut data, text + 16, TEXT_RAW as u32);
        put32(&mut data, text + 20, HEADERS as u32);
        put32(&mut data, text + 36, 0x6000_0020);
        let section = table + 40;
        data[section..section + 5].copy_from_slice(b".data");
        put32(&mut data, section + 8, DATA_RAW as u32);
        put32(&mut data, section + 12, DATA_RVA);
        put32(&mut data, section + 16, DATA_RAW as u32);
        put32(&mut data, section + 20, (HEADERS + TEXT_RAW) as u32);
        put32(&mut data, section + 36, 0xc000_0040);
        let text_offset = HEADERS;
        data[text_offset..text_offset + TEXT_RAW].copy_from_slice(&self.text);
        let data_offset = HEADERS + TEXT_RAW;
        data[data_offset..data_offset + DATA_RAW].copy_from_slice(&self.data);
        let at = |rva: u32| data_offset + (rva - DATA_RVA) as usize;
        if !self.exports.is_empty() {
            put32(&mut data, OPTIONAL + 96, EXPORT_RVA);
            put32(&mut data, OPTIONAL + 100, 0x28);
            let count = self.exports.len() as u32;
            let eat = EXPORT_RVA + 0x40;
            let names = eat + 4 * count;
            let ordinals = names + 4 * count;
            let mut strings = ordinals + 2 * count;
            let header = at(EXPORT_RVA);
            put32(&mut data, header + 16, 1);
            put32(&mut data, header + 20, count);
            put32(&mut data, header + 24, count);
            put32(&mut data, header + 28, eat);
            put32(&mut data, header + 32, names);
            put32(&mut data, header + 36, ordinals);
            let mut sorted: Vec<(usize, &(String, u32))> =
                self.exports.iter().enumerate().collect();
            sorted.sort_by(|a, b| a.1.0.cmp(&b.1.0));
            for (index, (name, rva)) in self.exports.iter().enumerate() {
                let _ = name;
                put32(&mut data, at(eat + 4 * index as u32), *rva);
            }
            for (position, (index, (name, _))) in sorted.into_iter().enumerate() {
                put32(&mut data, at(names + 4 * position as u32), strings);
                put16(&mut data, at(ordinals + 2 * position as u32), index as u16);
                let offset = at(strings);
                data[offset..offset + name.len()].copy_from_slice(name.as_bytes());
                strings += name.len() as u32 + 1;
            }
        }
        if let Some((name, slot)) = &self.import {
            put32(&mut data, OPTIONAL + 104, IMPORT_RVA);
            put32(&mut data, OPTIONAL + 108, 40);
            let lookup = IMPORT_RVA + 0x40;
            let module = IMPORT_RVA + 0x60;
            let hint = IMPORT_RVA + 0x80;
            put32(&mut data, at(IMPORT_RVA), lookup);
            put32(&mut data, at(IMPORT_RVA + 12), module);
            put32(&mut data, at(IMPORT_RVA + 16), *slot);
            put32(&mut data, at(lookup), hint);
            let offset = at(module);
            data[offset..offset + 13].copy_from_slice(b"KERNEL32.dll\0");
            let offset = at(hint + 2);
            data[offset..offset + name.len()].copy_from_slice(name.as_bytes());
            let iat = if (TEXT_RVA..TEXT_RVA + TEXT_RAW as u32).contains(slot) {
                HEADERS + (*slot - TEXT_RVA) as usize
            } else {
                at(*slot)
            };
            put32(&mut data, iat, hint);
            put32(&mut data, iat + 4, 0);
        }
        data
    }
}

struct Indexes<'a> {
    view: PeView<'a>,
    exports: ExportTable<'a>,
    imports: ImportTable<'a>,
    classes: ClassIndex,
}

fn parse(data: &[u8]) -> (Indexes<'_>, Budget) {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let exports = ExportTable::parse(&view, &mut budget).unwrap();
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    let classes = ClassIndex::discover(&view, &mut budget).unwrap();
    (
        Indexes {
            view,
            exports,
            imports,
            classes,
        },
        budget,
    )
}

fn code_index<'a>(indexes: &Indexes<'a>, budget: &mut Budget) -> CodeIndex<'a> {
    CodeIndex::build(
        &indexes.view,
        &indexes.exports,
        &indexes.imports,
        &indexes.classes,
        budget,
    )
    .unwrap()
}

fn va(rva: u32) -> Va {
    Va(BASE + u64::from(rva))
}

/// Generated straight-line and branching code, for property checks.
fn generated(state: &mut u64) -> Vec<u8> {
    let mut next = || {
        *state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (*state >> 33) as u32
    };
    let mut text = Vec::new();
    while text.len() < 0x180 {
        match next() % 10 {
            0 => text.push(0x90),
            1 => text.extend_from_slice(&[0x8b, 0xc3]),
            2 => text.extend_from_slice(&[0xb8, next() as u8, next() as u8, 0, 0]),
            3 => text.extend_from_slice(&[0x74, (next() % 24) as u8]),
            4 => text.extend_from_slice(&[0x0f, 0x85, (next() % 64) as u8, 0, 0, 0]),
            5 => text.extend_from_slice(&[0xe8, (next() % 32) as u8, 0, 0, 0]),
            6 => text.extend_from_slice(&[0x81, 0xc4, next() as u8, 0, 0, 0]),
            7 => text.extend_from_slice(&[0x8d, 0x44, 0x24, next() as u8]),
            8 => text.extend_from_slice(&[0x66, 0x89, 0x45, next() as u8]),
            _ => text.push(0x50 + (next() % 8) as u8),
        }
    }
    text.push(0xc3);
    text
}

#[test]
fn block_walks_reproduce_every_block_and_byte() {
    let mut state = 0x10ca_7e00u64;
    let mut blocks_checked = 0;
    for _ in 0..200 {
        let text = generated(&mut state);
        let mut pe = Pe::new();
        pe.code(TEXT_RVA, &text);
        let data = pe.build();
        let (indexes, mut parent) = parse(&data);
        let index = code_index(&indexes, &mut parent);
        let limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
        let mut budget = CfgBudget::new(&mut parent, limits);
        let mut cache = FlowCache::new();
        let flow = cache
            .get(
                &indexes.view,
                &index,
                &indexes.imports,
                va(TEXT_RVA),
                FlowOptions::default(),
                &mut budget,
            )
            .unwrap();
        assert!(!matches!(
            flow.status,
            FlowStatus::Partial(bpl_xref::cfg::PartialReason::Resource(_))
        ));
        for block in &flow.blocks {
            let mut starts = Vec::new();
            let walk = budget
                .visit_block(
                    &indexes.view,
                    flow,
                    block,
                    RedecodeKind::Boundary,
                    |instruction| {
                        starts.push((instruction.address, instruction.len));
                        Visit::Continue
                    },
                )
                .unwrap();
            assert_eq!(walk.decoded, u32::from(block.instruction_count));
            assert!(!walk.stopped);
            let covered: u32 = starts.iter().map(|&(_, len)| u32::from(len)).sum();
            assert_eq!(covered, u32::from(block.len));
            for &(start, len) in &starts {
                for byte in 0..u64::from(len) {
                    let at = budget
                        .instruction_in_block(
                            &indexes.view,
                            flow,
                            block,
                            Va(start.0 + byte),
                            RedecodeKind::Boundary,
                        )
                        .unwrap();
                    let expected = if byte == 0 {
                        InstructionAt::Start { len }
                    } else {
                        InstructionAt::Inside { start, len }
                    };
                    assert_eq!(at, expected);
                }
            }
            let end = va(block.start_rva + u32::from(block.len));
            assert_eq!(
                budget
                    .instruction_in_block(&indexes.view, flow, block, end, RedecodeKind::Boundary)
                    .unwrap(),
                InstructionAt::NotInBlock
            );
            blocks_checked += 1;
        }
    }
    assert!(blocks_checked > 400, "{blocks_checked} blocks");
}

#[test]
fn instruction_query_is_charged_before_decoding_from_the_block_count() {
    // nop; mov eax, imm32; push eax; ret
    let mut pe = Pe::new();
    pe.code(TEXT_RVA, &[0x90, 0xb8, 1, 2, 3, 4, 0x50, 0xc3]);
    let data = pe.build();
    let (indexes, mut parent) = parse(&data);
    let index = code_index(&indexes, &mut parent);
    let limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    let flow = cache
        .get(
            &indexes.view,
            &index,
            &indexes.imports,
            va(TEXT_RVA),
            FlowOptions::default(),
            &mut budget,
        )
        .unwrap();
    let block = flow.blocks[0];
    assert_eq!(block.instruction_count, 4);
    let before = budget.stats();
    let redecode = budget.redecode_work();
    let parent_work = budget.parent_used_work();
    // Offset 3 lies inside the mov. At most four instructions start at or
    // before it, and the block has four, so four decodes are charged.
    let at = budget
        .instruction_in_block(
            &indexes.view,
            flow,
            &block,
            va(TEXT_RVA + 3),
            RedecodeKind::Boundary,
        )
        .unwrap();
    assert_eq!(
        at,
        InstructionAt::Inside {
            start: va(TEXT_RVA + 1),
            len: 5
        }
    );
    assert_eq!(budget.redecode_work() - redecode, 4 * 64);
    assert_eq!(budget.parent_used_work() - parent_work, 4 * 64);
    let after = budget.stats();
    assert_eq!(after.boundary_queries, before.boundary_queries + 1);
    assert_eq!(
        after.redecoded_instructions,
        before.redecoded_instructions + 2
    );
    // Offset 0 needs one instruction.
    let redecode = budget.redecode_work();
    budget
        .instruction_in_block(
            &indexes.view,
            flow,
            &block,
            va(TEXT_RVA),
            RedecodeKind::Semantic,
        )
        .unwrap();
    assert_eq!(budget.redecode_work() - redecode, 64);
    assert_eq!(
        budget.stats().semantic_redecodes,
        before.semantic_redecodes + 1
    );
}

#[test]
fn exhausted_redecode_quota_fails_before_decoding() {
    let mut pe = Pe::new();
    pe.code(TEXT_RVA, &[0x90, 0x90, 0x90, 0xc3]);
    let data = pe.build();
    let (indexes, mut parent) = parse(&data);
    let index = code_index(&indexes, &mut parent);
    let limits = CfgLimits {
        redecode_work: 3 * 64,
        ..CfgLimits::for_budget(&parent, TEXT_RAW as u64)
    };
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    let flow = cache
        .get(
            &indexes.view,
            &index,
            &indexes.imports,
            va(TEXT_RVA),
            FlowOptions::default(),
            &mut budget,
        )
        .unwrap();
    let block = flow.blocks[0];
    let parent_work = budget.parent_used_work();
    let mut visited = 0;
    let result = budget.visit_block(&indexes.view, flow, &block, RedecodeKind::Boundary, |_| {
        visited += 1;
        Visit::Continue
    });
    assert!(matches!(
        result,
        Err(CfgError::Exhausted(CfgResource::Redecode))
    ));
    assert_eq!(visited, 0);
    assert_eq!(budget.parent_used_work(), parent_work);
    assert_eq!(budget.stats().redecoded_instructions, 0);
    // Three instructions still fit.
    let at = budget
        .instruction_in_block(
            &indexes.view,
            flow,
            &block,
            va(TEXT_RVA + 2),
            RedecodeKind::Boundary,
        )
        .unwrap();
    assert_eq!(at, InstructionAt::Start { len: 1 });
}

#[test]
fn redecode_is_outside_the_quota_of_the_last_built_flow() {
    let mut pe = Pe::new();
    pe.code(TEXT_RVA, &[0x90, 0x90, 0xc3]);
    let data = pe.build();
    let (indexes, mut parent) = parse(&data);
    let index = code_index(&indexes, &mut parent);
    let mut budget = CfgBudget::new(
        &mut parent,
        CfgLimits::for_budget(&Budget::default(), TEXT_RAW as u64),
    );
    let flow = budget
        .build_flow(
            &indexes.view,
            &index,
            &indexes.imports,
            va(TEXT_RVA),
            FlowOptions::default(),
            bpl_xref::cfg::BuildKind::InitialDecode,
        )
        .unwrap();
    let used = budget.flow_work();
    budget
        .visit_block(
            &indexes.view,
            &flow,
            &flow.blocks[0],
            RedecodeKind::Boundary,
            |_| Visit::Continue,
        )
        .unwrap();
    assert_eq!(budget.flow_work(), used);
}

#[test]
fn foreign_flow_or_block_is_refused() {
    let mut first = Pe::new();
    first.code(TEXT_RVA, &[0x90, 0xc3]);
    let mut second = Pe::new();
    second.code(TEXT_RVA, &[0x90, 0x90, 0xc3]);
    let first = first.build();
    let second = second.build();
    let (one, mut parent) = parse(&first);
    let one_index = code_index(&one, &mut parent);
    let (two, mut other) = parse(&second);
    let two_index = code_index(&two, &mut other);
    let limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let flow = budget
        .build_flow(
            &one.view,
            &one_index,
            &one.imports,
            va(TEXT_RVA),
            FlowOptions::default(),
            bpl_xref::cfg::BuildKind::InitialDecode,
        )
        .unwrap();
    let foreign = budget
        .build_flow(
            &two.view,
            &two_index,
            &two.imports,
            va(TEXT_RVA),
            FlowOptions::default(),
            bpl_xref::cfg::BuildKind::InitialDecode,
        )
        .unwrap();
    assert!(matches!(
        budget.visit_block(
            &two.view,
            &flow,
            &flow.blocks[0],
            RedecodeKind::Boundary,
            |_| Visit::Continue
        ),
        Err(CfgError::ImageMismatch)
    ));
    // A block of another flow is not accepted even with the right image.
    assert!(matches!(
        budget.instruction_in_block(
            &one.view,
            &flow,
            &foreign.blocks[0],
            va(TEXT_RVA),
            RedecodeKind::Boundary
        ),
        Err(CfgError::Internal(_))
    ));
    let work = budget.session_work();
    assert!(matches!(
        budget.visit_range(
            &two.view,
            &flow,
            va(TEXT_RVA),
            va(TEXT_RVA + 2),
            RedecodeKind::Boundary,
            |_| Visit::Continue
        ),
        Err(CfgError::ImageMismatch)
    ));
    assert_eq!(budget.session_work(), work);
}

#[test]
fn range_crosses_blocks_and_skips_instructions_before_it() {
    // 0x1000 nop; 0x1001 jz 0x1005; 0x1003 nop; 0x1004 nop; 0x1005 mov
    // eax, imm32; 0x100a ret
    let mut pe = Pe::new();
    pe.code(
        TEXT_RVA,
        &[0x90, 0x74, 0x02, 0x90, 0x90, 0xb8, 1, 2, 3, 4, 0xc3],
    );
    let data = pe.build();
    let (indexes, mut parent) = parse(&data);
    let index = code_index(&indexes, &mut parent);
    let limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    let flow = cache
        .get(
            &indexes.view,
            &index,
            &indexes.imports,
            va(TEXT_RVA),
            FlowOptions::default(),
            &mut budget,
        )
        .unwrap();
    assert_eq!(flow.block_starts(), &[0x1000, 0x1003, 0x1005]);
    let mut seen = Vec::new();
    let walk = budget
        .visit_range(
            &indexes.view,
            flow,
            va(0x1002),
            va(0x1006),
            RedecodeKind::Semantic,
            |instruction| {
                seen.push(instruction.address.0 - BASE);
                Visit::Continue
            },
        )
        .unwrap();
    // 0x1001 starts before the range and is decoded only to reach it.
    assert_eq!(seen, vec![0x1003, 0x1004, 0x1005]);
    assert_eq!(walk.blocks, 3);
    assert_eq!(walk.visited, 3);
    assert_eq!(walk.decoded, 5);
    let mut first = None;
    let walk = budget
        .visit_range(
            &indexes.view,
            flow,
            va(0x1000),
            va(0x100b),
            RedecodeKind::Boundary,
            |instruction| {
                first = Some(instruction.address);
                Visit::Stop
            },
        )
        .unwrap();
    assert!(walk.stopped);
    assert_eq!(walk.decoded, 1);
    assert_eq!(first, Some(va(0x1000)));
}

#[test]
fn range_above_the_instruction_cap_is_refused_before_any_charge() {
    let mut text = vec![0x90u8; MAX_BLOCK_INSTRUCTIONS as usize + 8];
    *text.last_mut().unwrap() = 0xc3;
    let mut pe = Pe::new();
    pe.code(TEXT_RVA, &text);
    let data = pe.build();
    let (indexes, mut parent) = parse(&data);
    let index = code_index(&indexes, &mut parent);
    let limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    let flow = cache
        .get(
            &indexes.view,
            &index,
            &indexes.imports,
            va(TEXT_RVA),
            FlowOptions::default(),
            &mut budget,
        )
        .unwrap();
    assert_eq!(flow.status, FlowStatus::Complete);
    assert_eq!(flow.blocks.len(), 2);
    let work = budget.session_work();
    let end = va(TEXT_RVA + text.len() as u32);
    assert!(matches!(
        budget.visit_range(
            &indexes.view,
            flow,
            va(TEXT_RVA),
            end,
            RedecodeKind::Boundary,
            |_| Visit::Continue
        ),
        Err(CfgError::Exhausted(CfgResource::Instructions))
    ));
    assert_eq!(budget.session_work(), work);
    // The second block alone fits.
    let second = va(flow.blocks[1].start_rva);
    let walk = budget
        .visit_range(
            &indexes.view,
            flow,
            second,
            end,
            RedecodeKind::Boundary,
            |_| Visit::Continue,
        )
        .unwrap();
    assert_eq!(walk.visited, u32::from(flow.blocks[1].instruction_count));
}

#[test]
fn locate_profile_equals_the_default_and_no_flow_is_exhaustive() {
    assert_eq!(FlowOptions::LOCATE, FlowOptions::default());
    let mut pe = Pe::new();
    pe.code(TEXT_RVA, &[0x90, 0xc3]);
    let data = pe.build();
    let (indexes, mut parent) = parse(&data);
    let index = code_index(&indexes, &mut parent);
    let limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    let flow = cache
        .get(
            &indexes.view,
            &index,
            &indexes.imports,
            va(TEXT_RVA),
            FlowOptions::LOCATE,
            &mut budget,
        )
        .unwrap();
    assert_eq!(flow.status, FlowStatus::Complete);
    assert!(flow.unresolved.is_empty());
    assert!(!flow.exhaustive());
}
