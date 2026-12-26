#![forbid(unsafe_code)]

//! Accounted re-decoding of flow blocks and location queries.

use std::mem::size_of;

use bpl_xref::cfg::{
    CfgBudget, CfgError, CfgLimits, CfgResource, FlowCache, FlowOptions, FlowStatus, InstructionAt,
    MAX_BLOCK_INSTRUCTIONS, RedecodeKind, Unfollowed, UnresolvedReason, Visit,
};
use bpl_xref::locate::{
    Coverage, DataEvidence, DecodedAt, Exhaustion, Locator, MAX_BATCH_FLOWS, Owner, Place, Symbol,
};
use bpl_xref::{
    Budget, ClassIndex, CodeIndex, Error, ExportKind, ExportTable, ImportTable, ImportTarget,
    Limits, PeView, Va,
};

#[path = "support/locate_images.rs"]
mod locate_images;
use locate_images::*;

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
fn locate_profile_recovers_structures_and_only_it_is_exhaustive() {
    let default = FlowOptions::default();
    assert!(!default.include_exceptions && !default.include_jump_tables);
    assert_eq!(
        FlowOptions::LOCATE,
        FlowOptions {
            include_exceptions: true,
            include_jump_tables: true,
            ..default
        }
    );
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
    assert!(flow.exhaustive());
    for options in [
        default,
        FlowOptions {
            include_jump_tables: true,
            ..default
        },
        FlowOptions {
            include_exceptions: true,
            ..default
        },
    ] {
        let flow = cache
            .get(
                &indexes.view,
                &index,
                &indexes.imports,
                va(TEXT_RVA),
                options,
                &mut budget,
            )
            .unwrap();
        assert_eq!(flow.status, FlowStatus::Complete);
        assert!(!flow.exhaustive(), "{options:?}");
    }
}

/// A jump to another function is something that a flow does not follow, and
/// yet leaves it exhaustive, unless the flow has something else.
#[test]
fn a_flow_that_leaves_for_another_function_is_still_exhaustive() {
    const OTHER: u32 = TEXT_RVA + 0x40;
    let other = Unfollowed::OtherFunction;
    let far_jump = Unfollowed::Reference(UnresolvedReason::FarBranch);
    // jmp 0x1b:0.
    let far = [0xea, 0, 0, 0, 0, 0x1b, 0];
    let ends: [(&str, &[u8], Unfollowed); 4] = [
        ("ret", &[0xc3], other),
        ("jmp OTHER", &[0xeb, 0x3c], other),
        ("into; ret", &[0xce, 0xc3], Unfollowed::Trap),
        ("jmp far", &far, far_jump),
    ];
    for (text, end, unfollowed) in ends {
        let mut pe = Pe::new();
        // je OTHER, and `end`.
        pe.code(TEXT_RVA, &[&[0x74, 0x3e], end].concat());
        pe.code(OTHER, &[0xc3]);
        pe.export("@Unit@Other$qqrv", OTHER);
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
        assert_eq!(flow.status, FlowStatus::Complete, "{text}");
        assert_eq!(flow.unfollowed(), Some(unfollowed), "{text}");
        assert_eq!(flow.exhaustive(), unfollowed == other, "{text}");
    }
}

const REAL: u32 = 0x1010;
const FAKE: u32 = 0x1018;
const TAIL: u32 = 0x1030;
const AFTER_TAIL: u32 = 0x1039;
const TARGET: u32 = 0x1050;
const RESOURCE: u32 = 0x1070;
const AFTER: u32 = 0x1080;
const THUNK: u32 = 0x10a0;
const LONG: u32 = 0x1100;
const LONG_NOPS: u32 = 64;
const IAT: u32 = 0x2f00;

/// Real is `push ebp; mov ebp, esp; nop x3; mov ecx, 0xec8b5500; pop ebp;
/// ret`. The immediate holds `55 8b ec` at the aligned FAKE after a zero
/// byte, so the prologue scan takes it as a start inside the operand. TailA
/// ends with a jump to Target, and the code right after it (AFTER_TAIL) has
/// no start. RESOURCE is a resourcestring export in code, After a function
/// export, THUNK an import thunk and LONG a block of 64 nops.
fn sample() -> Pe {
    let mut pe = Pe::new();
    pe.text_virtual = 0x3000;
    pe.import = Some(("ExitProcess".to_owned(), IAT));
    pe.code(
        REAL,
        &[
            0x55, 0x8b, 0xec, 0x90, 0x90, 0x90, 0xb9, 0x00, 0x55, 0x8b, 0xec, 0x5d, 0xc3,
        ],
    );
    let jump = (TARGET as i32 - (TAIL as i32 + 9)).to_le_bytes();
    pe.code(TAIL, &[0x55, 0x8b, 0xec, 0x5d, 0xe9]);
    pe.code(TAIL + 5, &jump);
    let call = (TARGET as i32 - (AFTER_TAIL as i32 + 8)).to_le_bytes();
    pe.code(AFTER_TAIL, &[0x53, 0x8b, 0xd8, 0xe8]);
    pe.code(AFTER_TAIL + 4, &call);
    pe.code(AFTER_TAIL + 8, &[0x5b, 0xc3]);
    pe.code(TARGET, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    pe.code(RESOURCE, &[0x00, 0x00, 0x00, 0x00, 0x10, 0x20, 0x40, 0x00]);
    pe.code(AFTER, &[0x55, 0x8b, 0xec, 0x8b, 0xc0, 0x5d, 0xc3]);
    let slot = (BASE as u32 + IAT).to_le_bytes();
    pe.code(THUNK, &[0xff, 0x25]);
    pe.code(THUNK + 2, &slot);
    pe.code(THUNK + 6, &[0x8b, 0xc0]);
    let mut long = vec![0x90; LONG_NOPS as usize];
    long.push(0xc3);
    pe.code(LONG, &long);
    pe.export("@Unit@Real$qqrv", REAL)
        .export("@Unit@TailA$qqrv", TAIL)
        .export("@Unit@Target$qqrv", TARGET)
        .export("@Unit@_ResName", RESOURCE)
        .export("@Unit@After$qqrv", AFTER)
        .export("@Unit@Long$qqrv", LONG);
    pe
}

struct Session<'a> {
    indexes: &'a Indexes<'a>,
    index: CodeIndex<'a>,
    parent: Budget,
}

fn session<'a>(indexes: &'a Indexes<'a>, mut parent: Budget) -> Session<'a> {
    let index = code_index(indexes, &mut parent);
    Session {
        indexes,
        index,
        parent,
    }
}

impl<'a> Session<'a> {
    fn locator(&'a self, budget: &mut Budget) -> Locator<'a> {
        Locator::new(
            &self.indexes.view,
            &self.indexes.exports,
            &self.indexes.imports,
            &self.indexes.classes,
            &self.index,
            budget,
        )
        .unwrap()
    }
}

fn limits() -> CfgLimits {
    CfgLimits::for_budget(&Budget::default(), TEXT_RAW as u64)
}

/// Answers of `vas` queried one by one, each with a new cache and budget.
fn alone(locator: &Locator<'_>, vas: &[Va]) -> Vec<DecodedAt> {
    vas.iter()
        .map(|&va| {
            let mut parent = Budget::default();
            let mut budget = CfgBudget::new(&mut parent, limits());
            let mut cache = FlowCache::new();
            locator.decoded_at(&mut cache, &mut budget, va).unwrap()
        })
        .collect()
}

#[test]
fn place_classifies_without_building_flows() {
    let data = sample().build();
    let (indexes, parent) = parse(&data);
    let mut session = session(&indexes, parent);
    let mut scratch = Budget::default();
    let locator = session.locator(&mut scratch);
    let mut parent = Budget::default();
    let mut budget = CfgBudget::new(&mut parent, limits());
    let mut cache = FlowCache::new();
    let cases = [
        (Va(0x10), Place::OutsideImage),
        (va(0x5000), Place::OutsideImage),
        (va(0x10), Place::Headers),
        (
            va(0x4010),
            Place::Data {
                section: 1,
                name: *b".data\0\0\0",
            },
        ),
        (
            va(0x3100),
            Place::Code {
                section: 0,
                name: *b".text\0\0\0",
                backed: false,
            },
        ),
    ];
    for (address, expected) in cases {
        assert_eq!(locator.place(address), expected);
        assert_eq!(
            locator
                .decoded_at(&mut cache, &mut budget, address)
                .unwrap(),
            DecodedAt::NotCode(expected)
        );
        assert_eq!(
            locator.owner_of(&mut cache, &mut budget, address).unwrap(),
            Owner::NotCode(expected)
        );
    }
    assert_eq!(cache.stats.misses + cache.stats.hits, 0);
    assert_eq!(budget.stats().initial_decodes, 0);
    assert_eq!(budget.stats().redecoded_instructions, 0);
    assert!(locator.place(va(REAL)).is_backed_code());
    let _ = &mut session.parent;
}

#[test]
fn locator_refuses_indexes_of_another_image() {
    let first = sample().build();
    let mut other = sample();
    other.code(0x1200, &[0x90]);
    let second = other.build();
    let (one, parent) = parse(&first);
    let (two, other_parent) = parse(&second);
    let one = session(&one, parent);
    let two = session(&two, other_parent);
    let mut budget = Budget::default();
    assert!(
        Locator::new(
            &one.indexes.view,
            &one.indexes.exports,
            &one.indexes.imports,
            &one.indexes.classes,
            &two.index,
            &mut budget,
        )
        .is_err()
    );
}

#[test]
fn false_prologue_inside_an_operand_is_a_conflict_not_a_boundary() {
    let data = sample().build();
    let (indexes, parent) = parse(&data);
    let session = session(&indexes, parent);
    assert!(
        session
            .index
            .start(va(FAKE))
            .is_some_and(|start| start.evidence.bits() == bpl_xref::StartEvidence::PROLOGUE)
    );
    let mut scratch = Budget::default();
    let locator = session.locator(&mut scratch);
    let mut parent = Budget::default();
    let mut budget = CfgBudget::new(&mut parent, limits());
    let mut cache = FlowCache::new();
    let at = |cache: &mut FlowCache, budget: &mut CfgBudget<'_>, rva: u32| {
        locator.decoded_at(cache, budget, va(rva)).unwrap()
    };
    // FAKE + 1 starts `mov ebp, esp` in the fake flow and lies inside the
    // real `mov ecx, imm32` at REAL + 6.
    match at(&mut cache, &mut budget, FAKE + 1) {
        DecodedAt::Conflict { first, second } => {
            assert_eq!(first.via.flow.start, va(FAKE));
            assert_eq!(first.coverage, Coverage::Start { len: 2 });
            assert_eq!(second.via.flow.start, va(REAL));
            assert_eq!(
                second.coverage,
                Coverage::Inside {
                    start: va(REAL + 6),
                    len: 5
                }
            );
        }
        other => panic!("{other:?}"),
    }
    // Both flows say inside, but of different instructions.
    assert!(matches!(
        at(&mut cache, &mut budget, FAKE + 2),
        DecodedAt::Conflict { .. }
    ));
    // Both agree that `pop ebp` starts at REAL + 11.
    assert!(matches!(
        at(&mut cache, &mut budget, REAL + 11),
        DecodedAt::Start { len: 1, .. }
    ));
    // Below the fake start only the real flow is a candidate.
    match at(&mut cache, &mut budget, REAL + 7) {
        DecodedAt::Inside { start, len, via } => {
            assert_eq!((start, len), (va(REAL + 6), 5));
            assert_eq!(via.flow.start, va(REAL));
            assert_eq!(via.status, FlowStatus::Complete);
            assert!(via.exhaustive);
        }
        other => panic!("{other:?}"),
    }
    // The owner is the exported function, which beats the weak fake start.
    for rva in [FAKE + 1, REAL + 11] {
        match locator.owner_of(&mut cache, &mut budget, va(rva)).unwrap() {
            Owner::Verified { via } => assert_eq!(via.flow.start, va(REAL)),
            other => panic!("{other:?}"),
        }
    }
}

#[test]
fn weak_start_never_owns_an_address_that_a_stronger_unreliable_flow_covers() {
    // The export jumps into the immediate of its `mov ecx, imm32`, where
    // `55 8b ec` makes an aligned prologue start after a zero byte. The
    // export flow is not reliable, and the weak flow is complete.
    const EXPORT: u32 = 0x1200;
    const WEAK: u32 = EXPORT + 8;
    let mut pe = Pe::new();
    pe.code(
        EXPORT,
        &[
            0x85, 0xc0, 0x74, 0x04, 0x90, 0x90, 0xb9, 0x00, 0x55, 0x8b, 0xec, 0xc3,
        ],
    );
    pe.export("@Unit@Shaky$qqrv", EXPORT);
    let data = pe.build();
    let (indexes, parent) = parse(&data);
    let session = session(&indexes, parent);
    assert!(
        session
            .index
            .start(va(WEAK))
            .is_some_and(|start| start.evidence.bits() == bpl_xref::StartEvidence::PROLOGUE)
    );
    let mut scratch = Budget::default();
    let locator = session.locator(&mut scratch);
    let mut parent = Budget::default();
    let mut budget = CfgBudget::new(&mut parent, limits());
    let mut cache = FlowCache::new();
    // `mov ebp, esp` starts in the weak flow and lies inside the `mov` of
    // the export flow.
    assert!(matches!(
        locator
            .decoded_at(&mut cache, &mut budget, va(WEAK + 1))
            .unwrap(),
        DecodedAt::Conflict { .. }
    ));
    // Both flows agree on the final `ret`, so only the weak flow answers it.
    match locator
        .decoded_at(&mut cache, &mut budget, va(WEAK + 3))
        .unwrap()
    {
        DecodedAt::Start { len: 1, via } => assert_eq!(via.flow.start, va(WEAK)),
        other => panic!("{other:?}"),
    }
    for rva in [WEAK + 1, WEAK + 3] {
        match locator.owner_of(&mut cache, &mut budget, va(rva)).unwrap() {
            Owner::Insufficient(seen) => {
                assert_eq!(seen.via.flow.start, va(EXPORT));
                assert_ne!(seen.via.status, FlowStatus::Complete);
            }
            other => panic!("{rva:#x} {other:?}"),
        }
    }
}

#[test]
fn code_after_a_tail_jump_is_absent_only_from_the_examined_flows() {
    let data = sample().build();
    let (indexes, parent) = parse(&data);
    let session = session(&indexes, parent);
    let mut scratch = Budget::default();
    let locator = session.locator(&mut scratch);
    let mut parent = Budget::default();
    let mut budget = CfgBudget::new(&mut parent, limits());
    let mut cache = FlowCache::new();
    for rva in [AFTER_TAIL, AFTER_TAIL + 2, AFTER_TAIL + 3] {
        let answer = locator
            .decoded_at(&mut cache, &mut budget, va(rva))
            .unwrap();
        // Every candidate flow is exhaustive and none holds the address.
        match answer {
            DecodedAt::Absent { via } => {
                assert_eq!(via.flow.start, va(TAIL));
                assert!(via.exhaustive);
            }
            other => panic!("{other:?}"),
        }
        // The negative answer names no owner.
        match locator.owner_of(&mut cache, &mut budget, va(rva)).unwrap() {
            Owner::NotRecovered {
                nearest: Some(nearest),
            } => assert_eq!(nearest.va, va(TAIL)),
            other => panic!("{other:?}"),
        }
    }
    // The tail jump itself belongs to TailA.
    assert!(matches!(
        locator
            .decoded_at(&mut cache, &mut budget, va(TAIL + 4))
            .unwrap(),
        DecodedAt::Start { len: 5, .. }
    ));
}

#[test]
fn data_export_is_a_symbol_but_neither_a_start_nor_a_neighbor() {
    let data = sample().build();
    let (indexes, parent) = parse(&data);
    let session = session(&indexes, parent);
    assert!(session.index.start(va(RESOURCE)).is_none());
    let mut budget = Budget::default();
    let locator = session.locator(&mut budget);
    let mut symbols = Vec::new();
    locator
        .symbols_at(va(RESOURCE), &mut budget, |symbol| symbols.push(symbol))
        .unwrap();
    assert!(matches!(
        symbols.as_slice(),
        [Symbol::Export(export)] if export.kind == ExportKind::Data && export.name == b"@Unit@_ResName"
    ));
    let around = locator.exports_around(va(RESOURCE + 2));
    assert_eq!(around.prev.unwrap().va, va(TARGET));
    assert_eq!(around.next.unwrap().va, va(AFTER));
    let at_start = locator.exports_around(va(TARGET));
    assert_eq!(at_start.prev.unwrap().name, b"@Unit@Target$qqrv");
    assert_eq!(at_start.next.unwrap().va, va(AFTER));
    assert!(locator.exports_around(va(REAL - 1)).prev.is_none());
    assert!(locator.exports_around(va(LONG + 1)).next.is_none());
}

#[test]
fn import_thunk_and_slot_are_named() {
    let data = sample().build();
    let (indexes, parent) = parse(&data);
    let session = session(&indexes, parent);
    let mut budget = Budget::default();
    let locator = session.locator(&mut budget);
    let name = |symbol: Option<Symbol<'_>>| match symbol {
        Some(Symbol::ImportThunk {
            slot,
            module,
            target,
        }) => {
            assert_eq!(slot, va(IAT));
            assert_eq!(module, b"KERNEL32.dll");
            match target {
                ImportTarget::Name { name, .. } => name.to_vec(),
                ImportTarget::Ordinal(_) => Vec::new(),
            }
        }
        other => panic!("{other:?}"),
    };
    assert_eq!(
        name(locator.call_target_name(va(THUNK), &mut budget).unwrap()),
        b"ExitProcess"
    );
    match locator.call_target_name(va(TARGET), &mut budget).unwrap() {
        Some(Symbol::Export(export)) => assert_eq!(export.name, b"@Unit@Target$qqrv"),
        other => panic!("{other:?}"),
    }
    assert!(
        locator
            .call_target_name(va(THUNK + 1), &mut budget)
            .unwrap()
            .is_none()
    );
    let mut symbols = Vec::new();
    locator
        .symbols_at(va(IAT + 2), &mut budget, |symbol| symbols.push(symbol))
        .unwrap();
    assert!(matches!(
        symbols.as_slice(),
        [Symbol::ImportSlot { slot, .. }] if *slot == va(IAT)
    ));
}

/// Every byte of the sample code, plus data and unbacked addresses.
fn sample_addresses() -> Vec<Va> {
    let mut vas: Vec<Va> = (0x1000..0x1150).map(va).collect();
    vas.extend([va(0x10), va(0x3100), va(0x4010), Va(0x10)]);
    vas
}

#[test]
fn batch_answers_equal_single_queries_in_any_order_and_cache_state() {
    let data = sample().build();
    let (indexes, parent) = parse(&data);
    let session = session(&indexes, parent);
    let mut scratch = Budget::default();
    let locator = session.locator(&mut scratch);
    let vas = sample_addresses();
    let expected = alone(&locator, &vas);
    assert!(
        expected
            .iter()
            .any(|answer| matches!(answer, DecodedAt::Conflict { .. }))
    );
    assert!(
        expected
            .iter()
            .any(|answer| matches!(answer, DecodedAt::Inside { .. }))
    );
    assert!(
        !expected
            .iter()
            .any(|answer| matches!(answer, DecodedAt::Budget(_)))
    );
    let mut state = 0x0bad_5eedu64;
    for round in 0..6 {
        let mut order: Vec<usize> = (0..vas.len()).collect();
        if round == 1 {
            order.reverse();
        } else if round > 1 {
            for at in (1..order.len()).rev() {
                state = state
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                order.swap(at, (state >> 33) as usize % (at + 1));
            }
        }
        let shuffled: Vec<Va> = order.iter().map(|&at| vas[at]).collect();
        let mut parent = Budget::default();
        let mut budget = CfgBudget::new(&mut parent, limits());
        let mut cache = FlowCache::new();
        if round >= 3 {
            // A cache already holding flows of other addresses.
            let warm: Vec<Va> = shuffled.iter().rev().take(40).copied().collect();
            locator
                .decoded_at_many(&mut cache, &mut budget, &warm)
                .unwrap();
        }
        let answers = if round == 5 {
            shuffled
                .iter()
                .map(|&address| {
                    locator
                        .decoded_at(&mut cache, &mut budget, address)
                        .unwrap()
                })
                .collect()
        } else {
            locator
                .decoded_at_many(&mut cache, &mut budget, &shuffled)
                .unwrap()
        };
        for (position, &at) in order.iter().enumerate() {
            assert_eq!(answers[position], expected[at], "address {:?}", vas[at]);
        }
    }
    // Repeated addresses get the same answer.
    let twice = [va(REAL + 7), va(REAL + 7)];
    let mut parent = Budget::default();
    let mut budget = CfgBudget::new(&mut parent, limits());
    let mut cache = FlowCache::new();
    let answers = locator
        .decoded_at_many(&mut cache, &mut budget, &twice)
        .unwrap();
    assert_eq!(answers[0], answers[1]);
}

#[test]
fn exhaustion_is_budget_for_the_address_never_another_answer() {
    let data = sample().build();
    let (indexes, parent) = parse(&data);
    let session = session(&indexes, parent);
    let mut scratch = Budget::default();
    let locator = session.locator(&mut scratch);
    let vas = sample_addresses();
    let expected = alone(&locator, &vas);
    let mut budgets = 0;
    let mut answered = 0;
    for step in 0..60u64 {
        for quota in 0..3 {
            let mut limits = limits();
            match quota {
                0 => limits.session_work = 1_500 * step,
                1 => limits.redecode_work = 64 * step,
                _ => limits.temp_live_bytes = 4_000 * step,
            }
            let mut parent = Budget::default();
            let mut budget = CfgBudget::new(&mut parent, limits);
            let mut cache = FlowCache::new();
            let answers = match locator.decoded_at_many(&mut cache, &mut budget, &vas) {
                Ok(answers) => answers,
                Err(CfgError::Exhausted(_)) => continue,
                Err(error) => panic!("{error:?}"),
            };
            for (answer, expected) in answers.iter().zip(&expected) {
                if let DecodedAt::Budget(Exhaustion::Cfg(_)) = answer {
                    budgets += 1;
                } else {
                    answered += 1;
                    assert_eq!(answer, expected);
                }
            }
            // Single queries share the budget and stay consistent too.
            for (&address, expected) in vas.iter().zip(&expected).step_by(7) {
                match locator.decoded_at(&mut cache, &mut budget, address) {
                    Ok(DecodedAt::Budget(_)) | Err(CfgError::Exhausted(_)) => {}
                    Ok(answer) => assert_eq!(&answer, expected),
                    Err(error) => panic!("{error:?}"),
                }
            }
        }
    }
    assert!(budgets > 1_000, "{budgets} budget answers");
    assert!(answered > 1_000, "{answered} other answers");
}

#[test]
fn batch_decodes_each_block_once_and_single_queries_repeat_it() {
    let data = sample().build();
    let (indexes, parent) = parse(&data);
    let session = session(&indexes, parent);
    let mut scratch = Budget::default();
    let locator = session.locator(&mut scratch);
    let mut rows = Vec::new();
    for size in [1u32, 4, 16, 64] {
        // Addresses spread over the block of 64 nops.
        let vas: Vec<Va> = (0..size)
            .map(|at| va(LONG + at * (LONG_NOPS / size)))
            .collect();
        let mut parent = Budget::default();
        let mut budget = CfgBudget::new(&mut parent, limits());
        let mut cache = FlowCache::new();
        let batch = locator
            .decoded_at_many(&mut cache, &mut budget, &vas)
            .unwrap();
        let batch_stats = budget.stats();
        let batch_misses = cache.stats.misses;
        let mut parent = Budget::default();
        let mut budget = CfgBudget::new(&mut parent, limits());
        let mut cache = FlowCache::new();
        let single: Vec<DecodedAt> = vas
            .iter()
            .map(|&address| {
                locator
                    .decoded_at(&mut cache, &mut budget, address)
                    .unwrap()
            })
            .collect();
        let single_stats = budget.stats();
        assert_eq!(batch, single);
        assert!(
            batch
                .iter()
                .all(|answer| matches!(answer, DecodedAt::Start { len: 1, .. }))
        );
        rows.push((
            size,
            batch_stats.redecoded_instructions,
            single_stats.redecoded_instructions,
            batch_stats.boundary_queries,
            single_stats.boundary_queries,
            batch_misses,
            cache.stats.misses + cache.stats.hits,
        ));
    }
    for &(size, batch, single, batch_walks, single_walks, misses, fetches) in &rows {
        let step = LONG_NOPS / size;
        // Only the flow of Long covers the block. The batch fetches each
        // candidate flow once and walks the block once, up to the last
        // address.
        assert!(misses <= 4, "{rows:?}");
        assert_eq!(batch_walks, 1, "{rows:?}");
        assert_eq!(batch, u64::from((size - 1) * step) + 1, "{rows:?}");
        // Single queries fetch every candidate and walk the block once per
        // address, each up to its own address.
        assert_eq!(fetches, misses * u64::from(size), "{rows:?}");
        assert_eq!(single_walks, u64::from(size), "{rows:?}");
        let prefixes: u64 = (0..size).map(|at| u64::from(at * step) + 1).sum();
        assert_eq!(single, prefixes, "{rows:?}");
    }
    // The batch cost is bounded by the block while single queries grow with
    // the number of addresses.
    let (_, batch_small, single_small, ..) = rows[1];
    let (_, batch_large, single_large, ..) = rows[3];
    assert!(batch_large <= u64::from(LONG_NOPS));
    assert!(batch_large < 2 * batch_small, "{rows:?}");
    assert!(single_large >= 16 * single_small, "{rows:?}");
}

#[test]
fn batch_flow_ceiling_refuses_later_addresses_before_building() {
    // 2048 four-byte functions `push ebp; mov ebp, esp; ret`, each a
    // prologue start.
    let mut pe = Pe::new();
    let function = [0x55, 0x8b, 0xec, 0xc3];
    for at in (0..TEXT_RAW as u32).step_by(4) {
        pe.code(TEXT_RVA + at, &function);
    }
    let data = pe.build();
    let (indexes, parent) = parse(&data);
    let session = session(&indexes, parent);
    assert!(session.index.starts().len() > MAX_BATCH_FLOWS + 16);
    let mut scratch = Budget::default();
    let locator = session.locator(&mut scratch);
    let vas: Vec<Va> = (0..(MAX_BATCH_FLOWS as u32 + 16))
        .map(|at| va(TEXT_RVA + 4 * at + 1))
        .collect();
    let mut parent = Budget::default();
    let mut budget = CfgBudget::new(
        &mut parent,
        CfgLimits::for_budget(&Budget::default(), 64 << 20),
    );
    let mut cache = FlowCache::new();
    let answers = locator
        .decoded_at_many(&mut cache, &mut budget, &vas)
        .unwrap();
    let refused = answers
        .iter()
        .position(|answer| *answer == DecodedAt::Budget(Exhaustion::BatchFlows))
        .unwrap();
    assert!(refused > MAX_BATCH_FLOWS - 8);
    assert!(
        answers[refused..]
            .iter()
            .all(|answer| *answer == DecodedAt::Budget(Exhaustion::BatchFlows))
    );
    assert!(
        answers[..refused]
            .iter()
            .all(|answer| matches!(answer, DecodedAt::Start { len: 2, .. }))
    );
    assert!(cache.stats.misses <= MAX_BATCH_FLOWS as u64);
    // The same address alone is answered.
    assert!(matches!(
        alone(&locator, &vas[refused..refused + 1])[0],
        DecodedAt::Start { len: 2, .. }
    ));
}

#[test]
fn held_cache_flow_is_redecoded_with_the_same_budget() {
    let data = sample().build();
    let (indexes, parent) = parse(&data);
    let session = session(&indexes, parent);
    let mut parent = Budget::default();
    let mut budget = CfgBudget::new(&mut parent, limits());
    let mut cache = FlowCache::new();
    let flow = cache
        .get(
            &indexes.view,
            &session.index,
            &indexes.imports,
            va(REAL),
            FlowOptions::LOCATE,
            &mut budget,
        )
        .unwrap();
    let block = flow.block_at(bpl_xref::Rva(REAL + 7)).unwrap();
    let at = budget
        .instruction_in_block(
            &indexes.view,
            flow,
            block,
            va(REAL + 7),
            RedecodeKind::Boundary,
        )
        .unwrap();
    assert_eq!(
        at,
        InstructionAt::Inside {
            start: va(REAL + 6),
            len: 5
        }
    );
    assert_eq!(flow.key.start, va(REAL));
}

#[test]
fn queries_without_any_work_left_answer_budget_or_place() {
    let data = sample().build();
    let (indexes, parent) = parse(&data);
    let session = session(&indexes, parent);
    let mut scratch = Budget::default();
    let locator = session.locator(&mut scratch);
    let mut parent = Budget::default();
    let exhausted = CfgLimits {
        session_work: 0,
        ..limits()
    };
    let mut budget = CfgBudget::new(&mut parent, exhausted);
    let mut cache = FlowCache::new();
    let budget_answer = DecodedAt::Budget(Exhaustion::Cfg(CfgResource::SessionWork));
    assert_eq!(
        locator
            .decoded_at(&mut cache, &mut budget, va(REAL))
            .unwrap(),
        budget_answer
    );
    assert_eq!(
        locator.owner_of(&mut cache, &mut budget, va(REAL)).unwrap(),
        Owner::Budget(Exhaustion::Cfg(CfgResource::SessionWork))
    );
    assert!(matches!(
        locator
            .decoded_at(&mut cache, &mut budget, va(0x4010))
            .unwrap(),
        DecodedAt::NotCode(Place::Data { .. })
    ));
    let many = locator
        .decoded_at_many(&mut cache, &mut budget, &[va(0x4010), va(REAL), va(TARGET)])
        .unwrap();
    assert!(matches!(many[0], DecodedAt::NotCode(_)));
    assert_eq!(many[1], budget_answer);
    assert_eq!(many[2], budget_answer);
    let owners = locator
        .owner_of_many(&mut cache, &mut budget, &[va(TARGET), va(0x10)])
        .unwrap();
    assert!(matches!(owners[0], Owner::Budget(_)));
    assert_eq!(owners[1], Owner::NotCode(Place::Headers));
    assert_eq!(cache.stats.misses, 0);
    // Batch answers equal single owner answers.
    let mut parent = Budget::default();
    let mut budget = CfgBudget::new(&mut parent, limits());
    let mut cache = FlowCache::new();
    let vas = sample_addresses();
    let owners = locator
        .owner_of_many(&mut cache, &mut budget, &vas)
        .unwrap();
    for (&address, owner) in vas.iter().zip(&owners) {
        let mut parent = Budget::default();
        let mut budget = CfgBudget::new(&mut parent, limits());
        let mut cache = FlowCache::new();
        assert_eq!(
            &locator.owner_of(&mut cache, &mut budget, address).unwrap(),
            owner
        );
    }
}

#[test]
fn batch_without_working_memory_answers_like_single_queries() {
    let data = sample().build();
    let (indexes, parent) = parse(&data);
    let session = session(&indexes, parent);
    let mut scratch = Budget::default();
    let locator = session.locator(&mut scratch);
    let starved = CfgLimits {
        temp_live_bytes: 0,
        ..limits()
    };
    let refused = Exhaustion::Cfg(CfgResource::TempMemory);
    let vas = [va(REAL), va(0x4010), va(TARGET + 1), va(0x10)];
    for &address in &vas {
        let mut parent = Budget::default();
        let mut budget = CfgBudget::new(&mut parent, starved);
        let mut cache = FlowCache::new();
        let single = locator
            .decoded_at(&mut cache, &mut budget, address)
            .unwrap();
        let batch = locator
            .decoded_at_many(&mut cache, &mut budget, &[address])
            .unwrap();
        assert_eq!(batch, [single]);
        let owner = locator.owner_of(&mut cache, &mut budget, address).unwrap();
        let owners = locator
            .owner_of_many(&mut cache, &mut budget, &[address])
            .unwrap();
        assert_eq!(owners, [owner]);
        let place = locator.place(address);
        if place.is_backed_code() {
            assert_eq!(single, DecodedAt::Budget(refused));
            assert_eq!(owner, Owner::Budget(refused));
        } else {
            assert_eq!(single, DecodedAt::NotCode(place));
            assert_eq!(owner, Owner::NotCode(place));
        }
        assert_eq!(cache.stats.misses, 0);
    }
    let mut parent = Budget::default();
    let mut budget = CfgBudget::new(&mut parent, starved);
    let mut cache = FlowCache::new();
    let answers = locator
        .decoded_at_many(&mut cache, &mut budget, &vas)
        .unwrap();
    assert_eq!(answers[0], DecodedAt::Budget(refused));
    assert!(matches!(answers[1], DecodedAt::NotCode(Place::Data { .. })));
    assert_eq!(answers[2], DecodedAt::Budget(refused));
    assert_eq!(answers[3], DecodedAt::NotCode(Place::Headers));
    assert_eq!(budget.temp_bytes(), 0);
}

#[test]
fn generated_images_keep_answers_coherent_and_order_independent() {
    let mut state = 0x6e0c_a7e5u64;
    let mut kinds = [0usize; 8];
    for round in 0..60 {
        let mut pe = Pe::new();
        let text = generated(&mut state);
        pe.code(TEXT_RVA, &text);
        // A second copy shifted by one byte overlaps the first one with
        // other instruction boundaries, and prologues give weak starts.
        pe.code(TEXT_RVA + 0x201, &text);
        for at in (0..0x400u32).step_by(0x40) {
            pe.code(TEXT_RVA + 0x400 + at, &[0x55, 0x8b, 0xec]);
        }
        pe.export("@Unit@First$qqrv", TEXT_RVA);
        if round % 2 == 0 {
            pe.export("Second", TEXT_RVA + 0x201);
        }
        let data = pe.build();
        let (indexes, parent) = parse(&data);
        let session = session(&indexes, parent);
        let mut scratch = Budget::default();
        let locator = session.locator(&mut scratch);
        let vas: Vec<Va> = (TEXT_RVA..TEXT_RVA + 0x800).step_by(3).map(va).collect();
        let mut parent = Budget::default();
        let mut budget = CfgBudget::new(&mut parent, limits());
        let mut cache = FlowCache::new();
        let forward = locator
            .decoded_at_many(&mut cache, &mut budget, &vas)
            .unwrap();
        let reversed: Vec<Va> = vas.iter().rev().copied().collect();
        let mut parent = Budget::default();
        let mut budget = CfgBudget::new(&mut parent, limits());
        let mut cache = FlowCache::new();
        let backward = locator
            .decoded_at_many(&mut cache, &mut budget, &reversed)
            .unwrap();
        for (at, answer) in forward.iter().enumerate() {
            assert_eq!(*answer, backward[vas.len() - 1 - at]);
            let address = vas[at];
            let slot = match answer {
                DecodedAt::Start { via, .. } => {
                    assert!(via.flow.start <= address);
                    0
                }
                DecodedAt::Inside { start, len, via } => {
                    assert!(*start < address && address.0 < start.0 + u64::from(*len));
                    assert!(via.flow.start <= *start);
                    1
                }
                DecodedAt::Conflict { first, second } => {
                    assert_ne!(first.coverage, second.coverage);
                    2
                }
                DecodedAt::Insufficient(_) => 3,
                DecodedAt::NotRecovered { .. } => 4,
                DecodedAt::Budget(_) => panic!("budget for {address:?}"),
                DecodedAt::NotCode(_) => 5,
                DecodedAt::Absent { via } => {
                    assert!(via.exhaustive && via.flow.start <= address);
                    6
                }
                DecodedAt::Data {
                    start, len, via, ..
                } => {
                    assert!(*start <= address && address.0 < start.0 + u64::from(*len));
                    assert!(via.flow.start <= *start);
                    7
                }
            };
            kinds[slot] += 1;
        }
        // A sample of single queries with a cache warmed by the batch.
        for (at, &address) in vas.iter().enumerate().step_by(37) {
            assert_eq!(
                locator
                    .decoded_at(&mut cache, &mut budget, address)
                    .unwrap(),
                forward[at]
            );
        }
    }
    eprintln!("answer kinds {kinds:?}");
    assert!(kinds[0] > 500 && kinds[1] > 200, "{kinds:?}");
    assert!(kinds[2] > 0 && kinds[3] > 0 && kinds[4] > 0, "{kinds:?}");
}

#[test]
fn large_batch_of_repeated_addresses_shares_flows_and_charges_its_answers() {
    let data = sample().build();
    let (indexes, parent) = parse(&data);
    let session = session(&indexes, parent);
    let mut scratch = Budget::default();
    let locator = session.locator(&mut scratch);
    let pair = [va(REAL), va(TARGET + 1)];
    let expected = alone(&locator, &pair);
    let mut parent = Budget::default();
    let mut budget = CfgBudget::new(&mut parent, limits());
    let mut cache = FlowCache::new();
    locator
        .decoded_at_many(&mut cache, &mut budget, &pair)
        .unwrap();
    let pair_misses = cache.stats.misses;
    let pair_redecoded = budget.stats().redecoded_instructions;
    let pair_peak = budget.peak_live_bytes();
    drop(budget);
    let pair_memory = parent.used().memory_bytes;

    let vas: Vec<Va> = (0..100_000).map(|at| pair[at % 2]).collect();
    let mut parent = Budget::default();
    let mut budget = CfgBudget::new(&mut parent, limits());
    let mut cache = FlowCache::new();
    let answers = locator
        .decoded_at_many(&mut cache, &mut budget, &vas)
        .unwrap();
    for (at, answer) in answers.iter().enumerate() {
        assert_eq!(answer, &expected[at % 2]);
    }
    assert_eq!(cache.stats.misses, pair_misses);
    assert_eq!(budget.stats().redecoded_instructions, pair_redecoded);
    assert_eq!(budget.temp_bytes(), 0);
    let peak = budget.peak_live_bytes();
    drop(budget);
    let answer_bytes = (vas.len() * size_of::<DecodedAt>()) as u64;
    assert!(parent.used().memory_bytes >= pair_memory + answer_bytes);
    // Requested addresses cost their order and slot, and the two distinct
    // ones are planned once.
    assert!(peak >= (vas.len() * 8) as u64, "{peak}");
    assert!(peak < (vas.len() * 16) as u64 + pair_peak, "{peak}");
}

/// Addresses of every kind for the resource sweeps, with their answers when
/// nothing is short.
fn sweep_addresses(locator: &Locator<'_>) -> (Vec<Va>, Vec<DecodedAt>) {
    let vas = vec![va(REAL), va(0x4010), va(TARGET + 1), va(0x10), va(REAL)];
    let expected = alone(locator, &vas);
    (vas, expected)
}

#[test]
fn parent_memory_short_of_the_answers_fails_the_batch_before_any_flow() {
    let data = sample().build();
    let (indexes, parent) = parse(&data);
    let session = session(&indexes, parent);
    let mut scratch = Budget::default();
    let locator = session.locator(&mut scratch);
    let (vas, expected) = sweep_addresses(&locator);
    let answer_bytes = (vas.len() * size_of::<DecodedAt>()) as u64;
    let mut planning_short = 0;
    let mut first_ok = None;
    for memory in (0..answer_bytes + 64 * 1024).step_by(16) {
        let mut parent = Budget::new(Limits {
            memory_bytes: memory,
            ..Limits::default()
        });
        let mut budget = CfgBudget::new(&mut parent, limits());
        let mut cache = FlowCache::new();
        match locator.decoded_at_many(&mut cache, &mut budget, &vas) {
            Err(CfgError::Exhausted(CfgResource::ParentMemory)) => {
                assert!(memory < answer_bytes, "{memory}");
                assert_eq!(cache.stats.misses, 0);
                assert_eq!(budget.stats().initial_decodes, 0);
            }
            Ok(answers) => {
                assert!(memory >= answer_bytes);
                first_ok.get_or_insert(memory);
                for (answer, expected) in answers.iter().zip(&expected) {
                    match answer {
                        DecodedAt::Budget(Exhaustion::Cfg(_)) => {
                            assert!(!matches!(expected, DecodedAt::NotCode(_)));
                        }
                        other => assert_eq!(other, expected),
                    }
                }
                if answers.iter().any(|answer| {
                    *answer == DecodedAt::Budget(Exhaustion::Cfg(CfgResource::ParentMemory))
                }) {
                    planning_short += 1;
                }
                assert_eq!(budget.temp_bytes(), 0);
            }
            Err(error) => panic!("{error:?}"),
        }
    }
    // Memory for the answers but not for planning answers each address.
    assert_eq!(first_ok, Some(answer_bytes.next_multiple_of(16)));
    assert!(planning_short > 0);
    // A single query is a batch of one.
    let mut parent = Budget::new(Limits {
        memory_bytes: 0,
        ..Limits::default()
    });
    let mut budget = CfgBudget::new(&mut parent, limits());
    let mut cache = FlowCache::new();
    assert!(matches!(
        locator.owner_of(&mut cache, &mut budget, va(0x4010)),
        Err(CfgError::Exhausted(CfgResource::ParentMemory))
    ));
}

#[test]
fn parent_work_short_of_the_placements_fails_and_short_of_sorting_answers_budget() {
    let data = sample().build();
    let (indexes, parent) = parse(&data);
    let session = session(&indexes, parent);
    let mut scratch = Budget::default();
    let locator = session.locator(&mut scratch);
    let (vas, expected) = sweep_addresses(&locator);
    let mut failed = 0;
    let mut refused = 0;
    let mut complete = 0;
    for work in 0..4_000u64 {
        let mut parent = Budget::new(Limits {
            work,
            ..Limits::default()
        });
        let mut budget = CfgBudget::new(&mut parent, limits());
        let mut cache = FlowCache::new();
        match locator.decoded_at_many(&mut cache, &mut budget, &vas) {
            Err(CfgError::Exhausted(CfgResource::ParentWork)) => {
                assert_eq!(refused + complete, 0, "failure after answers at {work}");
                assert_eq!(cache.stats.misses, 0);
                failed += 1;
            }
            Ok(answers) => {
                let mut short = false;
                for (answer, expected) in answers.iter().zip(&expected) {
                    match answer {
                        DecodedAt::Budget(Exhaustion::Cfg(_)) => short = true,
                        other => assert_eq!(other, expected),
                    }
                }
                if short {
                    refused += 1;
                } else {
                    complete += 1;
                }
                assert_eq!(budget.temp_bytes(), 0);
            }
            Err(error) => panic!("{error:?}"),
        }
    }
    assert!(
        failed > 0 && refused > 0 && complete > 0,
        "{failed} {refused} {complete}"
    );
    // CFG work quotas never fail a batch.
    let mut parent = Budget::default();
    let exhausted = CfgLimits {
        session_work: 0,
        ..limits()
    };
    let mut budget = CfgBudget::new(&mut parent, exhausted);
    let mut cache = FlowCache::new();
    let answers = locator
        .decoded_at_many(&mut cache, &mut budget, &vas)
        .unwrap();
    assert_eq!(
        answers[0],
        DecodedAt::Budget(Exhaustion::Cfg(CfgResource::SessionWork))
    );
    assert_eq!(answers[1], expected[1]);
}

#[test]
fn proven_data_in_code_answers_from_its_place_without_flows() {
    let data = sample().build();
    let (indexes, parent) = parse(&data);
    let session = session(&indexes, parent);
    let mut scratch = Budget::default();
    let locator = session.locator(&mut scratch);
    let text = *b".text\0\0\0";
    let known = |evidence| Place::KnownData {
        section: 0,
        name: text,
        evidence,
    };
    let cases = [
        (va(RESOURCE), known(DataEvidence::DataExport)),
        (va(IAT), known(DataEvidence::ImportSlot)),
        (va(IAT + 3), known(DataEvidence::ImportSlot)),
    ];
    for (address, place) in cases {
        assert_eq!(locator.place(address), place);
        let mut parent = Budget::default();
        let mut budget = CfgBudget::new(&mut parent, limits());
        let mut cache = FlowCache::new();
        assert_eq!(
            locator
                .decoded_at(&mut cache, &mut budget, address)
                .unwrap(),
            DecodedAt::NotCode(place)
        );
        assert_eq!(
            locator.owner_of(&mut cache, &mut budget, address).unwrap(),
            Owner::NotCode(place)
        );
        let description = locator.describe(&mut cache, &mut budget, address).unwrap();
        assert_eq!(description.place, place);
        assert_eq!(description.owner, Owner::NotCode(place));
        assert_eq!(description.exports, locator.exports_around(address));
        assert_eq!(cache.stats.misses + cache.stats.hits, 0);
        assert_eq!(budget.stats().initial_decodes, 0);
        assert_eq!(budget.stats().construction_work, 0);
        assert_eq!(budget.stats().redecoded_instructions, 0);
    }
    // The proof covers the export address and the four bytes of the slot,
    // never an extent after them.
    for address in [va(RESOURCE + 2), va(IAT + 4)] {
        assert!(locator.place(address).is_backed_code(), "{address:?}");
        let mut parent = Budget::default();
        let mut budget = CfgBudget::new(&mut parent, limits());
        let mut cache = FlowCache::new();
        let answer = locator
            .decoded_at(&mut cache, &mut budget, address)
            .unwrap();
        assert!(
            matches!(
                answer,
                DecodedAt::NotRecovered { .. } | DecodedAt::Absent { .. }
            ),
            "{answer:?}"
        );
        assert!(budget.stats().initial_decodes > 0);
    }
    let vas = [va(RESOURCE), va(REAL), va(IAT), va(RESOURCE + 2)];
    let mut parent = Budget::default();
    let mut budget = CfgBudget::new(&mut parent, limits());
    let mut cache = FlowCache::new();
    assert_eq!(
        locator
            .decoded_at_many(&mut cache, &mut budget, &vas)
            .unwrap(),
        alone(&locator, &vas)
    );
}

#[test]
fn code_evidence_at_a_data_address_keeps_it_code() {
    // A data export with a function alias at the same address, and a data
    // export on a prologue that the index takes as a start.
    const PROLOGUE: u32 = 0x10c0;
    let mut pe = sample();
    pe.code(PROLOGUE, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    pe.export("@Unit@Alias$qqrv", RESOURCE)
        .export("@Unit@_ResOther", PROLOGUE);
    let data = pe.build();
    let (indexes, parent) = parse(&data);
    let session = session(&indexes, parent);
    assert!(session.index.start(va(PROLOGUE)).is_some());
    let mut scratch = Budget::default();
    let locator = session.locator(&mut scratch);
    for address in [va(RESOURCE), va(PROLOGUE)] {
        assert!(locator.place(address).is_backed_code(), "{address:?}");
        let mut parent = Budget::default();
        let mut budget = CfgBudget::new(&mut parent, limits());
        let mut cache = FlowCache::new();
        let answer = locator
            .decoded_at(&mut cache, &mut budget, address)
            .unwrap();
        assert!(!matches!(answer, DecodedAt::NotCode(_)), "{answer:?}");
        assert!(budget.stats().initial_decodes > 0);
    }
}

/// The flow of a start that needs its caller counts under the ceiling too.
#[test]
fn batch_flow_ceiling_counts_the_starts_that_need_their_caller() {
    let answer = |functions: u32| {
        // Four-byte functions, constants that end as no function does, and a
        // function that only its caller tells about.
        let mut pe = Pe::new();
        let function = [0x55, 0x8b, 0xec, 0xc3];
        for at in 0..functions {
            pe.code(TEXT_RVA + 4 * at, &function);
        }
        let next = TEXT_RVA + 4 * functions + 0x10;
        pe.code(next - 4, b"\x03ABC").code(next, &function);
        let rel = 0u32.wrapping_sub(9);
        pe.code(next + 4, &[0xe8])
            .code(next + 5, &rel.to_le_bytes())
            .code(next + 9, &[0xc3]);
        let data = pe.build();
        let (indexes, parent) = parse(&data);
        let session = session(&indexes, parent);
        assert!(session.index.start(va(next)).unwrap().needs_its_caller());
        let mut scratch = Budget::default();
        let locator = session.locator(&mut scratch);
        let mut vas: Vec<Va> = (0..functions).map(|at| va(TEXT_RVA + 4 * at + 1)).collect();
        vas.push(va(next + 1));
        let mut parent = Budget::default();
        let mut budget = CfgBudget::new(
            &mut parent,
            CfgLimits::for_budget(&Budget::default(), 64 << 20),
        );
        let answers = locator
            .decoded_at_many(&mut FlowCache::new(), &mut budget, &vas)
            .unwrap();
        answers.into_iter().next_back().unwrap()
    };
    let ceiling = MAX_BATCH_FLOWS as u32;
    assert!(matches!(
        answer(ceiling - 1),
        DecodedAt::Start { len: 2, .. }
    ));
    // Without room for its flow, the address keeps the first answer.
    assert_eq!(answer(ceiling), DecodedAt::NotRecovered { candidates: 4 });
}

/// A flow of the second examination that a quota cut holds the address, and
/// the address keeps the first answer.
#[test]
fn a_flow_that_a_quota_cut_answers_nothing_in_the_second_examination() {
    // A function, constants, and a long one that only its caller tells about.
    let mut pe = Pe::new();
    pe.code(TEXT_RVA, &[0x55, 0x8b, 0xec, 0xc3]);
    let next = TEXT_RVA + 0x20;
    pe.code(next - 4, b"\x03ABC")
        .code(next, &[0x55, 0x8b, 0xec]);
    pe.code(next + 3, &[0x90; 200])
        .code(next + 203, &[0x5d, 0xc3]);
    let call = TEXT_RVA + 0x900;
    let rel = next.wrapping_sub(call + 5);
    pe.code(call, &[0xe8])
        .code(call + 1, &rel.to_le_bytes())
        .code(call + 5, &[0xc3]);
    let data = pe.build();
    let (indexes, parent) = parse(&data);
    let session = session(&indexes, parent);
    assert!(session.index.start(va(next)).unwrap().needs_its_caller());
    let mut scratch = Budget::default();
    let locator = session.locator(&mut scratch);
    let (mut kept, mut answered) = (false, false);
    for flow_work in (1..=2000).map(|step| step * 100) {
        let mut parent = Budget::default();
        let limits = CfgLimits {
            flow_work,
            ..CfgLimits::default()
        };
        let mut budget = CfgBudget::new(&mut parent, limits);
        let answers = locator
            .decoded_at_many(&mut FlowCache::new(), &mut budget, &[va(next + 3)])
            .unwrap();
        match answers[0] {
            DecodedAt::Start { via, .. } => {
                assert_eq!(via.status, FlowStatus::Complete, "{flow_work}");
                answered = true;
            }
            ref other => {
                // The first examination alone, which has one candidate.
                assert!(
                    matches!(
                        other,
                        DecodedAt::Absent { .. } | DecodedAt::NotRecovered { candidates: 1 }
                    ),
                    "{flow_work}: {other:?}"
                );
                kept = true;
            }
        }
        if answered {
            break;
        }
    }
    assert!(kept && answered, "{kept} {answered}");
}

/// The second examination of an address builds no more flows than it has
/// candidates, however many starts need their caller.
#[test]
fn an_address_in_no_function_is_examined_again_with_four_starts_at_most() {
    let fetched = |count: u32| {
        // A function, then `count` that only their callers tell about, data,
        // and the calls.
        let mut pe = Pe::new();
        let function = [0x55, 0x8b, 0xec, 0xc3];
        pe.code(TEXT_RVA, &function);
        for number in 0..count {
            let at = TEXT_RVA + 0x10 + 8 * number;
            pe.code(at, b"\x03ABC").code(at + 4, &function);
            let call = TEXT_RVA + 0x1000 + 8 * number;
            let rel = (at + 4).wrapping_sub(call + 5);
            pe.code(call, &[0xe8])
                .code(call + 1, &rel.to_le_bytes())
                .code(call + 5, &[0xc3]);
        }
        let data = pe.build();
        let (indexes, parent) = parse(&data);
        let session = session(&indexes, parent);
        let waiting = session.index.starts().iter();
        assert_eq!(
            waiting.filter(|start| start.needs_its_caller()).count(),
            count as usize
        );
        let mut scratch = Budget::default();
        let locator = session.locator(&mut scratch);
        let mut parent = Budget::default();
        let mut budget = CfgBudget::new(
            &mut parent,
            CfgLimits::for_budget(&Budget::default(), 64 << 20),
        );
        let mut cache = FlowCache::new();
        let address = va(TEXT_RVA + 0x10 + 8 * count + 0x20);
        let answers = locator
            .decoded_at_many(&mut cache, &mut budget, &[address])
            .unwrap();
        assert!(
            matches!(
                answers[0],
                DecodedAt::Absent { .. } | DecodedAt::NotRecovered { .. }
            ),
            "{answers:?}"
        );
        cache.stats.misses
    };
    // The one function, and then the four nearest.
    for count in [4, 16, 256] {
        assert_eq!(fetched(count), 5, "{count}");
    }
    assert_eq!(fetched(0), 1);
}

/// A quota that ends at the six bytes of a thunk is an error of the caller,
/// and never a target without a name.
#[test]
fn a_quota_never_takes_the_name_of_an_import() {
    let data = sample().build();
    let (indexes, parent) = parse(&data);
    let session = session(&indexes, parent);
    let mut scratch = Budget::default();
    let locator = session.locator(&mut scratch);
    let named = |work: u64| {
        let mut budget = Budget::new(Limits {
            work,
            ..Limits::default()
        });
        let mut symbols = 0;
        let name = locator.call_target_name(va(THUNK), &mut budget);
        let name = name.map(|name| name.is_some());
        let mut budget = Budget::new(budget.limits());
        let seen = locator.symbols_at(va(THUNK), &mut budget, |_| symbols += 1);
        (name, seen.map(|()| symbols))
    };
    let (name, whole) = named(1_000);
    assert!(name.unwrap() && whole.is_ok());
    let whole = whole.unwrap();
    let mut refused = [0; 2];
    for work in 0..100 {
        let (name, symbols) = named(work);
        match name {
            Ok(name) => assert!(name, "{work}"),
            Err(error) => {
                assert!(matches!(error, Error::Limit("work")), "{error}");
                refused[0] += 1;
            }
        }
        match symbols {
            Ok(symbols) => assert_eq!(symbols, whole, "{work}"),
            Err(error) => {
                assert!(matches!(error, Error::Limit("work")), "{error}");
                refused[1] += 1;
            }
        }
    }
    assert!(
        refused.iter().all(|&runs| runs > 0 && runs < 100),
        "{refused:?}"
    );
}
