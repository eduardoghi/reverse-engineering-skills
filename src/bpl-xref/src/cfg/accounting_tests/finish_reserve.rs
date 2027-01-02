//! Bytes and work that decoding holds for `finish`.
//!
//! Every `finish` of a flow with decoded instructions is checked in
//! `CfgBudget::end_finish`, in every test of the crate. The bytes it reserves
//! minus the ones it releases never exceed what it held when it started. The
//! tests here build the shapes that need the most bytes of `finish` per
//! decoded instruction, per flow and per table or frame target, and check
//! that no decoded instruction is lost for lack of memory. Losses to the
//! retained quota, `single_flow_bytes` and work are counted apart, since they
//! are refusals that `finish` makes on purpose.

use super::super::budget::{FinishProbe, LAST_FINISH};
use super::super::build::{FINISH_LOSSES, FinishLoss, take_meter, with_ceiling};
use super::*;
use crate::code_index::sort_bound;

mod exhaustion;
mod large_flows;

const TEXT_RVA: u32 = 0x1000;

fn put16(data: &mut [u8], offset: usize, value: u16) {
    data[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
}

fn put32(data: &mut [u8], offset: usize, value: u32) {
    data[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

/// A PE with one `.text` section of any size at `TEXT_RVA`.
fn big_image(text: &[u8]) -> Vec<u8> {
    const HEADERS: usize = 0x400;
    const OPTIONAL: usize = 0x98;
    let raw = text.len().next_multiple_of(0x200);
    let virtual_size = raw.next_multiple_of(0x1000);
    let mut data = vec![0u8; HEADERS + raw];
    data[..2].copy_from_slice(b"MZ");
    put32(&mut data, 0x3c, 0x80);
    data[0x80..0x84].copy_from_slice(b"PE\0\0");
    put16(&mut data, 0x84, 0x14c);
    put16(&mut data, 0x86, 1);
    let table = OPTIONAL + 96 + 16 * 8;
    put16(&mut data, 0x94, (table - OPTIONAL) as u16);
    put16(&mut data, OPTIONAL, 0x10b);
    put32(&mut data, OPTIONAL + 28, BASE as u32);
    put32(&mut data, OPTIONAL + 32, 0x1000);
    put32(&mut data, OPTIONAL + 36, 0x200);
    put32(
        &mut data,
        OPTIONAL + 56,
        TEXT_RVA + virtual_size as u32 + 0x1000,
    );
    put32(&mut data, OPTIONAL + 60, HEADERS as u32);
    put32(&mut data, OPTIONAL + 92, 16);
    data[table..table + 5].copy_from_slice(b".text");
    put32(&mut data, table + 8, virtual_size as u32);
    put32(&mut data, table + 12, TEXT_RVA);
    put32(&mut data, table + 16, raw as u32);
    put32(&mut data, table + 20, HEADERS as u32);
    put32(&mut data, table + 36, 0x6000_0020);
    data[HEADERS..HEADERS + text.len()].copy_from_slice(text);
    // Unused bytes decode as `int3`, as in the shared synthetic images.
    for byte in &mut data[HEADERS + text.len()..] {
        *byte = 0xcc;
    }
    data
}

/// What one build left for these tests.
#[derive(Debug)]
struct Run {
    status: FlowStatus,
    blocks: usize,
    unresolved: usize,
    tables: usize,
    frames: usize,
    probe: FinishProbe,
    /// Losses of `finish` in this build, by `FinishLoss`.
    losses: [u64; 5],
    /// The result of `coherent`.
    coherent: bool,
    overlap_resolution: OverlapResolution,
    /// Successful runs of the greedy fallback during the build.
    fallbacks: u64,
    /// Work of the whole flow, and its recovery rounds.
    work: u64,
    rounds: u32,
}

impl Run {
    fn lost(&self, kind: FinishLoss) -> u64 {
        self.losses[kind as usize]
    }

    /// No decoded instruction lost for lack of the held bytes, and the real
    /// heap of `finish` within them too.
    fn assert_reserve_was_enough(&self, context: &str) {
        assert_eq!(self.lost(FinishLoss::Reserve), 0, "{context}: {self:?}");
        assert!(
            self.probe.peak_net <= self.probe.held as i64,
            "{context}: {self:?}"
        );
        assert!(
            self.probe.real_peak <= self.probe.held as i64,
            "{context}: {self:?}"
        );
    }
}

/// Builds the flow at `start` with `limits`, on a parent with `memory` bytes
/// left after the indexes, or on a default parent.
fn run(
    data: &[u8],
    start: u32,
    options: FlowOptions,
    memory: Option<u64>,
    limits: CfgLimits,
) -> Run {
    let parent = memory.map(|memory| parent_with(data, memory));
    run_on(data, start, options, parent, limits)
}

/// Builds the flow at `start` with `limits` on `parent`, or on a default
/// parent.
fn run_on(
    data: &[u8],
    start: u32,
    options: FlowOptions,
    parent: Option<Budget>,
    limits: CfgLimits,
) -> Run {
    let mut parent = parent.unwrap_or_default();
    let prepared = prepare(data, &mut parent);
    let mut budget = CfgBudget::new(&mut parent, limits);
    LAST_FINISH.with(|last| last.set(FinishProbe::default()));
    let before = FINISH_LOSSES.with(std::cell::Cell::get);
    let fallbacks = super::super::build::FALLBACK.with(|meter| meter.get().runs);
    let lease = budget
        .build_flow(
            &prepared.indexes.view,
            &prepared.index,
            &prepared.indexes.imports,
            Va(BASE + u64::from(start)),
            options,
            BuildKind::InitialDecode,
        )
        .unwrap();
    let after = FINISH_LOSSES.with(std::cell::Cell::get);
    let mut run = Run {
        status: lease.status,
        blocks: lease.blocks.len(),
        unresolved: lease.unresolved.len(),
        tables: lease.jump_tables.len(),
        frames: lease.exception_frames.len(),
        probe: LAST_FINISH.with(std::cell::Cell::get),
        losses: std::array::from_fn(|kind| after[kind] - before[kind]),
        coherent: coherent(&lease, start),
        overlap_resolution: lease.overlap_resolution,
        fallbacks: super::super::build::FALLBACK.with(|meter| meter.get().runs) - fallbacks,
        work: 0,
        rounds: lease.metrics.recovery_rounds,
    };
    // The flow tells whether the greedy fallback chose its instructions,
    // and such a flow is never complete.
    assert_eq!(
        run.overlap_resolution == OverlapResolution::Greedy,
        run.fallbacks == 1,
        "{run:?}"
    );
    assert!(
        run.overlap_resolution == OverlapResolution::Exact || run.status != FlowStatus::Complete,
        "{run:?}"
    );
    drop(lease);
    run.work = budget.flow_work();
    assert!(budget.accounting_consistent());
    run
}

fn stopped_by_a_resource(status: FlowStatus) -> bool {
    matches!(status, FlowStatus::Partial(PartialReason::Resource(_)))
}

fn roomy(data: &[u8], start: u32, options: FlowOptions) -> Run {
    run(data, start, options, None, CfgLimits::default())
}

// Shapes that maximize the bytes of `finish` per decoded instruction.

fn rel32(from_end: u32, target: i64) -> [u8; 4] {
    (target - i64::from(from_end)).to_le_bytes()[..4]
        .try_into()
        .unwrap()
}

/// `n` conditional branches to the next instruction, then `ret`.
fn jcc_next(n: u32) -> Vec<u8> {
    let mut text = [0x74, 0x00].repeat(n as usize);
    text.push(0xc3);
    text
}

fn jmp_next(n: u32) -> Vec<u8> {
    let mut text = [0xeb, 0x00].repeat(n as usize);
    text.push(0xc3);
    text
}

/// Conditional branches to an address outside every section.
fn jcc_out(n: u32) -> Vec<u8> {
    let mut text = Vec::new();
    for _ in 0..n {
        let end = TEXT_RVA + text.len() as u32 + 6;
        text.extend_from_slice(&[0x0f, 0x84]);
        text.extend_from_slice(&rel32(end, 0x7000_0000));
    }
    text.push(0xc3);
    text
}

/// `je` over a local call to the final `ret`, so the call is a block.
fn call_over(n: u32) -> Vec<u8> {
    let mut text = Vec::new();
    let ret = TEXT_RVA + 7 * n;
    for _ in 0..n {
        text.extend_from_slice(&[0x74, 0x05]);
        let end = TEXT_RVA + text.len() as u32 + 5;
        text.push(0xe8);
        text.extend_from_slice(&rel32(end, i64::from(ret)));
    }
    text.push(0xc3);
    text
}

/// `je` over an indirect call through a cell that is not an import.
fn calli_over(n: u32) -> Vec<u8> {
    let mut text = Vec::new();
    for _ in 0..n {
        text.extend_from_slice(&[0x74, 0x06, 0xff, 0x15]);
        text.extend_from_slice(&(BASE as u32 + 0x1000).to_le_bytes());
    }
    text.push(0xc3);
    text
}

/// An unresolved indirect call and a `jcc` to nowhere per pair, one block,
/// one edge, one call and two unresolved references.
fn calli_jccout(n: u32) -> Vec<u8> {
    let mut text = Vec::new();
    for _ in 0..n {
        text.extend_from_slice(&[0xff, 0x15]);
        text.extend_from_slice(&(BASE as u32 + 0x1000).to_le_bytes());
        let end = TEXT_RVA + text.len() as u32 + 6;
        text.extend_from_slice(&[0x0f, 0x84]);
        text.extend_from_slice(&rel32(end, 0x7000_0000));
    }
    text.push(0xc3);
    text
}

/// Local calls and `je` to the next instruction, one block and two edges
/// per pair.
fn call_jcc(n: u32) -> Vec<u8> {
    let mut text = Vec::new();
    let ret = TEXT_RVA + 7 * n;
    for _ in 0..n {
        let end = TEXT_RVA + text.len() as u32 + 5;
        text.push(0xe8);
        text.extend_from_slice(&rel32(end, i64::from(ret)));
        text.extend_from_slice(&[0x74, 0x00]);
    }
    text.push(0xc3);
    text
}

/// `je +1` into the immediate of a `mov`, so candidates overlap and overlap
/// resolution runs in `finish`.
fn overlap(n: u32) -> Vec<u8> {
    let mut text = [0x74, 0x01, 0xb8, 0x90, 0x90, 0x90, 0x90].repeat(n as usize);
    text.push(0xc3);
    text
}

/// An address inside the first instruction of the shapes below.
const INSIDE: u32 = BASE as u32 + TEXT_RVA + 2;

/// `mov edi, 0x90909090`, `n` times `push held`, and `ret`.
fn pushes(n: u32, held: u32) -> Vec<u8> {
    let mut text = vec![0xbf, 0x90, 0x90, 0x90, 0x90];
    for _ in 0..n {
        text.push(0x68);
        text.extend_from_slice(&held.to_le_bytes());
    }
    text.push(0xc3);
    text
}

fn push_inside(n: u32) -> Vec<u8> {
    pushes(n, INSIDE)
}

/// The same `mov`, and `je` over a call to its middle, so the call is a block.
fn call_inside(n: u32) -> Vec<u8> {
    let mut text = pushes(0, 0);
    text.pop();
    for _ in 0..n {
        text.extend_from_slice(&[0x74, 0x05]);
        let end = TEXT_RVA + text.len() as u32 + 5;
        text.push(0xe8);
        text.extend_from_slice(&rel32(end, i64::from(TEXT_RVA + 2)));
    }
    text.push(0xc3);
    text
}

/// The same `mov`, and a call through a far pointer to its middle and a `jcc`
/// to nowhere per pair, one block, one edge, one call and two unresolved
/// references.
fn far_inside(n: u32) -> Vec<u8> {
    let mut text = pushes(0, 0);
    text.pop();
    for _ in 0..n {
        text.push(0x9a);
        text.extend_from_slice(&INSIDE.to_le_bytes());
        text.extend_from_slice(&[0x23, 0x00]);
        let end = TEXT_RVA + text.len() as u32 + 6;
        text.extend_from_slice(&[0x0f, 0x84]);
        text.extend_from_slice(&rel32(end, 0x7000_0000));
    }
    text.push(0xc3);
    text
}

type Shape = (&'static str, fn(u32) -> Vec<u8>);

const SHAPES: &[Shape] = &[
    ("jcc_next", jcc_next),
    ("jmp_next", jmp_next),
    ("jcc_out", jcc_out),
    ("call_over", call_over),
    ("calli_over", calli_over),
    ("calli_jccout", calli_jccout),
    ("call_jcc", call_jcc),
    ("push_inside", push_inside),
    ("call_inside", call_inside),
    ("far_inside", far_inside),
];

/// Small sizes, where the part per flow counts, and sizes just above a
/// doubling of the vectors.
fn sizes() -> Vec<u32> {
    let mut sizes: Vec<u32> = (1..=40).collect();
    sizes.extend([255, 256, 257, 1023, 1024, 1025, 4095, 4096, 4097, 8193]);
    sizes
}

// Tables and frames, whose share is held per target.

struct Asm {
    bytes: Vec<u8>,
}

impl Asm {
    fn new(len: u32) -> Self {
        Self {
            bytes: vec![0xcc; len as usize],
        }
    }

    fn at(&mut self, rva: u32, bytes: &[u8]) {
        let offset = (rva - TEXT_RVA) as usize;
        self.bytes[offset..offset + bytes.len()].copy_from_slice(bytes);
    }

    fn dword(&mut self, rva: u32, value: u32) {
        self.at(rva, &value.to_le_bytes());
    }

    /// `cmp eax, entries - 1`, `ja default` and `jmp [eax*4+table]` at `pc`,
    /// 18 bytes.
    fn site(&mut self, pc: u32, entries: u32, default: u32, table: u32) {
        self.at(pc, &[0x3d]);
        self.dword(pc + 1, entries - 1);
        let mut ja = vec![0x0f, 0x87];
        ja.extend_from_slice(&rel32(pc + 11, i64::from(default)));
        self.at(pc + 5, &ja);
        let mut jump = vec![0xff, 0x24, 0x85];
        jump.extend_from_slice(&(BASE as u32 + table).to_le_bytes());
        self.at(pc + 11, &jump);
    }
}

const SITE: u32 = 18;

/// `sites` bound-checked tables of `entries` entries. With `distinct`, entry
/// `j` of every table goes to its own `nop; ret`.
fn tables_text(sites: u32, entries: u32, distinct: bool) -> Vec<u8> {
    let tables = TEXT_RVA + sites * SITE + 16;
    let targets = tables + sites * entries * 4;
    let mut asm = Asm::new(targets - TEXT_RVA + entries * 2 + 64);
    for site in 0..sites {
        let pc = TEXT_RVA + site * SITE;
        let table = tables + site * entries * 4;
        asm.site(pc, entries, pc + SITE, table);
        for entry in 0..entries {
            let target = if distinct {
                targets + 2 * entry
            } else {
                targets
            };
            asm.dword(table + 4 * entry, BASE as u32 + target);
        }
    }
    asm.at(TEXT_RVA + sites * SITE, &[0xc3]);
    for entry in 0..if distinct { entries } else { 1 } {
        asm.at(targets + 2 * entry, &[0x90, 0xc3]);
    }
    asm.bytes
}

/// A table of `entries` targets that are unresolved indirect calls, each
/// followed by `filler` bytes that do not decode (`0f 04`) or by the next
/// call. Every target is a block with a call and an unresolved call.
fn table_calls_text(entries: u32, filler: bool) -> Vec<u8> {
    let table = TEXT_RVA + SITE + 16;
    let targets = table + entries * 4;
    let body = if filler { 8 } else { 6 };
    let mut asm = Asm::new(targets - TEXT_RVA + entries * body + 64);
    asm.site(TEXT_RVA, entries, TEXT_RVA + SITE, table);
    asm.at(TEXT_RVA + SITE, &[0xc3]);
    for entry in 0..entries {
        let target = targets + entry * body;
        asm.dword(table + 4 * entry, BASE as u32 + target);
        let mut code = vec![0xff, 0x15];
        code.extend_from_slice(&(BASE as u32 + 0x1000).to_le_bytes());
        if filler {
            code.extend_from_slice(&[0x0f, 0x04]);
        }
        asm.at(target, &code);
    }
    asm.bytes
}

/// A table with `inside` targets that are calls followed by bytes that do not
/// decode, within `max_span`, and `outside` distinct targets beyond it, each
/// an unresolved reference. Returns the text and the span.
fn table_mixed_text(inside: u32, outside: u32) -> (Vec<u8>, u32) {
    let entries = inside + outside;
    let calls = TEXT_RVA + SITE + 16;
    let span = SITE + 16 + inside * 8;
    let table = calls + inside * 8;
    let far = table + entries * 4;
    let mut asm = Asm::new(far - TEXT_RVA + outside * 2 + 64);
    asm.site(TEXT_RVA, entries, TEXT_RVA + SITE, table);
    asm.at(TEXT_RVA + SITE, &[0xc3]);
    for entry in 0..inside {
        let target = calls + entry * 8;
        asm.dword(table + 4 * entry, BASE as u32 + target);
        let mut code = vec![0xff, 0x15];
        code.extend_from_slice(&(BASE as u32 + 0x1000).to_le_bytes());
        code.extend_from_slice(&[0x0f, 0x04]);
        asm.at(target, &code);
    }
    for entry in 0..outside {
        let target = far + entry * 2;
        asm.dword(table + 4 * (inside + entry), BASE as u32 + target);
        asm.at(target, &[0x90, 0xc3]);
    }
    (asm.bytes, span)
}

fn except_seq(count: u32) -> Vec<u8> {
    let mut code = exc::Code::new(exc::Mode::Signature);
    let mut pc = exc::TEXT_RVA;
    for _ in 0..count {
        pc = exc::except(
            &mut code,
            pc,
            exc::Rtl::HandleAnyException,
            exc::nop,
            exc::nop,
        )
        .cont;
    }
    code.at(pc, &[0xc3]);
    exc::image(&code, None)
}

fn finally_seq(count: u32) -> Vec<u8> {
    let mut code = exc::Code::new(exc::Mode::Signature);
    let mut pc = exc::TEXT_RVA;
    for _ in 0..count {
        pc = exc::finally(&mut code, pc, exc::Terminal::Ret, exc::nop).cont;
    }
    code.at(pc, &[0xc3]);
    exc::image(&code, None)
}

fn on_seq(count: u32, entries: u32) -> Vec<u8> {
    let mut code = exc::Code::new(exc::Mode::Signature);
    let mut pc = exc::TEXT_RVA;
    let clauses: Vec<(u32, u32)> = (0..entries).map(|entry| (0x1800 + 4 * entry, 1)).collect();
    for _ in 0..count {
        pc = exc::on_clauses(&mut code, pc, &clauses).0.cont;
    }
    code.at(pc, &[0xc3]);
    exc::image(&code, None)
}

fn nested_seq(depth: u32) -> Vec<u8> {
    let mut code = exc::Code::new(exc::Mode::Signature);
    let cont = nested(&mut code, exc::TEXT_RVA, depth).cont;
    code.at(cont, &[0xc3]);
    exc::image(&code, None)
}

/// Images with tables or frames, the start and the options of each.
fn structure_cases() -> Vec<(String, Vec<u8>, FlowOptions)> {
    let tables = options(true, false);
    let both = options(true, true);
    let span = |max_span: u32| FlowOptions { max_span, ..tables };
    let mut cases = Vec::new();
    for entries in [1u32, 2, 16, 256, 4096] {
        for distinct in [false, true] {
            cases.push((
                format!("tables(1x{entries}, distinct {distinct})"),
                big_image(&tables_text(1, entries, distinct)),
                both,
            ));
        }
    }
    for sites in [2u32, 64] {
        cases.push((
            format!("tables({sites}x2)"),
            big_image(&tables_text(sites, 2, false)),
            both,
        ));
    }
    // Every target beyond the span is an unresolved reference, with no
    // decoded instruction to hold bytes for it.
    for entries in [16u32, 257, 513, 1025, 2049, 4096] {
        cases.push((
            format!("table_out_of_span({entries})"),
            big_image(&tables_text(1, entries, true)),
            span(0x40),
        ));
    }
    for (inside, outside) in [(1u32, 4095u32), (512, 513), (2048, 2048), (4095, 1)] {
        let (text, max_span) = table_mixed_text(inside, outside);
        cases.push((
            format!("table_mixed({inside}+{outside})"),
            big_image(&text),
            span(max_span),
        ));
    }
    for entries in [4u32, 33, 257, 1025, 4096] {
        for filler in [false, true] {
            cases.push((
                format!("table_calls({entries}, filler {filler})"),
                big_image(&table_calls_text(entries, filler)),
                tables,
            ));
        }
    }
    for count in [1u32, 8, 40] {
        cases.push((format!("except_seq({count})"), except_seq(count), both));
        cases.push((format!("finally_seq({count})"), finally_seq(count), both));
    }
    for (count, entries) in [(1u32, 64u32), (4, 16), (16, 2), (30, 1)] {
        cases.push((
            format!("on_seq({count}x{entries})"),
            on_seq(count, entries),
            both,
        ));
    }
    for depth in [4u32, 32] {
        cases.push((format!("nested({depth})"), nested_seq(depth), both));
    }
    cases
}

/// Bytes per instruction that follow from the element sizes. One block and
/// its index entry, one call and two unresolved references per instruction,
/// at twice their length in capacity, plus the old buffer of the unresolved
/// vector while it grows.
fn derived_bound_per_instruction() -> u64 {
    use std::mem::size_of;
    let raw = size_of::<BasicBlock>()
        + size_of::<u32>()
        + size_of::<CallRef>()
        + 2 * size_of::<UnresolvedEdge>();
    (2 * raw + 2 * size_of::<UnresolvedEdge>()) as u64
}

#[test]
fn the_flat_reserve_covers_the_bound_derived_from_the_element_sizes() {
    use std::mem::size_of;
    assert_eq!(derived_bound_per_instruction(), 136);
    assert_eq!(FINISH_TEMP_PER_INSTRUCTION, 144);
    assert!(FINISH_TEMP_PER_INSTRUCTION >= derived_bound_per_instruction());
    // The first growth of the five vectors that grow per instruction.
    let first_growth = 4
        * (size_of::<BasicBlock>()
            + size_of::<u32>()
            + size_of::<Edge>()
            + size_of::<CallRef>()
            + size_of::<UnresolvedEdge>()) as u64;
    assert_eq!(FINISH_TEMP_PER_FLOW, 208);
    assert_eq!(FINISH_TEMP_PER_FLOW, first_growth);
    // A target is one unresolved reference, live twice while its vector
    // grows plus its share of the capacity, and one edge.
    let per_target = (3 * size_of::<UnresolvedEdge>() + size_of::<Edge>()) as u64;
    assert_eq!(per_target, 44);
    assert_eq!(FINISH_TEMP_PER_TABLE_TARGET, 48);
    assert_eq!(FINISH_TEMP_PER_FRAME_TARGET, 48);
    assert!(FINISH_TEMP_PER_TABLE_TARGET >= per_target);
}

/// Instruction shapes at every small size and just above the doublings,
/// with and without tables and frames.
#[test]
fn finish_peak_fits_the_held_bytes_on_adversarial_shapes() {
    warm_up();
    for &(name, shape) in SHAPES {
        for n in sizes() {
            let data = big_image(&shape(n));
            for options in [options(false, false), options(true, true)] {
                let run = roomy(&data, TEXT_RVA, options);
                assert!(!stopped_by_a_resource(run.status), "{name}({n}): {run:?}");
                assert!(run.probe.decoded > n as usize, "{name}({n}): {run:?}");
                run.assert_reserve_was_enough(&format!("{name}({n}) {options:?}"));
                assert_eq!(run.losses, [0; 5], "{name}({n}): {run:?}");
            }
        }
    }
}

/// Tables and frames, including tables whose targets are all unresolved and
/// tables whose targets are blocks with an unresolved call each.
#[test]
fn finish_peak_fits_the_held_bytes_on_tables_and_frames() {
    warm_up();
    for (name, data, options) in structure_cases() {
        let run = roomy(&data, TEXT_RVA, options);
        assert!(
            run.tables > 0 || run.frames > 0,
            "{name} recognized nothing: {run:?}"
        );
        run.assert_reserve_was_enough(&name);
        assert_eq!(run.lost(FinishLoss::Retained), 0, "{name}: {run:?}");
        assert_eq!(run.lost(FinishLoss::SingleFlow), 0, "{name}: {run:?}");
    }
}

/// A table whose 4 096 targets are all beyond the span holds bytes for them
/// only in its share per target, and finishes on a parent swept around the
/// smallest memory that completes it.
/// The tree algorithm adds its arrays to those of the classic loop only in
/// a flow that passes the ceiling. Forced from the start of every
/// resolution, the peak of `finish` still fits the held bytes, on
/// overlapping candidates of every small size and above each doubling, and
/// on the tables and frames, whose rounds also resolve.
#[test]
fn finish_peak_fits_the_held_bytes_when_the_tree_resolves() {
    warm_up();
    super::super::build::take_meter();
    for n in sizes() {
        let data = big_image(&overlap(n));
        for options in [options(false, false), options(true, true)] {
            let run =
                super::super::build::with_ceiling(Some(0), || roomy(&data, TEXT_RVA, options));
            run.assert_reserve_was_enough(&format!("overlap({n})"));
        }
    }
    for (name, data, options) in structure_cases() {
        let run = super::super::build::with_ceiling(Some(0), || roomy(&data, TEXT_RVA, options));
        run.assert_reserve_was_enough(&name);
    }
    let meter = super::super::build::take_meter();
    assert!(meter.switches > 0, "{meter:?}");
}

/// Work of `finish` for `held` addresses inside a flow of `count` instructions
/// and `bytes` bytes. It is one search each, or a map with one bit per byte,
/// one step per instruction and one test per address, whichever is less.
fn held_work(held: u32, count: u32, bytes: u32) -> u64 {
    let searches = u64::from(held) * search_work(count as usize);
    searches.min(u64::from(bytes.div_ceil(64) + count + held))
}

/// `finish` pays for each address between the first instruction and the end of
/// the last one. An address that no instruction of the flow may hold pays
/// nothing.
#[test]
fn an_address_in_the_flow_pays_a_search_or_its_share_of_a_map() {
    warm_up();
    let work = |n: u32, held: u32| {
        let run = roomy(
            &big_image(&pushes(n, held)),
            TEXT_RVA,
            options(false, false),
        );
        assert_eq!(run.unresolved, if held == INSIDE { n as usize } else { 0 });
        run.probe.linear_work
    };
    let mut mapped = 0;
    for n in [1u32, 14, 100, 1000] {
        let start = BASE as u32 + TEXT_RVA;
        // The end of the `ret`.
        let end = start + 6 + 5 * n;
        let paid = held_work(n, n + 2, 6 + 5 * n);
        mapped += u32::from(paid < u64::from(n) * search_work(n as usize + 2));
        let nothing = work(n, 0x10);
        assert_eq!(work(n, start - 1), nothing, "{n}");
        assert_eq!(work(n, end), nothing, "{n}");
        for held in [start, INSIDE, start + 5, end - 1] {
            // An instruction to mark pays one search more.
            let marked = if held == INSIDE { u64::from(n) } else { 0 };
            let paid = paid + marked * search_work(n as usize + 2);
            assert_eq!(work(n, held), nothing + paid, "{n} {held:x}");
        }
    }
    assert!((1..4).contains(&mapped), "{mapped}");
}

/// `cmp eax, 1 / ja X / jmp [eax*4 + TABLE]`, and `other` followed by the two
/// cases, which starts with `X`.
fn run_with_a_table(other: &[u8]) -> Run {
    let run = roomy(&image_with_a_table(other), TEXT_RVA, options(true, true));
    assert_eq!((run.status, run.tables), (FlowStatus::Complete, 1));
    assert_eq!(run.rounds, 3);
    run
}

fn image_with_a_table(other: &[u8]) -> Vec<u8> {
    const TABLE: u32 = TEXT_RVA + 0x6000;
    let mut code = Asm::new(0x7000);
    let end = TEXT_RVA + SITE + other.len() as u32;
    code.site(TEXT_RVA, 2, TEXT_RVA + SITE, TABLE);
    code.at(TEXT_RVA + SITE, other);
    code.at(end, &[0xc3, 0xc3]);
    code.dword(TABLE, BASE as u32 + end);
    code.dword(TABLE + 4, BASE as u32 + end + 1);
    big_image(&code.bytes)
}

/// The rounds pay the same map whatever the instructions hold, and reading it
/// is part of each step of a chain. Only `finish` pays for the addresses.
#[test]
fn the_rounds_pay_the_same_whatever_the_instructions_hold() {
    warm_up();
    assert_eq!(run_with_a_table(&pushes(1, 0x10)).work, 1_216);
    for n in [1u32, 14, 100, 1000] {
        let nothing = run_with_a_table(&pushes(n, 0x10));
        for held in [TEXT_RVA, TEXT_RVA + SITE, TEXT_RVA + 0x6800] {
            let run = run_with_a_table(&pushes(n, BASE as u32 + held));
            let finish = run.probe.linear_work - nothing.probe.linear_work;
            assert_eq!(run.work - nothing.work, finish, "{n} {held:x}");
            assert_eq!(finish == 0, held == TEXT_RVA + 0x6800, "{n} {held:x}");
        }
        // The targets of the calls to another function too.
        let calls = |target: u32| {
            let mut code = Vec::new();
            for call in 0..n {
                code.push(0xe8);
                let end = TEXT_RVA + SITE + 5 * (call + 1);
                code.extend_from_slice(&rel32(end, i64::from(target)));
            }
            code.push(0xc3);
            run_with_a_table(&code).work
        };
        let count = n + 6;
        let finish = held_work(n, count, SITE + 5 * n + 3);
        assert_eq!(calls(TEXT_RVA) - calls(TEXT_RVA + 0x6800), finish, "{n}");
    }
}

/// Each entry that repeats the one before it is left out of the sort of the
/// targets, which every round pays in its worst case.
#[test]
fn a_table_pays_the_sort_of_the_targets_that_change_from_one_entry_to_the_next() {
    warm_up();
    for entries in [8u32, 128, 1024] {
        // The same two targets, half of the entries each.
        let work = |grouped: bool| {
            let tables = TEXT_RVA + SITE + 16;
            let mut text = tables_text(1, entries, true);
            for entry in 0..entries {
                let second = if grouped {
                    entry >= entries / 2
                } else {
                    entry % 2 == 1
                };
                let target = tables + 4 * entries + 2 * u32::from(second);
                let at = (tables - TEXT_RVA + 4 * entry) as usize;
                put32(&mut text, at, BASE as u32 + target);
            }
            let run = roomy(&big_image(&text), TEXT_RVA, options(true, false));
            assert_eq!((run.status, run.tables), (FlowStatus::Complete, 1));
            assert_eq!(run.rounds, 3);
            run.work
        };
        let sorts = 3 * (sort_bound(entries as usize).unwrap() - sort_bound(2).unwrap());
        assert_eq!(work(false) - work(true), sorts, "{entries}");
    }
}

/// Each of the two maps of a round takes one bit per byte of the flow, and they
/// are given back before the next round. The three rounds of these flows need
/// the memory of one pair. What the instructions hold takes none.
#[test]
fn the_map_of_a_round_does_not_outlive_it() {
    warm_up();
    let memory = |held: u32, words: usize| {
        let mut other = pushes(1000, held);
        // Bytes that no instruction reaches, before the targets of the table.
        other.resize(other.len() + 64 * words, 0xcc);
        let data = image_with_a_table(&other);
        smallest_memory_that_completes(&data, options(true, true))
    };
    let near = memory(0x10, 0);
    assert_eq!(memory(BASE as u32 + TEXT_RVA + SITE, 0), near);
    for words in [16, 256] {
        assert_eq!(memory(0x10, words) - near, 2 * 8 * words as u64, "{words}");
    }
}

#[test]
fn a_table_of_unresolved_targets_finishes_at_its_memory_threshold() {
    warm_up();
    let data = big_image(&tables_text(1, 4096, true));
    let options = FlowOptions {
        max_span: 0x40,
        ..options(true, false)
    };
    let full = roomy(&data, TEXT_RVA, options);
    assert_eq!(full.tables, 1);
    assert_eq!(full.unresolved, 4096);
    let threshold = smallest_memory_that_completes(&data, options);
    for memory in (threshold.saturating_sub(2_048)..threshold + 64).step_by(4) {
        let run = run(&data, TEXT_RVA, options, Some(memory), CfgLimits::default());
        run.assert_reserve_was_enough(&format!("{memory} bytes"));
    }
}

fn smallest_memory_that_completes(data: &[u8], options: FlowOptions) -> u64 {
    let (mut low, mut high) = (0u64, 64u64 << 20);
    while low + 1 < high {
        let middle = (low + high) / 2;
        let run = run(data, TEXT_RVA, options, Some(middle), CfgLimits::default());
        if run.status == FlowStatus::Complete {
            high = middle;
        } else {
            low = middle;
        }
    }
    high
}

/// The smallest flows, on every parent memory around the smallest one that
/// completes them. Below it decoding stops, and at it `finish` keeps the
/// block it built.
#[test]
fn minimal_flows_keep_their_block_at_the_memory_threshold() {
    warm_up();
    for text in [vec![0xc3], vec![0x90, 0xc3]] {
        let data = big_image(&text);
        for options in [options(false, false), options(true, true)] {
            let threshold = smallest_memory_that_completes(&data, options);
            for memory in threshold.saturating_sub(512)..threshold + 16 {
                let run = run(&data, TEXT_RVA, options, Some(memory), CfgLimits::default());
                run.assert_reserve_was_enough(&format!("{text:x?} with {memory} bytes"));
                if run.status == FlowStatus::Complete {
                    assert_eq!(run.blocks, 1, "{text:x?} with {memory} bytes");
                }
            }
        }
    }
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

/// `tokens` gadgets drawn with `weights`. Every gadget falls through or
/// branches to the next one, so the whole text is reachable from the byte
/// after the leading `ret`, which every local call targets.
fn mix_text(tokens: u32, weights: &[u32; 12], rng: &mut Rng) -> Vec<u8> {
    let total: u32 = weights.iter().sum();
    let mut text: Vec<u8> = vec![0xc3];
    let ret_at = TEXT_RVA;
    for _ in 0..tokens {
        let mut pick = (rng.next() % u64::from(total)) as u32;
        let mut kind = 0;
        for (index, &weight) in weights.iter().enumerate() {
            if pick < weight {
                kind = index;
                break;
            }
            pick -= weight;
        }
        let pc = TEXT_RVA + text.len() as u32;
        let cell = (BASE as u32 + 0x1000).to_le_bytes();
        match kind {
            0 => text.push(0x90),
            1 => text.extend_from_slice(&[0x74, 0x00]),
            2 => text.extend_from_slice(&[0x74, 0x01, 0x90]),
            3 => text.extend_from_slice(&[0xeb, 0x00]),
            4 => {
                text.extend_from_slice(&[0x0f, 0x84]);
                text.extend_from_slice(&rel32(pc + 6, 0x7000_0000));
            }
            5 => {
                text.push(0xe8);
                text.extend_from_slice(&rel32(pc + 5, i64::from(ret_at)));
            }
            6 => {
                text.extend_from_slice(&[0xff, 0x15]);
                text.extend_from_slice(&cell);
            }
            7 => text.extend_from_slice(&[0x74, 0x01, 0xc3]),
            8 => text.extend_from_slice(&[0x74, 0x01, 0xcc]),
            9 => {
                text.extend_from_slice(&[0x74, 0x06, 0xff, 0x25]);
                text.extend_from_slice(&cell);
            }
            10 => text.extend_from_slice(&[0xeb, 0x01, 0xcc]),
            _ => {
                text.extend_from_slice(&[0x74, 0x05, 0xe8]);
                text.extend_from_slice(&rel32(pc + 7, i64::from(ret_at)));
            }
        }
    }
    text.push(0xc3);
    text
}

/// Skewed random mixes of gadgets with fixed seeds.
#[test]
fn finish_peak_fits_the_held_bytes_on_random_mixes() {
    warm_up();
    for seed in 1..=16u64 {
        let mut rng = Rng(0x9e37_79b9_7f4a_7c15 ^ seed.wrapping_mul(0x2545_f491_4f6c_dd1d));
        let mut weights = [0u32; 12];
        for weight in &mut weights {
            *weight = if rng.next().is_multiple_of(3) {
                (rng.next() % 12) as u32
            } else {
                0
            };
        }
        if weights.iter().sum::<u32>() == 0 {
            weights[1] = 1;
        }
        for tokens in [150u32, 1025, 4097] {
            let data = big_image(&mix_text(tokens, &weights, &mut rng));
            let run = roomy(&data, TEXT_RVA + 1, options(true, true));
            run.assert_reserve_was_enough(&format!("seed {seed}, {tokens} tokens"));
            assert_eq!(run.lost(FinishLoss::Retained), 0);
            assert_eq!(run.lost(FinishLoss::SingleFlow), 0);
        }
    }
}

/// The finished flow is refused by the retained quota or by
/// `single_flow_bytes` on purpose. Those losses are counted apart from the
/// ones of the held bytes, which stay at zero.
#[test]
fn quota_refusals_in_finish_are_not_reserve_losses() {
    warm_up();
    let data = big_image(&calli_over(1025));
    let options = options(false, false);
    let full = roomy(&data, TEXT_RVA, options);
    assert_eq!(full.status, FlowStatus::Complete);
    let decoded = full.probe.decoded as u64;
    let single = run(
        &data,
        TEXT_RVA,
        options,
        None,
        CfgLimits {
            single_flow_bytes: SINGLE_FLOW_PER_INSTRUCTION * (decoded + 1),
            ..CfgLimits::default()
        },
    );
    assert_eq!(
        single.status,
        FlowStatus::Partial(PartialReason::Resource(CfgResource::SingleFlow))
    );
    assert_eq!(single.lost(FinishLoss::SingleFlow), 1);
    assert_eq!(single.lost(FinishLoss::Reserve), 0);
    let retained = run(
        &data,
        TEXT_RVA,
        options,
        None,
        CfgLimits {
            cache_live_bytes: 1024,
            ..CfgLimits::default()
        },
    );
    assert_eq!(
        retained.status,
        FlowStatus::Partial(PartialReason::Resource(CfgResource::RetainedMemory))
    );
    assert_eq!(retained.lost(FinishLoss::Retained), 1);
    assert_eq!(retained.lost(FinishLoss::Reserve), 0);
    for run in [single, retained] {
        assert_eq!(run.blocks, 0);
        assert!(run.probe.peak_net <= run.probe.held as i64);
    }
}

/// Whether `flow` is coherent. Its blocks do not overlap, the entry starts
/// one, every edge ends at a block start and every block is reached from
/// the entry through edges.
fn coherent(flow: &Flow, entry: u32) -> bool {
    let blocks = &flow.blocks;
    let disjoint = blocks
        .windows(2)
        .all(|pair| pair[0].start_rva + u32::from(pair[0].len) <= pair[1].start_rva);
    let at = |rva: u32| {
        blocks
            .binary_search_by_key(&rva, |block| block.start_rva)
            .ok()
    };
    if blocks.is_empty() {
        return true;
    }
    let Some(first) = at(entry) else {
        return false;
    };
    let mut seen = vec![false; blocks.len()];
    let mut stack = vec![first];
    seen[first] = true;
    while let Some(index) = stack.pop() {
        let block = &blocks[index];
        let edges = &flow.edges[block.edge_first as usize..][..usize::from(block.edge_count)];
        for edge in edges {
            let Some(next) = at(edge.target_rva) else {
                return false;
            };
            if !seen[next] {
                seen[next] = true;
                stack.push(next);
            }
        }
    }
    disjoint && seen.iter().all(|&seen| seen)
}

/// Builds like `run` and records the starts of the kept instructions and
/// whether the flow is coherent.
fn run_kept(
    data: &[u8],
    options: FlowOptions,
    parent: Option<Budget>,
    limits: CfgLimits,
) -> (Run, Vec<u32>) {
    use super::super::build::KEPT;
    KEPT.with(|kept| *kept.borrow_mut() = Some(Vec::new()));
    let run = run_on(data, TEXT_RVA, options, parent, limits);
    let kept = KEPT
        .with(|kept| kept.borrow_mut().take())
        .unwrap_or_default();
    (run, kept)
}

fn wide() -> CfgLimits {
    CfgLimits {
        session_work: 1 << 40,
        flow_work: 1 << 40,
        redecode_work: 1 << 40,
        ..CfgLimits::default()
    }
}

fn fallback_meter() -> super::super::build::FallbackMeter {
    super::super::build::FALLBACK.with(|meter| meter.replace(Default::default()))
}

/// Runs `body` with `finish` going straight to the fallback.
fn skipping_exact<T>(body: impl FnOnce() -> T) -> T {
    use super::super::build::SKIP_EXACT;
    SKIP_EXACT.with(|skip| skip.set(true));
    let result = body();
    SKIP_EXACT.with(|skip| skip.set(false));
    result
}

/// A flow that decoded within its work is never emptied for lack of work in
/// `finish`. With the work above the reserve the exact resolution runs, and
/// when that is refused the fallback keeps a coherent set. Every flow work
/// from decoding and the linear reserve to the exact result is tried.
#[test]
fn overlap_resolution_never_empties_a_decoded_flow_for_lack_of_work() {
    warm_up();
    let options = options(false, false);
    fallback_meter();
    for groups in [100u32, 400, 800, 2048] {
        let data = big_image(&overlap(groups));
        let (ample, exact) = run_kept(&data, options, None, wide());
        assert!(!stopped_by_a_resource(ample.status), "{ample:?}");
        let candidates = 6 * u64::from(groups) + 1;
        for per in (160u64..=420).step_by(4) {
            let limits = CfgLimits {
                flow_work: per * candidates,
                ..CfgLimits::default()
            };
            let (r, kept) = run_kept(&data, options, None, limits);
            assert_eq!(r.lost(FinishLoss::Work), 0, "{groups} {per}: {r:?}");
            r.assert_reserve_was_enough(&format!("{groups} {per}"));
            assert!(r.blocks > 0 && r.coherent, "{groups} {per}: {r:?}");
            if r.probe.decoded as u64 == candidates && !stopped_by_a_resource(r.status) {
                assert_eq!(kept, exact, "{groups} {per}");
            }
        }
        let r = roomy(&data, TEXT_RVA, options);
        assert_eq!(r.lost(FinishLoss::Work), 0, "{groups}: {r:?}");
        assert!(r.blocks > 0 && r.coherent, "{groups}: {r:?}");
    }
    let meter = fallback_meter();
    assert!(meter.runs > 20, "{meter:?}");
    assert!(meter.operations <= meter.paid, "{meter:?}");
}

/// A text where the fallback keeps another instruction
/// than the exact resolution. `je` at 0 skips to the `ret` at 8, inside the
/// `mov` at 5, which only the long chain from the `jmp` at 36 reaches. The
/// exact resolution keeps the `mov` at 5, the lower start that stays
/// reachable without the `ret`. The fallback takes candidates by address
/// as it reaches them, keeps the `ret` before it reaches the `mov`, and
/// rejects the `mov`.
fn fallback_counterexample() -> Vec<u8> {
    let mut text = vec![0xccu8; 40];
    text[0..4].copy_from_slice(&[0x74, 0x06, 0xeb, 0x20]);
    text[5..10].copy_from_slice(&[0xb8, 0x90, 0x90, 0xc3, 0x90]);
    text[36..38].copy_from_slice(&[0xeb, 0xdf]);
    text
}

/// The fallback is coherent but not a subset of the exact resolution. The
/// sets of kept instructions differ, while the bytes they cover do not
/// show it, since the `ret` lies inside the `mov`.
#[test]
fn the_fallback_is_coherent_but_not_a_subset_of_the_exact_resolution() {
    warm_up();
    let options = options(false, false);
    let data = big_image(&fallback_counterexample());
    let (ample, exact) = run_kept(&data, options, None, wide());
    let (fallback, greedy) =
        skipping_exact(|| run_kept(&data, options, None, CfgLimits::default()));
    let at = |offset: u32| TEXT_RVA + offset;
    assert!(
        exact.contains(&at(5)) && !exact.contains(&at(8)),
        "{exact:x?}"
    );
    assert!(
        greedy.contains(&at(8)) && !greedy.contains(&at(5)),
        "{greedy:x?}"
    );
    assert!(ample.coherent && fallback.coherent);
    assert_eq!(
        fallback.status,
        FlowStatus::Partial(PartialReason::Resource(CfgResource::FlowWork))
    );
    assert_eq!(ample.overlap_resolution, OverlapResolution::Exact);
    assert_eq!(fallback.overlap_resolution, OverlapResolution::Greedy);
    // The same happens on real exhaustion, for some flow work below the
    // exact cost and above decoding.
    let mut diverged = 0;
    let mut fell_back = 0;
    for work in (1_100u64..=1_900).step_by(10) {
        let limits = CfgLimits {
            flow_work: work,
            session_work: work,
            ..CfgLimits::default()
        };
        let (r, kept) = run_kept(&data, options, None, limits);
        assert_eq!(r.lost(FinishLoss::Work), 0, "{work}: {r:?}");
        assert!(r.coherent, "{work}: {r:?}");
        if kept == greedy && kept != exact {
            diverged += 1;
        }
        if r.overlap_resolution == OverlapResolution::Greedy {
            fell_back += 1;
        }
    }
    assert!(diverged > 0);
    // Real exhaustion marks the flow too.
    assert!(fell_back > 0);
}

/// A refusal at any payment of the exact resolution in `finish`, by any of
/// the three work quotas, ends in the fallback computed from the decoded
/// set, the same as without running the exact resolution at all, with the
/// peak of `finish` within the held bytes. With the tree algorithm forced,
/// every payment of the tree is refused once too.
#[test]
fn a_refusal_at_any_payment_ends_in_the_clean_fallback() {
    use super::super::build::REFUSE_PAYMENT;
    warm_up();
    let options = options(false, false);
    let resources = [
        CfgResource::FlowWork,
        CfgResource::SessionWork,
        CfgResource::ParentWork,
    ];
    let texts = [
        overlap(40),
        fallback_counterexample(),
        late_overlap(60, 5),
        [0x74, 0x01].repeat(300),
    ];
    let mut refused = 0;
    for text in &texts {
        let data = big_image(text);
        let (clean, clean_kept) = skipping_exact(|| run_kept(&data, options, None, wide()));
        assert!(clean.coherent);
        for ceiling in [None, Some(0)] {
            REFUSE_PAYMENT.with(|cell| cell.set((None, CfgResource::FlowWork, 0)));
            super::super::build::with_ceiling(ceiling, || {
                run(&data, TEXT_RVA, options, None, wide())
            });
            let payments = REFUSE_PAYMENT.with(std::cell::Cell::get).2;
            assert!(payments > 0);
            for k in 1..=payments {
                let resource = resources[k as usize % 3];
                REFUSE_PAYMENT.with(|cell| cell.set((Some(k), resource, 0)));
                let (r, kept) = super::super::build::with_ceiling(ceiling, || {
                    run_kept(&data, options, None, wide())
                });
                assert_eq!(kept, clean_kept, "payment {k} of {payments}");
                assert_eq!(r.blocks, clean.blocks);
                assert_eq!(
                    r.status,
                    FlowStatus::Partial(PartialReason::Resource(resource)),
                    "payment {k}"
                );
                r.assert_reserve_was_enough(&format!("payment {k}"));
                assert_eq!(r.losses, [0; 5]);
                refused += 1;
            }
        }
    }
    REFUSE_PAYMENT.with(|cell| cell.set((None, CfgResource::FlowWork, 0)));
    assert!(refused > 200, "{refused}");
}

/// Each of the three work quotas can refuse the exact resolution, and each
/// ends in the fallback with its own reason and nothing lost.
#[test]
fn every_work_quota_ends_in_the_fallback() {
    warm_up();
    let options = options(false, false);
    let data = big_image(&overlap(2048));
    let candidates = 6 * 2048 + 1;
    let tight = 280 * candidates;
    let cases = [
        (
            None,
            CfgLimits {
                flow_work: tight,
                ..CfgLimits::default()
            },
            CfgResource::FlowWork,
        ),
        (
            None,
            CfgLimits {
                session_work: tight,
                flow_work: 1 << 40,
                ..CfgLimits::default()
            },
            CfgResource::SessionWork,
        ),
        (
            Some(parent_working(&data, tight)),
            wide(),
            CfgResource::ParentWork,
        ),
    ];
    for (parent, limits, resource) in cases {
        fallback_meter();
        let (r, _) = run_kept(&data, options, parent, limits);
        assert_eq!(
            r.status,
            FlowStatus::Partial(PartialReason::Resource(resource))
        );
        assert_eq!(r.probe.decoded as u64, candidates, "{resource:?}: {r:?}");
        assert_eq!(r.losses, [0; 5], "{resource:?}: {r:?}");
        assert!(r.blocks > 0 && r.coherent, "{resource:?}: {r:?}");
        assert_eq!(fallback_meter().runs, 1, "{resource:?}");
    }
}

/// Groups of 13 conditional branches, each to its own offset inside the
/// next 14 bytes, 13 `66` prefixes and a `nop`. There is a candidate at
/// every byte of the prefixes, so the windows of the fallback are full.
fn dense(groups: usize) -> Vec<u8> {
    let mut group = Vec::new();
    for branch in 0..13u8 {
        group.extend([0x74, 24 - branch]);
    }
    group.extend([0x66; 13]);
    group.push(0x90);
    let mut text = group.repeat(groups);
    text.push(0xc3);
    text
}

/// An overlap, then `count` conditional branches, each to its own `ret`
/// after them, the first one to the last `ret`, so the queue of the
/// fallback holds every target at once.
fn fan(count: usize) -> Vec<u8> {
    let mut text = vec![0x74, 0x01, 0xb8, 0xc3, 0x90, 0x90, 0x90];
    for branch in 0..count {
        let target = 6 * count + (count - 1 - branch);
        let rel = (target - 6 * (branch + 1)) as u32;
        text.extend([0x0f, 0x84]);
        text.extend(rel.to_le_bytes());
    }
    text.extend(std::iter::repeat_n(0xc3, count));
    text
}

/// The operations of the fallback per candidate and once more, counted at
/// every comparison of its queue, binary search and windows and at every
/// map operation, stay within `FINISH_WORK_PER_OVERLAPPING_INSTRUCTION`
/// up to the largest flow. The bound per candidate is 48 comparisons for a
/// queue entry and removal, 30 window steps, 18 for the search of a branch
/// target and 14 more, 110 in all. The fan fills the queue, and the dense
/// shape fills the windows.
#[test]
fn the_fallback_runs_within_its_share_of_the_reserve() {
    warm_up();
    let options = options(false, false);
    type Sized = (&'static str, fn(usize) -> Vec<u8>, &'static [usize]);
    let shapes: [Sized; 5] = [
        ("dense", dense, &[1, 10, 300, 2_520]),
        ("overlap", |n| overlap(n as u32), &[1, 100, 5_000, 10_922]),
        ("late", |n| late_overlap(n, 3), &[1, 1_000, 65_520]),
        ("fan", fan, &[1, 100, 32_760]),
        ("counterexample", |_| fallback_counterexample(), &[1]),
    ];
    let mut worst = 0;
    for (name, shape, sizes) in shapes {
        for &size in sizes {
            let data = big_image(&shape(size));
            fallback_meter();
            let (r, _) = skipping_exact(|| run_kept(&data, options, None, wide()));
            let meter = fallback_meter();
            assert_eq!(meter.runs, 1, "{name} {size}: {r:?}");
            assert!(r.coherent && r.blocks > 0, "{name} {size}: {r:?}");
            assert!(
                meter.worst <= FINISH_WORK_PER_OVERLAPPING_INSTRUCTION,
                "{name} {size}: {meter:?}"
            );
            if size == sizes[sizes.len() - 1] && name != "counterexample" {
                assert!(r.probe.decoded > 65_000, "{name}: {}", r.probe.decoded);
            }
            worst = worst.max(meter.worst);
            eprintln!(
                "{name} {size}: {} candidates, {} operations per share",
                meter.candidates, meter.worst
            );
        }
    }
    eprintln!("most operations per share {worst}");
}

/// A parent with `work` units left after preparing `data`.
fn parent_working(data: &[u8], work: u64) -> Budget {
    let mut parent = Budget::default();
    drop(prepare(data, &mut parent));
    let prepared = parent.used().work;
    Budget::new(crate::Limits {
        work: prepared + work,
        ..crate::Limits::default()
    })
}

/// Branches to the next instruction, then a branch into the immediate of a
/// `mov` whose bytes hold a `ret`, so two candidates overlap, and `tail`
/// more branches.
fn late_overlap(head: usize, tail: usize) -> Vec<u8> {
    let mut text = [0x74, 0x00].repeat(head);
    text.extend_from_slice(&[0x74, 0x01, 0xb8, 0xc3, 0x90, 0x90, 0x90]);
    text.extend([0x74, 0x00].repeat(tail));
    text.push(0xc3);
    text
}

/// From the first overlap on, decoding keeps aside the overlap share of the
/// reserve for every candidate and once more. The increase is checked
/// against what is left of the session and the flow, so the instruction that
/// reveals the overlap is refused when they cannot pay it, and `finish`
/// always starts with the whole reserve, which `arm_finish_probe` checks
/// against the quotas in every test.
#[test]
fn the_overlap_share_of_the_reserve_fits_the_quotas() {
    warm_up();
    let options = options(false, false);
    let (mut with, mut without) = (0, 0);
    for tail in [0usize, 1, 5, 40] {
        let data = big_image(&late_overlap(500, tail));
        for flow in (30_000u64..=170_000).step_by(1_000) {
            for session in [flow, 1 << 40] {
                let limits = CfgLimits {
                    flow_work: flow,
                    session_work: session,
                    ..CfgLimits::default()
                };
                let r = run(&data, TEXT_RVA, options, None, limits);
                let decoded = r.probe.decoded as u64;
                let linear = FINISH_WORK_PER_INSTRUCTION * decoded;
                if r.probe.work_reserve == linear {
                    without += 1;
                } else {
                    with += 1;
                    assert_eq!(
                        r.probe.work_reserve,
                        linear + fallback_work(decoded as usize),
                        "tail {tail}, flow {flow}: {r:?}"
                    );
                }
                assert!(r.probe.work_reserve <= r.probe.work_room);
            }
        }
    }
    assert!(
        with > 100 && without > 100,
        "{with} with, {without} without"
    );
}

/// Held bytes against the peak of `finish` on every shape, for the
/// measurements of the reserve. Run with `--ignored --nocapture`.
#[test]
#[ignore = "prints measurements"]
fn measure_finish_margins() {
    warm_up();
    eprintln!("FINISH\tshape\tdecoded\ttables\tframes\tunresolved\theld\tpeak_net\treal_peak");
    let mut rows = Vec::new();
    for &(name, shape) in SHAPES {
        for n in sizes() {
            let data = big_image(&shape(n));
            rows.push((
                format!("{name}({n})"),
                roomy(&data, TEXT_RVA, options(true, true)),
            ));
        }
    }
    for (name, data, options) in structure_cases() {
        rows.push((name, roomy(&data, TEXT_RVA, options)));
    }
    for (name, run) in rows {
        eprintln!(
            "FINISH\t{name}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            run.probe.decoded,
            run.tables,
            run.frames,
            run.unresolved,
            run.probe.held,
            run.probe.peak_net,
            run.probe.real_peak
        );
    }
}

/// No claim rests on a flow of the greedy fallback. In the counterexample
/// under an export, the exact flow holds the `ret` at 8 inside the `mov` at
/// 5 and leaves the `je` into the `mov` open, so the site is neither dropped
/// nor confirmed. The greedy flow keeps the `ret` instead, and the claims
/// name the fallback as the weakness.
#[test]
fn no_claim_rests_on_a_flow_of_the_greedy_fallback() {
    use super::locate_images::Pe;
    use crate::claim::{OwnerClaim, SiteClaim, SiteDoubt, Stop, Weakness};
    use crate::locate::{Coverage, DecodedAt, Locator, Owner, Strength};
    warm_up();
    const START: u32 = 0x1100;
    let mut pe = Pe::new();
    pe.code(START, &fallback_counterexample())
        .export("@Unit@Counter$qqrv", START);
    let data = pe.build();
    let site = Va(BASE + u64::from(START + 8));
    let answers = || {
        let mut parent = Budget::default();
        let prepared = prepare(&data, &mut parent);
        let locator = Locator::new(
            &prepared.indexes.view,
            &prepared.indexes.exports,
            &prepared.indexes.imports,
            &prepared.indexes.classes,
            &prepared.index,
            &mut parent,
        )
        .unwrap();
        let limits = CfgLimits::for_budget(&parent, 0x2000);
        let mut budget = CfgBudget::new(&mut parent, limits);
        let mut cache = FlowCache::new();
        let decoded = locator.decoded_at(&mut cache, &mut budget, site).unwrap();
        let owner = locator.owner_of(&mut cache, &mut budget, site).unwrap();
        let claims = locator
            .claims_many(&mut cache, &mut budget, &[site])
            .unwrap();
        (decoded, owner, claims[0].site, claims[0].owner)
    };
    let (decoded, owner, site_claim, owner_claim) = answers();
    let DecodedAt::Insufficient(seen) = decoded else {
        panic!("{decoded:?}")
    };
    let mov = Va(BASE + u64::from(START + 5));
    assert_eq!(seen.coverage, Coverage::Inside { start: mov, len: 5 });
    assert_eq!(seen.via.overlap_resolution, OverlapResolution::Exact);
    assert_eq!(
        seen.via.status,
        FlowStatus::Partial(PartialReason::StructuralConflict)
    );
    let open = Weakness::OpenPath {
        edge: Some(UnresolvedReason::InsideInstruction),
    };
    assert_eq!(owner, Owner::Insufficient(seen));
    assert_eq!(
        site_claim,
        SiteClaim::Unverified(SiteDoubt::WeakOnly {
            by: seen.via.flow.start,
            weakness: open,
            start: false,
        })
    );
    assert_eq!(
        owner_claim,
        OwnerClaim::Probable {
            start: seen.via.flow.start,
            strength: Strength::of(seen.via.evidence),
            weakness: open,
            limit: None,
            examined: 1,
            stop: Stop::Span,
        }
    );
    let (decoded, _, site_claim, owner_claim) = skipping_exact(answers);
    let DecodedAt::Insufficient(seen) = decoded else {
        panic!("{decoded:?}")
    };
    assert_eq!(seen.coverage, Coverage::Start { len: 1 });
    assert_eq!(seen.via.overlap_resolution, OverlapResolution::Greedy);
    assert_eq!(
        site_claim,
        SiteClaim::Unverified(SiteDoubt::WeakOnly {
            by: seen.via.flow.start,
            weakness: Weakness::Greedy,
            start: true,
        })
    );
    assert_eq!(
        owner_claim,
        OwnerClaim::Probable {
            start: seen.via.flow.start,
            strength: Strength::of(seen.via.evidence),
            weakness: Weakness::Greedy,
            limit: Weakness::Greedy.limit(),
            examined: 1,
            stop: Stop::Span,
        }
    );
}

/// A competitor of the greedy fallback keeps exclusivity unknown through
/// the Locator, never the reach. The counterexample under an export ends
/// before a second export that returns, and both are strong. Its exact flow
/// leaves the `je` into the `mov` open, and its greedy flow is not settled
/// either, so the owner of the second function is reached but never proven
/// exclusive on them, and the instruction that its exact flow starts at the
/// site stays confirmed. Skipping the exact resolution empties every flow,
/// so the second flow is cached before.
#[test]
fn a_greedy_competitor_keeps_exclusivity_unknown() {
    use super::super::build::SKIP_EXACT;
    use super::locate_images::Pe;
    use crate::claim::{Gap, Link, OwnerClaim, SiteClaim, SiteProof, Unsettled};
    use crate::locate::Strength;
    use crate::locate::{Locator, Owner};
    warm_up();
    const FIRST: u32 = 0x1100;
    const SECOND: u32 = FIRST + 40;
    let mut pe = Pe::new();
    pe.code(FIRST, &fallback_counterexample())
        .code(SECOND, &[0x55, 0x8b, 0xec, 0x5d, 0xc3])
        .export("@Unit@Counter$qqrv", FIRST)
        .export("@Unit@Next$qqrv", SECOND);
    let data = pe.build();
    let site = Va(BASE + u64::from(SECOND + 3));
    let answers = |skip: bool| {
        let mut parent = Budget::default();
        let prepared = prepare(&data, &mut parent);
        let view = &prepared.indexes.view;
        let locator = Locator::new(
            view,
            &prepared.indexes.exports,
            &prepared.indexes.imports,
            &prepared.indexes.classes,
            &prepared.index,
            &mut parent,
        )
        .unwrap();
        let limits = CfgLimits::for_budget(&parent, 0x2000);
        let mut budget = CfgBudget::new(&mut parent, limits);
        let mut cache = FlowCache::new();
        let second = Va(BASE + u64::from(SECOND));
        let imports = &prepared.indexes.imports;
        let flow = cache
            .get(
                view,
                &prepared.index,
                imports,
                second,
                FlowOptions::LOCATE,
                &mut budget,
            )
            .unwrap();
        assert_eq!(flow.status, FlowStatus::Complete);
        SKIP_EXACT.with(|flag| flag.set(skip));
        let owner = locator.owner_of(&mut cache, &mut budget, site).unwrap();
        let claims = locator
            .claims_many(&mut cache, &mut budget, &[site])
            .unwrap();
        SKIP_EXACT.with(|flag| flag.set(false));
        (owner, claims[0].owner, claims[0].site)
    };
    let competitor = Va(BASE + u64::from(FIRST));
    for (skip, cause) in [
        (
            false,
            Unsettled::OpenPath {
                edge: Some(UnresolvedReason::InsideInstruction),
            },
        ),
        (true, Unsettled::Greedy),
    ] {
        let (owner, owner_claim, site_claim) = answers(skip);
        let Owner::Verified { via } = owner else {
            panic!("{owner:?}")
        };
        assert_eq!(via.flow.start, Va(BASE + u64::from(SECOND)));
        assert_eq!(via.overlap_resolution, OverlapResolution::Exact);
        assert_eq!(
            owner_claim,
            OwnerClaim::Reached {
                start: via.flow.start,
                strength: Strength::Strong,
                link: Link::Flow,
                gap: Gap::UnsettledCompetitor { competitor, cause },
            }
        );
        assert_eq!(
            site_claim,
            SiteClaim::Confirmed {
                len: 1,
                by: via.flow.start,
                proof: SiteProof::Flow,
                contested_by: None,
            }
        );
    }
}
