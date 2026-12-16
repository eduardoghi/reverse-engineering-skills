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
use super::super::build::{FINISH_LOSSES, FinishLoss};
use super::*;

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
    let mut parent = match memory {
        Some(memory) => parent_with(data, memory),
        None => Budget::default(),
    };
    let prepared = prepare(data, &mut parent);
    let mut budget = CfgBudget::new(&mut parent, limits);
    LAST_FINISH.with(|last| last.set(FinishProbe::default()));
    let before = FINISH_LOSSES.with(std::cell::Cell::get);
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
    let run = Run {
        status: lease.status,
        blocks: lease.blocks.len(),
        unresolved: lease.unresolved.len(),
        tables: lease.jump_tables.len(),
        frames: lease.exception_frames.len(),
        probe: LAST_FINISH.with(std::cell::Cell::get),
        losses: std::array::from_fn(|kind| after[kind] - before[kind]),
    };
    drop(lease);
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

type Shape = (&'static str, fn(u32) -> Vec<u8>);

const SHAPES: &[Shape] = &[
    ("jcc_next", jcc_next),
    ("jmp_next", jmp_next),
    ("jcc_out", jcc_out),
    ("call_over", call_over),
    ("calli_over", calli_over),
    ("calli_jccout", calli_jccout),
    ("call_jcc", call_jcc),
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

/// The work held for `finish` covers its linear part only. Overlap
/// resolution costs more than that per candidate once it has conflicts, so
/// a flow that decoded within its work can still be emptied by `finish`.
/// The flow work leaves a little more than decoding and the reserve need.
/// This test fixes the current behavior until that work is bounded before
/// decoding ends.
#[test]
fn overlap_resolution_can_empty_a_decoded_flow_for_lack_of_work() {
    warm_up();
    let options = options(false, false);
    let wide = CfgLimits {
        session_work: 1 << 40,
        flow_work: 1 << 40,
        redecode_work: 1 << 40,
        ..CfgLimits::default()
    };
    let mut emptied = 0;
    for groups in [100u32, 400, 800] {
        let data = big_image(&overlap(groups));
        let ample = run(&data, TEXT_RVA, options, None, wide);
        assert!(
            !stopped_by_a_resource(ample.status),
            "{groups} groups: {ample:?}"
        );
        assert_eq!(ample.losses, [0; 5]);
        let candidates = 6 * u64::from(groups) + 1;
        let limits = CfgLimits {
            flow_work: 170 * candidates,
            ..CfgLimits::default()
        };
        let default = run(&data, TEXT_RVA, options, None, limits);
        assert_eq!(default.lost(FinishLoss::Reserve), 0);
        if default.lost(FinishLoss::Work) > 0 {
            emptied += 1;
            assert_eq!(default.blocks, 0, "{groups} groups");
            assert!(
                matches!(
                    default.status,
                    FlowStatus::Partial(PartialReason::Resource(
                        CfgResource::FlowWork | CfgResource::SessionWork
                    ))
                ),
                "{groups} groups: {default:?}"
            );
        }
    }
    assert!(emptied > 0, "no overlap shape ran out of work in finish");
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
                        linear + FINISH_WORK_PER_OVERLAPPING_INSTRUCTION * (decoded + 1),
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
