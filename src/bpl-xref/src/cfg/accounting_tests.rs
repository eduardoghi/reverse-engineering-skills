//! Charged memory against the heap requested by construction, the cache,
//! leases and the Locator, checked at every allocation event by the counting
//! allocator of the unit tests.

use super::*;
use crate::locate::Locator;
use crate::test_alloc::{self, Report};
use crate::{Budget, ClassIndex, CodeIndex, ExportTable, ImportTable, PeView};

#[path = "../../tests/support/exception_images.rs"]
mod exception_images;
#[path = "../../tests/support/locate_images.rs"]
mod locate_images;
#[path = "../../tests/support/table_images.rs"]
mod table_images;

use exception_images as exc;
use table_images as tab;

const BASE: u64 = 0x40_0000;

fn options(tables: bool, exceptions: bool) -> FlowOptions {
    FlowOptions {
        include_jump_tables: tables,
        include_exceptions: exceptions,
        ..FlowOptions::default()
    }
}

fn all_options() -> [FlowOptions; 4] {
    [
        options(false, false),
        options(true, false),
        options(false, true),
        options(true, true),
    ]
}

/// One image with the starts to build in it.
struct Case {
    name: &'static str,
    data: Vec<u8>,
    starts: Vec<u32>,
}

fn text_case(name: &'static str, text: tab::Text, starts: Vec<u32>) -> Case {
    Case {
        name,
        data: tab::image(&text, None),
        starts,
    }
}

fn minimal() -> Case {
    let mut text = tab::Text::new();
    text.at(0x1000, &[0xc3]);
    text.at(0x1001, &[0x90, 0xc3]);
    text.at(0x1003, &[0x90, 0x90, 0x90, 0xc3]);
    text_case(
        "minimal",
        text,
        vec![0x1000, 0x1001, 0x1003, 0x1004, 0x1006],
    )
}

fn linear() -> Case {
    let mut text = tab::Text::new();
    text.at(0x1000, &[0x90; 0xf00]);
    text.at(0x1f00, &[0xc3]);
    text_case("linear", text, vec![0x1000, 0x1800])
}

/// Conditional branches over one `nop`, so every third byte starts a block.
fn branches() -> Case {
    let mut text = tab::Text::new();
    let mut pc = 0x1000;
    while pc < 0x1f00 {
        text.at(pc, &[0x74, 0x01, 0x90]);
        pc += 3;
    }
    text.at(pc, &[0xc3]);
    text_case("branches", text, vec![0x1000, 0x1600])
}

/// A branch into the immediate of a `mov`, so candidates overlap and the
/// resolution arrays are built.
fn overlaps() -> Case {
    let mut text = tab::Text::new();
    let mut pc = 0x1000;
    while pc < 0x1f00 {
        text.at(pc, &[0x74, 0x01, 0xb8, 0x90, 0x90, 0x90, 0x90]);
        pc += 7;
    }
    text.at(pc, &[0xc3]);
    text_case("overlaps", text, vec![0x1000, 0x1700])
}

fn calls() -> Case {
    let mut text = tab::Text::new();
    let mut pc = 0x1000;
    while pc < 0x1e00 {
        let delta = 0x1f00i64 - i64::from(pc + 5);
        let mut call = vec![0xe8];
        call.extend_from_slice(&(delta as i32).to_le_bytes());
        text.at(pc, &call);
        pc += 5;
    }
    text.at(pc, &[0xc3]);
    text.at(0x1f00, &[0xc3]);
    text_case("calls", text, vec![0x1000])
}

fn jump_table(cases: u32) -> Case {
    let mut text = tab::Text::new();
    text.at(0x1000, &[0x83, 0xf8, (cases - 1) as u8]);
    text.short(0x1003, 0x77, 0x1078);
    text.table_jump(0x1005, 0x85, 0x100c);
    let bodies: Vec<u32> = (0..cases).map(|case| 0x1200 + 2 * case).collect();
    text.table(0x100c, &bodies);
    for &body in &bodies {
        text.at(body, &[0x90, 0xc3]);
    }
    text.at(0x1078, &[0xc3]);
    text_case("jump table", text, vec![0x1000])
}

fn exception_case(name: &'static str, build: impl FnOnce(&mut exc::Code) -> u32) -> Case {
    let mut code = exc::Code::new(exc::Mode::Signature);
    let cont = build(&mut code);
    code.at(cont, &[0xc3]);
    Case {
        name,
        data: exc::image(&code, None),
        starts: vec![exc::TEXT_RVA],
    }
}

fn nested(code: &mut exc::Code, rva: u32, depth: u32) -> exc::Layout {
    exc::except(
        code,
        rva,
        exc::Rtl::HandleAnyException,
        |code, pc| {
            if depth > 1 {
                nested(code, pc, depth - 1).cont
            } else {
                code.at(pc, &[0x90])
            }
        },
        exc::nop,
    )
}

fn cases() -> Vec<Case> {
    vec![
        minimal(),
        linear(),
        branches(),
        overlaps(),
        calls(),
        jump_table(4),
        jump_table(64),
        exception_case("finally", |code| {
            exc::finally(code, exc::TEXT_RVA, exc::Terminal::Ret, exc::nop).cont
        }),
        exception_case("nested excepts", |code| nested(code, exc::TEXT_RVA, 8).cont),
        exception_case("on table", |code| {
            exc::on_clauses(code, exc::TEXT_RVA, &[(0x1800, 1), (0x1804, 2), (0, 1)])
                .0
                .cont
        }),
    ]
}

/// Indexes of one image, built outside the probe.
struct Indexes<'a> {
    view: PeView<'a>,
    exports: ExportTable<'a>,
    imports: ImportTable<'a>,
    classes: ClassIndex,
}

fn indexes<'a>(data: &'a [u8], parent: &mut Budget) -> Indexes<'a> {
    let view = PeView::parse(data, parent).unwrap();
    let exports = ExportTable::parse(&view, parent).unwrap();
    let imports = ImportTable::parse(&view, parent).unwrap();
    let classes = ClassIndex::discover(&view, parent).unwrap();
    Indexes {
        view,
        exports,
        imports,
        classes,
    }
}

/// Initializes the decoder tables of the process, a fixed cost outside every
/// session budget, so the probes see only session memory.
fn warm_up() {
    let case = minimal();
    let mut parent = Budget::default();
    let indexes = indexes(&case.data, &mut parent);
    let index = CodeIndex::build(
        &indexes.view,
        &indexes.exports,
        &indexes.imports,
        &indexes.classes,
        &mut parent,
    )
    .unwrap();
    let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
    let _ = budget.build_flow(
        &indexes.view,
        &index,
        &indexes.imports,
        Va(BASE + 0x1000),
        options(true, true),
        BuildKind::InitialDecode,
    );
}

fn assert_covered(name: &str, report: Report) {
    if std::env::var_os("BPL_XREF_ACCOUNTING_REPORT").is_some() {
        eprintln!("{name}: {report:?}");
    }
    assert!(report.events > 0, "{name}: nothing was allocated");
    assert!(
        report.worst_excess <= 0,
        "{name}: {} bytes requested above the charge, at an allocation of {} bytes after the \
         charge at {:?} ({report:?})",
        report.worst_excess,
        report.worst_size,
        report.worst_site
    );
}

/// Builds every start of `case` as leases and through a cache, in one
/// session, and checks every allocation event.
fn probe_builds(case: &Case, options: FlowOptions) -> Report {
    let mut parent = Budget::default();
    let indexes = indexes(&case.data, &mut parent);
    let index = CodeIndex::build(
        &indexes.view,
        &indexes.exports,
        &indexes.imports,
        &indexes.classes,
        &mut parent,
    )
    .unwrap();
    let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
    // The vector of leases belongs to the test, so it exists before the probe.
    let mut leases = Vec::with_capacity(case.starts.len());
    let mut cache = FlowCache::new();
    test_alloc::start();
    for &start in &case.starts {
        let lease = budget
            .build_flow(
                &indexes.view,
                &index,
                &indexes.imports,
                Va(BASE + u64::from(start)),
                options,
                BuildKind::InitialDecode,
            )
            .unwrap();
        leases.push(lease);
        assert_conserved(&budget, &leases, &cache);
        cache
            .get(
                &indexes.view,
                &index,
                &indexes.imports,
                Va(BASE + u64::from(start)),
                options,
                &mut budget,
            )
            .unwrap();
        assert_conserved(&budget, &leases, &cache);
    }
    drop(leases);
    drop(cache);
    assert!(budget.accounting_consistent());
    drop(budget);
    test_alloc::stop()
}

/// Temporary memory ends with each build, retained memory is what leases
/// and the cache hold, and live memory is the sum of the three pools.
fn assert_conserved(budget: &CfgBudget<'_>, leases: &[FlowLease], cache: &FlowCache) {
    assert_eq!(budget.temp_bytes(), 0);
    let leased: u64 = leases.iter().map(|lease| lease.live_bytes).sum();
    assert_eq!(budget.retained_bytes(), leased + cache.retained_bytes());
    assert_eq!(
        budget.live_bytes(),
        budget.temp_bytes() + budget.retained_bytes() + budget.session_bytes()
    );
}

#[test]
fn every_construction_event_is_covered_by_the_charge() {
    warm_up();
    let mut reallocs = 0;
    for case in cases() {
        for options in all_options() {
            let report = probe_builds(&case, options);
            assert!(report.peak_real > 0);
            reallocs += report.reallocs;
            assert_covered(&format!("{} {options:?}", case.name), report);
        }
    }
    // Vector growth, with the old and the new buffer live, was exercised.
    assert!(reallocs > 0);
}

/// Exported functions of increasing size with branches over one `nop`, more
/// than the cache holds. Every fifth one also branches into an immediate, so
/// its flow is partial and stays in the scratch slot.
fn locator_image() -> (Vec<u8>, Vec<Va>) {
    let mut pe = locate_images::Pe::new();
    let mut rva = locate_images::TEXT_RVA;
    let mut names = Vec::new();
    for function in 0..60u32 {
        let mut code = vec![0x55, 0x8b, 0xec];
        for _ in 0..function {
            code.extend_from_slice(&[0x74, 0x01, 0x90]);
        }
        if function % 5 == 0 {
            code.extend_from_slice(&[0x74, 0x01, 0xb8, 0x90, 0x90, 0x90, 0x90]);
        }
        code.extend_from_slice(&[0x5d, 0xc3]);
        pe.code(rva, &code);
        names.push((format!("@Unit@F{function}$qqrv"), rva));
        rva += (code.len() as u32).next_multiple_of(16);
    }
    for (name, rva) in &names {
        pe.export(name, *rva);
    }
    let vas = (locate_images::TEXT_RVA..rva)
        .map(|rva| Va(BASE + u64::from(rva)))
        .collect();
    (pe.build(), vas)
}

#[test]
fn every_locator_event_is_covered_by_the_charge() {
    warm_up();
    let (data, vas) = locator_image();
    let mut parent = Budget::default();
    let indexes = indexes(&data, &mut parent);
    let index = CodeIndex::build(
        &indexes.view,
        &indexes.exports,
        &indexes.imports,
        &indexes.classes,
        &mut parent,
    )
    .unwrap();
    let locator = Locator::new(
        &indexes.view,
        &indexes.exports,
        &indexes.imports,
        &indexes.classes,
        &index,
        &mut parent,
    )
    .unwrap();
    let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
    let mut cache = FlowCache::new();
    test_alloc::start();
    let mut built = 0;
    for pass in 0..2 {
        for chunk in vas.chunks(97) {
            let owners = locator
                .owner_of_many(&mut cache, &mut budget, chunk)
                .unwrap();
            built += owners
                .iter()
                .filter(|owner| {
                    matches!(
                        owner,
                        crate::locate::Owner::Verified { .. }
                            | crate::locate::Owner::Insufficient(_)
                    )
                })
                .count();
        }
        for &va in vas.iter().skip(pass).step_by(13) {
            locator.decoded_at(&mut cache, &mut budget, va).unwrap();
        }
    }
    let evictions = cache.stats.evictions;
    drop((cache, budget));
    let report = test_alloc::stop();
    assert!(
        built > 0 && evictions > 0,
        "{built} owners, {evictions} evictions"
    );
    assert_covered("locator", report);
}

#[test]
fn release_before_destruction_is_detected_by_the_probe() {
    let mut parent = Budget::default();
    let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
    test_alloc::start();
    budget.reserve_temp(64).unwrap();
    let buffer: Vec<u8> = Vec::with_capacity(64);
    budget.release_temp(64);
    drop(buffer);
    let report = test_alloc::stop();
    assert_eq!(report.worst_excess, 64, "{report:?}");
}

#[test]
fn refused_reservations_leave_the_counters_unchanged() {
    let mut parent = Budget::new(crate::Limits {
        memory_bytes: 1000,
        ..crate::Limits::default()
    });
    let limits = CfgLimits {
        temp_live_bytes: 600,
        ..CfgLimits::default()
    };
    let mut budget = CfgBudget::new(&mut parent, limits);
    budget.reserve_temp(500).unwrap();
    let snapshot = |budget: &CfgBudget<'_>| {
        (
            budget.temp_bytes(),
            budget.live_bytes(),
            budget.peak_live_bytes(),
            budget.cumulative_bytes(),
            budget.parent_used_memory(),
        )
    };
    let before = snapshot(&budget);
    assert!(matches!(
        budget.reserve_temp(101),
        Err(CfgStop::Resource(CfgResource::TempMemory))
    ));
    assert_eq!(snapshot(&budget), before);
    budget.limits.temp_live_bytes = 10_000;
    assert!(matches!(budget.reserve_temp(501), Err(CfgStop::Budget(_))));
    assert_eq!(snapshot(&budget), before);
    assert!(budget.accounting_consistent());
}

#[test]
fn an_inconsistent_release_frees_only_what_the_pool_holds() {
    super::budget::TOLERATE_INCONSISTENCY.with(|tolerate| tolerate.set(true));
    let mut parent = Budget::default();
    let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
    budget.reserve_temp(100).unwrap();
    budget.reserve_retained(40).unwrap();
    budget.release_temp(150);
    assert_eq!(budget.temp_bytes(), 0);
    assert_eq!(budget.retained_bytes(), 40);
    assert_eq!(budget.live_bytes(), 40);
    assert!(!budget.accounting_consistent());
    super::budget::TOLERATE_INCONSISTENCY.with(|tolerate| tolerate.set(false));
}

#[test]
#[cfg(debug_assertions)]
#[should_panic(expected = "a release exceeds the bytes held by its pool")]
fn an_inconsistent_release_stops_debug_builds() {
    let mut parent = Budget::default();
    let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
    budget.reserve_retained(10).unwrap();
    budget.release_retained(11);
}

#[test]
fn a_panic_in_a_visitor_returns_the_decoder_to_its_session() {
    warm_up();
    let case = linear();
    let mut parent = Budget::default();
    let indexes = indexes(&case.data, &mut parent);
    let index = CodeIndex::build(
        &indexes.view,
        &indexes.exports,
        &indexes.imports,
        &indexes.classes,
        &mut parent,
    )
    .unwrap();
    let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
    let lease = budget
        .build_flow(
            &indexes.view,
            &index,
            &indexes.imports,
            Va(BASE + 0x1000),
            options(false, false),
            BuildKind::InitialDecode,
        )
        .unwrap();
    let block = lease.blocks[0];
    let session = budget.session_bytes();
    let parent_memory = budget.parent_used_memory();
    for _ in 0..3 {
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            budget.visit_block(
                &indexes.view,
                &lease,
                &block,
                RedecodeKind::Semantic,
                |_| panic!("visitor failed"),
            )
        }));
        assert!(result.is_err());
        assert_eq!(budget.session_bytes(), session);
        assert_eq!(budget.parent_used_memory(), parent_memory);
    }
    // The panic payloads belong to the test, so the probe starts after them.
    test_alloc::start();
    let walk = budget
        .visit_block(
            &indexes.view,
            &lease,
            &block,
            RedecodeKind::Semantic,
            |_| Visit::Continue,
        )
        .unwrap();
    assert_eq!(walk.decoded, u32::from(block.instruction_count));
    assert_eq!(budget.session_bytes(), session);
    assert_eq!(budget.parent_used_memory(), parent_memory);
    assert!(budget.accounting_consistent());
    // The scratch came back, so the visit allocates nothing.
    let report = test_alloc::stop();
    assert_eq!(report.events, 0, "{report:?}");
}

#[test]
fn finish_draws_on_the_held_bytes_without_a_second_charge() {
    let mut parent = Budget::default();
    let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
    budget.set_finish_reserve(10, 1000).unwrap();
    assert_eq!(budget.temp_bytes(), 1000);
    let charged = budget.parent_used_memory();
    // Raising and lowering the reserve charges and releases only the change.
    budget.set_finish_reserve(10, 1200).unwrap();
    assert_eq!(budget.parent_used_memory(), charged + 200);
    budget.set_finish_reserve(10, 1000).unwrap();
    assert_eq!(budget.temp_bytes(), 1000);
    let charged = budget.parent_used_memory();
    budget.begin_finish();
    budget.reserve_temp(600).unwrap();
    assert_eq!(budget.parent_used_memory(), charged);
    budget.reserve_temp(600).unwrap();
    assert_eq!(budget.parent_used_memory(), charged + 200);
    assert_eq!(budget.temp_bytes(), 1200);
    budget.end_finish();
    assert_eq!(budget.temp_bytes(), 1200);
    budget.release_temp(1200);
    assert_eq!(budget.live_bytes(), 0);
    assert!(budget.accounting_consistent());
}

/// Outcome of one build on a parent of `memory` bytes left after the
/// indexes.
fn build_on_parent(
    case: &Case,
    start: u32,
    options: FlowOptions,
    memory: u64,
) -> (FlowStatus, bool, FlowMetrics) {
    let mut parent = Budget::default();
    let indexes = indexes(&case.data, &mut parent);
    let index = CodeIndex::build(
        &indexes.view,
        &indexes.exports,
        &indexes.imports,
        &indexes.classes,
        &mut parent,
    )
    .unwrap();
    let used = parent.used();
    let mut parent = Budget::new(crate::Limits {
        memory_bytes: used.memory_bytes + memory,
        ..crate::Limits::default()
    });
    parent.reserve(used.memory_bytes).unwrap();
    let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
    let lease = budget
        .build_flow(
            &indexes.view,
            &index,
            &indexes.imports,
            Va(BASE + u64::from(start)),
            options,
            BuildKind::InitialDecode,
        )
        .unwrap();
    assert_eq!(budget.temp_bytes(), 0);
    assert!(budget.accounting_consistent());
    assert!(budget.parent_used_memory() <= used.memory_bytes + memory);
    (lease.status, lease.blocks.is_empty(), lease.metrics)
}

/// Sweeps the parent memory left for the CFG and checks that a flow whose
/// decoding started is never emptied by `finish`: the bytes held for it
/// were charged while decoding.
#[test]
fn finish_never_runs_out_of_parent_memory_after_decoding() {
    for (case, step) in [(minimal(), 1), (branches(), 61), (jump_table(16), 7)] {
        for options in all_options() {
            let mut previous: Option<u32> = None;
            for memory in (0..60_000u64).step_by(step) {
                let (status, empty, metrics) =
                    build_on_parent(&case, case.starts[0], options, memory);
                let decoded = metrics.initial_decode_work > 0;
                let emptied = empty
                    && matches!(
                        status,
                        FlowStatus::Partial(PartialReason::Resource(
                            CfgResource::ParentMemory
                                | CfgResource::TempMemory
                                | CfgResource::LiveMemory
                        ))
                    );
                assert!(
                    !(decoded && emptied),
                    "{} {options:?} with {memory} bytes: {status:?} {metrics:?}",
                    case.name
                );
                // More parent memory never yields fewer instructions.
                let instructions = metrics.instructions;
                assert!(previous.is_none_or(|previous| instructions >= previous));
                previous = Some(instructions);
                if status == FlowStatus::Complete {
                    break;
                }
            }
        }
    }
}
