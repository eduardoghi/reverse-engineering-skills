//! Charged memory against the heap requested by construction, the cache,
//! leases and the Locator, checked at every allocation event by the counting
//! allocator of the unit tests.

use super::budget::FaultSite;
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

/// A jump table whose entries carry relocations, so recognition builds the
/// relocation index of the session.
fn relocated_jump_table() -> Case {
    let mut case = jump_table(16);
    let mut text = tab::Text::new();
    let start = tab::HEADERS;
    text.bytes
        .copy_from_slice(&case.data[start..start + tab::TEXT_RAW]);
    let relocations: Vec<u32> = (0..16).map(|entry| 0x100c + 4 * entry).collect();
    case.data = tab::image(&text, Some(&relocations));
    case.name = "relocated jump table";
    case
}

/// More starts than the cache holds, so entries are evicted and the cache is
/// dropped with its eviction history.
fn many_starts() -> Case {
    let mut case = branches();
    case.name = "many starts";
    case.starts = (0..48).map(|step| 0x1e00 + 3 * step).collect();
    case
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
        relocated_jump_table(),
        many_starts(),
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
    let growths = super::build::GROWTHS.with(std::cell::Cell::get);
    for case in cases() {
        for options in all_options() {
            let report = probe_builds(&case, options);
            assert!(report.peak_real > 0);
            assert_covered(&format!("{} {options:?}", case.name), report);
        }
    }
    // Vector growth, with the old and the new buffer live, was exercised.
    assert!(super::build::GROWTHS.with(std::cell::Cell::get) > growths);
}

/// Two jumps through tables, the second one bounded by a test above the first.
/// The entries of the first alternate between two ways to the second, so each
/// is a run of its own, but the ones of 4, 5 and 6 are one. With `split`, the 5
/// goes into the first jump by a way of its own, and that run leaves two states
/// on the other way. The flow asked before it has a jump that nothing bounds,
/// so the cache keeps that its extension is refused.
fn behind_a_table(entries: u32, split: bool) -> Case {
    let mut text = tab::Text::new();
    // `cmp eax, 2 / ja X / cmp eax, n-1 / ja X / J: jmp [eax*4+T]`, and before
    // the jump, to split, cmp eax, 5 / je J / nop
    text.at(0x1000, &[0x83, 0xf8, 0x02]);
    text.short(0x1003, 0x77, 0x1040);
    text.at(0x1005, &[0x3d]);
    text.dword(0x1006, entries - 1);
    text.short(0x100a, 0x77, 0x1040);
    let mut jump = 0x100c;
    if split {
        text.at(jump, &[0x83, 0xf8, 0x05, 0x74, 0x01, 0x90]);
        jump += 6;
    }
    text.table_jump(jump, 0x85, 0x1380);
    text.at(0x1040, &[0xc3]);
    // Two ways to and eax, 3 / jmp [eax*4+U]
    text.short(0x1044, 0xeb, 0x1048);
    text.short(0x1046, 0xeb, 0x1048);
    text.at(0x1048, &[0x83, 0xe0, 0x03]);
    text.table_jump(0x104b, 0x85, 0x1360);
    text.table(0x1360, &[0x1040; 4]);
    let ways: Vec<u32> = (0..entries)
        .map(|entry| 0x1044 + 2 * u32::from(entry % 2 == 1 && entry != 5))
        .collect();
    text.table(0x1380, &ways);
    text.table_jump(0x1060, 0x85, 0x1360);
    text_case("a table in a region", text, vec![0x1060, 0x1000])
}

/// Asks for the extended flow of every start of `case`, in one session, and
/// checks every allocation event.
fn probe_extensions(case: &Case) -> (Report, ExtensionStats) {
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
    let mut cache = FlowCache::new();
    test_alloc::start();
    for &start in &case.starts {
        cache
            .get_extended(
                &indexes.view,
                &index,
                &indexes.imports,
                Va(BASE + u64::from(start)),
                FlowOptions::EXTENDED,
                &mut budget,
                &mut |_, _| {},
            )
            .unwrap();
        assert_conserved(&budget, &[], &cache);
    }
    let extensions = cache.stats.extensions;
    drop(cache);
    assert!(budget.accounting_consistent());
    drop(budget);
    (test_alloc::stop(), extensions)
}

#[test]
fn every_extension_event_is_covered_by_the_charge() {
    warm_up();
    for (entries, split) in [(2, false), (40, false), (120, false), (60, true)] {
        let case = behind_a_table(entries, split);
        let (report, extensions) = probe_extensions(&case);
        assert_covered(&format!("{} of {entries}, {split}", case.name), report);
        let ended = (extensions.accepted, extensions.refused);
        assert_eq!(ended, (1, 1), "{entries} {split} {extensions:?}");
    }
}

/// The same builds with the tree algorithm from the start of every overlap
/// resolution. It reserves its own arrays when it starts, and each of its
/// allocations stays within the charge.
#[test]
fn every_tree_resolution_event_is_covered_by_the_charge() {
    warm_up();
    super::build::take_meter();
    for case in cases() {
        for options in all_options() {
            let report = super::build::with_ceiling(Some(0), || probe_builds(&case, options));
            assert_covered(&format!("{} {options:?}", case.name), report);
        }
    }
    let meter = super::build::take_meter();
    assert!(meter.switches > 0, "{meter:?}");
    assert!(meter.touched <= meter.paid, "{meter:?}");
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
    budget.release_temp(64, FaultSite::Unit);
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
    budget.release_temp(150, FaultSite::Unit);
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
    budget.release_retained(11, FaultSite::Unit);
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
    let base = budget.parent_used_memory();
    budget.set_finish_reserve(10, 1000).unwrap();
    assert_eq!(budget.temp_bytes(), 1000);
    assert_eq!(budget.cumulative_bytes(), 1000);
    // Raising and lowering the reserve reserves and releases only the change.
    budget.set_finish_reserve(10, 1200).unwrap();
    assert_eq!(budget.cumulative_bytes(), 1200);
    budget.set_finish_reserve(10, 1000).unwrap();
    assert_eq!(budget.temp_bytes(), 1000);
    assert_eq!(budget.parent_used_memory(), base + 1200);
    budget.begin_finish();
    budget.reserve_temp(600).unwrap();
    assert_eq!(budget.cumulative_bytes(), 1200);
    // 400 held bytes are left, so only 200 are reserved, and they fit the
    // charge of the earlier peak.
    budget.reserve_temp(600).unwrap();
    assert_eq!(budget.cumulative_bytes(), 1400);
    assert_eq!(budget.temp_bytes(), 1200);
    assert_eq!(budget.parent_used_memory(), base + 1200);
    budget.reserve_temp(100).unwrap();
    assert_eq!(budget.parent_used_memory(), base + 1300);
    budget.end_finish();
    assert_eq!(budget.temp_bytes(), 1300);
    budget.release_temp(1300, FaultSite::Unit);
    assert_eq!(budget.live_bytes(), 0);
    assert_eq!(budget.reusable_bytes(), 1300);
    assert!(budget.accounting_consistent());
}

/// A larger work reserve must fit what is left of the session, the flow and
/// the parent. A refused increase leaves the work and the held bytes as they
/// were, and a reserve that does not grow is not checked.
#[test]
fn a_work_reserve_increase_must_fit_every_remaining_quota() {
    let limits = CfgLimits {
        session_work: 1_000,
        flow_work: 800,
        ..CfgLimits::default()
    };
    let refused = |budget: &mut CfgBudget<'_>, work: u64, resource: CfgResource| {
        let (reserve, temp) = (budget.reserved_work(), budget.temp_bytes());
        let stop = budget.set_finish_reserve(work, temp + 64).unwrap_err();
        assert_eq!(stop.resource(), resource);
        assert_eq!(budget.reserved_work(), reserve);
        assert_eq!(budget.temp_bytes(), temp);
    };
    let mut parent = Budget::default();
    let mut budget = CfgBudget::new(&mut parent, limits);
    refused(&mut budget, 801, CfgResource::FlowWork);
    refused(&mut budget, 1_001, CfgResource::SessionWork);
    budget.set_finish_reserve(800, 64).unwrap();
    assert_eq!(budget.reserved_work(), 800);
    // Work charged above the reserve leaves less room for a larger one.
    budget.reset_flow_work();
    budget.set_finish_reserve(300, 64).unwrap();
    budget.charge_reserved_work(400).unwrap();
    refused(&mut budget, 401, CfgResource::FlowWork);
    budget.set_finish_reserve(400, 64).unwrap();
    // A reserve that does not grow is accepted even if the quotas could no
    // longer pay a larger one.
    budget.set_finish_reserve(400, 0).unwrap();
    budget.set_finish_reserve(10, 0).unwrap();
    assert!(budget.accounting_consistent());
    drop(budget);

    let mut parent = Budget::new(crate::Limits {
        work: 500,
        ..crate::Limits::default()
    });
    let mut budget = CfgBudget::new(&mut parent, limits);
    refused(&mut budget, 501, CfgResource::ParentWork);
    budget.set_finish_reserve(500, 0).unwrap();
    assert!(budget.accounting_consistent());
}

/// Outcome of one build on a parent of `memory` bytes left after the
/// indexes.
fn build_on_parent(
    case: &Case,
    start: u32,
    options: FlowOptions,
    memory: u64,
) -> (FlowStatus, FlowMetrics) {
    build_on_parent_probed(case, start, options, memory, false).0
}

/// Builds `start` on a parent with `memory` bytes left after the indexes,
/// checks that `finish` emptied nothing it had built and, with `probe`,
/// returns the counting allocator report of the session.
fn build_on_parent_probed(
    case: &Case,
    start: u32,
    options: FlowOptions,
    memory: u64,
    probe: bool,
) -> ((FlowStatus, FlowMetrics), Option<Report>) {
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
    let losses = super::build::FINISH_LOSSES.with(std::cell::Cell::get);
    if probe {
        test_alloc::start();
    }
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
    let outcome = (lease.status, lease.metrics);
    drop(lease);
    let report = probe.then(test_alloc::stop);
    assert_finish_lost_nothing(
        losses,
        &format!("{} {options:?} with {memory} bytes: {outcome:?}", case.name),
    );
    assert_eq!(budget.temp_bytes(), 0);
    assert!(budget.accounting_consistent());
    assert!(budget.parent_used_memory() <= used.memory_bytes + memory);
    (outcome, report)
}

/// Checks that `finish` lost no decoded instruction since `before`, of any
/// kind. With the default quotas of these builds, nothing that decoding
/// accepted is dropped in `finish`.
fn assert_finish_lost_nothing(before: [u64; 5], context: &str) {
    let after = super::build::FINISH_LOSSES.with(std::cell::Cell::get);
    assert_eq!(
        after, before,
        "loss in finish by kind (Reserve, Retained, SingleFlow, Work, Quota), {context}"
    );
}

/// Sweeps the parent memory left for the CFG and checks that a flow with
/// decoded instructions is never emptied by `finish`, since the bytes held
/// for it were charged while decoding.
#[test]
fn finish_never_runs_out_of_parent_memory_after_decoding() {
    for (case, step) in [(minimal(), 1), (branches(), 61), (jump_table(16), 7)] {
        for options in all_options() {
            let mut previous: Option<u32> = None;
            for memory in (0..60_000u64).step_by(step) {
                let (status, metrics) = build_on_parent(&case, case.starts[0], options, memory);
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

/// Prepared image of one case, for the session tests.
struct Prepared<'a> {
    indexes: Indexes<'a>,
    index: CodeIndex<'a>,
}

fn prepare<'a>(data: &'a [u8], parent: &mut Budget) -> Prepared<'a> {
    let indexes = indexes(data, parent);
    let index = CodeIndex::build(
        &indexes.view,
        &indexes.exports,
        &indexes.imports,
        &indexes.classes,
        parent,
    )
    .unwrap();
    Prepared { indexes, index }
}

fn lease(budget: &mut CfgBudget<'_>, prepared: &Prepared<'_>, start: u32) -> FlowLease {
    budget
        .build_flow(
            &prepared.indexes.view,
            &prepared.index,
            &prepared.indexes.imports,
            Va(BASE + u64::from(start)),
            options(true, true),
            BuildKind::InitialDecode,
        )
        .unwrap()
}

/// A parent with `memory` bytes left after preparing `data`.
fn parent_with(data: &[u8], memory: u64) -> Budget {
    let mut parent = Budget::default();
    drop(prepare(data, &mut parent));
    let prepared = parent.used().memory_bytes;
    Budget::new(crate::Limits {
        memory_bytes: prepared + memory,
        ..crate::Limits::default()
    })
}

#[test]
fn the_parent_charge_is_the_monotonic_peak_of_live_memory() {
    let mut parent = Budget::default();
    let base = parent.used().memory_bytes;
    let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
    let mut state = 0x2545_f491_u64;
    let mut live = Vec::new();
    let mut peak = 0u64;
    let mut charged = 0u64;
    for _ in 0..5_000 {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        if !state.is_multiple_of(3) || live.is_empty() {
            let bytes = 1 + state % 4096;
            budget.reserve_temp(bytes).unwrap();
            live.push(bytes);
        } else {
            let bytes = live.swap_remove((state as usize / 3) % live.len());
            budget.release_temp(bytes, FaultSite::Unit);
        }
        peak = peak.max(live.iter().sum());
        assert!(budget.parent_charged_bytes() >= charged);
        charged = budget.parent_charged_bytes();
        assert_eq!(charged, peak);
        assert_eq!(budget.parent_used_memory() - base, peak);
        assert_eq!(budget.reusable_bytes(), peak - budget.live_bytes());
    }
}

#[test]
fn after_an_inconsistent_release_every_reservation_is_charged_in_full() {
    super::budget::TOLERATE_INCONSISTENCY.with(|tolerate| tolerate.set(true));
    let mut parent = Budget::default();
    let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
    budget.reserve_temp(1000).unwrap();
    budget.release_temp(1000, FaultSite::Unit);
    budget.reserve_temp(500).unwrap();
    let charged = budget.parent_used_memory();
    budget.release_temp(600, FaultSite::Unit);
    assert!(!budget.accounting_consistent());
    assert_eq!(budget.reusable_bytes(), 0);
    budget.reserve_temp(300).unwrap();
    assert_eq!(budget.parent_used_memory(), charged + 300);
    super::budget::TOLERATE_INCONSISTENCY.with(|tolerate| tolerate.set(false));
}

/// Runs `body` with the debug assertion of an inconsistent release off, as in
/// a release build, and restores the default afterwards.
fn tolerating(body: impl FnOnce()) {
    super::budget::TOLERATE_INCONSISTENCY.with(|tolerate| tolerate.set(true));
    body();
    super::budget::TOLERATE_INCONSISTENCY.with(|tolerate| tolerate.set(false));
}

/// A release build has no assertion to tolerate, so the fault only shows in
/// the diagnostic.
#[test]
#[cfg(not(debug_assertions))]
fn a_release_build_reports_the_fault_without_stopping() {
    let mut parent = Budget::default();
    let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
    budget.reserve_temp(10).unwrap();
    budget.release_temp(11, FaultSite::Unit);
    assert_eq!(budget.accounting_fault().map(|fault| fault.count), Some(1));
}

#[test]
#[cfg(debug_assertions)]
#[should_panic(expected = "a release exceeds the bytes held by its pool")]
fn a_refused_transfer_stops_debug_builds() {
    let mut parent = Budget::default();
    let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
    budget.reserve_temp(10).unwrap();
    let _ = budget.transfer_temp_to_retained(11);
}

#[test]
fn a_consistent_session_reports_no_fault() {
    let mut parent = Budget::default();
    let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
    budget.reserve_temp(100).unwrap();
    budget.release_temp(100, FaultSite::Unit);
    assert_eq!(budget.accounting_fault(), None);
}

#[test]
fn the_first_fault_is_kept_and_later_ones_are_counted() {
    tolerating(|| {
        let mut parent = Budget::default();
        let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
        budget.reserve_temp(100).unwrap();
        budget.reserve_retained(40).unwrap();
        budget.release_temp(150, FaultSite::GrowthOldBuffer);
        budget.release_retained(41, FaultSite::CacheEvict);
        let fault = budget.accounting_fault().unwrap();
        assert_eq!(fault.pool, FaultPool::Temp);
        assert_eq!(fault.site, FaultSite::GrowthOldBuffer);
        assert_eq!((fault.requested, fault.held), (150, 100));
        assert!(!fault.after_close);
        assert_eq!(fault.count, 2);
        assert_eq!(
            fault.warning_line(),
            "bpl-xref: cfg: accounting inconsistent, memory charged in full (temp pool, site growth-old-buffer, released 150 of 100 held, 2 occurrences)"
        );
        assert!(!budget.accounting_consistent());
    });
}

#[test]
fn a_builder_that_releases_more_than_it_holds_reports_its_own_site() {
    tolerating(|| {
        let mut parent = Budget::default();
        let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
        budget.reserve_temp(64).unwrap();
        let mut held = 64;
        build::release_temp_accounted_for_tests(&mut budget, &mut held, 80);
        let fault = budget.accounting_fault().unwrap();
        assert_eq!(fault.pool, FaultPool::Builder);
        assert_eq!(fault.site, FaultSite::BuilderTemp);
        assert_eq!((fault.requested, fault.held), (80, 64));
        assert_eq!(fault.count, 1, "one defect, one fault");
        assert_eq!(budget.temp_bytes(), 0);
    });
}

#[test]
fn a_refused_transfer_is_recorded_and_still_refused() {
    tolerating(|| {
        let mut parent = Budget::default();
        let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
        budget.reserve_temp(10).unwrap();
        assert!(budget.transfer_temp_to_retained(11).is_err());
        let fault = budget.accounting_fault().unwrap();
        assert_eq!(fault.site, FaultSite::TransferTempToRetained);
        assert_eq!((fault.requested, fault.held), (11, 10));
        assert_eq!(budget.temp_bytes(), 10);
        assert_eq!(budget.retained_bytes(), 0);
    });
}

#[test]
fn the_monitor_reads_faults_reported_after_the_session_closed() {
    tolerating(|| {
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
        let monitor = budget.accounting_monitor();
        let lease = budget
            .build_flow(
                &indexes.view,
                &index,
                &indexes.imports,
                Va(BASE + 0x1003),
                options(false, false),
                BuildKind::InitialDecode,
            )
            .unwrap();
        let mut cache = FlowCache::new();
        cache
            .get(
                &indexes.view,
                &index,
                &indexes.imports,
                Va(BASE + 0x1000),
                options(false, false),
                &mut budget,
            )
            .unwrap();
        let handle = budget.session_handle();
        drop(budget);
        // Closing a consistent session reports nothing, and the release of
        // the session bytes in `Drop` does not count as after the close.
        assert_eq!(monitor.fault(), None);
        drop(cache);
        assert_eq!(monitor.fault(), None);
        // The retained pool now holds only the lease, which a defect frees
        // twice, once here and once when the lease drops.
        handle.release_retained(lease.live_bytes, FaultSite::LeaseDropped);
        assert_eq!(monitor.fault(), None);
        let bytes = lease.live_bytes;
        drop(lease);
        let fault = monitor.fault().unwrap();
        assert_eq!(fault.pool, FaultPool::Retained);
        assert_eq!(fault.site, FaultSite::LeaseDropped);
        assert_eq!((fault.requested, fault.held), (bytes, 0));
        assert!(fault.after_close);
        assert_eq!(fault.count, 1);
    });
}

#[test]
fn the_monitor_keeps_the_fault_after_the_cache_is_cleared_or_dropped() {
    tolerating(|| {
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
        let monitor = budget.accounting_monitor();
        let mut cache = FlowCache::new();
        cache
            .get(
                &indexes.view,
                &index,
                &indexes.imports,
                Va(BASE + 0x1000),
                options(false, false),
                &mut budget,
            )
            .unwrap();
        let retained = budget.retained_bytes();
        budget.release_retained(retained + 1, FaultSite::CacheEvict);
        cache.clear(&mut budget).unwrap();
        let fault = monitor.fault().unwrap();
        assert_eq!(fault.site, FaultSite::CacheEvict);
        assert!(!fault.after_close);
        assert_eq!(fault.count, 2, "the clear finds nothing left to release");
        drop(cache);
        drop(budget);
        assert_eq!(monitor.fault().unwrap().count, 2);
    });
}

#[test]
fn every_warning_names_what_its_amounts_mean() {
    let fault = |pool, site| AccountingFault {
        pool,
        site,
        requested: 9,
        held: 4,
        after_close: true,
        count: 1,
    };
    assert_eq!(
        fault(FaultPool::Charge, FaultSite::ParentCharge).warning_line(),
        "bpl-xref: cfg: accounting inconsistent, memory charged in full (charge pool, site parent-charge, 9 live above 4 charged, after close, 1 occurrence)"
    );
    assert_eq!(
        fault(FaultPool::Temp, FaultSite::TransferTempToRetained).warning_line(),
        "bpl-xref: cfg: accounting inconsistent, memory charged in full (temp pool, site transfer-temp-to-retained, transfer of 9 above 4 held, after close, 1 occurrence)"
    );
}

#[test]
fn successive_sessions_on_one_parent_each_pay_their_own_peak() {
    let case = branches();
    let mut parent = Budget::default();
    let prepared = prepare(&case.data, &mut parent);
    let base = parent.used().memory_bytes;
    let (first_peak, kept) = {
        let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
        let kept = lease(&mut budget, &prepared, case.starts[0]);
        drop(lease(&mut budget, &prepared, case.starts[1]));
        (budget.parent_charged_bytes(), kept)
    };
    assert_eq!(parent.used().memory_bytes, base + first_peak);
    // A lease that outlives its session keeps its flow, and dropping it
    // later charges nothing and credits nothing.
    assert_eq!(kept.status, FlowStatus::Complete);
    let second_peak = {
        let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
        let mut cache = FlowCache::new();
        for &start in &case.starts {
            cache
                .get(
                    &prepared.indexes.view,
                    &prepared.index,
                    &prepared.indexes.imports,
                    Va(BASE + u64::from(start)),
                    options(true, true),
                    &mut budget,
                )
                .unwrap();
        }
        let peak = budget.parent_charged_bytes();
        drop(budget);
        // The cache outlives the session too.
        drop(cache);
        peak
    };
    drop(kept);
    assert_eq!(parent.used().memory_bytes, base + first_peak + second_peak);
}

#[test]
fn small_flows_after_a_large_one_reuse_its_charge() {
    let large = linear();
    let small = minimal();
    // Both cases share the image layout, so one parent fits the large flow.
    let mut parent = Budget::default();
    let probe = prepare(&large.data, &mut parent);
    let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
    drop(lease(&mut budget, &probe, large.starts[0]));
    let peak = budget.parent_charged_bytes();
    drop(budget);
    drop(probe);
    let mut parent = parent_with(&large.data, peak);
    let large_prepared = prepare(&large.data, &mut parent);
    let small_prepared = prepare(&small.data, &mut Budget::default());
    let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
    let flow = lease(&mut budget, &large_prepared, large.starts[0]);
    assert_eq!(flow.status, FlowStatus::Complete);
    drop(flow);
    for round in 0..20_000 {
        let start = small.starts[round % small.starts.len()];
        let flow = lease(&mut budget, &small_prepared, start);
        assert!(
            !matches!(
                flow.status,
                FlowStatus::Partial(PartialReason::Resource(
                    CfgResource::ParentMemory | CfgResource::LiveMemory | CfgResource::TempMemory
                ))
            ),
            "round {round}: {:?}",
            flow.status
        );
    }
    assert_eq!(budget.parent_charged_bytes(), peak);
}

#[test]
fn alternating_large_and_small_flows_and_frequent_evictions_keep_the_peak() {
    let case = branches();
    let mut parent = Budget::default();
    let prepared = prepare(&case.data, &mut parent);
    let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
    let mut cache = FlowCache::new();
    let mut starts = Vec::new();
    for step in 0..400u32 {
        // Alternate the long flow at the start with short flows near the end.
        starts.push(if step % 2 == 0 {
            0x1000
        } else {
            0x1e00 + 3 * (step % 64)
        });
    }
    let mut charged = Vec::new();
    for (round, &start) in starts.iter().enumerate() {
        cache
            .get(
                &prepared.indexes.view,
                &prepared.index,
                &prepared.indexes.imports,
                Va(BASE + u64::from(start)),
                options(true, true),
                &mut budget,
            )
            .unwrap();
        assert_eq!(budget.temp_bytes(), 0);
        if round >= 100 {
            charged.push(budget.parent_charged_bytes());
        }
    }
    assert!(cache.stats.evictions > 0);
    // Once the working set was seen, the charge stays flat.
    assert!(charged.windows(2).all(|pair| pair[0] == pair[1]));
    assert_eq!(budget.parent_charged_bytes(), budget.peak_live_bytes());
}

#[test]
fn a_consumer_of_the_same_parent_between_builds_cannot_take_held_bytes() {
    let case = branches();
    let mut parent = parent_with(&case.data, 2_000_000);
    let prepared = prepare(&case.data, &mut parent);
    let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
    let first = lease(&mut budget, &prepared, case.starts[0]);
    assert_eq!(first.status, FlowStatus::Complete);
    drop(first);
    // Another consumer of the parent takes everything that is left.
    let left = budget.parent_mut().remaining_memory();
    budget.parent_mut().reserve(left).unwrap();
    // The session still builds within the charge of its peak.
    for &start in &case.starts {
        let flow = lease(&mut budget, &prepared, start);
        assert_eq!(flow.status, FlowStatus::Complete, "{start:#x}");
    }
    // A flow larger than the peak stops on the parent, coherently.
    let larger = linear();
    let larger_prepared = prepare(&larger.data, &mut Budget::default());
    let flow = lease(&mut budget, &larger_prepared, larger.starts[0]);
    assert!(matches!(flow.status, FlowStatus::Partial(_)));
    assert_eq!(budget.temp_bytes(), 0);
    assert!(budget.accounting_consistent());
}

#[test]
fn dropping_a_cache_with_eviction_history_releases_after_destruction() {
    let case = many_starts();
    let mut parent = Budget::default();
    let prepared = prepare(&case.data, &mut parent);
    let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
    let mut cache = FlowCache::new();
    for &start in &case.starts {
        cache
            .get(
                &prepared.indexes.view,
                &prepared.index,
                &prepared.indexes.imports,
                Va(BASE + u64::from(start)),
                options(false, false),
                &mut budget,
            )
            .unwrap();
    }
    assert!(cache.stats.evictions > 0);
    test_alloc::start();
    drop(cache);
    let report = test_alloc::stop();
    assert!(report.worst_excess <= 0, "{report:?}");
    assert_eq!(budget.retained_bytes(), 0);
}

#[test]
fn the_relocation_index_is_built_within_its_reservation() {
    let mut text = tab::Text::new();
    text.at(0x1000, &[0xc3]);
    let relocations: Vec<u32> = (0..150).map(|entry| 0x1100 + 4 * (entry % 110)).collect();
    let data = tab::image(&text, Some(&relocations));
    let mut parent = Budget::default();
    let view = PeView::parse(&data, &mut parent).unwrap();
    let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
    test_alloc::start();
    let index = budget.take_relocations(&view).unwrap();
    assert!(index.bytes() > 0);
    budget.return_relocations(index);
    drop(budget);
    let report = test_alloc::stop();
    assert!(report.events > 0);
    assert!(report.worst_excess <= 0, "{report:?}");
}

/// The relocation index is built in the middle of a flow, for its first
/// table. Wherever a quota ends, the scan leaves the finish reserve whole,
/// which the test build checks at every charge, and the session never spends
/// more than its own limit.
#[test]
fn the_relocation_index_leaves_the_finish_reserve_whole() {
    let case = relocated_jump_table();
    let run = |work: u64, session_work: u64| {
        let mut parent = Budget::new(crate::Limits {
            work,
            ..crate::Limits::default()
        });
        let indexes = indexes(&case.data, &mut parent);
        let index = CodeIndex::build(
            &indexes.view,
            &indexes.exports,
            &indexes.imports,
            &indexes.classes,
            &mut parent,
        )
        .unwrap();
        let before = parent.used().work;
        let limits = CfgLimits {
            session_work,
            ..CfgLimits::default()
        };
        let mut budget = CfgBudget::new(&mut parent, limits);
        let status = FlowCache::new()
            .get(
                &indexes.view,
                &index,
                &indexes.imports,
                Va(BASE + 0x1000),
                options(true, false),
                &mut budget,
            )
            .map(|flow| flow.status);
        let session = budget.session_work();
        let scan = budget.stats().session_index_work;
        drop(budget);
        let spent = parent.used().work - before;
        assert_eq!(spent, session);
        assert!(session <= session_work);
        (before, spent, scan, status)
    };
    let free = crate::Limits::default().work;
    let session_work = CfgLimits::default().session_work;
    let (before, whole, scan, status) = run(free, session_work);
    let unresolved = FlowStatus::Partial(PartialReason::UnresolvedTarget);
    assert_eq!(status.unwrap(), unresolved);
    assert!(scan > 0);
    let mut refused = [0u64; 2];
    for cut in 0..whole {
        let cuts = [
            (run(free, cut), CfgResource::SessionWork),
            (run(before + cut, session_work), CfgResource::ParentWork),
        ];
        for (side, ((_, _, partial, status), quota)) in cuts.into_iter().enumerate() {
            match status {
                Ok(status) => {
                    assert_eq!(
                        status,
                        FlowStatus::Partial(PartialReason::Resource(quota)),
                        "cut at {cut}"
                    );
                }
                Err(CfgError::Exhausted(resource)) => assert_eq!(resource, quota, "cut at {cut}"),
                Err(error) => panic!("cut at {cut}: {error:?}"),
            }
            refused[side] += u64::from(partial > 0 && partial < scan);
        }
    }
    // The session is the first to refuse when both end at the same unit.
    let (.., status) = run(before + whole - 1, whole - 1);
    let both = FlowStatus::Partial(PartialReason::Resource(CfgResource::SessionWork));
    assert_eq!(status.unwrap(), both);
    // Some cuts end inside the scan, on each side.
    assert!(refused.iter().all(|&cuts| cuts > 0), "{refused:?}");
}

/// The scan of the relocations is work of the session and not of the flow that
/// asks for it first. A flow limit that ends below the cost of the scan never
/// stops it halfway.
#[test]
fn the_flow_limit_does_not_bound_the_relocation_scan() {
    let case = relocated_jump_table();
    let run = |flow_work: u64| {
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
        let limits = CfgLimits {
            flow_work,
            ..CfgLimits::default()
        };
        let mut budget = CfgBudget::new(&mut parent, limits);
        // A flow refused by its limit is an error, and its charges stay.
        let _ = FlowCache::new().get(
            &indexes.view,
            &index,
            &indexes.imports,
            Va(BASE + 0x1000),
            options(true, false),
            &mut budget,
        );
        (budget.flow_work(), budget.stats().session_index_work)
    };
    let (whole, scan) = run(CfgLimits::default().flow_work);
    assert!(scan > 0);
    let mut scans = [0; 2];
    for limit in 0..=2 * whole {
        let (_, paid) = run(limit);
        assert!(paid == 0 || paid == scan, "{limit}: {paid} of {scan}");
        scans[usize::from(paid > 0)] += 1;
    }
    assert!(scans.iter().all(|&runs| runs > 0), "{scans:?}");
}

/// A long jump table whose case bodies are runs of `nop`, over 1 000
/// instructions in all.
fn large_jump_table() -> Case {
    let cases = 200u32;
    let mut text = tab::Text::new();
    text.at(0x1000, &[0x3d]);
    text.dword(0x1001, cases - 1);
    text.short(0x1005, 0x77, 0x1078);
    text.table_jump(0x1007, 0x85, 0x1100);
    let bodies: Vec<u32> = (0..cases).map(|case| 0x1500 + 10 * case).collect();
    text.table(0x1100, &bodies);
    for &body in &bodies {
        text.at(body, &[0x90; 9]);
        text.at(body + 9, &[0xc3]);
    }
    text.at(0x1078, &[0xc3]);
    text_case("large jump table", text, vec![0x1000])
}

/// Eight nested `except` frames around 1 200 `nop`.
fn large_exception_case() -> Case {
    fn nested_long(code: &mut exc::Code, rva: u32, depth: u32) -> exc::Layout {
        exc::except(
            code,
            rva,
            exc::Rtl::HandleAnyException,
            |code, pc| {
                if depth > 1 {
                    nested_long(code, pc, depth - 1).cont
                } else {
                    code.at(pc, &[0x90; 1200])
                }
            },
            exc::nop,
        )
    }
    exception_case("large nested excepts", |code| {
        nested_long(code, exc::TEXT_RVA, 8).cont
    })
}

/// Flows of more than 1 000 instructions, linear, branching, behind a jump
/// table and inside exception frames, built on parents around the smallest
/// memory that completes them. `finish` never empties a flow it built, and at
/// the threshold it grows its block, index and edge vectors, and the frame
/// vector of the exception case, from a nonzero capacity, with every
/// allocation covered by the charge.
#[test]
fn large_flows_finish_near_their_memory_thresholds() {
    warm_up();
    // Element types of the vectors that must grow from a nonzero capacity
    // while `finish` runs, at the threshold. The linear flow is one block
    // without edges, so nothing grows there.
    let block_vectors: &[&str] = &["BasicBlock", "u32", "Edge"];
    let frame_vectors: &[&str] = &["BasicBlock", "u32", "Edge", "ExceptionFrame"];
    let cases = [
        (linear(), options(true, true), &[][..]),
        (branches(), options(true, true), block_vectors),
        (branches(), options(false, false), block_vectors),
        (large_jump_table(), options(true, false), block_vectors),
        (large_exception_case(), options(false, true), frame_vectors),
    ];
    for (case, options, expected) in cases {
        let start = case.starts[0];
        let ((status, metrics), _) = build_on_parent_probed(&case, start, options, 64 << 20, false);
        assert_eq!(status, FlowStatus::Complete, "{}", case.name);
        assert!(metrics.instructions > 1_000, "{}: {metrics:?}", case.name);
        if options.include_jump_tables && case.name == "large jump table" {
            assert_eq!(metrics.jump_tables, 1);
        }
        if options.include_exceptions && case.name == "large nested excepts" {
            assert_eq!(metrics.exception_frames, 8);
        }
        // Smallest parent memory that completes the flow.
        let (mut low, mut high) = (0u64, 64u64 << 20);
        while low + 1 < high {
            let middle = (low + high) / 2;
            if build_on_parent(&case, start, options, middle).0 == FlowStatus::Complete {
                high = middle;
            } else {
                low = middle;
            }
        }
        let threshold = high;
        // Around the threshold, where finish runs with the least room, and
        // a coarse pass below it, where decoding stops at every size.
        let near = (threshold.saturating_sub(4_096)..threshold + 64).step_by(61);
        let coarse = (0..threshold).step_by((threshold / 48).max(1) as usize);
        for memory in near.chain(coarse) {
            let (status, _) = build_on_parent(&case, start, options, memory);
            assert_eq!(status == FlowStatus::Complete, memory >= threshold);
        }
        for memory in [threshold - 1, threshold] {
            super::build::FINISH_GROWN.with(|grown| grown.set([None; 16]));
            let (outcome, report) = build_on_parent_probed(&case, start, options, memory, true);
            assert_covered(
                &format!("{} with {memory} bytes: {outcome:?}", case.name),
                report.unwrap(),
            );
            let grown: Vec<&str> = super::build::FINISH_GROWN
                .with(std::cell::Cell::get)
                .iter()
                .flatten()
                .map(|name| name.rsplit("::").next().unwrap())
                .collect();
            if memory == threshold {
                for name in expected {
                    assert!(grown.contains(name), "{}: {grown:?}", case.name);
                }
            }
        }
    }
}

mod cache_policy;
mod finish_reserve;
