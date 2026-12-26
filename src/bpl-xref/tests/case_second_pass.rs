#![forbid(unsafe_code)]

//! The second pass of `case`. A site without a map, whose claim read a table
//! refused for its bound, is asked again over extended flows. A refused
//! extension leaves the first answer, and no quota turns an answer into
//! another.

use bpl_xref::analysis::Analysis;
use bpl_xref::case::{
    CaseEvidence, CaseMap, CaseOutcome, CaseReport, FromBytes, case_maps_with, run_case_with,
};
use bpl_xref::cfg::{
    CfgBudget, CfgLimits, ExtensionStats, FlowCache, FlowOptions, FlowStatus, PartialReason,
    UnresolvedReason,
};
use bpl_xref::claim::JumpSite;
use bpl_xref::{Budget, ClassIndex, CodeIndex, ExportTable, ImportTable, Limits, PeView, Va};

#[path = "support/locate_images.rs"]
mod locate_images;
use locate_images::*;

fn va(rva: u32) -> Va {
    Va(BASE + u64::from(rva))
}

fn short(pe: &mut Pe, rva: u32, opcode: u8, target: u32) {
    let delta = i64::from(target) - i64::from(rva + 2);
    pe.code(rva, &[opcode, i8::try_from(delta).unwrap() as u8]);
}

/// `jmp near`, 5 bytes.
fn near(pe: &mut Pe, rva: u32, target: u32) {
    pe.code(rva, &[0xe9]);
    pe.code(rva + 1, &(target as i32 - (rva as i32 + 5)).to_le_bytes());
}

/// `jmp [index*4 + table]`, 7 bytes. `sib` selects the index (0x85 eax, 0x8d
/// ecx, 0x95 edx).
fn table_jump(pe: &mut Pe, rva: u32, sib: u8, table: u32) {
    pe.code(rva, &[0xff, 0x24, sib]);
    pe.pointer(rva + 3, table);
}

fn table(pe: &mut Pe, rva: u32, targets: &[u32]) {
    for (position, &target) in targets.iter().enumerate() {
        pe.pointer(rva + 4 * position as u32, target);
    }
}

fn returns(pe: &mut Pe, targets: &[u32]) {
    for &target in targets {
        pe.code(target, &[0x5d, 0xc3]);
    }
}

/// The nine entries of [`guard`] for the table base `start + 0x40`.
const FILL_ENTRIES: u32 = 9;

/// `cmp ecx, 0x20; ja X; sub ecx, 8; jg Y; jmp [ecx*4+T]` at `at`, the shape
/// of `FillChar`, which only a region bounds, with the values -8 to 0. The
/// tables, the exits and the jump lie at fixed places after `base`. Returns
/// the jump.
fn guard(pe: &mut Pe, at: u32, base: u32, cases: &[u32]) -> u32 {
    pe.code(at, &[0x83, 0xf9, 0x20]);
    short(pe, at + 3, 0x77, base + 0x70);
    pe.code(at + 5, &[0x83, 0xe9, 0x08]);
    short(pe, at + 8, 0x7f, base + 0x72);
    table_jump(pe, at + 10, 0x8d, base + 0x40);
    let targets: Vec<u32> = (0..FILL_ENTRIES)
        .map(|entry| cases[entry as usize % cases.len()])
        .collect();
    table(pe, base + 0x20, &targets);
    returns(pe, &[base + 0x70, base + 0x72]);
    at + 10
}

/// A function at `start` with a prologue and [`guard`]. Returns the jump.
fn fill(pe: &mut Pe, start: u32, cases: &[u32]) -> u32 {
    pe.code(start, &[0x55, 0x8b, 0xec]);
    guard(pe, start + 3, start, cases)
}

/// The function of [`fill`] with two bodies of its own, exported.
fn exported_fill(pe: &mut Pe, name: &str, start: u32) -> u32 {
    pe.export(name, start);
    returns(pe, &[start + 0x50, start + 0x58]);
    fill(pe, start, &[start + 0x50, start + 0x58])
}

/// `push ebp; mov ebp, esp; mov eax, [ebp+8]; jmp dispatch`, 11 bytes.
fn caller(pe: &mut Pe, start: u32, dispatch: u32) {
    pe.code(start, &[0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08]);
    near(pe, start + 6, dispatch);
}

/// Leaves a call as all that tells of the start at `rva`, with bytes before it
/// that end no function and the call 0x80 bytes after it.
fn only_called(pe: &mut Pe, rva: u32) {
    pe.code(rva - 11, b"\x0aABCDEFGHIJ");
    pe.code(rva + 0x80, &[0xe8, 0x7b, 0xff, 0xff, 0xff, 0xc3]);
}

/// `cmp eax, 2; ja; jmp J` at `at`, with the jump through its three entries at
/// `J`, 0x100 bytes after, where the bytes right above it show no bound.
/// Returns the jump.
fn far_chain(pe: &mut Pe, at: u32) -> u32 {
    let jump = at + 0x100;
    pe.code(at, &[0x83, 0xf8, 0x02]);
    short(pe, at + 3, 0x77, at + 0x70);
    near(pe, at + 5, jump);
    table_jump(pe, jump, 0x85, jump + 0x40);
    table(pe, jump + 0x40, &[jump + 0x50, jump + 0x60, jump + 0x50]);
    returns(pe, &[jump + 0x50, jump + 0x60, at + 0x70]);
    jump
}

/// `cmp eax, 2; ja; jmp [eax*4+T]` at `at` with three entries. Returns the
/// jump.
fn chain(pe: &mut Pe, at: u32) -> u32 {
    pe.code(at, &[0x83, 0xf8, 0x02]);
    short(pe, at + 3, 0x77, at + 0x70);
    table_jump(pe, at + 5, 0x85, at + 0x40);
    table(pe, at + 0x40, &[at + 0x50, at + 0x60, at + 0x50]);
    returns(pe, &[at + 0x50, at + 0x60, at + 0x70]);
    at + 5
}

/// How one run is limited.
#[derive(Clone, Copy, Default)]
struct Under<'k> {
    session: Option<&'k dyn Fn(&mut CfgLimits)>,
    parent: Option<Limits>,
}

fn report(data: &[u8], sites: &[Va], again: bool, under: Under<'_>) -> Result<CaseReport, String> {
    let mut budget = Budget::new(under.parent.unwrap_or_default());
    let view = PeView::parse(data, &mut budget).map_err(|error| error.to_string())?;
    let mut limits = CfgLimits::for_budget(&budget, u64::from(view.image_size()));
    let mut analysis = match under.session {
        Some(set) => {
            set(&mut limits);
            Analysis::with_session_limits(&view, &mut budget, limits)
        }
        None => Analysis::new(&view, &mut budget),
    };
    let report = case_maps_with(&mut analysis, sites, again).map_err(|error| error.to_string())?;
    let mut missing: Vec<Va> = sites
        .iter()
        .zip(report.outcomes())
        .filter(|(_, outcome)| matches!(outcome, CaseOutcome::NotAnalyzed(_)))
        .map(|(&site, _)| site)
        .collect();
    missing.sort_unstable();
    missing.dedup();
    assert_eq!(missing.len() as u64, report.not_analyzed, "{report:?}");
    assert_eq!(
        !missing.is_empty(),
        report.stopped_at.is_some(),
        "{report:?}"
    );
    if let (Some(session), Some(cache)) = (analysis.session_budget(), analysis.flow_cache()) {
        assert!(session.accounting_consistent());
        assert_eq!(session.temp_bytes(), 0);
        assert_eq!(session.retained_bytes(), cache.retained_bytes());
    }
    Ok(report)
}

fn answers(report: &CaseReport) -> Vec<CaseOutcome> {
    report.outcomes().cloned().collect()
}

fn full(data: &[u8], sites: &[Va], again: bool) -> Vec<CaseOutcome> {
    answers(&report(data, sites, again, Under::default()).unwrap())
}

/// The answers of both passes, and what the extensions did.
fn extended(data: &[u8], sites: &[Va]) -> (Vec<CaseOutcome>, ExtensionStats) {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let report = case_maps_with(&mut analysis, sites, true).unwrap();
    let (_, cache) = analysis.session_stats().unwrap();
    (answers(&report), cache.extensions)
}

fn refused_bound(outcome: &CaseOutcome) -> bool {
    matches!(
        outcome,
        CaseOutcome::Refused {
            reason: UnresolvedReason::JumpTableNoBound | UnresolvedReason::JumpTableAmbiguousBound,
            ..
        }
    )
}

fn map(outcome: &CaseOutcome) -> &CaseMap {
    let CaseOutcome::Map(map) = outcome else {
        panic!("no map in {outcome:?}");
    };
    map
}

#[test]
fn a_site_that_no_bound_would_answer_is_not_asked_again() {
    let mut pe = Pe::new();
    pe.export("F", 0x1100);
    caller(&mut pe, 0x1100, 0x1200);
    let site = va(chain(&mut pe, 0x1200));
    // The bound is proven, and the entry of the case 1 is the null address.
    pe.code(0x1244, &[0; 4]);
    let (outcomes, extensions) = extended(&pe.build(), &[site]);
    let reason = UnresolvedReason::JumpTableTargetInvalid;
    let refused =
        matches!(outcomes[0], CaseOutcome::Refused { reason: found, .. } if found == reason);
    assert!(refused, "{outcomes:?}");
    assert_eq!(extensions.asked, 0);
}

/// `test eax, eax; je S` before the guard of `fill`, with `S` its `sub`. No
/// region closes on it, since `ecx` enters there with no test. Returns the
/// jump.
fn open_guard(pe: &mut Pe, base: u32) -> u32 {
    pe.code(base, &[0x85, 0xc0]);
    short(pe, base + 2, 0x74, base + 9);
    returns(pe, &[base + 0x50, base + 0x58]);
    guard(pe, base + 4, base, &[base + 0x50, base + 0x58])
}

#[test]
fn a_refused_extension_leaves_the_first_answer_and_is_tried_once() {
    let mut pe = Pe::new();
    // push ebp / mov ebp, esp / mov ecx, [ebp+8] / test edx, edx /
    // je 0x1900 / jmp 0x1800
    pe.export("Open", 0x1100);
    pe.code(0x1100, &[0x55, 0x8b, 0xec, 0x8b, 0x4d, 0x08, 0x85, 0xd2]);
    pe.code(0x1108, &[0x0f, 0x84]);
    pe.code(0x110a, &(0x1900i32 - 0x110e).to_le_bytes());
    near(&mut pe, 0x110e, 0x1800);
    let sites = [0x1800, 0x1900].map(|base| va(open_guard(&mut pe, base)));
    let data = pe.build();
    let first = full(&data, &sites, false);
    assert!(first.iter().all(refused_bound), "{first:?}");
    let (second, extensions) = extended(&data, &sites);
    assert_eq!(second, first);
    // One reading of the flow answers for both sites.
    assert_eq!(
        (extensions.asked, extensions.refused),
        (1, 1),
        "{extensions:?}"
    );
}

/// An exported function at `start` with the shape of `fill`. Returns the
/// address of its second case, which only its extended flow reaches.
fn behind_a_table(pe: &mut Pe, name: &str, start: u32) -> u32 {
    pe.export(name, start);
    returns(pe, &[start + 0x50]);
    fill(pe, start, &[start + 0x50, start + 0x58]);
    start + 0x58
}

fn unanchored(outcome: &CaseOutcome) -> bool {
    matches!(map(outcome).evidence, CaseEvidence::Unanchored { .. })
}

/// An image with a site of every answer that the second pass has to leave or
/// replace, and the sites.
fn mixed() -> (Vec<u8>, Vec<Va>) {
    let mut pe = Pe::new();
    let own = exported_fill(&mut pe, "Fill", 0x1100);
    pe.export("F1", 0x1200);
    pe.export("F2", 0x1300);
    let shared = chain(&mut pe, 0x1a00);
    caller(&mut pe, 0x1200, 0x1a00);
    returns(&mut pe, &[0x1350]);
    near(&mut pe, 0x1358, shared);
    let crossed = fill(&mut pe, 0x1300, &[0x1350, 0x1358]);
    pe.export("Outer", 0x1400);
    returns(&mut pe, &[0x1450]);
    let outer = fill(&mut pe, 0x1400, &[0x1450, 0x1458]);
    near(&mut pe, 0x1458, 0x1b00);
    pe.code(0x1b00, &[0x8b, 0x4d, 0x08]);
    returns(&mut pe, &[0x1b50, 0x1b58]);
    let inner = guard(&mut pe, 0x1b03, 0x1b00, &[0x1b50, 0x1b58]);
    // Straight code with a bound that nothing reaches.
    let loose = chain(&mut pe, 0x2003);
    pe.code(0x2000, &[0x0f, 0xb6, 0x06]);
    // An exported map and a refused extension.
    pe.export("Exact", 0x2100);
    caller(&mut pe, 0x2100, 0x2200);
    let exact = chain(&mut pe, 0x2200);
    pe.export("Open", 0x2300);
    pe.code(0x2300, &[0x55, 0x8b, 0xec, 0x8b, 0x4d, 0x08, 0x85, 0xc0]);
    short(&mut pe, 0x2308, 0x74, 0x230f);
    returns(&mut pe, &[0x2350, 0x2358]);
    let open = guard(&mut pe, 0x230a, 0x2300, &[0x2350, 0x2358]);
    // A map that only the second examination of the owner gives.
    only_called(&mut pe, 0x2400);
    pe.code(0x2400, &[0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08]);
    let called = far_chain(&mut pe, 0x2406);
    // A map read from the bytes, whose jump only a table leads to.
    let case = behind_a_table(&mut pe, "Behind", 0x2700);
    near(&mut pe, case, 0x2800);
    let read = chain(&mut pe, 0x2800);
    let sites = [
        own, shared, crossed, outer, inner, loose, exact, open, 0x1100, 0x1120, called, read,
    ];
    (pe.build(), sites.iter().map(|&rva| va(rva)).collect())
}

#[test]
fn a_site_asked_alone_gets_the_answer_of_the_batch() {
    let (data, sites) = mixed();
    for again in [false, true] {
        let batch = full(&data, &sites, again);
        for (&site, whole) in sites.iter().zip(&batch) {
            assert_eq!(
                &full(&data, &[site], again)[0],
                whole,
                "{again:?} {site:x?}"
            );
        }
        let mut backwards: Vec<Va> = sites.iter().rev().copied().collect();
        backwards.push(sites[0]);
        let mut reversed = full(&data, &backwards, again);
        assert_eq!(reversed.pop().unwrap(), batch[0]);
        reversed.reverse();
        assert_eq!(reversed, batch, "{again:?}");
    }
}

type Knob = fn(&mut CfgLimits, u64);

const KNOBS: [(&str, Knob); 7] = [
    ("session_work", |limits, value| limits.session_work = value),
    ("flow_work", |limits, value| limits.flow_work = value),
    ("redecode_work", |limits, value| {
        limits.redecode_work = value
    }),
    ("temp_live_bytes", |limits, value| {
        limits.temp_live_bytes = value
    }),
    ("total_live_bytes", |limits, value| {
        limits.total_live_bytes = value
    }),
    ("cache_live_bytes", |limits, value| {
        limits.cache_live_bytes = value
    }),
    ("single_flow_bytes", |limits, value| {
        limits.single_flow_bytes = value
    }),
];

/// The answer without the quota in the evidence of a map read from the bytes.
fn without_the_quota(outcome: &CaseOutcome) -> CaseOutcome {
    let mut outcome = outcome.clone();
    if let CaseOutcome::Map(map) = &mut outcome
        && let CaseEvidence::Unanchored { why } = &mut map.evidence
        && let FromBytes::Cut { nearest, .. } = *why
    {
        *why = FromBytes::Uncovered { nearest };
    }
    outcome
}

/// Checks the answers of the second pass under some limits against the ones
/// of the first pass alone under the same limits and against the ones that
/// the full budget gives. Returns how many were lost to a quota.
fn check(
    context: &str,
    alone: &[CaseOutcome],
    both: &[CaseOutcome],
    whole: &[CaseOutcome],
) -> usize {
    let mut lost = 0;
    for ((first, second), whole) in alone.iter().zip(both).zip(whole) {
        // A map read from the bytes stays, and says that a quota ended.
        let kept = without_the_quota(second);
        assert!(
            kept == *whole || matches!(second, CaseOutcome::NotAnalyzed(_)),
            "{context}: {second:?} where the full budget gives {whole:?}"
        );
        if first == second {
            continue;
        }
        assert!(
            !matches!(first, CaseOutcome::NotAnalyzed(_)),
            "{context}: {second:?} in place of {first:?}"
        );
        if let CaseOutcome::Map(_) = first {
            assert!(
                unanchored(first) && kept == *first,
                "{context}: {second:?} in place of {first:?}"
            );
        }
        lost += 1;
    }
    lost
}

#[test]
fn no_quota_of_the_session_turns_a_first_answer_into_another() {
    let (data, sites) = mixed();
    let whole = full(&data, &sites, true);
    let mut lost = 0;
    for (name, knob) in KNOBS {
        let run = |again: bool, value: u64| {
            let set = |limits: &mut CfgLimits| knob(limits, value);
            let under = Under {
                session: Some(&set),
                parent: None,
            };
            report(&data, &sites, again, under).unwrap()
        };
        // The sweep ends where the limit gives every answer.
        let enough = (6..40)
            .map(|bits| 1u64 << bits)
            .find(|&value| answers(&run(true, value)) == whole)
            .expect(name);
        for value in (0..=enough).step_by((enough / 160).max(1) as usize) {
            let [alone, both] = [false, true].map(|again| run(again, value));
            let [first, second] = [&alone, &both].map(answers);
            let context = format!("{name} = {value}");
            // The stop is the one without the second pass, or a site before it
            // that only the second pass lost.
            if let Some(stop) = alone.stopped_at
                && both.stopped_at != Some(stop)
            {
                let (site, _) = both.stopped_at.expect(&context);
                let at = sites.iter().position(|&asked| asked == site).unwrap();
                assert!(site < stop.0, "{context}");
                assert_ne!(first[at], second[at], "{context}");
            }
            lost += check(&context, &first, &second, &whole);
        }
    }
    // Nothing bounds a table yet, so an extension takes no more of the quotas
    // of one flow than the flow without it.
    assert!(lost > 0);
}

/// The text of `run_case`, one block per site, and the error that ended it,
/// with `work` units left to the parent once the indexes are built. They are
/// built from a hash map whose order changes the comparisons of a sort by a few
/// units from one run to the next, so a limit over the whole run would not
/// repeat.
fn blocks(
    data: &[u8],
    sites: &[Va],
    again: bool,
    work: Option<u64>,
    memory: Option<u64>,
) -> (Vec<String>, Option<String>) {
    let named: Vec<(String, Va)> = sites
        .iter()
        .map(|&site| (format!("{:x}", site.0), site))
        .collect();
    let mut out = Vec::new();
    let mut run = || {
        let whole = Limits::default();
        let mut budget = Budget::new(Limits {
            memory_bytes: memory.unwrap_or(whole.memory_bytes),
            ..whole
        });
        let view = PeView::parse(data, &mut budget)?;
        let mut analysis = Analysis::new(&view, &mut budget);
        if let Some(work) = work {
            analysis.prepare_locator()?;
            let spare = analysis.budget().remaining_work() - work;
            analysis.budget().work(spare)?;
        }
        run_case_with(&mut out, &mut analysis, &named, again)?;
        Ok::<_, Box<dyn std::error::Error>>(())
    };
    let error = run().err().map(|error| error.to_string());
    let mut blocks: Vec<String> = Vec::new();
    for line in String::from_utf8(out).unwrap().lines() {
        match blocks.last_mut() {
            Some(last) if line.starts_with("    ") => {
                last.push('\n');
                last.push_str(line);
            }
            _ => blocks.push(line.to_owned()),
        }
    }
    assert!(error.is_some() || blocks.len() == sites.len());
    (blocks, error)
}

/// Work that the parent and memory that the whole run of `case` spend.
fn spent(data: &[u8], sites: &[Va], again: bool) -> (u64, u64) {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    analysis.prepare_locator().unwrap();
    let before = analysis.budget().used().work;
    let named: Vec<(String, Va)> = sites.iter().map(|&site| (String::new(), site)).collect();
    let mut out = Vec::new();
    run_case_with(&mut out, &mut analysis, &named, again).unwrap();
    drop(analysis);
    (budget.used().work - before, budget.used().memory_bytes)
}

#[test]
fn no_limit_of_the_parent_loses_a_line_that_the_first_pass_prints() {
    let (data, mut sites) = mixed();
    // Each time that a site is asked its map is printed.
    sites.extend([sites[0]; 20]);
    assert!(keep_every_first_line(&data, &sites, 37, 193) > 0);
}

/// The work and the memory that the parent has.
type Limit = (Option<u64>, Option<u64>);

/// Checks that no limit of the parent, in steps of so much work and memory,
/// takes away from the command a line that it prints without the second pass,
/// or gives it one that the whole budget does not. No refusal takes the place
/// of a map of the whole budget. Returns how many times the text of the command
/// did not fit and a line was other than without the pass.
fn keep_every_first_line(data: &[u8], sites: &[Va], work: usize, memory: usize) -> usize {
    let is_map = |text: &str| text.contains(" case on ");
    // What a map read from the bytes says of a flow, when a quota ended first.
    let without_the_quota = |text: &str| {
        ["ParentWork", "ParentMemory"]
            .iter()
            .fold(text.to_owned(), |text, quota| {
                let ended =
                    format!("the budget {quota} ended before the flow of a function could answer");
                text.replace(&ended, "no owner was found for it")
            })
    };
    let (whole, _) = blocks(data, sites, true, None, None);
    let one = spent(data, sites, false);
    let two = spent(data, sites, true);
    // From before the text of the first answers to where every line comes, with
    // larger steps in the part before that ends the first pass.
    let values = |one: u64, two: u64, step: usize, limit: &dyn Fn(u64) -> Limit| {
        let enough = (8..30)
            .map(|bits| two + (1 << bits))
            .find(|&value| {
                let (work, memory) = limit(value);
                blocks(data, sites, true, work, memory).0 == whole
            })
            .expect("a limit that gives every line");
        let near = one - one / 8;
        let values = (one / 2..near).step_by(8 * step);
        let values = values.chain((near..=enough).step_by(step));
        values.map(limit).collect::<Vec<Limit>>()
    };
    let mut cases = values(one.0, two.0, work, &|value| (Some(value), None));
    cases.extend(values(one.1, two.1, memory, &|value| (None, Some(value))));
    let (mut failed, mut lost, mut unfit) = (0, 0, 0);
    for (work, memory) in cases {
        let (first, error) = blocks(data, sites, false, work, memory);
        let (second, other) = blocks(data, sites, true, work, memory);
        let context = format!("work {work:?}, memory {memory:?}, {error:?}, {other:?}");
        assert_eq!(error.is_some(), other.is_some(), "{context}");
        assert_eq!(first.len(), second.len(), "{context}");
        failed += usize::from(error.is_some());
        unfit += usize::from(error.is_some() && first != second);
        for ((first, second), whole) in first.iter().zip(&second).zip(&whole) {
            let stopped = second.contains("not analyzed (work budget)");
            assert!(
                is_map(second) || stopped || !is_map(whole),
                "{context}: {second}"
            );
            if first == second {
                continue;
            }
            let kept = *first == without_the_quota(second);
            assert!(second == whole || stopped || kept, "{context}: {second}");
            assert!(
                !first.contains("not analyzed") && (!is_map(first) || kept),
                "{context}: {second} in place of {first}"
            );
            lost += 1;
        }
    }
    assert!(lost > 0 && failed > 0);
    unfit
}

#[test]
fn the_order_of_the_passes_holds_inside_one_call_and_not_across_calls() {
    // The guarantee is of one call. A consumer that asks one site per call
    // in one session lets the extension of the first site spend what the
    // first pass of the second one needs.
    let (data, sites) = mixed();
    let (refused, exact) = (sites[0], sites[6]);
    let calls = |again: bool, value: u64| {
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut limits = CfgLimits::for_budget(&budget, u64::from(view.image_size()));
        limits.session_work = value;
        let mut analysis = Analysis::with_session_limits(&view, &mut budget, limits);
        [refused, exact]
            .map(|site| answers(&case_maps_with(&mut analysis, &[site], again).unwrap()).remove(0))
    };
    let mut lost = 0;
    for value in (0..60_000).step_by(101) {
        let alone = calls(false, value);
        let both = calls(true, value);
        lost += usize::from(
            matches!(alone[1], CaseOutcome::Map(_))
                && matches!(both[1], CaseOutcome::NotAnalyzed(_)),
        );
        let set = |limits: &mut CfgLimits| limits.session_work = value;
        let under = Under {
            session: Some(&set),
            parent: None,
        };
        let batch = |again| answers(&report(&data, &[refused, exact], again, under).unwrap());
        if matches!(batch(false)[1], CaseOutcome::Map(_)) {
            assert!(matches!(batch(true)[1], CaseOutcome::Map(_)));
        }
    }
    assert!(lost > 0);
}

/// What a consumer reads of a flow, with the options of its key.
fn text_of(flow: &bpl_xref::cfg::Flow) -> String {
    format!(
        "{:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?}",
        flow.key.options.extend,
        flow.status,
        flow.blocks,
        flow.edges,
        flow.calls,
        flow.unresolved,
        flow.data_ranges,
        flow.jump_tables,
        flow.exception_frames,
        flow.on_entries,
        flow.overlap_resolution
    )
}

#[test]
fn the_claim_of_a_jump_names_every_start_that_reaches_it() {
    // F1 and F2 run the chain at 0x1800. W may run it too, after
    // test edx, edx / je, and its flow stops at jmp eax.
    let mut pe = Pe::new();
    let jump = chain(&mut pe, 0x1800);
    for (name, start) in [("F1", 0x1100), ("F2", 0x1200)] {
        pe.export(name, start);
        caller(&mut pe, start, 0x1800);
    }
    pe.export("W", 0x1300);
    pe.code(0x1300, &[0x85, 0xd2, 0x0f, 0x84]);
    pe.code(0x1304, &(0x1800i32 - 0x1308).to_le_bytes());
    pe.code(0x1308, &[0xff, 0xe0]);
    let data = pe.build();
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    // The jump, and its table, which no flow runs.
    let sites = [jump, 0x1840].map(|rva| JumpSite(va(rva)));
    let claims = analysis.jump_claims(&sites).unwrap().claims;
    let mut exact: Vec<Va> = claims[0].site.exact.into_iter().flatten().collect();
    exact.sort_unstable();
    assert_eq!(exact, [va(0x1100), va(0x1200)]);
    assert_eq!(claims[0].site.weak, Some(va(0x1300)));
    let table = claims[1].site;
    assert!(table.exact.iter().all(Option::is_none) && table.weak.is_none());
}

/// Functions of [`mixed`].
const STARTS: [u32; 6] = [0x1100, 0x1200, 0x1300, 0x1400, 0x2100, 0x2300];

#[test]
fn a_request_for_an_extended_flow_gives_it_or_the_one_without() {
    let (data, _) = mixed();
    let mut parent = Budget::default();
    let view = PeView::parse(&data, &mut parent).unwrap();
    let exports = ExportTable::parse(&view, &mut parent).unwrap();
    let imports = ImportTable::parse(&view, &mut parent).unwrap();
    let classes = ClassIndex::discover(&view, &mut parent).unwrap();
    let index = CodeIndex::build(&view, &exports, &imports, &classes, &mut parent).unwrap();
    let mut run = |options: FlowOptions, set: &dyn Fn(&mut CfgLimits)| {
        let mut limits = CfgLimits::for_budget(&parent, u64::from(view.image_size()));
        set(&mut limits);
        let mut budget = CfgBudget::new(&mut parent, limits);
        let mut cache = FlowCache::new();
        let mut flows = Vec::new();
        // Twice, so that hits and known refusals answer too.
        for &start in STARTS.iter().chain(&STARTS) {
            let (flow, bounds) = cache
                .get_extended(&view, &index, &imports, va(start), options, &mut budget)
                .unwrap();
            flows.push((flow.status, format!("{} {bounds:?}", text_of(flow))));
        }
        assert_eq!(budget.temp_bytes(), 0);
        assert_eq!(budget.retained_bytes(), cache.retained_bytes());
        assert!(budget.accounting_consistent());
        (flows, cache.stats.extensions)
    };
    let (plain, _) = run(FlowOptions::LOCATE, &|_| {});
    let (extended, stats) = run(FlowOptions::EXTENDED, &|_| {});
    assert!(stats.refused >= 3, "{stats:?}");
    // The second time the refusals are known.
    assert_eq!(stats.remembered, stats.refused);
    assert_eq!(extended[..6], extended[6..]);
    // The exact flows and the ones whose extension is refused stay as they
    // were, with the key that they had.
    assert_eq!(extended, plain);
    // Under any quota, a flow is the whole one or says which quota stopped
    // it.
    for (name, knob) in KNOBS {
        for value in (0..40_000u64).step_by(173) {
            let (cut, _) = run(FlowOptions::EXTENDED, &|limits| knob(limits, value));
            for (cut, whole) in cut.iter().zip(&extended) {
                let stopped = matches!(cut.0, FlowStatus::Partial(PartialReason::Resource(_)))
                    || cut.1.contains(" Greedy ");
                assert!(
                    cut == whole || stopped,
                    "{name} = {value}: {} instead of {}",
                    cut.1,
                    whole.1
                );
            }
        }
    }
}

#[test]
fn an_extended_flow_does_not_change_the_one_that_every_command_reads() {
    let (data, _) = mixed();
    let mut parent = Budget::default();
    let view = PeView::parse(&data, &mut parent).unwrap();
    let exports = ExportTable::parse(&view, &mut parent).unwrap();
    let imports = ImportTable::parse(&view, &mut parent).unwrap();
    let classes = ClassIndex::discover(&view, &mut parent).unwrap();
    let index = CodeIndex::build(&view, &exports, &imports, &classes, &mut parent).unwrap();
    let mut run = |kinds: &[FlowOptions]| {
        let limits = CfgLimits::for_budget(&parent, u64::from(view.image_size()));
        let mut budget = CfgBudget::new(&mut parent, limits);
        let mut cache = FlowCache::new();
        let mut plain = Vec::new();
        for start in STARTS {
            for &options in kinds {
                let (flow, bounds) = cache
                    .get_extended(&view, &index, &imports, va(start), options, &mut budget)
                    .unwrap();
                if options == FlowOptions::LOCATE {
                    assert!(bounds.is_empty());
                    plain.push(text_of(flow));
                }
            }
        }
        plain
    };
    let alone = run(&[FlowOptions::LOCATE]);
    assert_eq!(alone.len(), 6);
    assert_eq!(run(&[FlowOptions::EXTENDED, FlowOptions::LOCATE]), alone);
    let twice = run(&[
        FlowOptions::LOCATE,
        FlowOptions::EXTENDED,
        FlowOptions::LOCATE,
    ]);
    assert!(twice.chunks(2).map(|pair| &pair[0]).eq(&alone));
    assert!(twice.chunks(2).map(|pair| &pair[1]).eq(&alone));
    // Nor does a query that has no place for the bounds.
    let limits = CfgLimits::for_budget(&parent, u64::from(view.image_size()));
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    let unbounded = STARTS.map(|start| {
        let options = FlowOptions::EXTENDED;
        text_of(
            cache
                .get(&view, &index, &imports, va(start), options, &mut budget)
                .unwrap(),
        )
    });
    assert_eq!(unbounded[..], alone[..]);
    assert_eq!(cache.stats.extensions.asked, 0);
}
