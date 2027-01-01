//! The analysis of flows built from small images. The evidence of each
//! result, the facts at a point, and the quotas.

use super::super::*;
use crate::cfg::{BuildKind, CallKind, CallRef, CfgLimits, FlowLease, FlowOptions, search_work};
use crate::test_alloc;
use crate::{Budget, ClassIndex, CodeIndex, ExportTable, ImportTable};

// The CFG accounting tests load the same images.
#[allow(clippy::duplicate_mod)]
#[path = "../../../tests/support/exception_images.rs"]
pub(super) mod exception_images;
#[allow(clippy::duplicate_mod)]
#[path = "../../../tests/support/table_images.rs"]
mod table_images;

use exception_images as exc;
use table_images as tab;

const BASE: u64 = 0x40_0000;

pub(super) fn options(tables: bool, exceptions: bool) -> FlowOptions {
    FlowOptions {
        include_jump_tables: tables,
        include_exceptions: exceptions,
        ..FlowOptions::default()
    }
}

pub(super) const FULL: DataflowOptions = DataflowOptions {
    diagnostics: false,
    order: VisitOrder::ReversePostorder,
};

const DIAGNOSTICS: DataflowOptions = DataflowOptions {
    diagnostics: true,
    order: VisitOrder::ReversePostorder,
};

pub(super) fn text(code: &[(u32, &[u8])]) -> Vec<u8> {
    let mut text = tab::Text::new();
    for &(rva, bytes) in code {
        text.at(rva, bytes);
    }
    tab::image(&text, None)
}

fn rel32(from: u32, opcode: &[u8], target: u32) -> Vec<u8> {
    let end = from + opcode.len() as u32 + 4;
    let mut bytes = opcode.to_vec();
    bytes.extend_from_slice(&target.wrapping_sub(end).to_le_bytes());
    bytes
}

/// A frame, an address in it, a call and the epilogue.
pub(super) fn framed() -> Vec<u8> {
    text(&[
        (0x1000, &[0x55]),             // push ebp
        (0x1001, &[0x89, 0xe5]),       // mov ebp, esp
        (0x1003, &[0x83, 0xec, 0x08]), // sub esp, 8
        (0x1006, &[0x8d, 0x45, 0xf8]), // lea eax, [ebp-8]
        (0x1009, &[0x53]),             // push ebx
        (0x100a, &rel32(0x100a, &[0xe8], 0x1100)),
        (0x100f, &[0x5b]),       // pop ebx
        (0x1010, &[0x89, 0xec]), // mov esp, ebp
        (0x1012, &[0x5d]),       // pop ebp
        (0x1013, &[0xc3]),       // ret
        (0x1100, &[0xc3]),
    ])
}

/// `mov eax, 1` and a loop of `shl eax, 1` and `count` times `nop`, which
/// loses one known bit of EAX per iteration.
fn shifting_loop(count: u32) -> Vec<u8> {
    let mut code = vec![0xb8, 1, 0, 0, 0, 0xd1, 0xe0];
    code.extend(std::iter::repeat_n(0x90, count as usize));
    let at = 0x1000 + code.len() as u32;
    code.extend_from_slice(&rel32(at, &[0x0f, 0x85], 0x1005));
    code.push(0xc3);
    text(&[(0x1000, &code)])
}

/// Writes [`MAX_KEYS`] stack positions, one per dword below and above the entry stack
/// pointer, so the list holds every key, then makes the frame escape and writes through an
/// unknown pointer, which rewrites every position, and writes some positions again.
pub(super) fn every_position() -> Vec<u8> {
    let mut code = vec![0x40]; // inc eax
    for index in 0..MAX_KEYS as i32 {
        code.extend_from_slice(&[0x89, 0x84, 0x24]); // mov [esp+disp32], eax
        code.extend_from_slice(&(4 * (index - 64)).to_le_bytes());
    }
    code.extend_from_slice(&[0x89, 0x23]); // mov [ebx], esp
    code.extend_from_slice(&[0x89, 0x03]); // mov [ebx], eax
    for index in (0..MAX_KEYS as i32).step_by(3) {
        code.extend_from_slice(&[0x89, 0x8c, 0x24]); // mov [esp+disp32], ecx
        code.extend_from_slice(&(4 * (index - 64)).to_le_bytes());
    }
    code.push(0xc3);
    text(&[(0x1000, &code)])
}

/// `depth` nested loops, each with an `inc` of its own register at its
/// head, around `count` times `nop`. Each change at an outer head visits the
/// inner loops again.
fn nested_loops(depth: usize, count: u32) -> Vec<u8> {
    let mut code = Vec::new();
    let mut heads = Vec::new();
    for level in 0..depth {
        heads.push(0x1000 + code.len() as u32);
        code.push(0x40 + level as u8); // inc
    }
    // One read of an argument gives the flow a position, so both phases run.
    code.extend_from_slice(&[0x8b, 0x5c, 0x24, 0x04]); // mov ebx, [esp+4]
    code.extend(std::iter::repeat_n(0x90, count as usize));
    for &head in heads.iter().rev() {
        let at = 0x1000 + code.len() as u32;
        code.extend_from_slice(&rel32(at, &[0x0f, 0x85], head));
    }
    code.push(0xc3);
    text(&[(0x1000, &code)])
}

/// A conditional branch over one `nop`, repeated, so each instruction is a
/// block.
fn branches() -> Vec<u8> {
    let mut code = Vec::new();
    for _ in 0..0x500 {
        code.extend_from_slice(&[0x74, 0x01, 0x90]);
    }
    code.push(0xc3);
    text(&[(0x1000, &code)])
}

pub(super) fn finally() -> Vec<u8> {
    let mut code = exc::Code::new(exc::Mode::Signature);
    let layout = exc::finally(&mut code, exc::TEXT_RVA, exc::Terminal::Ret, exc::nop);
    code.at(layout.cont, &[0xc3]);
    exc::image(&code, None)
}

/// One image with its indexes.
pub(super) struct Setup<'a> {
    pub(super) view: PeView<'a>,
    index: CodeIndex<'a>,
    imports: ImportTable<'a>,
}

fn setup<'a>(data: &'a [u8], parent: &mut Budget) -> Setup<'a> {
    let view = PeView::parse(data, parent).unwrap();
    let exports = ExportTable::parse(&view, parent).unwrap();
    let imports = ImportTable::parse(&view, parent).unwrap();
    let classes = ClassIndex::discover(&view, parent).unwrap();
    let index = CodeIndex::build(&view, &exports, &imports, &classes, parent).unwrap();
    Setup {
        view,
        index,
        imports,
    }
}

fn build(setup: &Setup<'_>, budget: &mut CfgBudget<'_>, options: FlowOptions) -> FlowLease {
    budget
        .build_flow(
            &setup.view,
            &setup.index,
            &setup.imports,
            Va(BASE + 0x1000),
            options,
            BuildKind::InitialDecode,
        )
        .unwrap()
}

pub(super) fn large() -> CfgLimits {
    CfgLimits {
        session_work: 1 << 40,
        flow_work: 1 << 40,
        redecode_work: 1 << 40,
        ..CfgLimits::default()
    }
}

/// Runs `check` on the flow of `data` at 0x1000, built with `options` in a
/// session of its own, and analysed in a second session with `limits`.
pub(super) fn with_flow<R>(
    data: &[u8],
    options: FlowOptions,
    limits: CfgLimits,
    check: impl FnOnce(&Setup<'_>, &Flow, &mut CfgBudget<'_>) -> R,
) -> R {
    let mut parent = Budget::default();
    let setup = setup(data, &mut parent);
    let mut build_parent = Budget::default();
    let mut builder = CfgBudget::new(&mut build_parent, large());
    let lease = build(&setup, &mut builder, options);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let result = check(&setup, &lease, &mut budget);
    assert_eq!(budget.temp_bytes(), 0);
    assert!(budget.accounting_consistent());
    result
}

fn exact(result: &DataflowResult) -> &Solution {
    match result {
        DataflowResult::Exact(solution) => solution,
        other => panic!("not exact: {other:?}"),
    }
}

fn at(rva: u64) -> Va {
    Va(BASE + rva)
}

fn value(kind: Kind, hypotheses: &[Hypothesis]) -> Value {
    Value::new(
        kind,
        hypotheses
            .iter()
            .fold(HypothesisSet::EMPTY, |set, &hypothesis| {
                set.with(hypothesis)
            }),
    )
}

#[test]
fn a_framed_function_is_exact_with_its_hypotheses() {
    with_flow(
        &framed(),
        options(true, true),
        large(),
        |setup, flow, budget| {
            let result = analyse(budget, &setup.view, flow, &ConservativeEffects, FULL).unwrap();
            let solution = exact(&result);
            let state = |budget: &mut CfgBudget<'_>, rva| {
                solution
                    .state_before(budget, &setup.view, flow, at(rva))
                    .unwrap()
            };
            let lea = state(budget, 0x1006);
            assert_eq!(
                lea.kind(EBP),
                Kind::Entry {
                    reg: ESP,
                    delta: -4
                }
            );
            assert_eq!(
                lea.kind(ESP),
                Kind::Entry {
                    reg: ESP,
                    delta: -12
                }
            );
            assert!(lea.state().hypotheses().is_empty());
            assert!(lea.is_fact() && !lea.needs_return());
            let push = state(budget, 0x1009);
            assert_eq!(push.reg(EAX), Value::entry(ESP, -12));
            // After the call, every kept register lists the convention, and
            // the point is reached only if the call returns.
            let pop = state(budget, 0x100f);
            let assumed = [Hypothesis::AbiAssumed];
            assert!(pop.needs_return());
            assert_eq!(
                pop.reach_hypotheses(),
                HypothesisSet::of(Hypothesis::Returns)
            );
            // EAX gave the callee a frame address, so it may return it. The
            // result keeps its call and the hypotheses of what the call got.
            assert_eq!(
                pop.reg(EAX),
                value(
                    Kind::Origin {
                        site: 0x100a,
                        kind: OriginKind::CallResult,
                        frame: true,
                    },
                    &[Hypothesis::AbiAssumed]
                )
            );
            assert_eq!(pop.reg(ESP), Value::top_f(HypothesisSet::EMPTY));
            assert_eq!(
                pop.reg(EBP),
                value(
                    Kind::Entry {
                        reg: ESP,
                        delta: -4
                    },
                    &assumed
                )
            );
            assert_eq!(
                pop.reg(EBX),
                value(Kind::Entry { reg: EBX, delta: 0 }, &assumed)
            );
            assert_eq!(
                pop.reg(ESI),
                value(Kind::Entry { reg: ESI, delta: 0 }, &assumed)
            );
            let ret = state(budget, 0x1013);
            assert_eq!(
                ret.reg(ESP),
                value(Kind::Entry { reg: ESP, delta: 0 }, &assumed)
            );
            // `pop ebp` loads through ESP, so the value lists what ESP lists,
            // and what the position does since the call.
            let popped = [&assumed[..], &[Hypothesis::PrivateFrame]].concat();
            assert_eq!(ret.reg(EBP), value(Kind::TopF, &popped));
            // Only the callee may have changed the return address, which refuses nothing.
            let stack = StackCheck {
                strays: solution.metrics().stack.strays,
                ..StackCheck::default()
            };
            assert_eq!(solution.metrics().stack, stack);
            assert_eq!(
                (stack.conflict(), solution.whole()),
                (None, Whole::default())
            );
            // The values inside the only block list the convention, which
            // no block entry shows.
            assert!(solution.entry_states()[0].hypotheses().is_empty());
            let entry = solution.entry_view(0).unwrap();
            assert!(entry.is_fact() && entry.reached() && !entry.needs_return());
            assert!(solution.entry_view(flow.blocks.len()).is_none());
            assert_eq!(
                solution.hypotheses(),
                HypothesisSet::of(Hypothesis::AbiAssumed).with(Hypothesis::PrivateFrame)
            );
            assert!(solution.is_exact());
            // An address inside an instruction or outside the flow has no state.
            for rva in [0x1007, 0x1014, 0x1100] {
                assert!(matches!(
                    solution.state_before(budget, &setup.view, flow, at(rva)),
                    Err(PointError::NotInstruction)
                ));
            }
        },
    );
}

/// Effects measured for the callee keep its registers with the measured
/// hypothesis, and a stack that the callee leaves alone.
struct Measured;

impl CallEffects for Measured {
    fn effect(&self, _: &crate::cfg::CallRef) -> CallSummary {
        CallSummary {
            preserved: [
                (EBX, Preservation::Measured),
                (ESI, Preservation::BodyProven),
                (EDI, Preservation::BodyProvenUnderAbi),
                (EBP, Preservation::Measured),
            ],
            stack: StackDelta::CalleePops(0),
            flow: CallFlow::Returns,
            stack_hypotheses: HypothesisSet::of(Hypothesis::RtlMeasured),
            ..ConservativeEffects::SUMMARY
        }
    }
}

#[test]
fn measured_effects_keep_the_stack_and_list_the_measure() {
    with_flow(
        &framed(),
        options(true, true),
        large(),
        |setup, flow, budget| {
            let result = analyse(budget, &setup.view, flow, &Measured, FULL).unwrap();
            let solution = exact(&result);
            let pop = solution
                .state_before(budget, &setup.view, flow, at(0x100f))
                .unwrap();
            let measured = [Hypothesis::RtlMeasured];
            assert_eq!(
                pop.reg(ESP),
                value(
                    Kind::Entry {
                        reg: ESP,
                        delta: -16
                    },
                    &measured
                )
            );
            assert_eq!(
                pop.reg(EBX),
                value(Kind::Entry { reg: EBX, delta: 0 }, &measured)
            );
            assert_eq!(pop.reg(ESI), Value::entry(ESI, 0));
            assert_eq!(
                pop.reg(EDI),
                value(
                    Kind::Entry { reg: EDI, delta: 0 },
                    &[Hypothesis::AbiBodyUnderAbi]
                )
            );
            assert_eq!(
                pop.reg(EAX),
                value(
                    Kind::Origin {
                        site: 0x100a,
                        kind: OriginKind::CallResult,
                        frame: true,
                    },
                    &[Hypothesis::AbiAssumed, Hypothesis::RtlMeasured]
                )
            );
        },
    );
}

#[test]
fn a_join_of_two_stack_depths_is_a_conflict() {
    let join = text(&[
        (0x1000, &[0x85, 0xc0]), // test eax, eax
        (0x1002, &[0x74, 0x01]), // jz 0x1005
        (0x1004, &[0x50]),       // push eax
        (0x1005, &[0xc3]),
    ]);
    // push [ecx]; ret
    let unbalanced = text(&[(0x1000, &[0xff, 0x31, 0xc3])]);
    for (data, joins, returns) in [(join, 1, 0), (unbalanced, 0, 1)] {
        with_flow(
            &data,
            options(true, true),
            large(),
            |setup, flow, budget| {
                let result =
                    analyse(budget, &setup.view, flow, &ConservativeEffects, FULL).unwrap();
                assert!(matches!(
                    result,
                    DataflowResult::Degraded {
                        cause: DegradeCause::StackConflict,
                        diagnostic: None
                    }
                ));
                let result =
                    analyse(budget, &setup.view, flow, &ConservativeEffects, DIAGNOSTICS).unwrap();
                let Some(solution) = result.solution() else {
                    panic!("no diagnostic: {result:?}");
                };
                assert!(result.facts().is_none());
                // A diagnostic tells itself apart, and so does every view.
                assert!(!solution.is_exact());
                let view = solution
                    .state_before(budget, &setup.view, flow, at(0x1000))
                    .unwrap();
                assert!(!view.is_fact());
                assert!(!solution.entry_view(0).unwrap().is_fact());
                assert_eq!(solution.metrics().stack.conflicting_joins, joins);
                assert_eq!(solution.metrics().stack.unbalanced_returns, returns);
            },
        );
    }
}

#[test]
fn weak_flows_degrade_with_their_cause() {
    let open = text(&[(0x1000, &[0xff, 0xe0])]); // jmp eax
    let trap = text(&[(0x1000, &[0x85, 0xc0, 0x74, 0x01, 0xcc, 0xc3])]);
    let framed = framed();
    type Expected = fn(DegradeCause) -> bool;
    let cases: [(&[u8], FlowOptions, Expected); 5] = [
        (&open, options(true, true), |cause| {
            matches!(cause, DegradeCause::Flow(claim::Weakness::OpenPath { .. }))
        }),
        (&trap, options(true, true), |cause| {
            cause == DegradeCause::Traps
        }),
        (&framed, options(false, true), |cause| {
            cause == DegradeCause::Profile
        }),
        (&framed, options(true, false), |cause| {
            cause == DegradeCause::Profile
        }),
        (&framed, options(false, false), |cause| {
            cause == DegradeCause::Profile
        }),
    ];
    for (data, options, expected) in cases {
        with_flow(data, options, large(), |setup, flow, budget| {
            for dataflow in [FULL, DIAGNOSTICS] {
                let result =
                    analyse(budget, &setup.view, flow, &ConservativeEffects, dataflow).unwrap();
                let DataflowResult::Degraded { cause, diagnostic } = &result else {
                    panic!("{result:?}");
                };
                assert!(expected(*cause), "{cause:?}");
                assert_eq!(diagnostic.is_some(), dataflow.diagnostics);
                assert!(result.facts().is_none());
            }
        });
    }
}

#[test]
fn a_flow_stopped_by_a_quota_is_incomplete() {
    let mut parent = Budget::default();
    let data = shifting_loop(400);
    let setup = setup(&data, &mut parent);
    let mut budget = CfgBudget::new(
        &mut parent,
        CfgLimits {
            flow_work: 600,
            ..large()
        },
    );
    let lease = build(&setup, &mut budget, options(true, true));
    assert!(matches!(flow_evidence(&lease), FlowEvidence::Incomplete(_)));
    for dataflow in [FULL, DIAGNOSTICS] {
        let result = analyse(
            &mut budget,
            &setup.view,
            &lease,
            &ConservativeEffects,
            dataflow,
        );
        assert!(
            matches!(result, Ok(DataflowResult::Incomplete(_))),
            "{result:?}"
        );
    }
}

/// The handler of a try/finally starts with any value in every register,
/// EBP included.
#[test]
fn exception_handlers_start_from_any_value() {
    with_flow(
        &finally(),
        options(true, true),
        large(),
        |setup, flow, budget| {
            assert_eq!(flow.metrics.frame_orphans, 0);
            let result = analyse(budget, &setup.view, flow, &ConservativeEffects, FULL).unwrap();
            let solution = exact(&result);
            let handlers: Vec<usize> = flow
                .edges
                .iter()
                .filter(|edge| edge.kind == crate::cfg::EDGE_EXC_HANDLER)
                .map(|edge| flow.block_starts().binary_search(&edge.target_rva).unwrap())
                .collect();
            assert!(!handlers.is_empty());
            for handler in handlers {
                let state = &solution.entry_states()[handler];
                for reg in 0..GPRS as u8 {
                    assert_eq!(state.reg(reg).kind(), Kind::TopF, "{reg}");
                }
            }
        },
    );
}

/// The work charged is the work the formula gives for the counts, and is
/// both the dataflow work of the session and the work of the solution.
#[test]
fn the_work_charged_is_the_work_done() {
    for data in [framed(), finally(), shifting_loop(8)] {
        with_flow(
            &data,
            options(true, true),
            large(),
            |setup, flow, budget| {
                let before = (budget.session_work(), budget.stats().dataflow_work);
                let redecode = budget.redecode_work();
                let result =
                    analyse(budget, &setup.view, flow, &ConservativeEffects, FULL).unwrap();
                let solution = exact(&result);
                let metrics = *solution.metrics();
                let blocks = flow.blocks.len() as u64;
                let edges = flow.edges.len() as u64;
                let evidence = flow.unresolved.len() as u64 + 1;
                let setup_work =
                    blocks + flow.calls.len() as u64 + edges * search_work(flow.blocks.len());
                // Both phases and the search of the positions between them.
                let phases = metrics.phases;
                // A visit costs 8 per operation, a join of a reached state one
                // per register and per position of its two lists and at most
                // 10 per key and 9 more, and `α` after it one per register and
                // two per listed position.
                for (counts, keys) in [(phases.first, 0), (metrics.counts, u64::from(phases.keys))]
                {
                    let joins = counts.work - 8 * counts.steps - counts.positions;
                    let most = (8 + 12 * keys + 9) + (8 + 2 * keys);
                    assert!(joins <= most * counts.joins);
                }
                // Without positions the second phase does not run.
                let second = if phases.keys == 0 {
                    0
                } else {
                    metrics.counts.work
                };
                let solve = phases.first.work + phases.key_work + second;
                assert_eq!(
                    metrics.work,
                    evidence + setup_work + 2 * (blocks + edges) + solve
                );
                let charged = metrics.work + metrics.record_work;
                assert_eq!(budget.stats().dataflow_work - before.1, charged);
                assert_eq!(metrics.decode_work, budget.redecode_work() - redecode);
                assert_eq!(metrics.decode_work, 64 * metrics.instructions);
                assert_eq!(
                    budget.session_work() - before.0,
                    charged + metrics.decode_work
                );
                assert!(metrics.work <= work_ceiling(metrics.instructions));
                assert_eq!(
                    metrics.state_bytes,
                    (size_of::<State>() + size_of::<Value>()) as u64 * blocks + phases.peak_bytes
                );
                // The solution holds its memory as retained memory until it is
                // dropped.
                assert!(budget.retained_bytes() > 0);
                drop(result);
                assert_eq!(budget.retained_bytes(), 0);
            },
        );
    }
}

/// Every allocation of the analysis and of the reader is covered by memory
/// charged before it, with lists of up to [`MAX_KEYS`] positions rebuilt
/// whole.
#[test]
fn every_allocation_is_charged_before_it_happens() {
    let most = std::cell::Cell::new(0);
    for data in [
        framed(),
        finally(),
        shifting_loop(40),
        shifting_loop(600),
        every_position(),
    ] {
        with_flow(
            &data,
            options(true, true),
            large(),
            |setup, flow, budget| {
                test_alloc::start();
                let result = analyse(budget, &setup.view, flow, &ConservativeEffects, DIAGNOSTICS);
                if let Ok(Some(solution)) = result.as_ref().map(DataflowResult::solution) {
                    most.set(most.get().max(solution.keys().len()));
                }
                if let Ok(result) = &result
                    && let Some(solution) = result.solution()
                {
                    let _ = solution.state_before(budget, &setup.view, flow, at(0x1000));
                }
                drop(result);
                let _ = audit(budget, &setup.view, flow, &ConservativeEffects, 7);
                let report = test_alloc::stop();
                assert!(report.events > 0);
                assert!(report.worst_excess <= 0, "{report:?}");
            },
        );
    }
    assert_eq!(most.get(), MAX_KEYS);
}

/// Every register at the start of every block of `flow`.
fn every_register(flow: &Flow) -> DefinitionBuffers {
    let vas: Vec<Va> = flow
        .blocks
        .iter()
        .map(|block| at(block.start_rva.into()))
        .collect();
    let asked: Vec<Asked> = (0..vas.len() as u32)
        .flat_map(|point| {
            (0..GPRS as Gpr).map(move |reg| Asked {
                point,
                after: false,
                reg,
            })
        })
        .collect();
    DefinitionBuffers {
        located: vec![points::Located::Absent; vas.len()],
        found: vec![None; asked.len()],
        given: Vec::new(),
        loads: Vec::with_capacity(most_loads(asked.len())),
        whole: Whole::default(),
        follow: true,
        vas,
        asked,
    }
}

/// A loop that turns six registers around, over `branches` blocks of one conditional branch.
/// Each register had the same constant from an instruction of its own, so the values are found
/// in one turn and every turn brings one more definition of each register.
fn turning_loop(branches: u32) -> Vec<u8> {
    let mut code = Vec::new();
    let encoded = [0, 1, 2, 3, 6, 7u8];
    for reg in encoded {
        code.extend_from_slice(&[0xb8 | reg, 1, 0, 0, 0]); // mov reg, 1
    }
    let top = 0x1000 + code.len() as u32;
    for reg in &encoded[1..] {
        code.extend_from_slice(&[0x87, 0xc0 | reg]); // xchg eax, reg
    }
    code.extend([0x74, 0x01, 0x90].repeat(branches as usize)); // jz over a nop
    let end = 0x1000 + code.len() as u32;
    code.extend_from_slice(&rel32(end, &[0x0f, 0x85], top));
    code.push(0xc3);
    text(&[(0x1000, &code)])
}

/// The pass reserves its memory before it allocates it, over many small blocks, over a few large
/// ones, over calls and over handlers.
#[test]
fn the_memory_of_the_definitions_is_reserved_first() {
    for data in [
        framed(),
        finally(),
        shifting_loop(600),
        turning_loop(4),
        small_blocks(30),
    ] {
        with_flow(
            &data,
            options(true, true),
            large(),
            |setup, flow, budget| {
                let result =
                    analyse(budget, &setup.view, flow, &ConservativeEffects, FULL).unwrap();
                let mut points = every_register(flow);
                let mut stats = DefinitionStats::default();
                test_alloc::start();
                let run = exact(&result).definitions_at(
                    budget,
                    &setup.view,
                    flow,
                    &mut points,
                    None,
                    &mut stats,
                );
                let report = test_alloc::stop();
                assert_eq!(run.unwrap(), Ok(()));
                assert!(points.found.iter().all(Option::is_some));
                assert!(report.events > 0 && report.worst_excess <= 0, "{report:?}");
            },
        );
    }
}

/// `count` blocks of one conditional branch in a row.
fn small_blocks(count: usize) -> Vec<u8> {
    let mut code = [0x74, 0x01, 0x90].repeat(count);
    code.push(0xc3);
    text(&[(0x1000, &code)])
}

/// The ceiling of the pass stops it without any mark on the solution, and its work, its bytes
/// and its visits are counted either way.
#[test]
fn the_ceiling_of_the_definitions_stops_only_the_pass() {
    let mut refused = Vec::new();
    for branches in [4, 40] {
        with_flow(
            &turning_loop(branches),
            options(true, true),
            large(),
            |setup, flow, budget| {
                let result =
                    analyse(budget, &setup.view, flow, &ConservativeEffects, FULL).unwrap();
                let solution = exact(&result);
                let mut stats = DefinitionStats::default();
                let live = budget.temp_bytes();
                let run = solution
                    .definitions_at(
                        budget,
                        &setup.view,
                        flow,
                        &mut every_register(flow),
                        None,
                        &mut stats,
                    )
                    .unwrap();
                assert_eq!(budget.temp_bytes(), live);
                let ceiling = definition_ceiling(stats.instructions);
                assert!(stats.work <= ceiling && stats.bytes > 0, "{stats:?}");
                match run {
                    Ok(()) => assert!(stats.block_visits > stats.blocks),
                    Err(exhaustion) => {
                        assert_eq!(exhaustion, Exhaustion::Cfg(CfgResource::Dataflow));
                        assert!(!exhaustion.spent());
                        assert!(stats.work > ceiling - 200, "{stats:?}");
                    }
                }
                refused.push(run.is_err());
            },
        );
    }
    assert_eq!(refused, [false, true]);
}

/// The ceilings of a flow grow by their weight per instruction from their constant and stay
/// at the largest value for counts whose product would overflow.
#[test]
fn the_ceilings_of_a_flow_saturate() {
    assert_eq!(WORK_PER_INSTRUCTION, 72);
    assert_eq!(work_ceiling(0), WORK_PER_FLOW);
    assert_eq!(work_ceiling(1), 72 + 4096);
    assert_eq!(work_ceiling(1000), 72 * 1000 + 4096);
    assert_eq!(memory_ceiling(1000), 96 * 1000 + 4096);
    let last = (u64::MAX - WORK_PER_FLOW) / WORK_PER_INSTRUCTION;
    assert_eq!(
        work_ceiling(last),
        last * WORK_PER_INSTRUCTION + WORK_PER_FLOW
    );
    for count in [last + 1, u64::MAX / WORK_PER_INSTRUCTION + 1, u64::MAX] {
        assert_eq!(work_ceiling(count), u64::MAX);
        assert_eq!(memory_ceiling(count), u64::MAX);
    }
}

#[test]
fn the_ceilings_of_the_flow_stop_the_analysis() {
    // Four nested loops over 600 instructions visit the inner one often
    // enough to pass 72 units per instruction. Two nested loops stay below.
    with_flow(
        &nested_loops(2, 600),
        options(true, true),
        large(),
        |setup, flow, budget| {
            let result = analyse(budget, &setup.view, flow, &ConservativeEffects, FULL).unwrap();
            assert!(exact(&result).metrics().work <= work_ceiling(606));
        },
    );
    with_flow(
        &nested_loops(4, 600),
        options(true, true),
        large(),
        |setup, flow, budget| {
            let before = budget.stats().dataflow_work;
            let result = analyse(budget, &setup.view, flow, &ConservativeEffects, DIAGNOSTICS);
            assert!(matches!(
                result,
                Ok(DataflowResult::Incomplete(Exhaustion::Cfg(
                    CfgResource::Dataflow
                )))
            ));
            let instructions = flow
                .blocks
                .iter()
                .map(|block| u64::from(block.instruction_count))
                .sum();
            assert!(budget.stats().dataflow_work - before <= work_ceiling(instructions));
            assert_eq!(budget.retained_bytes(), 0);
        },
    );
    // One block per instruction needs 108 state bytes per instruction,
    // above 96.
    with_flow(
        &branches(),
        options(true, true),
        large(),
        |setup, flow, budget| {
            let result = analyse(budget, &setup.view, flow, &ConservativeEffects, FULL);
            assert!(matches!(
                result,
                Ok(DataflowResult::Incomplete(Exhaustion::Cfg(
                    CfgResource::Dataflow
                )))
            ));
        },
    );
}

/// Every session quota short of the exact need gives `Incomplete` with no
/// state, and the need itself gives the same solution as no limit.
#[test]
fn a_session_quota_short_of_the_need_is_incomplete() {
    for data in [framed(), finally(), shifting_loop(8)] {
        let (need, reference) = with_flow(
            &data,
            options(true, true),
            large(),
            |setup, flow, budget| {
                let result =
                    analyse(budget, &setup.view, flow, &ConservativeEffects, FULL).unwrap();
                let solution = exact(&result);
                (budget.session_work(), solution.entry_states().to_vec())
            },
        );
        for limit in (0..need).step_by(7).chain(need.saturating_sub(70)..=need) {
            let limits = CfgLimits {
                session_work: limit,
                ..large()
            };
            with_flow(&data, options(true, true), limits, |setup, flow, budget| {
                let result =
                    analyse(budget, &setup.view, flow, &ConservativeEffects, DIAGNOSTICS).unwrap();
                if limit < need {
                    assert!(
                        matches!(result, DataflowResult::Incomplete(Exhaustion::Cfg(_))),
                        "{limit} {result:?}"
                    );
                    assert!(result.solution().is_none());
                } else {
                    assert_eq!(exact(&result).entry_states(), reference.as_slice());
                }
                drop(result);
                assert_eq!(budget.retained_bytes(), 0);
            });
        }
        // The same with the temporary memory.
        for limit in (0..4096).step_by(64) {
            let limits = CfgLimits {
                temp_live_bytes: limit,
                ..large()
            };
            with_flow(&data, options(true, true), limits, |setup, flow, budget| {
                let result =
                    analyse(budget, &setup.view, flow, &ConservativeEffects, FULL).unwrap();
                match &result {
                    DataflowResult::Exact(solution) => {
                        assert_eq!(solution.entry_states(), reference.as_slice());
                    }
                    DataflowResult::Incomplete(Exhaustion::Cfg(_)) => {}
                    other => panic!("{limit} {other:?}"),
                }
            });
        }
    }
}

/// For every image, profile, visit order and quota, `Exact` needs an exact
/// flow and no stack conflict, `Degraded` never gives facts, and
/// `Incomplete` gives no state.
#[test]
fn no_combination_turns_doubt_into_a_fact() {
    let images = [
        framed(),
        finally(),
        shifting_loop(8),
        shifting_loop(600),
        branches(),
        text(&[(0x1000, &[0xff, 0xe0])]),
        text(&[(0x1000, &[0x50, 0xc3])]),
        text(&[(0x1000, &[0x85, 0xc0, 0x74, 0x01, 0xcc, 0xc3])]),
    ];
    let mut seen = [0u32; 3];
    let orders = [
        VisitOrder::ReversePostorder,
        VisitOrder::Postorder,
        VisitOrder::Shuffled(11),
    ];
    for data in &images {
        for (tables, exceptions) in [(false, false), (false, true), (true, false), (true, true)] {
            for diagnostics in [false, true] {
                for order in orders {
                    for session_work in [200, 2_000, 20_000, 1 << 40] {
                        let limits = CfgLimits {
                            session_work,
                            ..large()
                        };
                        let options = options(tables, exceptions);
                        let dataflow = DataflowOptions { diagnostics, order };
                        with_flow(data, options, limits, |setup, flow, budget| {
                            let evidence = flow_evidence(flow);
                            let result =
                                analyse(budget, &setup.view, flow, &ConservativeEffects, dataflow)
                                    .unwrap();
                            match &result {
                                DataflowResult::Exact(solution) => {
                                    seen[0] += 1;
                                    assert_eq!(evidence, FlowEvidence::Exact);
                                    assert_eq!(solution.metrics().stack.conflict(), None);
                                }
                                DataflowResult::Degraded { cause, diagnostic } => {
                                    seen[1] += 1;
                                    assert!(result.facts().is_none());
                                    assert!(diagnostic.is_none() || diagnostics);
                                    match evidence {
                                        FlowEvidence::Degraded(flow_cause) => {
                                            assert_eq!(*cause, flow_cause)
                                        }
                                        FlowEvidence::Exact => {
                                            assert!(matches!(
                                                cause,
                                                DegradeCause::StackConflict
                                                    | DegradeCause::ReturnsElsewhere
                                                    | DegradeCause::ReturnKept
                                                    | DegradeCause::FrameLost
                                                    | DegradeCause::HandlerReplaced(_)
                                            ))
                                        }
                                        FlowEvidence::Incomplete(_) => panic!("{result:?}"),
                                    }
                                }
                                DataflowResult::Incomplete(_) => {
                                    seen[2] += 1;
                                    assert!(result.solution().is_none());
                                }
                            }
                            if let FlowEvidence::Incomplete(_) = evidence {
                                assert!(matches!(result, DataflowResult::Incomplete(_)));
                            }
                            drop(result);
                            assert_eq!(budget.retained_bytes(), 0);
                        });
                    }
                }
            }
        }
    }
    assert!(seen.iter().all(|&count| count > 0), "{seen:?}");
}

#[test]
fn the_reader_charges_its_steps_and_stops_on_a_quota() {
    with_flow(
        &framed(),
        options(true, true),
        large(),
        |setup, flow, budget| {
            let result = analyse(budget, &setup.view, flow, &ConservativeEffects, FULL).unwrap();
            let solution = exact(&result);
            let before = (budget.stats().dataflow_work, budget.redecode_work());
            let start = replayed();
            solution
                .state_before(budget, &setup.view, flow, at(0x1013))
                .unwrap();
            // Nine operations before the `ret`, and the work on the positions that they
            // charged, and the whole block decoded.
            let positions = replayed() - start;
            assert!(positions > 0, "the operations write and read the frame");
            assert_eq!(budget.stats().dataflow_work - before.0, 9 * 8 + positions);
            assert_eq!(budget.redecode_work() - before.1, 64 * 10);
        },
    );
    let mut parent = Budget::default();
    let data = framed();
    let setup = setup(&data, &mut parent);
    let mut budget = CfgBudget::new(&mut parent, large());
    let lease = build(&setup, &mut budget, options(true, true));
    let result = analyse(&mut budget, &setup.view, &lease, &ConservativeEffects, FULL).unwrap();
    let mut other_parent = Budget::default();
    let mut poor = CfgBudget::new(
        &mut other_parent,
        CfgLimits {
            session_work: 0,
            ..large()
        },
    );
    assert!(matches!(
        exact(&result).state_before(&mut poor, &setup.view, &lease, at(0x1006)),
        Err(PointError::Exhausted(_))
    ));
    assert_eq!(poor.temp_bytes(), 0);
}

/// The audit charges its work to the session before it runs, releases its
/// memory, and gives nothing when a quota stops it.
#[test]
fn the_audit_is_charged_and_stops_on_a_quota() {
    for data in [framed(), finally(), shifting_loop(600)] {
        let need = with_flow(
            &data,
            options(true, true),
            large(),
            |setup, flow, budget| {
                let before = budget.stats().dataflow_work;
                let audit = audit(budget, &setup.view, flow, &ConservativeEffects, 3)
                    .unwrap()
                    .expect("no quota");
                assert_eq!(audit.order_divergences, 0);
                assert!(audit.idempotent);
                assert!(budget.stats().dataflow_work - before >= 8 * 4 * audit.counts.steps);
                budget.session_work()
            },
        );
        for limit in [0, need / 2, need - 1] {
            let limits = CfgLimits {
                session_work: limit,
                ..large()
            };
            with_flow(&data, options(true, true), limits, |setup, flow, budget| {
                assert_eq!(
                    audit(budget, &setup.view, flow, &ConservativeEffects, 3).unwrap(),
                    None
                );
            });
        }
    }
}

/// A query that decoded the flow asks the pass about its program. It pays only for the pass, all
/// of its questions share one ceiling, and what it finds is what the pass finds by itself.
#[test]
fn the_locals_of_a_decoded_program_pay_only_for_the_pass() {
    use super::super::defs::Applied;
    use super::super::frame::cleanup::Managing;
    use super::super::frame::events::Noting;
    use super::super::frame::{Decoded, LocalBuffers, LocalRead, LocalStats, local_ceiling};
    let mut parts = 0;
    for data in [framed(), finally(), small_blocks(30)] {
        with_flow(
            &data,
            options(true, true),
            large(),
            |setup, flow, budget| {
                let result =
                    analyse(budget, &setup.view, flow, &ConservativeEffects, FULL).unwrap();
                let solution = exact(&result);
                let applied = Applied { flow, solution };
                let mut meter = FlowMeter {
                    budget: &mut *budget,
                    ceiling: u64::MAX,
                    spent: 0,
                    memory: u64::MAX,
                };
                let mut noting = Noting {
                    notes: Vec::new(),
                    other: &mut Unobserved,
                };
                let blocks = flow.blocks.iter();
                let ops: u64 = blocks.map(|block| u64::from(block.instruction_count)).sum();
                let program = program(
                    &mut meter,
                    &setup.view,
                    flow,
                    &applied,
                    ops,
                    &mut noting,
                    &mut 0,
                )
                .ok();
                let program = program.expect("decoded");
                let decoded = Decoded {
                    flow,
                    program: &program,
                    notes: &noting.notes,
                    managing: Managing::NOTHING,
                    base: BASE,
                };
                let asked: Vec<u32> = (0..ops as u32).collect();
                let mut found = vec![LocalRead::Unreached; asked.len()];
                let (mut spent, mut stats) = (0, LocalStats::default());
                let redecoded = budget.redecode_work();
                test_alloc::start_following_budget();
                let run = solution
                    .locals_in(budget, &decoded, &asked, &mut found, &mut spent, &mut stats);
                let report = test_alloc::stop();
                assert_eq!(run.unwrap(), Ok(None));
                assert!(report.events > 0 && report.worst_excess <= 0, "{report:?}");
                assert_eq!(budget.redecode_work(), redecoded);
                assert_eq!(budget.temp_bytes(), 0);
                assert!(
                    spent > 0 && stats.work == spent && stats.bytes > 0,
                    "{stats:?}"
                );

                // The pass that decodes for itself finds the same.
                let mut vas: Vec<Va> = program.sites.iter().map(|&site| at(site.into())).collect();
                vas.dedup();
                let mut points = LocalBuffers {
                    located: vec![points::Located::Absent; vas.len()],
                    found: vec![None; vas.len()],
                    vas,
                };
                let mut alone = LocalStats::default();
                test_alloc::start_following_budget();
                let run = solution.locals_at(
                    budget,
                    &setup.view,
                    flow,
                    Managing::NOTHING,
                    &mut points,
                    &mut alone,
                );
                let report = test_alloc::stop();
                assert_eq!(run.unwrap(), Ok(None));
                assert!(report.worst_excess <= 0, "{report:?}");
                let own: Vec<LocalRead> = points.found.into_iter().flatten().collect();
                assert_eq!(own, found);
                assert_eq!(alone.work, spent);
                assert!(budget.redecode_work() > redecoded);

                // The second question goes on from the work of the first.
                let first = spent;
                let run = solution
                    .locals_in(budget, &decoded, &asked, &mut found, &mut spent, &mut stats);
                assert_eq!(run.unwrap(), Ok(None));
                assert_eq!((spent, stats.work), (2 * first, 2 * first));
                let whole = found.clone();
                spent = local_ceiling(ops) - 1;
                let run = solution
                    .locals_in(budget, &decoded, &asked, &mut found, &mut spent, &mut stats);
                let stop = Exhaustion::Cfg(CfgResource::Dataflow);
                assert_eq!(run.unwrap(), Err(stop));
                assert!(spent < local_ceiling(ops));

                // Wherever the ceiling ends, the pass says it, and so does what it stopped.
                for left in (0..=first).step_by(1 + first as usize / 500) {
                    let mut spent = local_ceiling(ops) - left;
                    let run = solution
                        .locals_in(budget, &decoded, &asked, &mut found, &mut spent, &mut stats);
                    let Ok(part) = run.unwrap() else { continue };
                    let cut = |found: &LocalRead| match found {
                        LocalRead::Stopped(_) => true,
                        LocalRead::Found(local) => local.leaves.is_err(),
                        _ => false,
                    };
                    let some = found.iter().any(cut);
                    assert!(part == some.then_some(stop), "{left} of {first}");
                    let pairs = found.iter().zip(&whole);
                    assert!(pairs.clone().all(|(now, whole)| now == whole || cut(now)));
                    parts += u32::from(some);
                }

                // A program of another solution is not read.
                let short = Decoded {
                    notes: &noting.notes[1..],
                    ..decoded
                };
                let run =
                    solution.locals_in(budget, &short, &asked, &mut found, &mut 0, &mut stats);
                assert!(run.is_err());
            },
        );
    }
    assert!(parts > 0);
}

/// The word that such a call pushed is still there, whatever the code at its target does with the
/// stack before its `ret`.
#[test]
fn nothing_comes_back_from_a_call_to_the_next_instruction() {
    let called = |target_rva| {
        let call = CallRef {
            site_rva: 0x1000,
            target_rva,
            target_known: true,
            runs_finally: false,
            kind: CallKind::Local,
        };
        let effect = CallSummary {
            stack: StackDelta::CalleePops(0),
            stack_hypotheses: HypothesisSet::of(Hypothesis::AbiAssumed),
            ..effects::UNKNOWN_CALL
        };
        let effect = effect.at(&call);
        (effect.stack, effect.stack_hypotheses)
    };
    let nothing = (StackDelta::Unknown, HypothesisSet::EMPTY);
    assert_eq!(called(0x1005), nothing);
    let assumed = HypothesisSet::of(Hypothesis::AbiAssumed);
    assert_eq!(called(0x1006), (StackDelta::CalleePops(0), assumed));
}

/// A callee that gives EBX, ESI and EDI back from a frame that it supposes private, by each kind of
/// evidence.
struct FromItsFrame;

impl CallEffects for FromItsFrame {
    fn effect(&self, call: &CallRef) -> CallSummary {
        let proof = HypothesisSet::of(Hypothesis::PrivateFrame);
        CallSummary {
            proof,
            ..Measured.effect(call)
        }
    }
}

/// What the measured table or the convention says of a register does not come from the body.
#[test]
fn a_register_that_a_body_gives_back_lists_what_the_body_rests_on() {
    with_flow(
        &framed(),
        options(true, true),
        large(),
        |setup, flow, budget| {
            let result = analyse(budget, &setup.view, flow, &FromItsFrame, FULL).unwrap();
            let pop = exact(&result)
                .state_before(budget, &setup.view, flow, at(0x100f))
                .unwrap();
            let kept: [(_, &[Hypothesis]); 3] = [
                (EBX, &[Hypothesis::RtlMeasured]),
                (ESI, &[Hypothesis::PrivateFrame]),
                (
                    EDI,
                    &[Hypothesis::AbiBodyUnderAbi, Hypothesis::PrivateFrame],
                ),
            ];
            for (reg, listed) in kept {
                let expected = value(Kind::Entry { reg, delta: 0 }, listed);
                assert_eq!(pop.reg(reg), expected);
            }
        },
    );
}
