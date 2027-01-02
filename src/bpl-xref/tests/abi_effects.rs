#![forbid(unsafe_code)]
//! Call effects of `abi` over generated images. The sources of each field, their precedence, the
//! quotas of the preparation and the dataflow reading the effects. Names are of the standard RTL
//! or synthetic.

use bpl_xref::abi::{
    BodyFacts, BodyInfo, BodyRefusal, CallEffect, Conflicts, EffectCache, EffectEvidence, Fields,
    NameInfo, ReturnStack, SAVED, SelfKind, SigCompleteness, StackKnowledge, StackWrites,
    TableInfo, Target, VOLATILE, combine, rtl_table, signature,
};
use bpl_xref::cfg::{BuildKind, CfgBudget, CfgError, CfgLimits, FlowCache, FlowOptions};
use bpl_xref::code_index::CodeIndex;
use bpl_xref::dataflow::{
    self, CallFlow, ConservativeEffects, DataflowOptions, DataflowResult, DegradeCause, EAX, EBP,
    EBX, ECX, EDI, EDX, ESI, ESP, Hypothesis, HypothesisSet, Kind, Preservation, StackDelta,
    VisitOrder,
};
use bpl_xref::locate::Exhaustion;
use bpl_xref::x86::GprMask;
use bpl_xref::{Budget, ClassIndex, ExportTable, ImportTable, Limits, PeView, Va};

#[path = "support/locate_images.rs"]
mod locate_images;
use locate_images::*;

#[path = "support/exception_images.rs"]
mod exception_images;

const CALLER: u32 = 0x1100;
/// EBX and EDI in a mask of `bpl_xref::x86`.
const X86_EBX: u16 = 1 << 1;
const X86_EDI: u16 = 1 << 5;
const SLOT: u32 = 0x4080;

fn va(rva: u32) -> Va {
    Va(BASE + u64::from(rva))
}

/// `call rel32` at `site` to `target`.
fn call(site: u32, target: u32) -> Vec<u8> {
    let end = va(site + 5).0 as u32;
    let mut bytes = vec![0xe8];
    bytes.extend_from_slice(&(va(target).0 as u32).wrapping_sub(end).to_le_bytes());
    bytes
}

/// A caller at `CALLER` that calls each target in order and returns.
fn caller(pe: &mut Pe, targets: &[u32]) {
    let mut pc = CALLER;
    for &target in targets {
        pe.code(pc, &call(pc, target));
        pc += 5;
    }
    pe.code(pc, &[0xc3]);
}

fn generous() -> (Limits, Option<CfgLimits>) {
    (
        Limits {
            file_bytes: 1 << 20,
            read_bytes: 1 << 20,
            memory_bytes: 1 << 30,
            work: 1 << 40,
        },
        None,
    )
}

/// Effects of the calls of the flow at `CALLER`, prepared under `limits` (the session limits
/// derived from the parent when `None`), with the stats and the quota that stopped them.
fn effects_with(
    data: &[u8],
    limits: (Limits, Option<CfgLimits>),
) -> (Vec<CallEffect>, Option<Exhaustion>) {
    let mut budget = Budget::default();
    let image = PeView::parse(data, &mut budget).unwrap();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let classes = ClassIndex::discover(&image, &mut budget).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    let session = CfgLimits::for_budget(&budget, u64::from(image.image_size()));
    let mut cfg = CfgBudget::new(&mut budget, session);
    let mut flows = FlowCache::new();
    let flow = flows
        .get(
            &image,
            &index,
            &imports,
            va(CALLER),
            FlowOptions::LOCATE,
            &mut cfg,
        )
        .unwrap();
    let calls = flow.calls.clone();
    let mut parent = Budget::new(limits.0);
    let session = limits
        .1
        .unwrap_or_else(|| CfgLimits::for_budget(&parent, u64::from(image.image_size())));
    let mut effects_cfg = CfgBudget::new(&mut parent, session);
    let mut effects_flows = FlowCache::new();
    let mut effects = EffectCache::new();
    effects
        .prepare(
            &image,
            &index,
            &exports,
            &imports,
            &mut effects_flows,
            &mut effects_cfg,
            &calls,
        )
        .unwrap();
    let list = calls
        .iter()
        .map(|call| effects.effect_of(flow, call).unwrap())
        .collect();
    (list, effects.refused())
}

fn effects(data: &[u8]) -> Vec<CallEffect> {
    let (list, refused) = effects_with(data, generous());
    assert_eq!(refused, None);
    list
}

fn one(pe: &mut Pe, callee: u32, bytes: &[u8]) -> CallEffect {
    pe.code(callee, bytes);
    caller(pe, &[callee]);
    let list = effects(&pe.build());
    assert_eq!(list.len(), 1);
    list[0]
}

fn pops(bytes: u16) -> StackDelta {
    StackDelta::CalleePops(bytes)
}

fn facts(pops: Option<u16>) -> BodyFacts {
    BodyFacts {
        returns: u32::from(pops.is_some()),
        pops,
        ret_pops: pops,
        stack: ReturnStack::Proven,
        ..BodyFacts::default()
    }
}

// Field by field, an effect without a source is the default of the dataflow.
#[test]
fn an_effect_without_a_source_destroys_eax_ecx_and_edx_field_by_field() {
    let fields = Fields::CONSERVATIVE;
    for register in [EAX, ECX, EDX] {
        assert!(fields.clobbers.value.0 & (1 << register) != 0);
    }
    assert_eq!(fields.clobbers.value, VOLATILE);
    assert_eq!(fields.result.value, GprMask(1 << EAX));
    for field in fields.preserved {
        assert_eq!(field.value, Some(Preservation::Assumed));
        assert_eq!(field.source, EffectEvidence::AbiAssumed);
    }
    assert_eq!(fields.stack.value, StackDelta::Unknown);
    assert_eq!(fields.stack.source, EffectEvidence::Unknown);
    assert_eq!(fields.flow.value, CallFlow::MayNotReturn);
    assert_eq!(fields.summary(), ConservativeEffects::SUMMARY);
    let (fields, conflicts) = combine(None, None, None);
    assert_eq!(fields, Fields::CONSERVATIVE);
    assert_eq!(conflicts, Conflicts(0));
    let effect = CallEffect::conservative(Target::Local(0x1000));
    assert_eq!(effect.summary(), ConservativeEffects::SUMMARY);
}

/// Bodies, rows and names that `combine` meets, for the properties.
type Sources = (
    Vec<Option<BodyFacts>>,
    Vec<Option<&'static rtl_table::RtlRow>>,
    Vec<Option<StackKnowledge>>,
);

const STACKS: [ReturnStack; 6] = [
    ReturnStack::Proven,
    ReturnStack::UnderAbi,
    ReturnStack::Assumed,
    ReturnStack::Unknown,
    ReturnStack::Conflict,
    ReturnStack::Elsewhere,
];

fn sources() -> Sources {
    let mut bodies = vec![None];
    for pops in [None, Some(0), Some(4), Some(12)] {
        for tails in [0, 1] {
            for unrestored in [0u16, X86_EBX, X86_EBX | X86_EDI] {
                for no_return in [false, true] {
                    bodies.push(Some(BodyFacts {
                        returns: u32::from(pops.is_some()),
                        pops: pops.filter(|_| tails == 0),
                        ret_pops: pops,
                        tails,
                        no_return: no_return && pops.is_none() && tails == 0,
                        unrestored: GprMask(unrestored),
                        written: GprMask(unrestored),
                        caller_frame: pops == Some(4),
                        // each with every count, in turn
                        stack: STACKS[bodies.len() % STACKS.len()],
                        stack_writes: if bodies.len() % 2 == 0 {
                            StackWrites::Counted
                        } else {
                            StackWrites::Other
                        },
                        ..BodyFacts::default()
                    }));
                }
            }
        }
    }
    bodies.push(Some(BodyFacts {
        returns: 2,
        pops_conflict: true,
        ..BodyFacts::default()
    }));
    let mut rows = vec![None];
    rows.extend(rtl_table::ROWS.iter().take(40).map(Some));
    rows.push(rtl_table::row(b"@System@@TryFinallyExit$qqrv"));
    rows.push(rtl_table::ROWS.iter().find(|row| row.unrestored != 0));
    let names = vec![
        None,
        Some(StackKnowledge::Unknown),
        Some(StackKnowledge::Exact(0)),
        Some(StackKnowledge::Exact(1)),
        Some(StackKnowledge::Exact(3)),
        Some(StackKnowledge::Range { min: 1, max: 2 }),
    ];
    (bodies, rows, names)
}

// No combination of sources loses EAX, ECX or EDX, gives `Returns`, keeps a register the body or
// the table shows destroyed, or drops the hypothesis its stack needs.
#[test]
fn every_combination_keeps_the_volatile_registers_and_the_hypotheses_of_its_stack() {
    let (bodies, rows, names) = sources();
    let mut seen = 0;
    for body in &bodies {
        for &row in &rows {
            for &name in &names {
                let (fields, conflicts) = combine(row, body.as_ref(), name);
                let summary = fields.summary();
                assert_eq!(summary.clobbers.0 & VOLATILE.0, VOLATILE.0);
                assert_eq!(summary.result, GprMask(1 << EAX));
                assert_ne!(summary.flow, CallFlow::Returns);
                if summary.flow == CallFlow::NoReturn {
                    assert!(body.is_some_and(|facts| facts.no_return));
                    assert_eq!(fields.flow.source, EffectEvidence::BodyProven);
                }
                for (at, register) in SAVED.iter().enumerate() {
                    let gone = body.is_some_and(|facts| facts.unrestored.contains(*register))
                        || row.is_some_and(|row| row.unrestored & (1 << at) != 0);
                    if gone {
                        assert_eq!(fields.preserved[at].value, None);
                        let dataflow = [EBX, ESI, EDI, EBP][at];
                        assert!(summary.clobbers.0 & (1 << dataflow) != 0);
                        assert!(summary.preserved.iter().all(|&(reg, _)| reg != dataflow));
                    }
                    if fields.preserved[at].value == Some(Preservation::Measured) {
                        assert!(row.is_some_and(|row| row.kept & (1 << at) != 0));
                        assert!(!conflicts.has(Conflicts::TABLE_BODY));
                        assert!(!conflicts.has(Conflicts::BODY_RETURNS));
                    }
                }
                let expected = match (summary.stack, fields.stack.source) {
                    (StackDelta::Unknown, _) => HypothesisSet::EMPTY,
                    (_, EffectEvidence::RtlTable { .. }) => {
                        HypothesisSet::of(Hypothesis::RtlMeasured)
                    }
                    (_, EffectEvidence::BodyProven) => HypothesisSet::EMPTY,
                    (_, EffectEvidence::BodyUnderAbi) => {
                        HypothesisSet::of(Hypothesis::AbiBodyUnderAbi)
                    }
                    (_, EffectEvidence::DecoratedName(_) | EffectEvidence::AbiAssumed) => {
                        HypothesisSet::of(Hypothesis::AbiAssumed)
                    }
                    (stack, source) => panic!("{stack:?} from {source:?}"),
                };
                assert_eq!(summary.stack_hypotheses, expected);
                // a count the body proves is never set aside for the table or the name, and one
                // whose returns may find the stack elsewhere stands only by one of them
                if let Some(facts) = body
                    && let Some(proved) = facts.pops
                    && !conflicts.has(Conflicts::TABLE_BODY)
                {
                    let stands = match facts.stack {
                        ReturnStack::Conflict | ReturnStack::Elsewhere => false,
                        ReturnStack::Unknown => {
                            row.is_some_and(|row| row.pops.is_some())
                                || facts.stack_writes != StackWrites::Other
                                    && name == Some(StackKnowledge::Exact(proved / 4))
                        }
                        _ => true,
                    };
                    let expected = if stands {
                        pops(proved)
                    } else {
                        StackDelta::Unknown
                    };
                    assert_eq!(summary.stack, expected);
                }
                // a measure of the routine comes before a count under the convention
                if row.is_some_and(|row| row.pops.is_some())
                    && summary.stack != StackDelta::Unknown
                    && body.is_none_or(|facts| facts.stack != ReturnStack::Proven)
                {
                    assert!(matches!(
                        fields.stack.source,
                        EffectEvidence::RtlTable { .. }
                    ));
                }
                assert_eq!(
                    conflicts.has(Conflicts::BODY_STACK),
                    body.is_some_and(|facts| {
                        matches!(facts.stack, ReturnStack::Conflict | ReturnStack::Elsewhere)
                    })
                );
                // a body that contradicts a count never lets it through
                if let StackDelta::CalleePops(count) = summary.stack
                    && let Some(facts) = body
                {
                    assert!(!facts.pops_conflict);
                    assert!(facts.ret_pops.is_none_or(|ret| ret == count));
                }
                seen += 1;
            }
        }
    }
    assert!(seen > 2000);
}

// The join is an upper bound of both sides, commutative and idempotent.
#[test]
fn the_join_of_two_effects_states_nothing_either_side_does_not() {
    let (bodies, rows, names) = sources();
    let mut all = Vec::new();
    for body in bodies.iter().step_by(3) {
        for &row in rows.iter().step_by(7) {
            for &name in &names {
                all.push(combine(row, body.as_ref(), name).0);
            }
        }
    }
    for a in &all {
        assert_eq!(a.join(a), *a);
        for b in all.iter().step_by(5) {
            let joined = a.join(b);
            assert!(a.le(&joined) && b.le(&joined), "{a:?} {b:?}");
            if a.caller_frame.value && !b.caller_frame.value {
                assert!(joined.caller_frame.value && !a.le(b), "{a:?} {b:?}");
            }
            assert_eq!(joined, b.join(a));
        }
    }
}

// A body `ret N` that contradicts the name wins, and the conflict is counted.
#[test]
fn the_body_overrules_the_name_and_the_conflict_is_counted() {
    let (fields, conflicts) = combine(None, Some(&facts(Some(12))), Some(StackKnowledge::Exact(2)));
    assert_eq!(fields.stack.value, pops(12));
    assert_eq!(fields.stack.source, EffectEvidence::BodyProven);
    assert_eq!(fields.summary().stack_hypotheses, HypothesisSet::EMPTY);
    assert!(conflicts.has(Conflicts::NAME_BODY));

    // a count outside the range of the name is a conflict too
    let (fields, conflicts) = combine(
        None,
        Some(&facts(Some(16))),
        Some(StackKnowledge::Range { min: 1, max: 2 }),
    );
    assert_eq!(fields.stack.value, pops(16));
    assert!(conflicts.has(Conflicts::NAME_BODY));
    let (_, conflicts) = combine(
        None,
        Some(&facts(Some(8))),
        Some(StackKnowledge::Range { min: 1, max: 2 }),
    );
    assert_eq!(conflicts, Conflicts(0));

    // the name alone gives its count under the convention
    let (fields, _) = combine(None, None, Some(StackKnowledge::Exact(2)));
    assert_eq!(fields.stack.value, pops(8));
    assert_eq!(
        fields.summary().stack_hypotheses,
        HypothesisSet::of(Hypothesis::AbiAssumed)
    );
}

// A body with a tail proves no count, but its `ret` still contradicts another one.
#[test]
fn a_ret_of_a_body_with_tails_contradicts_the_name() {
    let tail = BodyFacts {
        returns: 1,
        pops: None,
        ret_pops: Some(8),
        tails: 1,
        ..BodyFacts::default()
    };
    let (fields, conflicts) = combine(None, Some(&tail), Some(StackKnowledge::Exact(1)));
    assert_eq!(fields.stack.value, StackDelta::Unknown);
    assert!(conflicts.has(Conflicts::NAME_BODY));
    let (fields, conflicts) = combine(None, Some(&tail), Some(StackKnowledge::Exact(2)));
    assert_eq!(fields.stack.value, pops(8));
    assert_eq!(
        fields.stack.source,
        EffectEvidence::DecoratedName(bpl_xref::abi::SigCompleteness::Complete)
    );
    assert_eq!(conflicts, Conflicts(0));
}

/// The count of a `ret` holds as far as the body shows ESP back where the call left it. The
/// calls of the body, and the runtime that enters its handlers, move it only by the convention.
#[test]
fn the_count_of_a_ret_rests_on_where_the_body_leaves_the_stack() {
    let (far, call) = (call(CALLEE + 7, CALLER), call(CALLEE + 3, CALLER));
    // push ebp; mov ebp, esp, and mov esp, ebp; pop ebp; ret 4
    let (frame, leave) = (&[0x55, 0x8b, 0xec][..], &[0x8b, 0xe5, 0x5d, 0xc2, 4, 0][..]);
    let ret = &[0xc2, 4, 0][..];
    let reserve = &[
        0xb8, 4, 0, 0, 0, 0x81, 0xc4, 0x04, 0xf0, 0xff, 0xff, 0x50, 0x48, 0x75, 0xf6,
    ][..];
    let proven = Some((EffectEvidence::BodyProven, HypothesisSet::EMPTY));
    let under_abi = Some((
        EffectEvidence::BodyUnderAbi,
        HypothesisSet::of(Hypothesis::AbiBodyUnderAbi),
    ));
    let assumed = Some((
        EffectEvidence::AbiAssumed,
        HypothesisSet::of(Hypothesis::AbiAssumed),
    ));
    // the call is at the fourth byte
    let cases: [(&str, Vec<u8>, ReturnStack, Option<_>); 34] = [
        ("ret", ret.to_vec(), ReturnStack::Proven, proven),
        (
            "push eax; pop ecx; ret",
            [&[0x50, 0x59], ret].concat(),
            ReturnStack::Proven,
            proven,
        ),
        (
            "sub esp, 8; lea esp, [esp+8]; ret",
            [&[0x83, 0xec, 8, 0x8d, 0x64, 0x24, 8], ret].concat(),
            ReturnStack::Proven,
            proven,
        ),
        (
            "a frame",
            [frame, &[0x51], leave].concat(),
            ReturnStack::Proven,
            proven,
        ),
        (
            "sub esp, eax in a frame",
            [frame, &[0x2b, 0xe0], leave].concat(),
            ReturnStack::Proven,
            proven,
        ),
        (
            "a call",
            [&[0x90; 3], &call[..], ret].concat(),
            ReturnStack::Assumed,
            assumed,
        ),
        (
            "push eax and a call",
            [&[0x90, 0x90, 0x50], &call[..], ret].concat(),
            ReturnStack::Assumed,
            assumed,
        ),
        (
            "push ebx, a call and pop ebx",
            [&[0x90, 0x90, 0x53], &call[..], &[0x5b], ret].concat(),
            ReturnStack::Assumed,
            assumed,
        ),
        (
            "a call in a frame",
            [frame, &call[..], leave].concat(),
            ReturnStack::UnderAbi,
            under_abi,
        ),
        (
            "a frame after a call",
            [&[0x90, 0x90, 0x90], &call[..], &[0x55, 0x8b, 0xec], leave].concat(),
            ReturnStack::Assumed,
            assumed,
        ),
        (
            "lea esp, [esp+8] after a call",
            [&[0x90; 3], &call[..], &[0x8d, 0x64, 0x24, 8], ret].concat(),
            ReturnStack::Assumed,
            assumed,
        ),
        (
            "a frame that a leave ends, after a call",
            [&[0x90; 3], &call[..], &[0x55, 0x8b, 0xec, 0xc9], ret].concat(),
            ReturnStack::Assumed,
            assumed,
        ),
        // the call, push ebp; mov ebp, eax; pop ebp
        (
            "a call and another value of EBP that ESP does not take",
            [&[0x90; 3], &call[..], &[0x55, 0x8b, 0xe8, 0x5d], ret].concat(),
            ReturnStack::Assumed,
            assumed,
        ),
        // test eax, eax; je +14, the frame with the call, then the short path
        (
            "a call in a frame on one path",
            [&[0x85, 0xc0, 0x74, 14], frame, &far[..], leave, ret].concat(),
            ReturnStack::UnderAbi,
            under_abi,
        ),
        // the call, push ebp; mov ebp, esp; lea esp, [ebp+0]; pop ebp
        (
            "lea esp, [ebp+0] after a call",
            [
                &[0x90; 3],
                &call[..],
                &[0x55, 0x8b, 0xec, 0x8d, 0x65, 0, 0x5d],
                ret,
            ]
            .concat(),
            ReturnStack::Assumed,
            assumed,
        ),
        // the call, push ebp; lea ebp, [esp]; mov esp, ebp; pop ebp
        (
            "a frame that lea ebp, [esp] sets, after a call",
            [
                &[0x90; 3],
                &call[..],
                &[0x55, 0x8d, 0x2c, 0x24, 0x8b, 0xe5, 0x5d],
                ret,
            ]
            .concat(),
            ReturnStack::Assumed,
            assumed,
        ),
        // out dx, al, whose accesses are not described
        (
            "an instruction that is not described",
            [&[0xee], ret].concat(),
            ReturnStack::Assumed,
            assumed,
        ),
        (
            "push eax; ret",
            [&[0x50], ret].concat(),
            ReturnStack::Elsewhere,
            None,
        ),
        (
            "pop ecx; ret",
            [&[0x59], ret].concat(),
            ReturnStack::Conflict,
            None,
        ),
        (
            "mov esp, [esp+4]; ret",
            [&[0x8b, 0x64, 0x24, 4], ret].concat(),
            ReturnStack::Conflict,
            None,
        ),
        // test eax, eax; je +1; push eax; pop ecx or not
        (
            "two places at a join",
            [&[0x85, 0xc0, 0x74, 1, 0x50], ret].concat(),
            ReturnStack::Conflict,
            None,
        ),
        (
            "a call and pop esp",
            [&[0x90; 3], &call[..], &[0x5c], ret].concat(),
            ReturnStack::Unknown,
            None,
        ),
        // mov [esp+4], esp; mov [eax], edx; mov esp, [esp+4], which holds unless the store is
        // to that argument
        (
            "a stack kept in an argument across a store",
            [&[0x89, 0x64, 0x24, 4, 0x89, 0x10, 0x8b, 0x64, 0x24, 4], ret].concat(),
            ReturnStack::Unknown,
            None,
        ),
        // mov eax, 4; add esp, -4092; push eax; dec eax; jne to the add, as a large frame is
        // reserved page by page, and one turn of the loop is not where it ends
        (
            "a frame reserved in a loop",
            [frame, reserve, leave].concat(),
            ReturnStack::Proven,
            proven,
        ),
        (
            "a block reserved in a loop and not given back",
            [reserve, ret].concat(),
            ReturnStack::Unknown,
            None,
        ),
        // push eax; dec ecx; jne to the push
        (
            "a loop of pushes",
            [&[0x50, 0x49, 0x75, 0xfc], ret].concat(),
            ReturnStack::Unknown,
            None,
        ),
        (
            "sub esp, eax; ret",
            [&[0x2b, 0xe0], ret].concat(),
            ReturnStack::Unknown,
            None,
        ),
        (
            "and esp, -16; ret",
            [&[0x83, 0xe4, 0xf0], ret].concat(),
            ReturnStack::Unknown,
            None,
        ),
        (
            "lea esp, [esp+edx*4]; ret",
            [&[0x8d, 0x24, 0x94], ret].concat(),
            ReturnStack::Unknown,
            None,
        ),
        (
            "a call and sub esp, eax",
            [&[0x90; 3], &call[..], &[0x2b, 0xe0], ret].concat(),
            ReturnStack::Unknown,
            None,
        ),
        (
            "a call and lea esp, [esp+edx*4]",
            [&[0x90; 3], &call[..], &[0x8d, 0x24, 0x94], ret].concat(),
            ReturnStack::Unknown,
            None,
        ),
        // push edx; push dword ptr [ecx]; ret 4
        (
            "a word from the memory over the return address",
            [&[0x52, 0xff, 0x31], ret].concat(),
            ReturnStack::Conflict,
            None,
        ),
        // the call, mov ebp, eax; mov esp, ebp
        (
            "a call and a stack from another value of EBP",
            [&[0x90; 3], &call[..], &[0x8b, 0xe8, 0x8b, 0xe5], ret].concat(),
            ReturnStack::Unknown,
            None,
        ),
        // pop ecx; mov edx, esp; sub esp, eax; push edx; push ecx; ret 4, as StackAlloc of the
        // Grids unit reserves a block for its caller
        (
            "a block for the caller",
            [&[0x59, 0x8b, 0xd4, 0x2b, 0xe0, 0x52, 0x51], ret].concat(),
            ReturnStack::Unknown,
            None,
        ),
    ];
    for (name, code, stack, expected) in cases {
        for signature in [None, Some("@Unit@Fn$qqrf")] {
            let mut pe = Pe::new();
            if let Some(signature) = signature {
                pe.export(signature, CALLEE);
            }
            let effect = one(&mut pe, CALLEE, &code);
            let BodyInfo::Facts(facts) = effect.body else {
                panic!("{name} {effect:?}");
            };
            assert_eq!((facts.pops, facts.stack), (Some(4), stack), "{name}");
            let conflict = effect.conflicts.has(Conflicts::BODY_STACK);
            let differs = matches!(stack, ReturnStack::Conflict | ReturnStack::Elsewhere);
            assert_eq!(conflict, differs, "{name}");
            let found = (effect.fields.stack.value != StackDelta::Unknown).then(|| {
                assert_eq!(effect.fields.stack.value, pops(4), "{name}");
                (
                    effect.fields.stack.source,
                    effect.summary().stack_hypotheses,
                )
            });
            // an exact name stands only beside a body that moves ESP by no value
            let named = signature.is_some()
                && stack == ReturnStack::Unknown
                && facts.stack_writes == StackWrites::Counted;
            let expected = if named {
                Some((
                    EffectEvidence::DecoratedName(SigCompleteness::Complete),
                    HypothesisSet::of(Hypothesis::AbiAssumed),
                ))
            } else {
                expected
            };
            assert_eq!(found, expected, "{name} {signature:?}");
        }
    }
}

/// A name tells the arguments of a routine. It stands beside a body that changes ESP by amounts
/// that its instructions tell, a number of times that is not known, and not beside one that
/// moves it by a value. The measured bytes of a row tell more than either.
#[test]
fn a_name_gives_no_count_to_a_body_that_moves_the_stack_by_a_value() {
    // TryFinallyExit removes the exception frame of its caller
    let row = rtl_table::row(b"@System@@TryFinallyExit$qqrv");
    assert_eq!(row.unwrap().pops, Some(12));
    let name = Some(StackKnowledge::Exact(3));
    for (stack_writes, count, expected) in [
        (StackWrites::Counted, Some(12), pops(12)),
        (StackWrites::Other, Some(12), StackDelta::Unknown),
        // a tail keeps the body from a count, and it still shows the move
        (StackWrites::Counted, None, pops(12)),
        (StackWrites::Other, None, StackDelta::Unknown),
    ] {
        let body = BodyFacts {
            pops: count,
            ret_pops: Some(12),
            tails: u32::from(count.is_none()),
            stack: ReturnStack::Unknown,
            stack_writes,
            ..BodyFacts::default()
        };
        let (fields, conflicts) = combine(None, Some(&body), name);
        assert_eq!(fields.stack.value, expected, "{body:?}");
        assert_eq!(conflicts, Conflicts(0));
        let (fields, _) = combine(row, Some(&body), name);
        assert_eq!(fields.stack.value, pops(12), "{body:?}");
    }
}

// Two proofs that disagree leave the field unknown and count the conflict.
#[test]
fn proofs_that_disagree_leave_the_stack_unknown() {
    let disagree = BodyFacts {
        returns: 2,
        pops_conflict: true,
        ..BodyFacts::default()
    };
    let row = rtl_table::row(b"@System@@TryFinallyExit$qqrv").unwrap();
    for (table, name) in [
        (None, None),
        (Some(row), None),
        (None, Some(StackKnowledge::Exact(0))),
    ] {
        let (fields, conflicts) = combine(table, Some(&disagree), name);
        assert_eq!(fields.stack.value, StackDelta::Unknown);
        assert!(conflicts.has(Conflicts::BODY_RETURNS));
    }
    let (fields, conflicts) = combine(Some(row), Some(&facts(Some(4))), None);
    assert_eq!(fields.stack.value, StackDelta::Unknown);
    assert!(conflicts.has(Conflicts::TABLE_BODY));
    // a body that is not the measured routine takes the measured preservation away too
    let kept = rtl_table::ROWS
        .iter()
        .find(|row| row.kept != 0 && row.pops.is_some())
        .unwrap();
    let other = facts(kept.pops.map(|pops| pops + 4));
    let (fields, conflicts) = combine(Some(kept), Some(&other), None);
    assert!(conflicts.has(Conflicts::TABLE_BODY));
    assert!(
        fields
            .preserved
            .iter()
            .all(|field| field.value == Some(Preservation::Assumed))
    );
    // the registers keep the hypothesis of the convention, and the unknown stack needs none
    let summary = fields.summary();
    assert!(
        summary
            .preserved
            .iter()
            .all(|&(_, kind)| kind == Preservation::Assumed)
    );
    assert_eq!(summary.preserved.len(), 4);
    assert_eq!(summary.stack_hypotheses, HypothesisSet::EMPTY);
    // and so does a body whose returns disagree
    let (fields, conflicts) = combine(Some(kept), Some(&disagree), None);
    assert!(conflicts.has(Conflicts::BODY_RETURNS));
    assert!(
        fields
            .preserved
            .iter()
            .all(|field| field.value == Some(Preservation::Assumed))
    );
    let (fields, _) = combine(Some(kept), Some(&facts(kept.pops)), None);
    assert!(
        fields
            .preserved
            .iter()
            .any(|field| field.value == Some(Preservation::Measured))
    );
    // the table overrules the name
    let (fields, conflicts) = combine(Some(row), None, Some(StackKnowledge::Exact(0)));
    assert_eq!(fields.stack.value, pops(12));
    assert_eq!(
        fields.summary().stack_hypotheses,
        HypothesisSet::of(Hypothesis::RtlMeasured)
    );
    assert!(conflicts.has(Conflicts::TABLE_NAME));
}

// A register the body writes with nothing that may restore it is destroyed, even when the table
// measured it kept.
#[test]
fn a_register_the_body_destroys_leaves_the_preserved_set() {
    let row = rtl_table::ROWS
        .iter()
        .find(|row| row.kept == 0b1111)
        .unwrap();
    let body = BodyFacts {
        unrestored: GprMask(X86_EBX),
        written: GprMask(X86_EBX),
        ..facts(row.pops)
    };
    let (fields, conflicts) = combine(Some(row), Some(&body), None);
    assert_eq!(fields.preserved[0].value, None);
    assert_eq!(fields.preserved[0].source, EffectEvidence::BodyProven);
    assert_eq!(fields.clobbers.source, EffectEvidence::BodyProven);
    for at in 1..4 {
        assert_eq!(fields.preserved[at].value, Some(Preservation::Measured));
    }
    assert!(conflicts.has(Conflicts::BODY_REGISTERS));
    let summary = fields.summary();
    assert!(summary.clobbers.0 & (1 << EBX) != 0);
    assert!(summary.preserved.iter().all(|&(reg, _)| reg != EBX));
}

// The rows are sorted, unique and consistent, and only matching bytes apply.
#[test]
fn the_rtl_table_is_sorted_and_applies_only_to_the_measured_bytes() {
    let rows = rtl_table::ROWS;
    assert!(!rows.is_empty());
    for pair in rows.windows(2) {
        assert!(pair[0].name < pair[1].name);
    }
    for row in rows {
        assert!(row.name.starts_with(b"@System@@"));
        assert!(row.span > 0);
        assert_ne!(row.digest, [0; 32]);
        assert_eq!(row.kept & row.unrestored, 0);
        assert!(row.kept < 16 && row.unrestored < 16);
        assert!(row.pops.is_none_or(|pops| pops % 4 == 0));
        assert!(std::ptr::eq(rtl_table::row(row.name).unwrap(), row));
    }
    assert!(rtl_table::row(b"@System@@NoSuchRoutine$qqrv").is_none());

    // the Delphi 2009 to 12 TryFinallyExit of the tests has the bytes of the row, so the bytes
    // alone do not tell the version
    let bytes = exception_images::SIGNATURES[7];
    let row = rtl_table::row(b"@System@@TryFinallyExit$qqrv").unwrap();
    assert_eq!(row.span as usize, bytes.len());
    assert_eq!(rtl_table::digest(bytes), row.digest);
    assert_eq!(row.pops, Some(12));
}

const EXIT: u32 = 0x1400;
const MARKERS: u32 = 0x1f00;

/// Exports of the Delphi 5 runtime (`rtl_table::DELPHI5_EXPORTS`), at one `ret`.
fn delphi5_exports(pe: &mut Pe) {
    pe.code(MARKERS, &[0xc3]);
    for name in [
        "@System@@VarAdd$qqrv",
        "@Sysutils@FreeAndNil$qqrpv",
        "@Sysutils@IncludeTrailingBackslash$qqrx17System@AnsiString",
    ] {
        pe.export(name, MARKERS);
    }
}

/// `data` with the time stamp of the Borland linker before Delphi 2006.
fn borland_stamp(mut data: Vec<u8>) -> Vec<u8> {
    data[0x88..0x8c].copy_from_slice(&rtl_table::BORLAND_STAMP.to_le_bytes());
    data
}

/// The effect of a call to `bytes` at `callee`, in an image that shows Delphi 5 built it.
fn one_delphi5(pe: &mut Pe, callee: u32, bytes: &[u8]) -> CallEffect {
    delphi5_exports(pe);
    pe.code(callee, bytes);
    caller(pe, &[callee]);
    let list = effects(&borland_stamp(pe.build()));
    assert_eq!(list.len(), 1);
    list[0]
}

// TryFinallyExit removes 12 bytes. The row applies only to its own bytes in an image of
// Delphi 5.
#[test]
fn try_finally_exit_removes_twelve_bytes_by_the_table() {
    let mut pe = Pe::new();
    pe.export("@System@@TryFinallyExit$qqrv", EXIT);
    let effect = one_delphi5(&mut pe, EXIT, exception_images::SIGNATURES[7]);
    assert!(matches!(effect.table, TableInfo::Applied(_)));
    assert_eq!(effect.fields.stack.value, pops(12));
    assert_eq!(effect.conflicts, Conflicts(0));
    assert_ne!(effect.summary().flow, CallFlow::Returns);

    // one byte off, the row does not apply and only the body may speak
    let mut bytes = exception_images::SIGNATURES[7].to_vec();
    bytes[1] = 0xc0; // xor eax, eax
    let mut pe = Pe::new();
    pe.export("@System@@TryFinallyExit$qqrv", EXIT);
    let effect = one_delphi5(&mut pe, EXIT, &bytes);
    assert!(matches!(effect.table, TableInfo::Unverified(_)));
    assert_ne!(
        effect.fields.stack.source,
        EffectEvidence::RtlTable {
            measured: true,
            independent: false
        }
    );
}

// An RTL name over bytes of another routine gets nothing from the table, and the body that
// contradicts the name wins.
#[test]
fn an_rtl_name_over_other_bytes_takes_the_body() {
    let mut pe = Pe::new();
    pe.export("@System@@TryFinallyExit$qqrv", EXIT);
    let effect = one_delphi5(&mut pe, EXIT, &[0xc2, 0x04, 0x00]);
    assert!(matches!(effect.table, TableInfo::Unverified(_)));
    assert_eq!(effect.fields.stack.value, pops(4));
    assert_eq!(effect.fields.stack.source, EffectEvidence::BodyProven);
}

// The row needs the name, the measured bytes and an image that shows Delphi 5 built it. The
// bytes of TryFinallyExit are also those of Delphi 2009 to 12, so without the evidence of the
// version they take nothing from the table.
#[test]
fn the_table_applies_only_with_the_evidence_of_delphi_5() {
    let name = "@System@@TryFinallyExit$qqrv";
    let bytes = exception_images::SIGNATURES[7];
    let measured = |effect: &CallEffect| {
        effect.fields.stack.source
            == EffectEvidence::RtlTable {
                measured: true,
                independent: false,
            }
    };
    // all three conditions
    let mut pe = Pe::new();
    pe.export(name, EXIT);
    let effect = one_delphi5(&mut pe, EXIT, bytes);
    assert!(matches!(effect.table, TableInfo::Applied(_)));
    assert!(measured(&effect));

    // no evidence of the version at all
    let mut pe = Pe::new();
    pe.export(name, EXIT);
    let effect = one(&mut pe, EXIT, bytes);
    assert!(matches!(effect.table, TableInfo::OtherVersion(_)));
    assert!(!measured(&effect));

    // each piece of the evidence missing
    let images: [(bool, &[&str]); 3] = [
        (
            false,
            &[
                "@System@@VarAdd$qqrv",
                "@Sysutils@FreeAndNil$qqrpv",
                "@Sysutils@IncludeTrailingBackslash$qqrv",
            ],
        ),
        (true, &[]),
        (
            true,
            &["@System@@VarAdd$qqrv", "@Sysutils@FreeAndNil$qqrpv"],
        ),
    ];
    for (stamp, exports) in images {
        let mut pe = Pe::new();
        pe.export(name, EXIT);
        pe.code(MARKERS, &[0xc3]);
        for export in exports {
            pe.export(export, MARKERS);
        }
        pe.code(EXIT, bytes);
        caller(&mut pe, &[EXIT]);
        let data = pe.build();
        let list = effects(&if stamp { borland_stamp(data) } else { data });
        assert!(
            matches!(list[0].table, TableInfo::OtherVersion(_)),
            "{stamp} {exports:?}"
        );
        assert!(!measured(&list[0]));
    }

    // all the evidence of Delphi 5 and one export of a later runtime, for each prefix
    for prefix in rtl_table::LATER_EXPORTS {
        let prefix = String::from_utf8_lossy(prefix);
        let later = match prefix.strip_suffix('$') {
            Some(_) => format!("{prefix}qqrv"),
            None => format!("{prefix}Later$qqrv"),
        };
        let mut pe = Pe::new();
        pe.export(name, EXIT);
        pe.export(&later, MARKERS);
        delphi5_exports(&mut pe);
        pe.code(EXIT, bytes);
        caller(&mut pe, &[EXIT]);
        let list = effects(&borland_stamp(pe.build()));
        assert!(
            matches!(list[0].table, TableInfo::OtherVersion(_)),
            "{later}"
        );
        assert!(!measured(&list[0]));
        assert!(
            list[0]
                .fields
                .preserved
                .iter()
                .all(|field| field.value != Some(Preservation::Measured))
        );
    }
}

// A cache keeps to the image it was first prepared for, so the evidence of the version of one
// image never serves another.
#[test]
fn an_effect_cache_refuses_another_image() {
    let name = "@System@@TryFinallyExit$qqrv";
    let bytes = exception_images::SIGNATURES[7];
    let build = |delphi5: bool| {
        let mut pe = Pe::new();
        pe.export(name, EXIT);
        if delphi5 {
            delphi5_exports(&mut pe);
        }
        pe.code(EXIT, bytes);
        caller(&mut pe, &[EXIT]);
        let data = pe.build();
        if delphi5 { borland_stamp(data) } else { data }
    };
    let (first, second) = (build(true), build(false));
    let mut budget = Budget::default();
    let mut parts = Vec::new();
    for data in [&first, &second] {
        let image = PeView::parse(data, &mut budget).unwrap();
        let exports = ExportTable::parse(&image, &mut budget).unwrap();
        let imports = ImportTable::parse(&image, &mut budget).unwrap();
        let classes = ClassIndex::discover(&image, &mut budget).unwrap();
        let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
        parts.push((image, imports, index, exports));
    }
    let mut calls = Vec::new();
    let mut caller_flows = Vec::new();
    for (image, imports, index, _) in &parts {
        let session = CfgLimits::for_budget(&budget, u64::from(image.image_size()));
        let mut cfg = CfgBudget::new(&mut budget, session);
        let flow = cfg
            .build_flow(
                image,
                index,
                imports,
                va(CALLER),
                FlowOptions::LOCATE,
                BuildKind::InitialDecode,
            )
            .unwrap();
        calls.push(flow.calls.clone());
        caller_flows.push(flow);
    }
    let mut parent = Budget::default();
    let session = CfgLimits::for_budget(&parent, u64::from(parts[0].0.image_size()));
    let mut cfg = CfgBudget::new(&mut parent, session);
    let mut flows = FlowCache::new();
    let mut cache = EffectCache::new();
    assert_eq!(cache.image(), None);
    let (image, imports, index, exports) = &parts[0];
    // the parts of two images together are refused before the cache takes either
    let (other_index, other_exports) = (&parts[1].2, &parts[1].3);
    for (index, exports) in [(other_index, exports), (index, other_exports)] {
        assert!(matches!(
            cache.prepare(
                image, index, exports, imports, &mut flows, &mut cfg, &calls[0]
            ),
            Err(CfgError::ImageMismatch)
        ));
    }
    cache
        .prepare(
            image, index, exports, imports, &mut flows, &mut cfg, &calls[0],
        )
        .unwrap();
    assert_eq!(cache.image(), Some(image.id()));
    assert_ne!(cache.image(), Some(parts[1].0.id()));
    let applied = cache.effect_of(&caller_flows[0], &calls[0][0]).unwrap();
    assert!(matches!(applied.table, TableInfo::Applied(_)));
    assert!(cache.version().is_some_and(|version| version.delphi5()));
    let stats = cache.stats();
    // the other image, whose bytes are the same but which shows no Delphi 5, is refused
    let (image, imports, index, exports) = &parts[1];
    assert!(matches!(
        cache.prepare(
            image, index, exports, imports, &mut flows, &mut cfg, &calls[1]
        ),
        Err(CfgError::ImageMismatch)
    ));
    assert_eq!(cache.stats(), stats);
    assert_eq!(cache.image(), Some(parts[0].0.id()));
    assert_eq!(
        cache.effect_of(&caller_flows[0], &calls[0][0]).unwrap(),
        applied
    );
    // the flow of the other image, whose call has the same RVAs, takes nothing from the cache
    assert!(matches!(
        cache.effect_of(&caller_flows[1], &calls[1][0]),
        Err(CfgError::ImageMismatch)
    ));
    // a cache of its own reads its own evidence
    let mut own = EffectCache::new();
    own.prepare(
        image, index, exports, imports, &mut flows, &mut cfg, &calls[1],
    )
    .unwrap();
    assert!(matches!(
        own.effect_of(&caller_flows[1], &calls[1][0]).unwrap().table,
        TableInfo::OtherVersion(_)
    ));
}

// The evidence needs every piece.
#[test]
fn the_evidence_of_delphi_5_needs_every_piece() {
    let all = (1u8 << rtl_table::DELPHI5_EXPORTS.len()) - 1;
    let full = rtl_table::VersionEvidence {
        borland_stamp: true,
        delphi5_exports: all,
        later_exports: 0,
    };
    assert!(full.delphi5());
    for evidence in [
        rtl_table::VersionEvidence {
            borland_stamp: false,
            ..full
        },
        rtl_table::VersionEvidence {
            delphi5_exports: all >> 1,
            ..full
        },
        rtl_table::VersionEvidence {
            later_exports: 1,
            ..full
        },
        rtl_table::VersionEvidence::default(),
    ] {
        assert!(!evidence.delphi5(), "{evidence:?}");
    }
}

const CALLEE: u32 = 0x1200;

// A `ret 12` of the body against a name that says two dwords (a Double on the stack).
#[test]
fn a_local_callee_with_a_contradicting_name_takes_the_body() {
    let mut pe = Pe::new();
    pe.export("@Unit@Fn$qqrd", CALLEE);
    let effect = one(&mut pe, CALLEE, &[0xc2, 0x0c, 0x00]);
    assert!(matches!(
        effect.name,
        NameInfo::Signature {
            stack: StackKnowledge::Exact(2),
            ..
        }
    ));
    assert_eq!(effect.fields.stack.value, pops(12));
    assert_eq!(effect.fields.stack.source, EffectEvidence::BodyProven);
    assert!(effect.conflicts.has(Conflicts::NAME_BODY));
}

#[test]
fn a_known_ret_gives_its_count_and_a_missing_body_gives_none() {
    let mut pe = Pe::new();
    let effect = one(&mut pe, CALLEE, &[0x55, 0x8b, 0xec, 0x5d, 0xc2, 0x08, 0x00]);
    assert_eq!(effect.fields.stack.value, pops(8));
    // push ebp; mov ebp, esp; pop ebp gives EBP back on the only path
    assert_eq!(
        effect.fields.preserved[3].value,
        Some(Preservation::BodyProven)
    );
    assert!(matches!(effect.body, BodyInfo::Facts(_)));

    // the indirect jump through a register ends the body in a way the reader cannot follow
    let mut pe = Pe::new();
    let effect = one(&mut pe, CALLEE, &[0xff, 0xe0]);
    assert_eq!(effect.fields.stack.value, StackDelta::Unknown);
    assert_eq!(effect.fields.flow.value, CallFlow::MayNotReturn);
}

// A missing `ret` does not prove that the call does not return, unless every path is accounted.
#[test]
fn only_a_body_whose_paths_all_end_without_returning_is_no_return() {
    // `jmp $`, every path stays in the body
    let mut pe = Pe::new();
    let effect = one(&mut pe, CALLEE, &[0xeb, 0xfe]);
    assert_eq!(effect.fields.flow.value, CallFlow::NoReturn);
    assert_eq!(effect.fields.flow.source, EffectEvidence::BodyProven);
    assert_eq!(effect.summary().stack_hypotheses, HypothesisSet::EMPTY);

    // `call eax` then `jmp $`, the unresolved call may leave by other means
    let mut pe = Pe::new();
    let effect = one(&mut pe, CALLEE, &[0xff, 0xd0, 0xeb, 0xfe]);
    assert_eq!(effect.fields.flow.value, CallFlow::MayNotReturn);

    // a jump to another function, whose return is not read
    let mut pe = Pe::new();
    pe.export("@Unit@Other$qqrv", 0x1300);
    pe.code(0x1300, &[0xc3]);
    let mut bytes = vec![0xe9];
    bytes.extend_from_slice(
        &(va(0x1300).0 as u32)
            .wrapping_sub(va(CALLEE + 5).0 as u32)
            .to_le_bytes(),
    );
    let effect = one(&mut pe, CALLEE, &bytes);
    assert_eq!(effect.fields.flow.value, CallFlow::MayNotReturn);
    assert_eq!(effect.fields.stack.value, StackDelta::Unknown);
}

// A body that writes EBX from a register and never restores it destroys EBX.
#[test]
fn a_body_that_writes_ebx_without_restoring_it_destroys_it() {
    let mut pe = Pe::new();
    let effect = one(&mut pe, CALLEE, &[0x8b, 0xd8, 0xc3]); // mov ebx, eax; ret
    assert_eq!(effect.fields.preserved[0].value, None);
    assert!(effect.summary().clobbers.0 & (1 << EBX) != 0);
    assert!(effect.conflicts.has(Conflicts::BODY_REGISTERS));

    // a load or a `pop` restores nothing the body did not read first
    for bytes in [&[0x8b, 0x58, 0x04, 0xc3][..], &[0x5b, 0xc3]] {
        let mut pe = Pe::new();
        let effect = one(&mut pe, CALLEE, bytes);
        assert_eq!(effect.fields.preserved[0].value, None, "{bytes:x?}");
        assert!(effect.conflicts.has(Conflicts::BODY_REGISTERS));
    }

    // push ebx; mov ebx, eax; pop ebx; ret gives EBX back, which the dataflow proves
    let mut pe = Pe::new();
    let effect = one(&mut pe, CALLEE, &[0x53, 0x8b, 0xd8, 0x5b, 0xc3]);
    assert_eq!(
        effect.fields.preserved[0].value,
        Some(Preservation::BodyProven)
    );
    assert_eq!(effect.conflicts, Conflicts(0));

    // add ebx, [eax]; ret reads EBX and loads from memory in one instruction. That is no proof
    // of a restore, but without stack positions it is not one of destruction either, so EBX
    // stays under the convention with its hypothesis, and never `BodyProven`.
    let mut pe = Pe::new();
    let effect = one(&mut pe, CALLEE, &[0x03, 0x18, 0xc3]);
    assert_eq!(
        effect.fields.preserved[0].value,
        Some(Preservation::Assumed)
    );
    assert_eq!(
        effect.fields.preserved[0].source,
        EffectEvidence::AbiAssumed
    );
    assert_eq!(effect.conflicts, Conflicts(0));
    let summary = effect.summary();
    assert!(summary.clobbers.0 & (1 << EBX) == 0);
    assert!(summary.preserved.contains(&(EBX, Preservation::Assumed)));
}

// A routine that calls itself is read at depth 1 and its `ret` stands.
#[test]
fn a_recursive_callee_is_read_once() {
    let mut pe = Pe::new();
    let mut bytes = call(CALLEE, CALLEE);
    bytes.extend_from_slice(&[0xc2, 0x04, 0x00]);
    let effect = one(&mut pe, CALLEE, &bytes);
    assert_eq!(effect.fields.stack.value, pops(4));
}

// Calls through a thunk of an import, through the slot itself, and through a register.
#[test]
fn imports_take_their_name_and_indirect_calls_the_default() {
    let thunk = 0x1300;
    let mut pe = Pe::new();
    pe.import = Some(("@Unit@Fn$qqrd".to_owned(), SLOT));
    let mut jump = vec![0xff, 0x25];
    jump.extend_from_slice(&(va(SLOT).0 as u32).to_le_bytes());
    pe.code(thunk, &jump);
    pe.code(CALLER, &call(CALLER, thunk));
    let mut direct = vec![0xff, 0x15];
    direct.extend_from_slice(&(va(SLOT).0 as u32).to_le_bytes());
    pe.code(CALLER + 5, &direct);
    pe.code(CALLER + 11, &[0xff, 0xd0, 0xc3]); // call eax; ret
    let list = effects(&pe.build());
    assert_eq!(list.len(), 3);
    assert!(matches!(list[0].body, BodyInfo::Thunk));
    assert!(matches!(list[0].target, Target::Local(rva) if rva == thunk));
    assert!(matches!(list[1].target, Target::Import(slot) if slot == SLOT));
    for effect in &list[..2] {
        assert_eq!(effect.fields.stack.value, pops(8));
        assert_eq!(
            effect.summary().stack_hypotheses,
            HypothesisSet::of(Hypothesis::AbiAssumed)
        );
        assert_eq!(effect.fields.flow.value, CallFlow::MayNotReturn);
    }
    assert!(matches!(list[2].target, Target::Unresolved(_)));
    assert_eq!(list[2].fields, Fields::CONSERVATIVE);
}

// An import whose name has a row gets nothing from it, since its bytes are not in the image.
#[test]
fn an_imported_rtl_routine_does_not_take_the_table() {
    // even an importer that shows Delphi 5 built it
    let mut pe = Pe::new();
    delphi5_exports(&mut pe);
    pe.import = Some(("@System@@TryFinallyExit$qqrv".to_owned(), SLOT));
    let mut direct = vec![0xff, 0x15];
    direct.extend_from_slice(&(va(SLOT).0 as u32).to_le_bytes());
    pe.code(CALLER, &direct);
    pe.code(CALLER + 6, &[0xc3]);
    let list = effects(&borland_stamp(pe.build()));
    assert!(matches!(list[0].table, TableInfo::Unverified(_)));
    assert_eq!(list[0].fields.stack.value, StackDelta::Unknown);
}

/// Callees for the quotas, each with a name and a body.
fn many() -> Vec<u8> {
    let mut pe = Pe::new();
    let mut targets = Vec::new();
    for at in 0..12u32 {
        let rva = 0x1200 + at * 0x20;
        pe.export(&format!("@Unit@F{at}$qqri"), rva);
        pe.code(rva, &[0x55, 0x8b, 0xec, 0x53, 0x5b, 0x5d, 0xc3]);
        targets.push(rva);
    }
    caller(&mut pe, &targets);
    pe.build()
}

// Under any quota, each effect is the one of a generous budget or the default with the quota as
// its cause. A quota is never read as a fact or as an absence.
#[test]
fn an_exhausted_quota_leaves_the_default_with_its_cause() {
    let data = many();
    let (full, refused) = effects_with(&data, generous());
    assert_eq!(refused, None);
    assert!(
        full.iter()
            .all(|effect| effect.fields.stack.source == EffectEvidence::BodyProven)
    );
    let (mut stopped, mut per_flow) = (0, 0);
    let base = CfgLimits {
        session_work: 1 << 30,
        flow_work: 1 << 30,
        cache_live_bytes: 1 << 24,
        temp_live_bytes: 1 << 24,
        total_live_bytes: 1 << 26,
        single_flow_bytes: 1 << 24,
        redecode_work: 1 << 30,
    };
    let mut cases = Vec::new();
    for work in [1u64, 10, 100, 1_000, 5_000, 20_000] {
        cases.push((
            Limits {
                work,
                ..generous().0
            },
            Some(base),
        ));
        cases.push((
            generous().0,
            Some(CfgLimits {
                session_work: work * 10,
                ..base
            }),
        ));
        cases.push((
            generous().0,
            Some(CfgLimits {
                redecode_work: work * 10,
                ..base
            }),
        ));
        cases.push((
            generous().0,
            Some(CfgLimits {
                flow_work: work,
                ..base
            }),
        ));
    }
    for memory in [1u64, 64, 512, 4096] {
        cases.push((
            Limits {
                memory_bytes: memory,
                ..generous().0
            },
            Some(base),
        ));
    }
    for limits in cases {
        let (list, refused) = effects_with(&data, limits);
        for (effect, expected) in list.iter().zip(&full) {
            if effect.refused.is_some() {
                assert_eq!(effect.refused, refused);
                assert_eq!(effect.fields, Fields::CONSERVATIVE);
                assert_eq!(effect.summary(), ConservativeEffects::SUMMARY);
                stopped += 1;
            } else if effect != expected {
                // a quota of one flow refuses that body only, which gives the default and keeps
                // its name as what it said
                let BodyInfo::Refused(BodyRefusal::Exhausted(cause)) = effect.body else {
                    panic!("{effect:?}");
                };
                assert_eq!(effect.refusal(), Some(cause));
                assert_eq!(effect.fields, Fields::CONSERVATIVE);
                assert_eq!(effect.summary(), ConservativeEffects::SUMMARY);
                assert_eq!(effect.name, expected.name);
                per_flow += 1;
            }
        }
    }
    assert!(stopped > 0);
    assert!(per_flow > 0);
}

// The cache answers the dataflow with the default for a call it did not prepare, and a cache
// that serves no image yet gives nothing.
#[test]
fn the_cache_gives_the_default_for_an_unprepared_call() {
    let mut pe = Pe::new();
    pe.export("@Unit@Fn$qqrd", CALLEE);
    pe.code(CALLEE, &[0xc2, 0x08, 0x00]);
    caller(&mut pe, &[CALLEE]);
    let data = pe.build();
    let mut budget = Budget::default();
    let image = PeView::parse(&data, &mut budget).unwrap();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let classes = ClassIndex::discover(&image, &mut budget).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    let session = CfgLimits::for_budget(&budget, u64::from(image.image_size()));
    let mut cfg = CfgBudget::new(&mut budget, session);
    let mut flows = FlowCache::new();
    let flow = flows
        .get(
            &image,
            &index,
            &imports,
            va(CALLER),
            FlowOptions::LOCATE,
            &mut cfg,
        )
        .unwrap();
    let options = DataflowOptions {
        diagnostics: false,
        order: VisitOrder::ReversePostorder,
    };
    let mut cache = EffectCache::new();
    assert!(matches!(
        cache.effect_of(flow, &flow.calls[0]),
        Err(CfgError::ImageMismatch)
    ));
    assert!(matches!(
        cache.analyse(&mut cfg, &image, flow, options),
        Err(CfgError::ImageMismatch)
    ));
    let mut prepare_flows = FlowCache::new();
    cache
        .prepare(
            &image,
            &index,
            &exports,
            &imports,
            &mut prepare_flows,
            &mut cfg,
            &[],
        )
        .unwrap();
    let effect = cache.effect_of(flow, &flow.calls[0]).unwrap();
    assert_eq!(effect.fields, Fields::CONSERVATIVE);
    assert_eq!(effect.summary(), ConservativeEffects::SUMMARY);
    // a call that is not one of the flow is refused
    let other = bpl_xref::cfg::CallRef {
        site_rva: CALLER + 1,
        ..flow.calls[0]
    };
    assert!(cache.effect_of(flow, &other).is_err());
    let with_cache = cache.analyse(&mut cfg, &image, flow, options).unwrap();
    let default = dataflow::analyse(&mut cfg, &image, flow, &ConservativeEffects, options).unwrap();
    let (Some(with_cache), Some(default)) = (with_cache.facts(), default.facts()) else {
        panic!("not exact");
    };
    for at in [CALLER, CALLER + 5] {
        let a = with_cache
            .state_before(&mut cfg, &image, flow, va(at))
            .unwrap();
        let b = default
            .state_before(&mut cfg, &image, flow, va(at))
            .unwrap();
        assert_eq!(a, b);
    }
}

// The count the body of a callee removes settles the reading of Self of its name.
#[test]
fn the_body_settles_the_reading_of_self() {
    let name = b"@Unit@TFoo@Bar$qqrp17System@TMetaClassiid";
    for (ret, kind, source) in [
        (16u8, SelfKind::Instance, EffectEvidence::BodyProven),
        (8, SelfKind::MetaclassFirstParam, EffectEvidence::BodyProven),
        (
            12,
            SelfKind::Ambiguous,
            EffectEvidence::DecoratedName(bpl_xref::abi::SigCompleteness::Complete),
        ),
    ] {
        let mut pe = Pe::new();
        pe.export(std::str::from_utf8(name).unwrap(), CALLEE);
        let effect = one(&mut pe, CALLEE, &[0xc2, ret, 0x00]);
        let settled = effect.self_kind.unwrap();
        assert_eq!((settled.value, settled.source), (kind, source));
    }
    // the reading rests on what the count does, and a body that gives none settles nothing
    let call = call(CALLEE + 3, CALLER);
    let ambiguous = EffectEvidence::DecoratedName(SigCompleteness::Complete);
    for (before, kind, source) in [
        (
            [&[0x90; 3], &call[..]].concat(),
            SelfKind::Instance,
            EffectEvidence::AbiAssumed,
        ),
        // sub esp, eax
        (vec![0x2b, 0xe0], SelfKind::Ambiguous, ambiguous),
        // push eax
        (vec![0x50], SelfKind::Ambiguous, ambiguous),
    ] {
        let mut pe = Pe::new();
        pe.export(std::str::from_utf8(name).unwrap(), CALLEE);
        let effect = one(&mut pe, CALLEE, &[&before[..], &[0xc2, 16, 0]].concat());
        let settled = effect.self_kind.unwrap();
        assert_eq!((settled.value, settled.source), (kind, source));
    }
}

/// The dataflow of the caller with the effects of `abi` or the default, and ESP before `at`.
fn esp_at_return(data: &[u8], abi: bool, at: u32) -> (Kind, HypothesisSet, bool) {
    let mut budget = Budget::default();
    let image = PeView::parse(data, &mut budget).unwrap();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let classes = ClassIndex::discover(&image, &mut budget).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    let session = CfgLimits::for_budget(&budget, u64::from(image.image_size()));
    let mut cfg = CfgBudget::new(&mut budget, session);
    let mut flows = FlowCache::new();
    let flow = flows
        .get(
            &image,
            &index,
            &imports,
            va(CALLER),
            FlowOptions::LOCATE,
            &mut cfg,
        )
        .unwrap();
    let mut cache = EffectCache::new();
    let mut prepare_flows = FlowCache::new();
    cache
        .prepare(
            &image,
            &index,
            &exports,
            &imports,
            &mut prepare_flows,
            &mut cfg,
            &flow.calls,
        )
        .unwrap();
    let options = DataflowOptions {
        diagnostics: false,
        order: VisitOrder::ReversePostorder,
    };
    let result = if abi {
        cache.analyse(&mut cfg, &image, flow, options)
    } else {
        dataflow::analyse(&mut cfg, &image, flow, &ConservativeEffects, options)
    }
    .unwrap();
    let DataflowResult::Exact(solution) = &result else {
        panic!("{result:?}");
    };
    let view = solution
        .state_before(&mut cfg, &image, flow, va(at))
        .unwrap();
    (
        view.kind(ESP),
        view.reg(ESP).hypotheses(),
        view.reach_hypotheses().contains(Hypothesis::Returns),
    )
}

// With the effects of `abi`, ESP after a call with a known count is known, with the hypothesis
// of its source, and the reach of the next instruction still depends on the call returning.
#[test]
fn the_dataflow_knows_esp_after_a_call_with_a_known_count() {
    let mut pe = Pe::new();
    pe.export("@Unit@Fn$qqrd", CALLEE);
    pe.code(CALLEE, &[0xc2, 0x08, 0x00]);
    pe.code(CALLER, &[0x6a, 0x01, 0x6a, 0x02]);
    pe.code(CALLER + 4, &call(CALLER + 4, CALLEE));
    pe.code(CALLER + 9, &[0xc3]);
    let data = pe.build();
    let (kind, hypotheses, returns) = esp_at_return(&data, true, CALLER + 9);
    assert_eq!(kind, Kind::Entry { reg: ESP, delta: 0 });
    assert!(!hypotheses.contains(Hypothesis::AbiAssumed));
    assert!(returns);
    let (kind, _, returns) = esp_at_return(&data, false, CALLER + 9);
    assert!(!matches!(kind, Kind::Entry { .. }));
    assert!(returns);

    // from the name, the count carries `AbiAssumed`
    let mut pe = Pe::new();
    pe.import = Some(("@Unit@Fn$qqrd".to_owned(), SLOT));
    pe.code(CALLER, &[0x6a, 0x01, 0x6a, 0x02, 0xff, 0x15]);
    pe.code(CALLER + 6, &(va(SLOT).0 as u32).to_le_bytes());
    pe.code(CALLER + 10, &[0xc3]);
    let (kind, hypotheses, _) = esp_at_return(&pe.build(), true, CALLER + 10);
    assert_eq!(kind, Kind::Entry { reg: ESP, delta: 0 });
    assert!(hypotheses.contains(Hypothesis::AbiAssumed));
}

// A body whose only exit is a call the CFG cuts is `NoReturn`, and one path to a `ret` is enough
// to lose it.
#[test]
fn a_body_that_ends_in_raise_except_does_not_return() {
    let mut raise = vec![0xff, 0x15];
    raise.extend_from_slice(&(va(SLOT).0 as u32).to_le_bytes());
    // call [RaiseExcept]; ret 8 (unreachable)
    let mut pe = Pe::new();
    pe.import = Some(("@System@@RaiseExcept$qqrv".to_owned(), SLOT));
    let mut bytes = raise.clone();
    bytes.extend_from_slice(&[0xc2, 0x08, 0x00]);
    let effect = one(&mut pe, CALLEE, &bytes);
    let BodyInfo::Facts(facts) = effect.body else {
        panic!("{effect:?}");
    };
    assert_eq!((facts.noreturn_calls, facts.returns), (1, 0));
    assert_eq!(effect.fields.flow.value, CallFlow::NoReturn);
    assert_eq!(effect.fields.flow.source, EffectEvidence::BodyProven);
    assert_eq!(effect.fields.stack.value, StackDelta::Unknown);

    // test eax, eax; jz over the call to a ret
    let mut pe = Pe::new();
    pe.import = Some(("@System@@RaiseExcept$qqrv".to_owned(), SLOT));
    let mut bytes = vec![0x85, 0xc0, 0x74, 0x06];
    bytes.extend_from_slice(&raise);
    bytes.push(0xc3);
    let effect = one(&mut pe, CALLEE, &bytes);
    assert_eq!(effect.fields.flow.value, CallFlow::MayNotReturn);
    assert_eq!(effect.fields.stack.value, pops(0));
}

// The flow of a body with a far return is not exact, so the body proves nothing, and what runs in
// the other code segment may link a frame. The name still gives its count under the convention.
#[test]
fn a_far_return_leaves_the_body_unread() {
    let refused = BodyInfo::Refused(BodyRefusal::NotExact(DegradeCause::FarBranch));
    // test eax, eax; jz over a ret 8 to a retf 4
    let both = [0x85, 0xc0, 0x74, 0x03, 0xc2, 0x08, 0x00, 0xca, 0x04, 0x00];
    for (code, name, stack) in [
        (&both[..], Some("@Unit@Fn$qqrd"), pops(8)),
        (&both, None, StackDelta::Unknown),
        (&both[7..], None, StackDelta::Unknown),
    ] {
        let mut pe = Pe::new();
        if let Some(name) = name {
            pe.export(name, CALLEE);
        }
        let effect = one(&mut pe, CALLEE, code);
        assert_eq!(effect.body, refused);
        assert!(effect.links_frame);
        assert_eq!(effect.fields.flow.value, CallFlow::MayNotReturn);
        assert_eq!(effect.fields.stack.value, stack);
        let expected = name.map(|_| Hypothesis::AbiAssumed);
        assert_eq!(
            effect.summary().stack_hypotheses,
            expected.map_or(HypothesisSet::EMPTY, HypothesisSet::of)
        );
    }
}

// The terminal `ret` of a finally body returns to the continuation, not to the caller.
#[test]
fn the_ret_of_a_finally_body_is_not_a_return_of_the_callee() {
    use exception_images::{Code, Mode, Terminal, finally, image};
    let callee = 0x1200;
    let mut code = Code::new(Mode::Signature);
    // push ebp; mov ebp, esp; try nop finally nop end; pop ebp; ret 4
    let pc = code.at(callee, &[0x55, 0x8b, 0xec]);
    let layout = finally(&mut code, pc, Terminal::Ret, |code, pc| {
        code.at(pc, &[0x90])
    });
    code.at(layout.cont, &[0x5d, 0xc2, 0x04, 0x00]);
    code.call(CALLER, callee);
    code.at(CALLER + 5, &[0xc3]);
    let list = effects(&image(&code, None));
    let BodyInfo::Facts(facts) = list[0].body else {
        panic!("{:?}", list[0]);
    };
    assert_eq!((facts.returns, facts.pops), (1, Some(4)));
    // the runtime that enters the handler gives ESP back by the convention
    assert_eq!(facts.stack, ReturnStack::Assumed);
    assert_eq!(list[0].fields.stack.value, pops(4));
    assert_eq!(list[0].fields.flow.value, CallFlow::MayNotReturn);
}

// Names that give no count, through the cache.
#[test]
fn a_truncated_or_malformed_name_gives_no_count() {
    // a named type long enough that the name stops at 253 bytes in the middle of it
    let long = format!("@Unit@Fn$qqrp250System@T{}", "x".repeat(250))[..253].to_owned();
    for (name, completeness) in [
        (long.as_str(), SigCompleteness::Truncated),
        ("@Unit@Fn$qqrQ", SigCompleteness::Malformed),
    ] {
        let mut pe = Pe::new();
        pe.import = Some((name.to_owned(), SLOT));
        let mut direct = vec![0xff, 0x15];
        direct.extend_from_slice(&(va(SLOT).0 as u32).to_le_bytes());
        pe.code(CALLER, &direct);
        pe.code(CALLER + 6, &[0xc3]);
        let list = effects(&pe.build());
        assert!(
            matches!(list[0].name, NameInfo::Signature { completeness: c, .. } if c == completeness),
            "{:?}",
            list[0].name
        );
        assert_eq!(list[0].fields, Fields::CONSERVATIVE);

        // the same name exported at a local callee whose body proves no count
        let mut pe = Pe::new();
        pe.export(name, CALLEE);
        let effect = one(
            &mut pe,
            CALLEE,
            &[0x85, 0xc0, 0x74, 0x01, 0xc3, 0xc2, 0x04, 0x00],
        );
        assert!(
            matches!(effect.name, NameInfo::Signature { completeness: c, .. } if c == completeness),
            "{:?}",
            effect.name
        );
        assert_eq!(effect.fields.stack.value, StackDelta::Unknown);
    }
}

// What the preparation charges is what it spends. The parent pays the work of the session, one
// unit per local target, the decoding of each name, the reading of the evidence of the version
// and the reading and hashing of each row, and holds the entries, the memory of the decoding
// and the memory the session charged to it.
#[test]
fn the_preparation_charges_what_it_spends() {
    let local = "@Unit@Fn$qqrd";
    let exit = "@System@@TryFinallyExit$qqrv";
    let imported = "@Unit@Gn$qqrii";
    let mut pe = Pe::new();
    delphi5_exports(&mut pe);
    pe.export(local, CALLEE);
    pe.export(exit, EXIT);
    pe.import = Some((imported.to_owned(), SLOT));
    pe.code(CALLEE, &[0xc2, 0x08, 0x00]);
    pe.code(EXIT, exception_images::SIGNATURES[7]);
    let mut code = call(CALLER, CALLEE);
    code.extend(call(CALLER + 5, EXIT));
    code.extend([0xff, 0x15]);
    code.extend((va(SLOT).0 as u32).to_le_bytes());
    code.push(0xc3);
    pe.code(CALLER, &code);
    let data = borland_stamp(pe.build());

    let mut budget = Budget::default();
    let image = PeView::parse(&data, &mut budget).unwrap();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let classes = ClassIndex::discover(&image, &mut budget).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    let session = CfgLimits::for_budget(&budget, u64::from(image.image_size()));
    let mut cfg = CfgBudget::new(&mut budget, session);
    let mut flows = FlowCache::new();
    let calls = flows
        .get(
            &image,
            &index,
            &imports,
            va(CALLER),
            FlowOptions::LOCATE,
            &mut cfg,
        )
        .unwrap()
        .calls
        .clone();
    assert_eq!(calls.len(), 3);

    let mut parent = Budget::new(generous().0);
    let session = CfgLimits::for_budget(&parent, u64::from(image.image_size()));
    let mut effects_cfg = CfgBudget::new(&mut parent, session);
    let mut effects_flows = FlowCache::new();
    let mut effects = EffectCache::new();
    effects
        .prepare(
            &image,
            &index,
            &exports,
            &imports,
            &mut effects_flows,
            &mut effects_cfg,
            &calls,
        )
        .unwrap();
    assert_eq!(effects.refused(), None);
    let stats = effects.stats();
    assert_eq!(
        (
            stats.targets,
            stats.flows,
            stats.bodies,
            stats.names,
            stats.rows_checked,
            stats.versions
        ),
        (3, 2, 2, 3, 1, 1)
    );
    assert!(effects.version().is_some_and(|version| version.delphi5()));
    let (names, names_memory) = [local, exit, imported]
        .iter()
        .map(|name| {
            let mut alone = Budget::default();
            signature(name.as_bytes(), &mut alone).unwrap();
            (alone.used().work, alone.used().memory_bytes)
        })
        .fold((0, 0), |(work, memory), one| (work + one.0, memory + one.1));
    let row = rtl_table::row(exit.as_bytes()).unwrap();
    // the bytes of a row are paid once read from the image and once hashed, and the evidence
    // of the version one unit per export plus one
    let version = index.exports().len() as u64 + 1;
    // one unit per local target and one per name walked at it, `local` and `exit`,
    // and the search of each one among the exports
    let searches = 2 * (u64::from(index.exports().len().ilog2()) + 2);
    let own = 2 + 2 + names + 2 * u64::from(row.span) + version + searches;
    let session_work = effects_cfg.session_work();
    let charged = effects_cfg.parent_charged_bytes();
    assert!(session_work > 0);
    drop(effects_cfg);
    assert_eq!(parent.used().work, session_work + own);
    assert_eq!(
        parent.used().memory_bytes,
        stats.bytes + names_memory + charged
    );
    // the entries of the targets, whether each of the two local ones links, and the buffers of
    // the search for a linked frame and of the callees, 16 bytes in `exit`
    assert_eq!(stats.bytes, 3 * ENTRY + 2 * LINK + 16);
}

/// The constructor of a record has the name form of the one of a class and removes 4 bytes less
/// when it has two parameters. A name alone gives no count then, the image that exports the VMT
/// of the owner shows a class, and the body of the routine counts either way.
#[test]
fn the_name_of_a_constructor_counts_only_with_the_vmt_of_its_class() {
    let name = "@Unit@TThing@$bctr$qqrxixi";
    let word = |stack| StackDelta::CalleePops(stack);
    // test eax, eax; je +2; jmp eax; ret 4, whose body gives no count
    let open = [0x85, 0xc0, 0x74, 2, 0xff, 0xe0, 0xc2, 4, 0];
    for (symbol, code, expected, conflict) in [
        (None, &open[..], StackDelta::Unknown, false),
        (Some("@Unit@TOther@"), &open, StackDelta::Unknown, false),
        (Some("@Unit@TThing@"), &open, word(4), false),
        (None, &[0xc3], word(0), false),
        (None, &[0xc2, 4, 0], word(4), false),
        (None, &[0xc2, 8, 0], word(8), true),
        (Some("@Unit@TThing@"), &[0xc3], word(0), true),
        (Some("@Unit@TThing@"), &[0xc2, 4, 0], word(4), false),
    ] {
        let mut pe = Pe::new();
        pe.export(name, CALLEE);
        if let Some(symbol) = symbol {
            pe.export(symbol, 0x1900);
        }
        let effect = one(&mut pe, CALLEE, code);
        assert_eq!(effect.fields.stack.value, expected, "{symbol:?} {code:x?}");
        assert_eq!(
            effect.conflicts.0 & Conflicts::NAME_BODY != 0,
            conflict,
            "{symbol:?} {code:x?}"
        );
    }
}

const BIG: u32 = 0x1200;
const SMALL: u32 = 0x1800;

/// A caller of a leaf of 1 200 instructions and of a small leaf, in `order`.
fn big_and_small(order: &[u32]) -> Vec<u8> {
    let mut pe = Pe::new();
    pe.export("@Unit@Big$qqrv", BIG);
    pe.export("@Unit@Small$qqrv", SMALL);
    pe.code(BIG, &[0x90; 1200]);
    pe.code(BIG + 1200, &[0xc3]);
    // push ebp; mov ebp, esp; push ebx; pop ebx; pop ebp; ret
    pe.code(SMALL, &[0x55, 0x8b, 0xec, 0x53, 0x5b, 0x5d, 0xc3]);
    caller(&mut pe, order);
    pe.build()
}

/// What one preparation of the calls of `CALLER` gave and spent, prepared `times` times in one
/// session under `limits`.
struct Prepared {
    effects: Vec<CallEffect>,
    refused: Option<Exhaustion>,
    stats: bpl_xref::abi::EffectStats,
    session_work: u64,
    redecode_work: u64,
    parent_memory: u64,
    /// The memory that the session itself charged to the parent, its peak live memory.
    session_memory: u64,
}

fn prepare_under(data: &[u8], limits: CfgLimits, batches: &[&[usize]]) -> Vec<Prepared> {
    let mut budget = Budget::default();
    let image = PeView::parse(data, &mut budget).unwrap();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let classes = ClassIndex::discover(&image, &mut budget).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    let session = CfgLimits::for_budget(&budget, u64::from(image.image_size()));
    let mut cfg = CfgBudget::new(&mut budget, session);
    let mut flows = FlowCache::new();
    let flow = flows
        .get(
            &image,
            &index,
            &imports,
            va(CALLER),
            FlowOptions::LOCATE,
            &mut cfg,
        )
        .unwrap();
    let mut parent = Budget::new(generous().0);
    let mut effects_cfg = CfgBudget::new(&mut parent, limits);
    let mut effects_flows = FlowCache::new();
    let mut effects = EffectCache::new();
    let mut out = Vec::new();
    for batch in batches {
        let calls: Vec<_> = batch.iter().map(|&at| flow.calls[at]).collect();
        effects
            .prepare(
                &image,
                &index,
                &exports,
                &imports,
                &mut effects_flows,
                &mut effects_cfg,
                &calls,
            )
            .unwrap();
        assert_eq!(effects_cfg.temp_bytes(), 0);
        assert!(effects_cfg.accounting_consistent());
        out.push(Prepared {
            effects: flow
                .calls
                .iter()
                .map(|call| effects.effect_of(flow, call).unwrap())
                .collect(),
            refused: effects.refused(),
            stats: effects.stats(),
            session_work: effects_cfg.session_work(),
            redecode_work: effects_cfg.redecode_work(),
            parent_memory: effects_cfg.parent_used_memory(),
            session_memory: effects_cfg.parent_charged_bytes(),
        });
    }
    out
}

/// The session and re-decode work of building the flow of `start` alone and reading its body,
/// under `limits`, and whether a quota refused either.
fn alone(data: &[u8], limits: CfgLimits, start: u32) -> (u64, u64, Option<Exhaustion>) {
    let mut budget = Budget::default();
    let image = PeView::parse(data, &mut budget).unwrap();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let classes = ClassIndex::discover(&image, &mut budget).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    let mut parent = Budget::new(generous().0);
    let mut cfg = CfgBudget::new(&mut parent, limits);
    let mut flows = FlowCache::new();
    let refused = match flows.get(
        &image,
        &index,
        &imports,
        va(start),
        FlowOptions::LOCATE,
        &mut cfg,
    ) {
        Ok(flow) => match bpl_xref::abi::read_body(&mut cfg, &image, flow).unwrap() {
            Err(BodyRefusal::Exhausted(exhaustion)) => Some(exhaustion),
            _ => None,
        },
        Err(CfgError::Exhausted(resource)) => Some(Exhaustion::Cfg(resource)),
        Err(error) => panic!("{error:?}"),
    };
    (cfg.session_work(), cfg.redecode_work(), refused)
}

fn temp_memory(bytes: u64) -> CfgLimits {
    CfgLimits {
        temp_live_bytes: bytes,
        ..CfgLimits::default()
    }
}

const TEMP: Exhaustion = Exhaustion::Cfg(bpl_xref::cfg::CfgResource::TempMemory);
/// Bytes of one entry of the cache in the parent, as the preparation reserves them.
const ENTRY: u64 = 2 * size_of::<((u8, u32), CallEffect)>() as u64;
/// Whether a local target links a frame, which is kept beside its entry.
const LINK: u64 = 2 * size_of::<(u32, bool)>() as u64;

/// A body refused by the temporary memory refuses its target alone, in either order. The target
/// keeps the default with the quota as its cause, the other target is prepared as
/// with a generous budget, the preparation is not stopped, and the work and the memory are the
/// sum of the two targets prepared apart.
#[test]
fn a_body_refused_by_the_temporary_memory_refuses_its_target_alone() {
    let full = |order: &[u32]| {
        prepare_under(&big_and_small(order), CfgLimits::default(), &[&[0, 1]])
            .pop()
            .unwrap()
    };
    let mut refused = [0; 2];
    for (n, order) in [[BIG, SMALL], [SMALL, BIG]].iter().enumerate() {
        let data = big_and_small(order);
        let generous = full(order);
        assert_eq!(generous.refused, None);
        let (big, small) = if order[0] == BIG { (0, 1) } else { (1, 0) };
        for bytes in (1..120u64).map(|step| step * 512) {
            let limits = temp_memory(bytes);
            let got = prepare_under(&data, limits, &[&[0, 1]]).pop().unwrap();
            let (big_work, big_redecode, big_refusal) = alone(&data, limits, BIG);
            let (small_work, small_redecode, small_refusal) = alone(&data, limits, SMALL);
            if big_refusal != Some(TEMP) || small_refusal.is_some() {
                continue;
            }
            refused[n] += 1;
            assert_eq!(got.refused, None, "{bytes}");
            let effect = got.effects[big];
            assert_eq!(effect.body, BodyInfo::Refused(BodyRefusal::Exhausted(TEMP)));
            assert_eq!(effect.refused, None);
            assert_eq!(effect.refusal(), Some(TEMP));
            assert_eq!(effect.fields, Fields::CONSERVATIVE);
            assert_eq!(effect.summary(), ConservativeEffects::SUMMARY);
            assert_eq!(got.effects[small], generous.effects[small], "{bytes}");
            assert_eq!(got.stats.targets, 2);
            assert_eq!(got.stats.flows, 2);
            // the flow that the quota cut gives no answer about a link to keep
            assert_eq!(got.stats.bytes, 2 * ENTRY + LINK);
            assert_eq!(
                got.parent_memory,
                got.stats.bytes + got.session_memory,
                "{bytes}"
            );
            // and one unit for the unresolved reference of the cut flow, looked at for a
            // finally body whose continuation it lacks
            assert_eq!(got.session_work, big_work + small_work + 1, "{bytes}");
            assert_eq!(got.redecode_work, big_redecode + small_redecode, "{bytes}");
        }
    }
    assert!(refused.iter().all(|&count| count > 0), "{refused:?}");
}

/// A target whose body a quota refused is not prepared again. A later preparation of the same
/// calls spends nothing and gives the same effects, and an effect prepared before stays.
#[test]
fn a_refused_target_is_not_prepared_again_and_an_earlier_effect_stays() {
    let data = big_and_small(&[SMALL, BIG]);
    let mut seen = 0;
    for bytes in (1..120u64).map(|step| step * 512) {
        let limits = temp_memory(bytes);
        let rounds = prepare_under(&data, limits, &[&[0], &[1], &[0, 1], &[1, 0]]);
        if rounds[1].effects[1].body != BodyInfo::Refused(BodyRefusal::Exhausted(TEMP))
            || !matches!(rounds[0].effects[0].body, BodyInfo::Facts(_))
        {
            continue;
        }
        seen += 1;
        // the small target prepared first keeps its effect after the refusal of the large one
        assert_eq!(rounds[1].effects[0], rounds[0].effects[0], "{bytes}");
        for round in &rounds[2..] {
            assert_eq!(round.effects, rounds[1].effects, "{bytes}");
            assert_eq!(round.stats, rounds[1].stats, "{bytes}");
            assert_eq!(round.session_work, rounds[1].session_work, "{bytes}");
            assert_eq!(round.parent_memory, rounds[1].parent_memory, "{bytes}");
            assert_eq!(round.refused, None);
        }
    }
    assert!(seen > 0);
}

/// A cumulative quota spent by the large target ends the preparation. The small target after it
/// keeps the default with that quota as its cause, and is not prepared later either.
#[test]
fn a_spent_cumulative_quota_ends_the_preparation() {
    let data = big_and_small(&[BIG, SMALL]);
    let mut stopped = 0;
    for work in (1..80u64).map(|step| step * 250) {
        for limits in [
            CfgLimits {
                session_work: work,
                ..CfgLimits::default()
            },
            CfgLimits {
                redecode_work: work,
                ..CfgLimits::default()
            },
        ] {
            let rounds = prepare_under(&data, limits, &[&[0, 1], &[1], &[0, 1]]);
            let Some(cause) = rounds[0].refused else {
                continue;
            };
            assert!(
                matches!(
                    cause,
                    Exhaustion::Cfg(
                        bpl_xref::cfg::CfgResource::SessionWork
                            | bpl_xref::cfg::CfgResource::Redecode
                    )
                ),
                "{cause:?}"
            );
            stopped += 1;
            let small = rounds[0].effects[1];
            assert_eq!(small.refused, Some(cause));
            assert_eq!(small.fields, Fields::CONSERVATIVE);
            for round in &rounds[1..] {
                assert_eq!(round.effects, rounds[0].effects);
                assert_eq!(round.stats, rounds[0].stats);
                assert_eq!(round.session_work, rounds[0].session_work);
            }
        }
    }
    assert!(stopped > 0);
}

/// What the effects of the calls of `CALLER`, prepared under `limits`, give on every path. The
/// effects, the dataflow of the caller with the cache and with the default compared before
/// `after`, and the audit of the caller with each.
struct Paths {
    effects: Vec<CallEffect>,
    /// ESP, EBX and the reach before `after` with the cache, and with the default, when the
    /// dataflow of the caller is exact.
    cache: Option<(Kind, Kind, bool)>,
    default: Option<(Kind, Kind, bool)>,
    audit_cache: Option<dataflow::Audit>,
    audit_default: Option<dataflow::Audit>,
}

fn paths(data: &[u8], limits: CfgLimits, after: u32) -> Paths {
    let mut budget = Budget::default();
    let image = PeView::parse(data, &mut budget).unwrap();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let classes = ClassIndex::discover(&image, &mut budget).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    let session = CfgLimits::for_budget(&budget, u64::from(image.image_size()));
    let mut cfg = CfgBudget::new(&mut budget, session);
    let mut flows = FlowCache::new();
    let flow = flows
        .get(
            &image,
            &index,
            &imports,
            va(CALLER),
            FlowOptions::LOCATE,
            &mut cfg,
        )
        .unwrap();
    let mut parent = Budget::new(generous().0);
    let mut prepare_cfg = CfgBudget::new(&mut parent, limits);
    let mut prepare_flows = FlowCache::new();
    let mut cache = EffectCache::new();
    cache
        .prepare(
            &image,
            &index,
            &exports,
            &imports,
            &mut prepare_flows,
            &mut prepare_cfg,
            &flow.calls,
        )
        .unwrap();
    let effects = flow
        .calls
        .iter()
        .map(|call| cache.effect_of(flow, call).unwrap())
        .collect();
    let options = DataflowOptions {
        diagnostics: false,
        order: VisitOrder::ReversePostorder,
    };
    let state = |result: DataflowResult, cfg: &mut CfgBudget<'_>| {
        let DataflowResult::Exact(solution) = &result else {
            return None;
        };
        let view = solution.state_before(cfg, &image, flow, va(after)).unwrap();
        Some((
            view.kind(ESP),
            view.kind(EBX),
            view.reach_hypotheses().contains(Hypothesis::Returns),
        ))
    };
    let with_cache = cache.analyse(&mut cfg, &image, flow, options).unwrap();
    let cache_state = state(with_cache, &mut cfg);
    let default = dataflow::analyse(&mut cfg, &image, flow, &ConservativeEffects, options).unwrap();
    let default_state = state(default, &mut cfg);
    Paths {
        effects,
        cache: cache_state,
        default: default_state,
        audit_cache: cache.audit(&mut cfg, &image, flow, 7).unwrap(),
        audit_default: dataflow::audit(&mut cfg, &image, flow, &ConservativeEffects, 7).unwrap(),
    }
}

/// Checks that the first call, whose body a quota of one flow refused, gives the default on every
/// path while its name and row stay as what they said, and that the second call keeps the effect
/// of a generous budget. Returns whether some limit refused the first body alone.
fn refused_body_gives_the_default(data: &[u8], after: u32, said: impl Fn(&CallEffect)) -> bool {
    let full = paths(data, CfgLimits::default(), after);
    assert_eq!(full.effects[0].refusal(), None);
    assert_ne!(full.effects[0].summary(), ConservativeEffects::SUMMARY);
    if full.cache.is_some() {
        assert_ne!(
            full.cache, full.default,
            "the sources must say more than the default"
        );
    }
    said(&full.effects[0]);
    let mut seen = false;
    for work in (1..400u64).map(|step| step * 5) {
        let limits = CfgLimits {
            flow_work: work,
            ..CfgLimits::default()
        };
        let got = paths(data, limits, after);
        let (first, second) = (got.effects[0], got.effects[1]);
        let BodyInfo::Refused(BodyRefusal::Exhausted(cause)) = first.body else {
            continue;
        };
        if second != full.effects[1] {
            continue;
        }
        seen = true;
        // the cause of the refusal, apart from a default for want of evidence
        assert_eq!(cause, Exhaustion::Cfg(bpl_xref::cfg::CfgResource::FlowWork));
        assert_eq!(first.refusal(), Some(cause));
        assert_eq!(first.refused, None);
        // the default on every path
        assert_eq!(first.fields, Fields::CONSERVATIVE, "{work}");
        assert_eq!(first.summary(), ConservativeEffects::SUMMARY, "{work}");
        assert_eq!(got.cache, got.default, "{work}");
        assert_eq!(got.audit_cache, got.audit_default, "{work}");
        // what the name and the row said stays
        said(&first);
        assert_eq!(first.name, full.effects[0].name);
        assert_eq!(first.table, full.effects[0].table);
    }
    seen
}

/// The second callee of the tests of a refused body, a `ret` that keeps every register.
const KEPT: u32 = 0x1e00;

/// A name that says the callee removes 8 bytes, over a body that a quota of its flow refuses,
/// gives the default.
#[test]
fn a_name_with_an_exact_stack_over_a_refused_body_gives_the_default() {
    let mut pe = Pe::new();
    pe.export("@Unit@Fn$qqrd", CALLEE);
    pe.export("@Unit@Kept$qqrv", KEPT);
    pe.code(CALLEE, &[0x90; 300]);
    pe.code(CALLEE + 300, &[0xc2, 0x08, 0x00]);
    pe.code(KEPT, &[0xc3]);
    pe.code(CALLER, &[0x6a, 0x01, 0x6a, 0x02]);
    pe.code(CALLER + 4, &call(CALLER + 4, CALLEE));
    pe.code(CALLER + 9, &call(CALLER + 9, KEPT));
    pe.code(CALLER + 14, &[0xc3]);
    let data = pe.build();
    let said = |effect: &CallEffect| {
        let NameInfo::Signature { stack, .. } = effect.name else {
            panic!("{:?}", effect.name);
        };
        // two slots of four bytes
        assert_eq!(stack, StackKnowledge::Exact(2));
    };
    assert!(
        paths(&data, CfgLimits::default(), CALLER + 9)
            .cache
            .is_some()
    );
    assert!(refused_body_gives_the_default(&data, CALLER + 9, said));
}

/// A row of the RTL table that applies to the bytes of the callee, over a body that a quota of
/// its flow refuses, gives the default. The frame of TryFinallyExit leaves the dataflow of the
/// caller degraded, so the paths of the dataflow are checked by the test of the name.
#[test]
fn a_row_that_applies_over_a_refused_body_gives_the_default() {
    let mut pe = Pe::new();
    pe.export("@System@@TryFinallyExit$qqrv", EXIT);
    pe.export("@Unit@Kept$qqrv", KEPT);
    delphi5_exports(&mut pe);
    pe.code(EXIT, exception_images::SIGNATURES[7]);
    pe.code(KEPT, &[0xc3]);
    for (at, push) in [0u32, 2, 4].iter().zip([1u8, 2, 3]) {
        pe.code(CALLER + at, &[0x6a, push]);
    }
    pe.code(CALLER + 6, &call(CALLER + 6, EXIT));
    pe.code(CALLER + 11, &call(CALLER + 11, KEPT));
    pe.code(CALLER + 16, &[0xc3]);
    let data = borland_stamp(pe.build());
    let said = |effect: &CallEffect| {
        assert!(
            matches!(effect.table, TableInfo::Applied(_)),
            "{:?}",
            effect.table
        );
    };
    assert!(refused_body_gives_the_default(&data, CALLER + 11, said));
}

/// The preservation that `bytes` as the body of the callee gives EBX.
fn ebx_of(bytes: &[u8]) -> Option<Preservation> {
    let mut pe = Pe::new();
    let effect = one(&mut pe, CALLEE, bytes);
    effect.fields.preserved[0].value
}

/// A routine that only returns, which the callee of [`with_call`] calls.
const INNER: u32 = CALLEE + 0x80;

/// The effect of a callee made of `before`, a call to [`INNER`] and `after`.
fn with_call(before: &[u8], after: &[u8]) -> CallEffect {
    let mut pe = Pe::new();
    pe.code(INNER, &[0xc3]);
    let mut bytes = before.to_vec();
    bytes.extend(call(CALLEE + before.len() as u32, INNER));
    bytes.extend_from_slice(after);
    one(&mut pe, CALLEE, &bytes)
}

// A restore needs the entry value at every normal return. The dataflow of the body proves it
// from the stack or from another register, and a read followed by a reload that may bring
// back another value proves nothing.
#[test]
fn the_body_proves_a_register_kept_only_when_every_return_gives_it_back() {
    let proven = Some(Preservation::BodyProven);
    let assumed = Some(Preservation::Assumed);
    let cases: [(&str, &[u8], Option<Preservation>); 8] = [
        // push ebx; mov ebx, eax; pop ebx; ret
        ("stack", &[0x53, 0x8b, 0xd8, 0x5b, 0xc3], proven),
        // mov ecx, ebx; mov ebx, eax; mov ebx, ecx; ret
        (
            "another register",
            &[0x8b, 0xcb, 0x8b, 0xd8, 0x8b, 0xd9, 0xc3],
            proven,
        ),
        // push ebx; mov ebx, eax; mov [esp], eax; pop ebx; ret
        (
            "saved position overwritten",
            &[0x53, 0x8b, 0xd8, 0x89, 0x04, 0x24, 0x5b, 0xc3],
            assumed,
        ),
        // push ebx; mov [ecx], esp; mov edx, [ecx]; mov [edx], eax; mov ebx, eax; pop ebx; ret
        (
            "frame address escaped and written back",
            &[
                0x53, 0x89, 0x21, 0x8b, 0x11, 0x89, 0x02, 0x8b, 0xd8, 0x5b, 0xc3,
            ],
            assumed,
        ),
        // push ebx; test eax, eax; jz +2; pop ebx; ret; mov ebx, eax; add esp, 4; ret
        (
            "one path without the restore",
            &[
                0x53, 0x85, 0xc0, 0x74, 0x02, 0x5b, 0xc3, 0x8b, 0xd8, 0x83, 0xc4, 0x04, 0xc3,
            ],
            assumed,
        ),
        // add ebx, [eax]; ret reads and reloads in one instruction
        ("read and reload at once", &[0x03, 0x18, 0xc3], assumed),
        // mov [esp+4], ebx; mov [ecx], eax; mov ebx, eax; mov ebx, [esp+4]; ret 4. The
        // argument position holds the value only if ECX does not point to it.
        (
            "restore that rests on no alias",
            &[
                0x89, 0x5c, 0x24, 0x04, 0x89, 0x01, 0x8b, 0xd8, 0x8b, 0x5c, 0x24, 0x04, 0xc2, 0x04,
                0x00,
            ],
            assumed,
        ),
        // push ebx; mov ebx, eax; dec ecx; jnz -5; pop ebx; ret
        (
            "loop",
            &[0x53, 0x8b, 0xd8, 0x49, 0x75, 0xfb, 0x5b, 0xc3],
            proven,
        ),
    ];
    for (name, bytes, expected) in cases {
        assert_eq!(ebx_of(bytes), expected, "{name}");
    }
    // push ebx; mov ebx, eax; call; pop ebx; ret. The calls of the body leave the stack
    // unknown, so the reload proves nothing.
    let effect = with_call(&[0x53, 0x8b, 0xd8], &[0x5b, 0xc3]);
    assert_eq!(
        effect.fields.preserved[0].value, assumed,
        "save across a call"
    );
}

/// Other code that runs in the middle of a body may change the registers that the body saves
/// or never writes, so the body proves none of them kept.
#[test]
fn a_body_that_gives_the_control_to_other_code_proves_no_register_kept() {
    let proven = Some(Preservation::BodyProven);
    // push ebx; BYTES; pop ebx; ret, and BYTES; ret
    for (between, kept) in [
        (&[0x90][..], proven),
        (&[0x0f, 0x31], proven),           // rdtsc
        (&[0xf4], None),                   // hlt
        (&[0x62, 0x0a], None),             // bound ecx, [edx]
        (&[0x0f, 0x37], None),             // getsec
        (&[0x0f, 0x01, 0xd7], None),       // enclu
        (&[0xf3, 0x0f, 0xa7, 0xd0], None), // rep xcryptcbc
    ] {
        let kept = kept.or(Some(Preservation::Assumed));
        assert_eq!(
            ebx_of(&[&[0x53], between, &[0x5b, 0xc3]].concat()),
            kept,
            "{between:02x?}"
        );
        assert_eq!(ebx_of(&[between, &[0xc3]].concat()), kept, "{between:02x?}");
        // mov ebx, [edx] may give back a value that only the other code saved
        let reloaded = ebx_of(&[between, &[0x8b, 0x1a, 0xc3]].concat());
        let expected = (kept != proven).then_some(Preservation::Assumed);
        assert_eq!(reloaded, expected, "{between:02x?}");
    }
}

// A register the body never writes is kept, with no hypothesis when the body calls nothing and
// under the convention for the calls it makes otherwise.
#[test]
fn a_register_the_body_never_writes_is_kept_under_the_hypotheses_of_its_calls() {
    assert_eq!(ebx_of(&[0x8b, 0xc1, 0xc3]), Some(Preservation::BodyProven));
    let effect = with_call(&[], &[0xc3]);
    assert_eq!(
        effect.fields.preserved[0].value,
        Some(Preservation::BodyProvenUnderAbi)
    );
    assert_eq!(
        effect.fields.preserved[0].source,
        EffectEvidence::BodyProven
    );
    assert!(
        effect
            .summary()
            .preserved
            .contains(&(EBX, Preservation::BodyProvenUnderAbi))
    );
}

// A table row that measured a register destroyed wins over a proof of the body, and a row that
// measured it kept wins over any proof of the body, as the table comes first among the sources.
#[test]
fn a_proof_of_the_body_takes_its_place_among_the_sources() {
    let row = |kept: u8, unrestored: u8| rtl_table::RtlRow {
        kept,
        unrestored,
        ..*rtl_table::ROWS.first().expect("a row")
    };
    let mut ebx = GprMask::default();
    ebx.insert(SAVED[0]);
    let none = GprMask::default();
    let body = |kept: GprMask, kept_under_abi: GprMask| BodyFacts {
        kept,
        kept_under_abi,
        ..facts(None)
    };
    let (fields, _) = combine(Some(&row(0, 1)), Some(&body(ebx, none)), None);
    assert_eq!(fields.preserved[0].value, None);
    let (fields, _) = combine(Some(&row(1, 0)), Some(&body(ebx, none)), None);
    assert_eq!(fields.preserved[0].value, Some(Preservation::Measured));
    let (fields, _) = combine(Some(&row(0, 0)), Some(&body(ebx, none)), None);
    assert_eq!(fields.preserved[0].value, Some(Preservation::BodyProven));
    let (fields, _) = combine(Some(&row(1, 0)), Some(&body(none, ebx)), None);
    assert_eq!(fields.preserved[0].value, Some(Preservation::Measured));
    let (fields, _) = combine(None, Some(&body(none, ebx)), None);
    assert_eq!(
        fields.preserved[0].value,
        Some(Preservation::BodyProvenUnderAbi)
    );
}

/// The census of the dataflow of the caller with the effects of the cache.
fn census_of_caller(data: &[u8]) -> dataflow::Census {
    let mut budget = Budget::default();
    let image = PeView::parse(data, &mut budget).unwrap();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let classes = ClassIndex::discover(&image, &mut budget).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    let session = CfgLimits::for_budget(&budget, u64::from(image.image_size()));
    let mut cfg = CfgBudget::new(&mut budget, session);
    let mut flows = FlowCache::new();
    let flow = flows
        .get(
            &image,
            &index,
            &imports,
            va(CALLER),
            FlowOptions::LOCATE,
            &mut cfg,
        )
        .unwrap();
    let mut cache = EffectCache::new();
    let mut prepare_flows = FlowCache::new();
    cache
        .prepare(
            &image,
            &index,
            &exports,
            &imports,
            &mut prepare_flows,
            &mut cfg,
            &flow.calls,
        )
        .unwrap();
    let options = DataflowOptions {
        diagnostics: false,
        order: VisitOrder::ReversePostorder,
    };
    let (result, census) = cache
        .analyse_census(&mut cfg, &image, flow, options)
        .unwrap();
    assert!(matches!(result, DataflowResult::Exact(_)), "{result:?}");
    census.expect("the census of an exact flow")
}

// The census replays the blocks with the effects of the calls the solution used, so ESP after a
// call whose body proves its count stays a known frame address.
#[test]
fn the_census_replays_the_calls_with_their_effects() {
    let mut pe = Pe::new();
    pe.code(CALLEE, &[0xc3]);
    caller(&mut pe, &[CALLEE]);
    let census = census_of_caller(&pe.build());
    assert_eq!(census.points, 2);
    assert_eq!(census.esp_unknown, 0);
    assert_eq!(census.escaped, 0);
}

// A handler receives every register unknown, so a body with one needs the dataflow even when it
// writes none of the callee-saved registers, and a return that a handler reaches proves nothing.
#[test]
fn a_handler_that_reaches_a_return_leaves_the_registers_unproven() {
    use exception_images::{Code, Mode, Terminal, finally, image};
    let callee = 0x1200;
    let mut code = Code::new(Mode::Signature);
    // try nop finally nop end; ret
    let layout = finally(&mut code, callee, Terminal::Ret, |code, pc| {
        code.at(pc, &[0x90])
    });
    code.at(layout.cont, &[0xc3]);
    code.call(CALLER, callee);
    code.at(CALLER + 5, &[0xc3]);
    let list = effects(&image(&code, None));
    let BodyInfo::Facts(facts) = list[0].body else {
        panic!("{:?}", list[0]);
    };
    assert_eq!(facts.written.0 & saved_mask().0, 0, "{facts:?}");
    assert_eq!(facts.kept, GprMask::default(), "{facts:?}");
    assert_eq!(
        list[0].fields.preserved[0].value,
        Some(Preservation::Assumed)
    );
}

fn saved_mask() -> GprMask {
    let mut mask = GprMask::default();
    for register in SAVED {
        mask.insert(register);
    }
    mask
}

/// Effects that give every try/finally frame the evidence of `EbpHandler`,
/// or none, with the conservative effect for each call.
struct HandlerEbp(bool);

impl dataflow::CallEffects for HandlerEbp {
    fn effect(&self, _site: &bpl_xref::cfg::CallRef) -> dataflow::CallSummary {
        ConservativeEffects::SUMMARY
    }

    fn handler_ebp(
        &self,
        _flow: &bpl_xref::cfg::Flow,
        _frame: &bpl_xref::cfg::ExceptionFrame,
    ) -> bool {
        self.0
    }
}

/// A body that uses the EBP it receives, or reads the copy that its frame saved, works in the
/// frame of its caller. One that only saves it, sets it or writes a value that does not depend on
/// it does not, on any path from the entry.
#[test]
fn a_body_that_uses_the_received_frame_pointer_works_in_the_frame_of_its_caller() {
    let uses: [(&str, &[u8]); 47] = [
        // push ebp; mov ebp, esp; mov eax, [ebp]; pop ebp; ret
        (
            "the saved one read",
            &[0x55, 0x8b, 0xec, 0x8b, 0x45, 0, 0x5d, 0xc3],
        ),
        // push ebp; mov ebp, esp; push dword [ebp]; pop eax; pop ebp; ret
        (
            "the saved one pushed",
            &[0x55, 0x8b, 0xec, 0xff, 0x75, 0, 0x58, 0x5d, 0xc3],
        ),
        // push ebp; mov ebp, esp; cmp dword [ebp], 0; pop ebp; ret
        (
            "the saved one compared",
            &[0x55, 0x8b, 0xec, 0x83, 0x7d, 0, 0, 0x5d, 0xc3],
        ),
        // push ebp; mov ebp, esp; push ebp; pop ebp; mov eax, [ebp]; pop ebp; ret
        (
            "the saved one read after a restore",
            &[0x55, 0x8b, 0xec, 0x55, 0x5d, 0x8b, 0x45, 0, 0x5d, 0xc3],
        ),
        // push ebp; mov ebp, esp; jmp +0; mov eax, [ebp]; pop ebp; ret
        (
            "the saved one read in another block",
            &[0x55, 0x8b, 0xec, 0xeb, 0, 0x8b, 0x45, 0, 0x5d, 0xc3],
        ),
        // push ebp; jmp +0; mov ebp, esp; mov eax, [ebp]; pop ebp; ret
        (
            "a frame set in two blocks",
            &[0x55, 0xeb, 0, 0x8b, 0xec, 0x8b, 0x45, 0, 0x5d, 0xc3],
        ),
        // push ebp; mov eax, 1; mov ebp, esp; mov eax, [ebp]; pop ebp; ret
        (
            "a frame set in two steps",
            &[
                0x55, 0xb8, 1, 0, 0, 0, 0x8b, 0xec, 0x8b, 0x45, 0, 0x5d, 0xc3,
            ],
        ),
        // push ebp; mov ebp, esp; leave; mov eax, [ebp-4]; ret
        (
            "used after leave",
            &[0x55, 0x8b, 0xec, 0xc9, 0x8b, 0x45, 0xfc, 0xc3],
        ),
        // enter 0, 0 or 1; mov eax, [ebp]; leave; ret
        (
            "the one saved by enter",
            &[0xc8, 0, 0, 0, 0x8b, 0x45, 0, 0xc9, 0xc3],
        ),
        (
            "the one saved by enter of one level",
            &[0xc8, 0, 0, 1, 0x8b, 0x45, 0, 0xc9, 0xc3],
        ),
        // push ebp; mov ebp, esp; pushad; popad; mov eax, [ebp]; pop ebp; ret
        (
            "the saved one read after popad",
            &[0x55, 0x8b, 0xec, 0x60, 0x61, 0x8b, 0x45, 0, 0x5d, 0xc3],
        ),
        // push ebp; mov ebp, esp; jmp +0; leave; jmp +0; mov eax, [ebp-4]; ret
        (
            "used blocks after leave",
            &[
                0x55, 0x8b, 0xec, 0xeb, 0, 0xc9, 0xeb, 0, 0x8b, 0x45, 0xfc, 0xc3,
            ],
        ),
        // test eax, eax; je +5; push ebp; mov ebp, esp; jmp +3; nop; jmp +0; mov eax, [ebp+8]; ret
        (
            "no frame on the path taken",
            &[
                0x85, 0xc0, 0x74, 5, 0x55, 0x8b, 0xec, 0xeb, 3, 0x90, 0xeb, 0, 0x8b, 0x45, 8, 0xc3,
            ],
        ),
        // test eax, eax; je +3; nop; jmp +3; push ebp; mov ebp, esp; mov eax, [ebp+8]; ret
        (
            "no frame on the path that falls",
            &[
                0x85, 0xc0, 0x74, 3, 0x90, 0xeb, 3, 0x55, 0x8b, 0xec, 0x8b, 0x45, 8, 0xc3,
            ],
        ),
        ("enter 0, 2; leave; ret", &[0xc8, 0, 0, 2, 0xc9, 0xc3]),
        // push ebp; enter 0, 2; leave; pop ebp; ret
        (
            "enter of two levels after a push",
            &[0x55, 0xc8, 0, 0, 2, 0xc9, 0x5d, 0xc3],
        ),
        (
            "mov dword [ebp-4], 2; ret",
            &[0xc7, 0x45, 0xfc, 2, 0, 0, 0, 0xc3],
        ),
        ("mov eax, [ebp-4]; ret", &[0x8b, 0x45, 0xfc, 0xc3]),
        ("mov eax, [ecx+ebp]; ret", &[0x8b, 0x04, 0x29, 0xc3]),
        ("lea eax, [ebp-4]; ret", &[0x8d, 0x45, 0xfc, 0xc3]),
        ("mov eax, ebp; ret", &[0x8b, 0xc5, 0xc3]),
        ("mov [eax], ebp; ret", &[0x89, 0x28, 0xc3]),
        (
            "push dword [ebp-4]; pop eax; ret",
            &[0xff, 0x75, 0xfc, 0x58, 0xc3],
        ),
        ("sub eax, ebp; ret", &[0x2b, 0xc5, 0xc3]),
        ("add ebp, 4; ret", &[0x83, 0xc5, 4, 0xc3]),
        ("and ebp, -8; ret", &[0x83, 0xe5, 0xf8, 0xc3]),
        ("or ebp, 1; ret", &[0x83, 0xcd, 1, 0xc3]),
        ("leave; ret", &[0xc9, 0xc3]),
        ("mov ax, [bp]; ret", &[0x67, 0x66, 0x8b, 0x46, 0, 0xc3]),
        ("mov [bp], bp; ret", &[0x67, 0x66, 0x89, 0x6e, 0, 0xc3]),
        ("mov bp, [eax+ebp]; ret", &[0x66, 0x8b, 0x2c, 0x28, 0xc3]),
        ("mov [ebp-4], bp; ret", &[0x66, 0x89, 0x6d, 0xfc, 0xc3]),
        ("sbb ebp, eax; ret", &[0x1b, 0xe8, 0xc3]),
        // a write of the low half leaves the rest
        (
            "mov bp, 1; mov eax, [ebp]; ret",
            &[0x66, 0xbd, 1, 0, 0x8b, 0x45, 0, 0xc3],
        ),
        // A write that may not happen leaves the received one on the path where it does not.
        // cmove ebp, ecx; mov eax, [ebp-4]; ret
        (
            "used after a cmov",
            &[0x0f, 0x44, 0xe9, 0x8b, 0x45, 0xfc, 0xc3],
        ),
        // cmove ebp, ecx; jmp +0; mov eax, [ebp-4]; ret
        (
            "used in the block after a cmov",
            &[0x0f, 0x44, 0xe9, 0xeb, 0, 0x8b, 0x45, 0xfc, 0xc3],
        ),
        // tzcnt ebp, ecx; mov eax, [ebp-4]; ret
        (
            "used after a tzcnt",
            &[0xf3, 0x0f, 0xbc, 0xe9, 0x8b, 0x45, 0xfc, 0xc3],
        ),
        // push ebp; cmove ebp, ecx; mov ebp, esp; mov eax, [ebp]; pop ebp; ret
        (
            "a cmov between the save and the frame",
            &[
                0x55, 0x0f, 0x44, 0xe9, 0x8b, 0xec, 0x8b, 0x45, 0, 0x5d, 0xc3,
            ],
        ),
        // push ebp; cmove esp, ecx; mov ebp, esp; mov eax, [ebp]; mov esp, ebp; pop ebp; ret
        (
            "a cmov of esp between the save and the frame",
            &[
                0x55, 0x0f, 0x44, 0xe1, 0x8b, 0xec, 0x8b, 0x45, 0, 0x8b, 0xe5, 0x5d, 0xc3,
            ],
        ),
        // push ebp; mov ebp, esp; cmove ebp, ecx; mov eax, [ebp]; pop ebp; ret
        (
            "the saved one read after a cmov",
            &[
                0x55, 0x8b, 0xec, 0x0f, 0x44, 0xe9, 0x8b, 0x45, 0, 0x5d, 0xc3,
            ],
        ),
        // push ebp; mov ebp, esp; lzcnt ebp, ecx; mov eax, [ebp]; pop ebp; ret
        (
            "the saved one read after a lzcnt",
            &[
                0x55, 0x8b, 0xec, 0xf3, 0x0f, 0xbd, 0xe9, 0x8b, 0x45, 0, 0x5d, 0xc3,
            ],
        ),
        // push ebp; mov ebp, esp; mov ebp, esp; mov eax, [ebp]; pop ebp; ret
        (
            "a frame set twice",
            &[0x55, 0x8b, 0xec, 0x8b, 0xec, 0x8b, 0x45, 0, 0x5d, 0xc3],
        ),
        // push ebp; mov eax, [ebp-4]; pop ebp; ret
        ("saved and used", &[0x55, 0x8b, 0x45, 0xfc, 0x5d, 0xc3]),
        // push ebp; pop ebp; mov eax, [ebp-4]; ret
        (
            "saved, restored and used",
            &[0x55, 0x5d, 0x8b, 0x45, 0xfc, 0xc3],
        ),
        // pushad; popad; mov eax, [ebp-4]; ret
        ("popad and used", &[0x60, 0x61, 0x8b, 0x45, 0xfc, 0xc3]),
        // test eax, eax; je +5; push ebp; mov ebp, esp; pop ebp; ret; mov eax, [ebp-4]; ret
        (
            "on the path taken",
            &[
                0x85, 0xc0, 0x74, 5, 0x55, 0x8b, 0xec, 0x5d, 0xc3, 0x8b, 0x45, 0xfc, 0xc3,
            ],
        ),
        // test eax, eax; je +5; mov eax, [ebp-4]; nop; ret; push ebp; mov ebp, esp; pop ebp; ret
        (
            "on the path that falls",
            &[
                0x85, 0xc0, 0x74, 5, 0x8b, 0x45, 0xfc, 0x90, 0xc3, 0x55, 0x8b, 0xec, 0x5d, 0xc3,
            ],
        ),
    ];
    let others: [(&str, &[u8]); 28] = [
        ("enter 0, 1; leave; ret", &[0xc8, 0, 0, 1, 0xc9, 0xc3]),
        // push ebp; mov ebp, esp; the instruction; pop ebp; ret
        (
            "mov [ebp], eax in a frame",
            &[0x55, 0x8b, 0xec, 0x89, 0x45, 0, 0x5d, 0xc3],
        ),
        (
            "lea eax, [ebp] in a frame",
            &[0x55, 0x8b, 0xec, 0x8d, 0x45, 0, 0x5d, 0xc3],
        ),
        (
            "mov eax, [ebp+ecx] in a frame",
            &[0x55, 0x8b, 0xec, 0x8b, 0x44, 0x0d, 0, 0x5d, 0xc3],
        ),
        (
            "mov eax, [eax] in a frame",
            &[0x55, 0x8b, 0xec, 0x8b, 0, 0x5d, 0xc3],
        ),
        // push ebp; mov ebp, esp; push ebp; mov ebp, eax; mov eax, [ebp]; pop ebp; pop ebp; ret
        (
            "read through another value",
            &[
                0x55, 0x8b, 0xec, 0x55, 0x8b, 0xe8, 0x8b, 0x45, 0, 0x5d, 0x5d, 0xc3,
            ],
        ),
        // push ebp; push ebx; mov ebp, esp; mov eax, [ebp]; pop ebx; pop ebp; ret
        (
            "a frame over another register",
            &[0x55, 0x53, 0x8b, 0xec, 0x8b, 0x45, 0, 0x5b, 0x5d, 0xc3],
        ),
        // push ebp; mov ebp, esp; enter 0, 0; mov eax, [ebp]; leave; pop ebp; ret
        (
            "a frame in a frame",
            &[
                0x55, 0x8b, 0xec, 0xc8, 0, 0, 0, 0x8b, 0x45, 0, 0xc9, 0x5d, 0xc3,
            ],
        ),
        // push ebp; mov ebp, esp; push ebp; mov ebp, eax; jmp +0; mov eax, [ebp]; pop ebp;
        // pop ebp; ret
        (
            "read through another value in another block",
            &[
                0x55, 0x8b, 0xec, 0x55, 0x8b, 0xe8, 0xeb, 0, 0x8b, 0x45, 0, 0x5d, 0x5d, 0xc3,
            ],
        ),
        // push ebp; mov ebp, eax; mov eax, [ebp]; pop ebp; ret
        (
            "read through another value after the save",
            &[0x55, 0x8b, 0xe8, 0x8b, 0x45, 0, 0x5d, 0xc3],
        ),
        // mov ebp, esp; mov eax, [ebp]; ret
        (
            "a frame with nothing saved",
            &[0x8b, 0xec, 0x8b, 0x45, 0, 0xc3],
        ),
        ("ret", &[0xc3]),
        (
            "movzx ebp, bp; mov eax, ebp; ret",
            &[0x0f, 0xb7, 0xed, 0x8b, 0xc5, 0xc3],
        ),
        (
            "sbb ebp, ebp; mov eax, ebp; ret",
            &[0x1b, 0xed, 0x8b, 0xc5, 0xc3],
        ),
        (
            "mov bp, ax; test bp, 1; ret",
            &[0x66, 0x8b, 0xe8, 0x66, 0xf7, 0xc5, 1, 0, 0xc3],
        ),
        ("movzx eax, bp; ret", &[0x0f, 0xb7, 0xc5, 0xc3]),
        ("push ebp; pop ebp; ret", &[0x55, 0x5d, 0xc3]),
        ("pushad; popad; ret", &[0x60, 0x61, 0xc3]),
        // push ebp; mov ebp, esp; mov eax, [ebp+8]; pop ebp; ret
        ("a frame", &[0x55, 0x8b, 0xec, 0x8b, 0x45, 8, 0x5d, 0xc3]),
        // enter 4, 0; mov eax, [ebp-4]; leave; ret
        ("enter", &[0xc8, 4, 0, 0, 0x8b, 0x45, 0xfc, 0xc9, 0xc3]),
        (
            "xor ebp, ebp; mov eax, ebp; ret",
            &[0x33, 0xed, 0x8b, 0xc5, 0xc3],
        ),
        (
            "sub ebp, ebp; mov eax, ebp; ret",
            &[0x2b, 0xed, 0x8b, 0xc5, 0xc3],
        ),
        (
            "or ebp, -1; mov eax, ebp; ret",
            &[0x83, 0xcd, 0xff, 0x8b, 0xc5, 0xc3],
        ),
        (
            "or ebp, 0xffffffff; mov eax, ebp; ret",
            &[0x81, 0xcd, 0xff, 0xff, 0xff, 0xff, 0x8b, 0xc5, 0xc3],
        ),
        (
            "and ebp, 0; mov eax, ebp; ret",
            &[0x83, 0xe5, 0, 0x8b, 0xc5, 0xc3],
        ),
        (
            "mov ebp, eax; mov eax, [ebp]; ret",
            &[0x8b, 0xe8, 0x8b, 0x45, 0, 0xc3],
        ),
        // push ebp; mov ebp, esp; jmp +4; pop ebp; ret; nop; nop; mov eax, [ebp+8]; jmp -9
        (
            "read in another block of a frame",
            &[
                0x55, 0x8b, 0xec, 0xeb, 4, 0x5d, 0xc3, 0x90, 0x90, 0x8b, 0x45, 8, 0xeb, 0xf7,
            ],
        ),
        // test eax, eax; je +5; push ebp; mov ebp, esp; jmp +3; push ebp; mov ebp, esp;
        // mov eax, [ebp+8]; pop ebp; ret
        (
            "a frame on both paths",
            &[
                0x85, 0xc0, 0x74, 5, 0x55, 0x8b, 0xec, 0xeb, 3, 0x55, 0x8b, 0xec, 0x8b, 0x45, 8,
                0x5d, 0xc3,
            ],
        ),
    ];
    let cases = uses.iter().map(|case| (case, true));
    for ((name, bytes), expected) in cases.chain(others.iter().map(|case| (case, false))) {
        let effect = one(&mut Pe::new(), CALLEE, bytes);
        assert!(
            matches!(effect.body, BodyInfo::Facts(_)),
            "{name} {effect:?}"
        );
        assert_eq!(effect.summary().caller_frame, expected, "{name}");
        let source = if expected {
            EffectEvidence::BodyProven
        } else {
            EffectEvidence::AbiAssumed
        };
        assert_eq!(effect.fields.caller_frame.source, source, "{name}");
    }
}

/// An except body runs with the frame pointer that its frame saved, which is the one of the
/// caller in a routine that has no frame of its own. Only the edge to the handler reaches it.
#[test]
fn a_handler_that_uses_the_received_frame_pointer_works_in_the_frame_of_the_caller() {
    use exception_images::{Code, Mode, Rtl, except, image, nop};
    for uses in [false, true] {
        let mut code = Code::new(Mode::Signature);
        let handler = |code: &mut Code, pc| {
            // mov dword [ebp-4], 2, or the same in memory of the image
            let place: &[u8] = if uses {
                &[0xc7, 0x45, 0xfc]
            } else {
                &[0xc7, 0x05, 0, 0x30, 0x40, 0]
            };
            let pc = code.at(pc, place);
            code.dword(pc, 2)
        };
        let layout = except(&mut code, CALLEE, Rtl::HandleAnyException, nop, handler);
        code.at(layout.cont, &[0xc3]);
        let pc = code.call(CALLER, CALLEE);
        code.at(pc, &[0xc3]);
        let list = effects(&image(&code, None));
        let BodyInfo::Facts(facts) = list[0].body else {
            panic!("{uses} {list:?}");
        };
        assert_eq!(facts.caller_frame, uses);
        assert_eq!(list[0].summary().caller_frame, uses);
    }
}

/// The search for a use of the frame of the caller is paid before it runs, one unit per block and
/// one search per edge for each value that EBP may have at the start of a block, and only when
/// the ends of the blocks do not settle it. A quota that refuses its work or its memory refuses the body, and no limit gives other
/// facts or keeps temporary memory.
#[test]
fn the_search_for_a_use_of_the_received_frame_pointer_is_paid() {
    // test eax, eax; je +1; ret; mov eax, [ebp+8]; ret
    let search = [0x85, 0xc0, 0x74, 1, 0xc3, 0x8b, 0x45, 8, 0xc3];
    // test eax, eax; je +5; push ebp; mov ebp, esp; jmp +3; push ebp; mov ebp, esp;
    // jmp +0; mov eax, [ebp+8]; pop ebp; ret
    let both = [
        0x85, 0xc0, 0x74, 5, 0x55, 0x8b, 0xec, 0xeb, 5, 0x55, 0x8b, 0xec, 0xeb, 0, 0x8b, 0x45, 8,
        0x5d, 0xc3,
    ];
    // push ebp; mov ebp, esp; jmp +0; mov eax, [ebp+8]; pop ebp; ret
    let framed = [0x55, 0x8b, 0xec, 0xeb, 0, 0x8b, 0x45, 8, 0x5d, 0xc3];
    // mov eax, [ebp+8]; jmp +0; ret
    let entry = [0x8b, 0x45, 8, 0xeb, 0, 0xc3];
    // test eax, eax; je +1; nop; ret
    let unused = [0x85, 0xc0, 0x74, 1, 0x90, 0xc3];
    // push ebp; mov ebp, esp; jmp +0; mov eax, [ebp]; pop ebp; ret
    let saved = [0x55, 0x8b, 0xec, 0xeb, 0, 0x8b, 0x45, 0, 0x5d, 0xc3];
    // push ebp; jmp +0; mov ebp, esp; jmp +0; mov eax, [ebp]; pop ebp; ret
    let split = [
        0x55, 0xeb, 0, 0x8b, 0xec, 0xeb, 0, 0x8b, 0x45, 0, 0x5d, 0xc3,
    ];
    // push ebp; mov ebp, esp; jmp +0; leave; ret
    let left = [0x55, 0x8b, 0xec, 0xeb, 0, 0xc9, 0xc3];
    for (name, code, expected, searched) in [
        ("one path", &search[..], true, 1),
        ("a frame on both paths", &both[..], false, 2),
        ("a frame", &framed[..], false, 0),
        ("used at the entry", &entry[..], true, 0),
        ("not used", &unused[..], false, 0),
        ("the saved one in another block", &saved[..], true, 2),
        ("a frame set in two blocks", &split[..], true, 3),
        ("a frame left in another block", &left[..], false, 0),
    ] {
        let mut pe = Pe::new();
        pe.code(CALLEE, code);
        caller(&mut pe, &[CALLEE]);
        let data = pe.build();
        let mut budget = Budget::default();
        let image = PeView::parse(&data, &mut budget).unwrap();
        let exports = ExportTable::parse(&image, &mut budget).unwrap();
        let imports = ImportTable::parse(&image, &mut budget).unwrap();
        let classes = ClassIndex::discover(&image, &mut budget).unwrap();
        let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
        let session = CfgLimits::for_budget(&budget, u64::from(image.image_size()));
        let mut cfg = CfgBudget::new(&mut budget, session);
        let mut flows = FlowCache::new();
        let locate = FlowOptions::LOCATE;
        let flow = flows
            .get(&image, &index, &imports, va(CALLEE), locate, &mut cfg)
            .unwrap();
        let read = |limits: CfgLimits| {
            let mut parent = Budget::new(generous().0);
            let mut cfg = CfgBudget::new(&mut parent, limits);
            let facts = bpl_xref::abi::read_body(&mut cfg, &image, flow).unwrap();
            assert_eq!(cfg.temp_bytes(), 0, "{name} {limits:?}");
            (facts, cfg.stats().query_work, cfg.session_work())
        };
        let (facts, query, total) = read(CfgLimits::default());
        assert_eq!(facts.unwrap().caller_frame, expected, "{name}");
        let blocks = flow.blocks.len() as u64;
        let bits = u64::from(u64::BITS - blocks.leading_zeros());
        let search = blocks + flow.edges.len() as u64 * (bits + 2);
        let reading = blocks + flow.unresolved.len() as u64 + 1;
        assert_eq!(query, reading + searched * search, "{name}");
        let check = |limits: CfgLimits| match read(limits).0 {
            Ok(other) => {
                assert_eq!(Ok(other), facts, "{name} {limits:?}");
                true
            }
            Err(refusal) => {
                assert!(matches!(refusal, BodyRefusal::Exhausted(_)), "{name}");
                false
            }
        };
        for work in 0..=total {
            let limits = CfgLimits {
                session_work: work,
                ..CfgLimits::default()
            };
            assert_eq!(check(limits), work == total, "{name} {work}");
        }
        let small = (0..256).chain((256..1 << 16).step_by(64));
        let passed: Vec<bool> = small.map(|bytes| check(temp_memory(bytes))).collect();
        assert!(
            !passed[0] && passed.ends_with(&[true]) && passed.is_sorted(),
            "{name}"
        );
    }
}

/// The finally body of a try/finally receives the frame pointer that the
/// frame saved only under the evidence of `EbpHandler`, and then lists the
/// hypothesis. Without it EBP is any value there.
#[test]
fn a_finally_body_keeps_the_frame_pointer_only_under_its_hypothesis() {
    use exception_images::{Code, Mode, Rtl, image};
    const FRAME: u32 = 0x1200;
    const HANDLER: u32 = 0x1226;
    let mut code = Code::new(Mode::Signature);
    code.at(FRAME, &[0x55, 0x8b, 0xec]);
    let pc = code.open(FRAME + 3);
    let pc = code.at(pc, &[0x90; 4]);
    let push = code.close(pc);
    let body = push + 5;
    let terminal = code.at(body, &[0xb0, 0xb8, 0x90]);
    assert_eq!(terminal + 1, HANDLER);
    code.at(terminal, &[0xc3]);
    code.stub(HANDLER, Rtl::HandleFinally);
    let cont = code.short(HANDLER + 5, 0xeb, body);
    code.push(push, cont);
    code.at(cont, &[0x5d, 0xc3]);
    code.set_handler(FRAME + 3, HANDLER);
    let data = image(&code, None);
    let mut budget = Budget::default();
    let image = PeView::parse(&data, &mut budget).unwrap();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let classes = ClassIndex::discover(&image, &mut budget).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    let session = CfgLimits::for_budget(&budget, u64::from(image.image_size()));
    let mut cfg = CfgBudget::new(&mut budget, session);
    let mut flows = FlowCache::new();
    let flow = flows
        .get(
            &image,
            &index,
            &imports,
            va(FRAME),
            FlowOptions::LOCATE,
            &mut cfg,
        )
        .unwrap();
    assert!(
        flow.exception_frames
            .iter()
            .any(|frame| frame.body_rva == body),
        "{:?}",
        flow.exception_frames
    );
    let at = flow.block_starts().binary_search(&body).unwrap();
    let options = DataflowOptions {
        diagnostics: false,
        order: VisitOrder::ReversePostorder,
    };
    for evidence in [false, true] {
        let result =
            dataflow::analyse(&mut cfg, &image, flow, &HandlerEbp(evidence), options).unwrap();
        let DataflowResult::Exact(solution) = result else {
            panic!("{result:?}");
        };
        let ebp = solution.entry_view(at).unwrap().reg(EBP);
        if evidence {
            assert_eq!(
                ebp.kind(),
                Kind::Entry {
                    reg: ESP,
                    delta: -4
                }
            );
            assert!(ebp.hypotheses().contains(Hypothesis::EbpHandler));
            assert!(solution.hypotheses().contains(Hypothesis::EbpHandler));
        } else {
            assert_eq!(ebp.kind(), Kind::TopF);
            assert!(!solution.hypotheses().contains(Hypothesis::EbpHandler));
        }
    }
}
