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
    EBX, ECX, EDI, EDX, ESI, ESP, GivesBack, Hypothesis, HypothesisSet, Kind, MOST_LEFT,
    Preservation, Put, Received, StackDelta, VisitOrder,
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
    let (list, refused, _) = effects_and_work(data, limits);
    (list, refused)
}

/// [`effects_with`], with the work that they took.
fn effects_and_work(
    data: &[u8],
    limits: (Limits, Option<CfgLimits>),
) -> (Vec<CallEffect>, Option<Exhaustion>, u64) {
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
    let work = effects_cfg.parent_mut().used().work;
    (list, effects.refused(), work)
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

const STACKS: [ReturnStack; 7] = [
    ReturnStack::Proven,
    ReturnStack::UnderAbi,
    ReturnStack::Assumed,
    ReturnStack::Unknown,
    ReturnStack::Moved,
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
                        ReturnStack::Unknown | ReturnStack::Moved => {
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
    // What the body takes back from its stack may be changed by the routine that it calls.
    let under_abi_and_private =
        under_abi.map(|(source, rests)| (source, rests.with(Hypothesis::PrivateFrame)));
    let assumed = Some((
        EffectEvidence::AbiAssumed,
        HypothesisSet::of(Hypothesis::AbiAssumed),
    ));
    // the call is at the fourth byte
    let cases: [(&str, Vec<u8>, ReturnStack, Option<_>); 35] = [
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
            ReturnStack::UnderAbi,
            under_abi_and_private,
        ),
        (
            "a call in a frame",
            [frame, &call[..], leave].concat(),
            ReturnStack::UnderAbi,
            under_abi_and_private,
        ),
        (
            "a frame after a call",
            [&[0x90, 0x90, 0x90], &call[..], &[0x55, 0x8b, 0xec], leave].concat(),
            ReturnStack::UnderAbi,
            under_abi,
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
            ReturnStack::UnderAbi,
            under_abi,
        ),
        // the call, push ebp; mov ebp, eax; pop ebp
        (
            "a call and another value of EBP that ESP does not take",
            [&[0x90; 3], &call[..], &[0x55, 0x8b, 0xe8, 0x5d], ret].concat(),
            ReturnStack::UnderAbi,
            under_abi,
        ),
        // test eax, eax; je +14, the frame with the call, then the short path
        (
            "a call in a frame on one path",
            [&[0x85, 0xc0, 0x74, 14], frame, &far[..], leave, ret].concat(),
            ReturnStack::UnderAbi,
            under_abi_and_private,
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
            ReturnStack::UnderAbi,
            under_abi,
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
            ReturnStack::UnderAbi,
            under_abi,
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
            ReturnStack::Moved,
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
            ReturnStack::Moved,
            None,
        ),
        // push eax; dec ecx; jne to the push
        (
            "a loop of pushes",
            [&[0x50, 0x49, 0x75, 0xfc], ret].concat(),
            ReturnStack::Moved,
            None,
        ),
        // enter 8, 0; leave; ret 4
        (
            "an enter, which is not followed",
            [&[0xc8, 8, 0, 0, 0xc9], ret].concat(),
            ReturnStack::Unknown,
            None,
        ),
        (
            "sub esp, eax; ret",
            [&[0x2b, 0xe0], ret].concat(),
            ReturnStack::Moved,
            None,
        ),
        (
            "and esp, -16; ret",
            [&[0x83, 0xe4, 0xf0], ret].concat(),
            ReturnStack::Moved,
            None,
        ),
        (
            "lea esp, [esp+edx*4]; ret",
            [&[0x8d, 0x24, 0x94], ret].concat(),
            ReturnStack::Moved,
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
            ReturnStack::Moved,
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
                && matches!(stack, ReturnStack::Unknown | ReturnStack::Moved)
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
            let moves = stack == ReturnStack::Moved && expected.is_none();
            assert_eq!(effect.summary().moves_stack, moves, "{name} {signature:?}");
        }
    }
}

/// A routine that only pushes below its return address writes nothing that its caller can have.
#[test]
fn a_body_says_whether_it_writes_in_memory() {
    let cases: [(&str, &[u8], bool); 13] = [
        ("nothing", &[], true),
        // push ebp; mov ebp, esp; push ebx; mov eax, [eax]; pop ebx; pop ebp
        (
            "a frame",
            &[0x55, 0x8b, 0xec, 0x53, 0x8b, 0x00, 0x5b, 0x5d],
            true,
        ),
        // cmp [eax], ecx
        ("a comparison", &[0x39, 0x08], true),
        // mov [eax], ecx
        ("a store", &[0x89, 0x08], false),
        // inc dword [eax]
        ("a change in place", &[0xff, 0x00], false),
        // push ecx; mov [esp], eax; pop ecx
        (
            "a store in its frame",
            &[0x51, 0x89, 0x04, 0x24, 0x59],
            false,
        ),
        // stosd
        ("an implicit store", &[0xab], false),
        // push ecx; pop dword [eax]
        ("a pop", &[0x51, 0x8f, 0x00], false),
        // pop ecx; push eax; mov eax, [esp]; pop edx; push ecx
        (
            "a push over the return address",
            &[0x59, 0x50, 0x8b, 0x04, 0x24, 0x5a, 0x51],
            false,
        ),
        // mov ecx, esp; mov esp, eax; push edx; mov esp, ecx
        (
            "a push elsewhere",
            &[0x8b, 0xcc, 0x8b, 0xe0, 0x52, 0x8b, 0xe1],
            false,
        ),
        // call eax
        ("a call", &[0xff, 0xd0], false),
        // bound eax, [ecx]
        ("a trap that may run more", &[0x62, 0x01], false),
        // int3
        ("an interruption", &[0xcc], false),
    ];
    for (name, code, expected) in cases {
        let mut pe = Pe::new();
        let effect = one(&mut pe, CALLEE, &[code, &[0xc3]].concat());
        assert_eq!(effect.summary().writes_nothing, expected, "{name}");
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
    with_call_of(&[0xc3], before, after)
}

/// A body that calls the routine with the code `inner` after `before`.
fn with_call_of(inner: &[u8], before: &[u8], after: &[u8]) -> CallEffect {
    let mut pe = Pe::new();
    pe.code(INNER, inner);
    let mut bytes = before.to_vec();
    bytes.extend(call(CALLEE + before.len() as u32, INNER));
    bytes.extend_from_slice(after);
    one(&mut pe, CALLEE, &bytes)
}

/// A jump to other code ends the body as a return does. A trap, a frame that it links or a jump that
/// nothing tells where it goes leaves nothing told.
#[test]
fn a_body_tells_what_it_leaves_before_it_jumps_to_other_code() {
    let five = [0xc7, 0x40, 8, 5, 0, 0, 0]; // mov dword [eax+8], 5
    let ends = |name: Option<&str>, target: u32, code: &[u8]| {
        let mut pe = Pe::new();
        pe.code(target, &[0xc3]);
        if let Some(name) = name {
            pe.export(name, target);
        }
        let mut bytes = [&five[..], code, &[0xe9]].concat();
        let next = CALLEE + bytes.len() as u32 + 4;
        bytes.extend(target.wrapping_sub(next).to_le_bytes());
        let left = one(&mut pe, CALLEE, &bytes).summary().left;
        left.writes().len()
    };
    let other = Some("@App@Other$qqrv");
    assert_eq!(ends(None, CALLER - 0x10, &[]), 1);
    assert_eq!(ends(other, INNER, &[]), 1);
    // test ecx, ecx; je over the next one
    let trap = [0x85, 0xc9, 0x74, 1, 0xcc];
    let open = [0x85, 0xc9, 0x74, 2, 0xff, 0xe2]; // jmp edx
    // mov fs:[0], esp
    let link = [0x64, 0x89, 0x25, 0, 0, 0, 0];
    for code in [&trap[..], &open, &link] {
        assert_eq!(ends(None, CALLER - 0x10, code), 0, "{code:02x?}");
        assert_eq!(ends(other, INNER, code), 0, "{code:02x?}");
    }
}

/// A body that jumps to other code after a call, and one that is only a jump to such a routine, leave
/// nothing when the routine called may return with a frame that it links, or is not in the code.
#[test]
fn a_body_that_calls_a_linker_leaves_nothing_before_a_jump() {
    let leaves = |called: Option<&[u8]>, only: bool| {
        let mut pe = Pe::new();
        let (out, real) = (CALLER - 0x10, if only { CALLEE - 0x40 } else { CALLEE });
        pe.code(out, &[0xc3]);
        pe.code(INNER, called.unwrap_or(&[0xc3]));
        let to = if called.is_some() { INNER } else { 0x10 };
        // push ebx; mov ebx, eax; the call; mov dword [ebx+8], 5; pop ebx; and jmp or ret
        let mut bytes = vec![0x53, 0x8b, 0xd8];
        bytes.extend(call(real + 3, to));
        bytes.extend([0xc7, 0x43, 8, 5, 0, 0, 0, 0x5b]);
        let jump =
            |at: u32, to: u32| [&[0xe9][..], &to.wrapping_sub(at + 5).to_le_bytes()].concat();
        if only {
            bytes.push(0xc3);
            pe.code(real, &bytes);
            bytes = jump(CALLEE, real);
        } else {
            bytes.extend(jump(real + bytes.len() as u32, out));
        }
        one(&mut pe, CALLEE, &bytes).summary().left.writes().len()
    };
    for only in [false, true] {
        assert_eq!(leaves(Some(&[0xc3]), only), 1, "{only}");
        // mov fs:[0], esp; ret
        let link = [0x64, 0x89, 0x25, 0, 0, 0, 0, 0xc3];
        assert_eq!(leaves(Some(&link), only), 0, "{only}");
        assert_eq!(leaves(None, only), 0, "{only}");
    }
}

/// The code where many routines only jump is read once, and what it leaves does not depend on
/// whether a call goes to it before.
#[test]
fn the_code_that_many_routines_jump_to_is_read_once() {
    const LONG: usize = 1_000;
    let real = CALLEE + 0x200;
    let asked = |body: &[u8], targets: &[u32]| {
        let mut pe = Pe::new();
        pe.export("@App@Real$qqrv", real);
        pe.code(real, body);
        for at in 0..8 {
            let stub = CALLEE + 16 * at;
            let to = real.wrapping_sub(stub + 5).to_le_bytes();
            pe.code(stub, &[&[0xe9][..], &to].concat());
        }
        caller(&mut pe, targets);
        let (effects, refused, work) = effects_and_work(&pe.build(), generous());
        assert_eq!(refused, None);
        (effects, work)
    };
    let five = [0xc7, 0x40, 8, 5, 0, 0, 0]; // mov dword [eax+8], 5
    let long = [&[0x90; LONG][..], &five, &[0xc3]].concat();
    let stubs: Vec<_> = (0..8).map(|at| CALLEE + 16 * at).collect();
    let (first, one) = asked(&long, &stubs[..1]);
    let (all, eight) = asked(&long, &stubs);
    assert!(one > LONG as u64, "{one}");
    assert!((eight - one) / 7 < LONG as u64 / 2, "{one} {eight}");
    for effect in &all {
        assert_eq!(effect.summary().left, first[0].summary().left);
        assert_eq!(effect.summary().left.writes().len(), 1);
    }
    // mov fs:[0], esp, which refuses what the code leaves
    let link = [&[0x64, 0x89, 0x25, 0, 0, 0, 0][..], &five, &[0xc3]].concat();
    for body in [&long, &link] {
        let (stub, _) = asked(body, &[stubs[0], real, stubs[1]]);
        let (direct, _) = asked(body, &[real, stubs[1], stubs[0]]);
        let summaries = |list: &[CallEffect], order: [usize; 3]| {
            order.map(|at| {
                let mut summary = list[at].summary();
                // where the list of the cache has its writes depends on what was read before
                summary.may.first = 0;
                summary
            })
        };
        assert_eq!(summaries(&stub, [0, 1, 2]), summaries(&direct, [2, 0, 1]));
    }
}

/// The writes of the callee `bytes` in what it received in EAX, each at its distance.
fn left_by_eax(bytes: &[u8]) -> Vec<(i32, Option<u32>)> {
    let left = one(&mut Pe::new(), CALLEE, bytes).summary().left;
    let writes = left.writes().iter();
    assert!(left.is_empty() || left.base() == Received::Register(EAX));
    let number = |put: Put| match put {
        Put::Number(number) => number,
        Put::Received(..) => panic!("{put:?}"),
    };
    writes
        .map(|one| (one.disp, one.value.map(number)))
        .collect()
}

/// A value that comes from no memory and that the dataflow does not know is another one. One that a
/// load may bring is told only when the dataflow knows it.
#[test]
fn a_body_tells_the_values_that_it_only_writes() {
    /// The value told of a write, if any is.
    type Written = Option<Option<u32>>;
    let (five, other, nothing) = (Some(Some(5)), Some(None), None);
    // mov ecx, 5; mov edx, 6; test eax, eax; and mov [eax+8], ecx
    let numbers = [0xb9, 5, 0, 0, 0, 0xba, 6, 0, 0, 0, 0x85, 0xc0];
    let store = [0x89, 0x48, 8];
    // test edx, edx; je to the next instruction
    let ways = [0x85, 0xd2, 0x74, 0];
    let cases: [(&str, Vec<u8>, Written); 21] = [
        // push 5; pop [eax+8]
        ("a pop", vec![0x6a, 5, 0x8f, 0x40, 8], five),
        (
            "a pop in another block",
            [&[0x6a, 5][..], &ways, &[0x8f, 0x40, 8]].concat(),
            five,
        ),
        // lock xadd [eax+8], ecx
        (
            "an exchange that adds",
            vec![0xf0, 0x0f, 0xc1, 0x48, 8],
            nothing,
        ),
        // push [edx]; pop [eax+8]
        ("a pop of a load", vec![0xff, 0x32, 0x8f, 0x40, 8], nothing),
        // push edx; pop [eax+8]
        ("a pop of a register", vec![0x52, 0x8f, 0x40, 8], nothing),
        ("movd", vec![0x66, 0x0f, 0x7e, 0x40, 8], other),
        ("fstp of 4 bytes", vec![0xd9, 0x58, 8], other),
        // a write of another size than a dword is another value too
        ("fstp of 8 bytes", vec![0xdd, 0x58, 8], other),
        ("movq", vec![0x66, 0x0f, 0xd6, 0x40, 8], other),
        ("a byte", vec![0xc6, 0x40, 8, 0], other),
        ("a word", vec![0x66, 0xc7, 0x40, 8, 0, 0], other),
        // mov ecx, 5; mov [eax+8], cl
        (
            "a part of a number",
            vec![0xb9, 5, 0, 0, 0, 0x88, 0x48, 8],
            other,
        ),
        // mov [eax+8], cl
        ("a part of a register", vec![0x88, 0x48, 8], nothing),
        // lea edi, [eax+8]
        ("stosd", vec![0x8d, 0x78, 8, 0xab], other),
        ("rep stosd", vec![0x8d, 0x78, 8, 0xf3, 0xab], nothing),
        ("movsd", vec![0x8d, 0x78, 8, 0xa5], nothing),
        // add [eax+8], ecx
        ("a sum", vec![0x01, 0x48, 8], nothing),
        // cmove ecx, edx
        (
            "one of two numbers",
            [&numbers[..], &[0x0f, 0x44, 0xca], &store].concat(),
            other,
        ),
        (
            "one of two numbers in another block",
            [&numbers[..], &[0x0f, 0x44, 0xca], &ways, &store].concat(),
            other,
        ),
        // cmove ecx, ebx
        (
            "a number or a register",
            [&numbers[..], &[0x0f, 0x44, 0xcb], &store].concat(),
            nothing,
        ),
        // je over mov [eax+8], ecx; jmp over movd
        (
            "one of two writes",
            [
                &numbers[..],
                &[0x74, 5],
                &store,
                &[0xeb, 5, 0x66, 0x0f, 0x7e, 0x40, 8],
            ]
            .concat(),
            other,
        ),
    ];
    for (name, bytes, expected) in cases {
        let alone: Vec<_> = expected.into_iter().map(|value| (8, value)).collect();
        assert_eq!(
            left_by_eax(&[&bytes[..], &[0xc3]].concat()),
            alone,
            "{name}"
        );
        // a repeated one may write there too
        if name == "rep stosd" {
            continue;
        }
        // mov dword [eax+16], 9, so that the body is read whatever the other write is
        let read = [&[0xc7, 0x40, 16, 9, 0, 0, 0][..], &bytes, &[0xc3]].concat();
        let both = [alone, vec![(16, Some(9))]].concat();
        assert_eq!(left_by_eax(&read), both, "{name}, after another write");
    }
}

/// A write that only puts a value is told by the received ESP or EBP too, whatever the distance is
/// from the register that has the address.
#[test]
fn a_body_tells_what_it_only_writes_by_esp_and_by_ebp() {
    let left = |bytes: &[u8]| {
        let left = one(&mut Pe::new(), CALLEE, bytes).summary().left;
        let writes = left.writes().iter();
        let writes: Vec<_> = writes
            .map(|one| match one.value {
                Some(Put::Received(..)) => panic!("{one:?}"),
                Some(Put::Number(number)) => (one.disp, one.size, Some(number)),
                None => (one.disp, one.size, None),
            })
            .collect();
        (left.base(), writes)
    };
    let eight = |base| (base, vec![(8, 4, None)]);
    let movd = |tail: &[u8]| [&[0x66, 0x0f, 0x7e][..], tail].concat();
    // push ebp; push eax; pop ebp; movd [ebp-8], xmm0, with eax+16 in ebp; pop ebp; ret
    let by_ebp = [
        &[0x55, 0x8d, 0x40, 16, 0x50, 0x5d][..],
        &movd(&[0x45, 0xf8]),
        &[0x5d, 0xc3],
    ];
    assert_eq!(left(&by_ebp.concat()), eight(Received::Register(EAX)));
    // push 5; pop [ebp-8] in the place of the movd
    let popped = [
        &[0x55, 0x8d, 0x40, 16, 0x50, 0x5d][..],
        &[0x6a, 5, 0x8f, 0x45, 0xf8, 0x5d, 0xc3],
    ];
    let five = (Received::Register(EAX), vec![(8, 4, Some(5))]);
    assert_eq!(left(&popped.concat()), five);
    // mov ecx, 8; movd [esp+ecx], xmm0; ret
    let by_index = [&[0xb9, 8, 0, 0, 0][..], &movd(&[0x04, 0x0c]), &[0xc3]];
    assert_eq!(left(&by_index.concat()), eight(Received::Register(ESP)));
    // add esp, 8; movd [esp], xmm0; sub esp, 8; ret
    let by_sum = [
        &[0x83, 0xc4, 8][..],
        &movd(&[0x04, 0x24]),
        &[0x83, 0xec, 8, 0xc3],
    ];
    assert_eq!(left(&by_sum.concat()), eight(Received::Register(ESP)));
    // a local of the body is no place of the caller
    let local = [
        &[0x55, 0x8b, 0xec, 0x51][..],
        &movd(&[0x45, 0xfc]),
        &[0x59, 0x5d, 0xc3],
    ];
    assert_eq!(left(&local.concat()).1, []);
    // movq [eax+8], xmm0; and mov byte [eax+8], 0, on one of two paths
    let movq = [0x66, 0x0f, 0xd6, 0x40, 8];
    let wide = (Received::Register(EAX), vec![(8, 8, None)]);
    assert_eq!(left(&[&movq[..], &[0xc3]].concat()), wide);
    let paths = [
        &[0x85, 0xd2, 0x74, 6][..],
        &[0xc6, 0x40, 8, 0, 0xeb, 5],
        &movq,
        &[0xc3],
    ];
    let least = (Received::Register(EAX), vec![(8, 1, None)]);
    assert_eq!(left(&paths.concat()), least);
}

/// A write of more than a dword leaves each of its dwords, whatever another write does to the others,
/// and the order of the paths says nothing.
#[test]
fn a_body_tells_each_dword_of_a_wider_write() {
    let left = |bytes: &[&[u8]]| {
        let left = one(&mut Pe::new(), CALLEE, &bytes.concat()).summary().left;
        assert_eq!(left.cut(), None);
        let writes = left.writes().iter();
        writes
            .map(|one| (one.disp, one.size, one.value))
            .collect::<Vec<_>>()
    };
    let movq: &[u8] = &[0x66, 0x0f, 0xd6, 0x40, 8]; // movq [eax+8], xmm0
    let dword: &[u8] = &[0xc7, 0x40, 8, 5, 0, 0, 0]; // mov dword [eax+8], 5
    let second: &[u8] = &[0xc7, 0x40, 12, 5, 0, 0, 0]; // mov dword [eax+12], 5
    let ret: &[u8] = &[0xc3];
    let cases: [(&str, &[&[u8]], Vec<_>); 6] = [
        (
            // Who asks what is at 6 takes the first one that starts there.
            "a dword in two of them after a word",
            // mov word [eax+6], 5; mov dword [eax+6], 5
            &[
                &[0x66, 0xc7, 0x40, 6, 5, 0],
                &[0xc7, 0x40, 6, 5, 0, 0, 0],
                ret,
            ],
            vec![(6, 4, Some(Put::Number(5))), (6, 2, None)],
        ),
        (
            "a dword after it",
            &[movq, dword, ret],
            vec![(8, 4, Some(Put::Number(5))), (12, 4, None)],
        ),
        (
            "a byte after it",
            // mov byte [eax+8], 0
            &[movq, &[0xc6, 0x40, 8, 0], ret],
            vec![(8, 8, None)],
        ),
        (
            "a load after it",
            // mov ecx, [edx]; mov [eax+8], ecx
            &[movq, &[0x8b, 0x0a, 0x89, 0x48, 8], ret],
            vec![(12, 4, None)],
        ),
        (
            "16 bytes",
            // movups [eax+8], xmm0
            &[&[0x0f, 0x11, 0x40, 8], ret],
            vec![(8, 16, None)],
        ),
        (
            "10 bytes",
            // fstp tbyte [eax+8]
            &[&[0xdb, 0x78, 8], ret],
            vec![(8, 10, None)],
        ),
    ];
    for (name, bytes, expected) in cases {
        assert_eq!(left(bytes), expected, "{name}");
    }
    // test edx, edx; je over the first one and a jmp over the other
    let either = |one: &[&[u8]], other: &[&[u8]]| {
        let (one, other) = (one.concat(), other.concat());
        let over = [0x85, 0xd2, 0x74, one.len() as u8 + 2];
        left(&[&over, &one, &[0xeb, other.len() as u8], &other, ret])
    };
    for (other, expected) in [
        (&[dword][..], vec![(8, 4, None)]),
        (&[dword, second], vec![(8, 8, None)]),
    ] {
        assert_eq!(either(&[movq], other), expected);
        assert_eq!(either(other, &[movq]), expected);
    }
    // A number next to it keeps its own size.
    let after: &[u8] = &[0x66, 0x0f, 0xd6, 0x40, 12]; // movq [eax+12], xmm0
    let number = (8, 4, Some(Put::Number(5)));
    assert_eq!(left(&[dword, after, ret]), [number, (12, 8, None)]);
    // movups [eax+disp], xmm0, over more dwords than a routine is told to leave
    let store = |at: u32| [&[0x0f, 0x11, 0x80][..], &at.wrapping_mul(16).to_le_bytes()].concat();
    let many: Vec<u8> = (0..15).flat_map(store).collect();
    assert_eq!(left(&[&many, ret]), [(0, 240, None)]);
    // The same below the pointer, across it, and by words, in both orders.
    for from in [-15_i32, -5] {
        let many: Vec<u8> = (from..from + 10).flat_map(|at| store(at as u32)).collect();
        assert_eq!(left(&[&many, ret]), [(16 * from, 160, None)]);
    }
    // mov word [eax+disp], 5
    let word = |at: u32| [&[0x66, 0xc7, 0x80][..], &(2 * at).to_le_bytes(), &[5, 0]].concat();
    let up: Vec<u8> = (0..100).flat_map(word).collect();
    let down: Vec<u8> = (0..100).rev().flat_map(word).collect();
    assert_eq!(left(&[&up, ret]), [(0, 200, None)]);
    assert_eq!(left(&[&down, ret]), [(0, 200, None)]);
    // mov dword [eax+disp], 5, in every other dword of what was cleared, which is one write with them
    let field = |at: u32| [&[0xc7, 0x80][..], &(8 * at).to_le_bytes(), &[5, 0, 0, 0]].concat();
    let fields = |count: u32| (0..count).flat_map(field).collect::<Vec<_>>();
    let cleared = left(&[&many, &fields(30), ret]);
    assert_eq!(cleared.len(), 31);
    for (at, one) in cleared.into_iter().enumerate() {
        let expected = match at {
            0 => (0, 4, Some(Put::Number(5))),
            1 => (4, 236, None),
            _ => (8 * (at as i32 - 1), 4, Some(Put::Number(5))),
        };
        assert_eq!(one, expected);
    }
    // One more than there is room for is a limit that the summary tells.
    let few: Vec<u8> = (0..17).flat_map(store).collect();
    for (count, cut) in [(31, false), (32, true)] {
        let bytes = [&few[..15 * 7], &fields(30), &field(31)[..], &field(32)].concat();
        let bytes = [&bytes[..bytes.len() - 10 * (32 - count)], ret].concat();
        let left = one(&mut Pe::new(), CALLEE, &bytes).summary().left;
        assert_eq!(left.cut().is_some(), cut, "{count}");
    }
}

/// What the routine received and leaves over a part of a wider write is told, since no return has
/// the number that was there before it. One that only some paths leave says that the others have it.
#[test]
fn a_body_tells_what_it_received_over_a_wider_write() {
    let left = |bytes: &[&[u8]]| {
        let left = one(&mut Pe::new(), CALLEE, &bytes.concat()).summary().left;
        let writes = left.writes().iter();
        writes
            .map(|one| (one.disp, one.size, one.value, one.or_other))
            .collect::<Vec<_>>()
    };
    let wide: &[u8] = &[0x0f, 0x11, 0x00]; // movups [eax], xmm0
    let word: &[u8] = &[0x66, 0xc7, 0x40, 4, 5, 0]; // mov word [eax+4], 5
    let dword: &[u8] = &[0xc7, 0x40, 4, 5, 0, 0, 0]; // mov dword [eax+4], 5
    let given: &[u8] = &[0x89, 0x50, 4]; // mov [eax+4], edx
    let over: &[u8] = &[0x85, 0xd2, 0x74, 3]; // test edx, edx; je past it
    let ret: &[u8] = &[0xc3];
    let value = Some(Put::Received(Received::Register(EDX), 0));
    let edx = (4, 4, value, false);
    let cleared = (0, 16, None, false);
    assert_eq!(left(&[wide, given, ret]), [cleared, edx]);
    assert_eq!(left(&[word, given, ret]), [edx]);
    assert_eq!(left(&[dword, given, ret]), [edx]);
    let edx = (4, 4, value, true);
    assert_eq!(left(&[wide, over, given, ret]), [cleared, edx]);
    assert_eq!(left(&[word, over, given, ret]), [edx]);
    assert_eq!(left(&[wide, given, wide, ret]), [cleared]);
    // mov [eax+4], ecx, which is another one
    let other: &[u8] = &[0x89, 0x48, 4];
    let ecx = (4, 4, Some(Put::Received(Received::Register(ECX), 0)), true);
    assert_eq!(left(&[given, over, other, ret]), [ecx, edx]);
    assert_eq!(left(&[wide, given, over, other, ret]), [cleared, ecx, edx]);
    // Both, and the number of the paths that go over them.
    let over_two = [0x85, 0xd2, 0x74, 10];
    let two = [&over_two[..], given, over, other];
    let all = [cleared, ecx, edx];
    assert_eq!(left(&[wide, &two.concat(), ret]), all);
}

/// What a routine received keeps its value when there is no room, since it may be what was there.
#[test]
fn a_body_leaves_out_what_it_received_and_not_its_value() {
    for (count, is_cut) in [(31, false), (32, true)] {
        // movups [eax+at], xmm0 over 160 bytes
        let clear = (0..10_u32).flat_map(|at| {
            let code = [0x0f, 0x11, 0x80].into_iter();
            code.chain((16 * at).to_le_bytes())
        });
        // mov [eax+at], edx
        let given = (1..=count).flat_map(|at: u32| {
            let code = [0x89, 0x90].into_iter();
            code.chain((4 * at).to_le_bytes())
        });
        let code: Vec<u8> = clear.chain(given).chain([0xc3]).collect();
        let left = one(&mut Pe::new(), CALLEE, &code).summary().left;
        assert_eq!(left.cut().is_some(), is_cut);
        let values = left.writes().iter().filter(|write| write.value.is_some());
        let blocks = MOST_LEFT - values.count();
        assert_eq!((left.writes().len(), blocks), (MOST_LEFT, 1));
    }
}

/// What another write goes over on every way to a return is told by no path, also when that one is in
/// another block. A number in a part of it is enough.
#[test]
fn a_body_tells_nothing_of_what_it_clears_later() {
    let left = |bytes: &[&[u8]]| {
        let left = one(&mut Pe::new(), CALLEE, &bytes.concat()).summary().left;
        let writes = left.writes().iter();
        writes
            .map(|one| (one.disp, one.size, one.value))
            .collect::<Vec<_>>()
    };
    let wide: &[u8] = &[0x0f, 0x11, 0x00]; // movups [eax], xmm0
    let word: &[u8] = &[0x66, 0xc7, 0x40, 6, 5, 0]; // mov word [eax+6], 5
    let dword: &[u8] = &[0xc7, 0x40, 4, 5, 0, 0, 0]; // mov dword [eax+4], 5
    let given: &[u8] = &[0x89, 0x50, 4]; // mov [eax+4], edx
    let some: &[u8] = &[0x85, 0xc9, 0x74, 1, 0x90]; // test ecx, ecx; je +1; nop
    let ret: &[u8] = &[0xc3];
    let five = Some(Put::Number(5));
    for (last, expected) in [
        (wide, (0, 16, None)),
        (word, (6, 2, None)),
        (dword, (4, 4, five)),
    ] {
        assert_eq!(left(&[given, some, last, ret]), [expected]);
        // test ecx, ecx; je over it, so that some path has no other
        let over = [0x85, 0xc9, 0x74, 3];
        assert_eq!(left(&[&over, given, last, ret]), [expected]);
        // dec ecx; jne back to it
        let turn = [0x49, 0x75, 0xfa];
        assert_eq!(left(&[given, &turn, last, ret]), [expected]);
    }
    // The two returns, one with what was received and the other with the number.
    let over = [0x85, 0xc9, 0x74, 1];
    let edx = Some(Put::Received(Received::Register(EDX), 0));
    assert_eq!(left(&[given, &over, ret, dword, ret]), [(4, 4, edx)]);
}

/// A dword changes when each path writes a number in some part of it, whatever the size of each write
/// is and whichever other dword it goes over too.
#[test]
fn a_body_tells_a_dword_that_each_path_changes_in_part() {
    let left = |bytes: &[&[u8]]| {
        let left = one(&mut Pe::new(), CALLEE, &bytes.concat()).summary().left;
        let writes = left.writes().iter();
        writes
            .map(|one| (one.disp, one.size, one.value))
            .collect::<Vec<_>>()
    };
    let either = |one: &[u8], other: &[u8]| {
        // test edx, edx; je over the first one and a jmp over the other
        let over = [0x85, 0xd2, 0x74, one.len() as u8 + 2];
        left(&[&over, one, &[0xeb, other.len() as u8], other, &[0xc3]])
    };
    let dword = |at: u8| [0xc7, 0x40, at, 5, 0, 0, 0]; // mov dword [eax+at], 5
    let word = |at: u8| [0x66, 0xc7, 0x40, at, 5, 0]; // mov word [eax+at], 5
    let cases: [(&[u8], &[u8], &[_]); 6] = [
        (&dword(4), &word(6), &[(6, 2, None)]),
        // mov [eax+6], edx, which is in two dwords, and the other path changes only the first
        (&[0x89, 0x50, 6], &word(6), &[]),
        (&word(4), &word(6), &[(4, 4, None)]),
        // The number of the dword that starts in the middle is not the one of a return.
        (&dword(4), &dword(6), &[(6, 2, None)]),
        (&word(2), &dword(4), &[]),
        // mov word [eax+4], cx, which may be what was there
        (&dword(4), &[0x66, 0x89, 0x48, 4], &[]),
    ];
    for (one, other, expected) in cases {
        assert_eq!(either(one, other), expected, "{one:x?} {other:x?}");
        assert_eq!(either(other, one), expected, "{other:x?} {one:x?}");
    }
    let five = Some(Put::Number(5));
    let next = [(8, 4, five), (6, 2, None)];
    assert_eq!(left(&[&word(6), &dword(8), &[0xc3]]), [next[1], next[0]]);
    // A dword that starts in the middle of another keeps its number, and the other is told with it.
    let middle = [(0, 4, None), (2, 4, five)];
    assert_eq!(left(&[&word(0), &dword(2), &[0xc3]]), middle);
    let middle = [(2, 4, five), (4, 4, None)];
    assert_eq!(left(&[&word(6), &dword(2), &[0xc3]]), middle);
    // mov [edx], ecx, and mov ecx, [edx]; mov [ecx], eax, which may go over what was there
    for other in [&[0x89, 0x0a][..], &[0x8b, 0x0a, 0x89, 0x01]] {
        assert_eq!(left(&[&word(4), other, &word(6), &[0xc3]]), [(6, 2, None)]);
    }
    // test edx, edx; je to the next one, which is of another block
    let over = [0x85, 0xd2, 0x74, 0];
    assert_eq!(
        left(&[&word(6), &over, &dword(8), &[0xc3]]),
        [next[1], next[0]]
    );
}

/// The bytes of a dword of each path of random writes say when it changes, and with what.
#[test]
fn what_a_body_leaves_is_what_the_bytes_of_every_path_say() {
    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    enum Byte {
        Kept,
        Number(u8),
        Some,
        Given(u8),
        Unknown,
    }
    /// What a path leaves in a dword.
    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    enum Dword {
        Number,
        Given(u8),
        Other,
    }
    /// The code of a block and what it writes, by the first byte.
    type Block = (Vec<u8>, Vec<(usize, Vec<Byte>)>);
    let mut seed = 0x9e37_79b9_7f4a_7c15_u64;
    let mut below = move |count: u64| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed >> 20) % count
    };
    let mut seen = [0; 6];
    for round in 0..12000 {
        // The dwords of each write are the ones of the caller, so all that changes is told.
        let aligned = round % 2 == 0;
        let mut parts: [Block; 6] = Default::default();
        for (code, writes) in &mut parts {
            for _ in 0..below(4) {
                let at = below(17) as u8;
                let start = if aligned { at & !3 } else { at };
                let number = below(3) as u8;
                let known = |size: usize| {
                    let zeros = (1..size).map(|_| Byte::Number(0));
                    std::iter::once(Byte::Number(number)).chain(zeros).collect()
                };
                let (bytes, at, left): (Vec<u8>, _, _) = match below(9) {
                    0 => (vec![0xc6, 0x40, at, number], at, known(1)),
                    1 => (vec![0x66, 0xc7, 0x40, at, number, 0], at, known(2)),
                    2 | 3 => (vec![0xc7, 0x40, start, number, 0, 0, 0], start, known(4)),
                    4 => (vec![0x66, 0x0f, 0xd6, 0x40, at], at, vec![Byte::Some; 8]),
                    5 => (vec![0x0f, 0x11, 0x40, at], at, vec![Byte::Some; 16]),
                    // mov [eax+start], ecx, with what was read
                    6 => (vec![0x89, 0x48, start], start, vec![Byte::Unknown; 4]),
                    // mov [eax+start], edx or ebx
                    7 => (vec![0x89, 0x50, start], start, vec![Byte::Given(EDX); 4]),
                    _ => (vec![0x89, 0x58, start], start, vec![Byte::Given(EBX); 4]),
                };
                code.extend(bytes);
                writes.push((at.into(), left));
            }
        }
        let codes = parts.each_ref().map(|(code, _)| &code[..]);
        // test edx, edx; je over the first one and a jmp over the other
        let either = |one: &[u8], other: &[u8]| {
            let over = [0x85, 0xd2, 0x74, one.len() as u8 + 2];
            [&over, one, &[0xeb, other.len() as u8], other].concat()
        };
        let code = [
            &[0x8b, 0x0a], // mov ecx, [edx]
            codes[0],
            &either(codes[1], codes[2]),
            codes[3],
            &either(codes[4], &[]),
            codes[5],
            &[0xc3],
        ];
        let left = one(&mut Pe::new(), CALLEE, &code.concat()).summary().left;
        assert_eq!(left.cut(), None);
        let ways: [&[usize]; 4] = [
            &[0, 1, 3, 4, 5],
            &[0, 1, 3, 5],
            &[0, 2, 3, 4, 5],
            &[0, 2, 3, 5],
        ];
        let paths = ways.map(|way| {
            let mut bytes = [Byte::Kept; 40];
            for (at, left) in way.iter().flat_map(|&part| &parts[part].1) {
                bytes[*at..at + left.len()].copy_from_slice(left);
            }
            bytes
        });
        let leaves = |path: &[Byte; 40], at: usize| {
            let bytes = &path[at..at + 4];
            let is_number = |byte: &Byte| matches!(byte, Byte::Number(_) | Byte::Some);
            match bytes[0] {
                _ if bytes.iter().any(is_number) => Dword::Number,
                Byte::Given(reg) if bytes == [Byte::Given(reg); 4] => Dword::Given(reg),
                _ => Dword::Other,
            }
        };
        let writes = left.writes();
        // The registers that the summary tells of the dword at `at`, and whether it tells it whole.
        let told = |at: usize| {
            let own = writes.iter().filter(|write| write.disp as usize == at);
            let own = own.filter_map(|write| match write.value? {
                Put::Number(_) => None,
                Put::Received(Received::Register(reg), 0) => Some((reg, write.or_other)),
                value => panic!("{value:?}"),
            });
            own.collect::<Vec<_>>()
        };
        let has_value = |at: usize| {
            let mut values = writes.iter().filter(|write| write.value.is_some());
            values.any(|write| (at..at + 4).contains(&(write.disp as usize)))
        };
        for write in writes {
            let at = write.disp as usize;
            match write.value {
                Some(Put::Number(number)) => {
                    let expected = number.to_le_bytes().map(Byte::Number);
                    for path in &paths {
                        assert_eq!(path[at..at + 4], expected, "{write:?}");
                    }
                    seen[0] += 1;
                }
                Some(Put::Received(..)) => {
                    let own = told(at);
                    let is_told = |path: &[Byte; 40]| match leaves(path, at) {
                        Dword::Number => own[0].1,
                        Dword::Given(reg) => own.iter().any(|&(own, _)| own == reg),
                        Dword::Other => false,
                    };
                    assert!(paths.iter().all(is_told), "{own:?} {paths:?}");
                    seen[own.len().min(2)] += 1;
                }
                None => {
                    let end = at + usize::from(write.size);
                    for dword in (at / 4 * 4..end).step_by(4) {
                        // The bytes of a value inside it are of that one.
                        let near = dword.saturating_sub(3)..=dword;
                        let changed = |path: &[Byte; 40]| leaves(path, dword) == Dword::Number;
                        assert!(
                            near.into_iter().any(has_value) || paths.iter().all(changed),
                            "{write:?} {writes:?} {paths:?}"
                        );
                    }
                    seen[3] += 1;
                }
            }
        }
        for dword in (0..40).step_by(4).filter(|_| aligned) {
            let paths = paths.each_ref().map(|path| leaves(path, dword));
            let own = told(dword);
            if paths.contains(&Dword::Other) {
                let is_over = |write: &dataflow::Write| {
                    let at = write.disp as usize;
                    at < dword + 4 && at + usize::from(write.size) > dword
                };
                assert!(!writes.iter().any(is_over), "{dword}: {writes:?} {paths:?}");
                continue;
            }
            let given = [EBX, EDX].map(|reg| paths.contains(&Dword::Given(reg)));
            let count = given.iter().filter(|&&given| given).count();
            let or_other = count > 1 || paths.contains(&Dword::Number);
            let expected = [EBX, EDX].iter().zip(given).filter(|(_, given)| *given);
            let expected: Vec<_> = expected.map(|(&reg, _)| (reg, or_other)).collect();
            assert_eq!(own, expected, "{dword}: {writes:?} {paths:?}");
            let is_over = |write: &dataflow::Write| {
                let at = write.disp as usize;
                at < dword + 4 && at + usize::from(write.size) > dword
            };
            assert!(writes.iter().any(is_over), "{dword}: {writes:?} {paths:?}");
            seen[4 + usize::from(or_other && count > 0)] += 1;
        }
    }
    assert!(seen.iter().all(|&count| count > 200), "{seen:?}");
}

/// A write by `fs` that is of no exception frame of the flow keeps the body from being exact. What
/// it leaves is told when it returns with no frame linked.
#[test]
fn a_body_that_writes_in_the_block_of_the_thread_tells_what_it_leaves() {
    let five = [0xc7, 0x40, 8, 5, 0, 0, 0]; // mov dword [eax+8], 5
    // mov dword fs:[14h], 0; and the same with a trap that test ecx, ecx; je goes over
    let field = [0x64, 0xc7, 0x05, 0x14, 0, 0, 0, 0, 0, 0, 0];
    let trap = [0x85, 0xc9, 0x74, 1, 0xcc];
    let link = [0x64, 0x89, 0x25, 0, 0, 0, 0]; // mov fs:[0], esp
    let left = |code: &[&[u8]]| left_by_eax(&[&five[..], &code.concat(), &[0xc3]].concat());
    assert_eq!(left(&[&field]), [(8, Some(5))]);
    assert_eq!(left(&[&field, &trap]), []);
    assert_eq!(left(&[&link]), []);
}

/// A body that ends in other code is read further only when it may leave a number, and the search
/// of the block of each jump is paid for.
#[test]
fn the_costs_of_a_body_that_jumps_to_other_code() {
    let work = |code: &[u8]| {
        let mut pe = Pe::new();
        let mut bytes = [code, &[0xe9]].concat();
        let next = CALLEE + bytes.len() as u32 + 4;
        bytes.extend((CALLER - 0x10).wrapping_sub(next).to_le_bytes());
        pe.code(CALLER - 0x10, &[0xc3]);
        pe.code(CALLEE, &bytes);
        caller(&mut pe, &[CALLEE]);
        effects_and_work(&pe.build(), generous()).2
    };
    let costs = [
        work(&[0x8b, 0xc1]),                // mov eax, ecx
        work(&[0xc7, 0x40, 8, 5, 0, 0, 0]), // mov dword [eax+8], 5
    ];
    assert_eq!(costs, [297, 606]);
}

/// The returns have in EAX what the body received there, or a number, only when each of them shows it.
#[test]
fn a_body_tells_what_it_gives_back_in_eax() {
    use GivesBack::{Number, NumberOrReceived, Object, ObjectOrReceived, Received, Unshown};
    let number = [0xb8, 5, 0, 0, 0]; // mov eax, 5
    // push ebp; mov ebp, esp; the code; pop ebp; ret
    let framed = |code: &[u8]| [&[0x55, 0x8b, 0xec][..], code, &[0x5d, 0xc3]].concat();
    // test edx, edx; je over the number
    let branch = [&[0x85, 0xd2, 0x74, 5][..], &number].concat();
    let both = [&number[..], &branch].concat();
    let cases: [(&str, &[u8], GivesBack); 18] = [
        ("nothing", &[], Received),
        ("a number", &number, Number(5)),
        (
            "a number by ecx",
            &[0xb9, 5, 0, 0, 0, 0x8b, 0xc1],
            Number(5),
        ),
        ("a number by the stack", &[0x6a, 5, 0x58], Number(5)),
        ("an address", &[0x8d, 0x05, 5, 0, 0, 0], Number(5)),
        ("on one path", &branch, NumberOrReceived(5)),
        ("the same on both paths", &both, Number(5)),
        // mov ecx, eax; xor eax, eax; mov eax, ecx
        (
            "kept in ecx",
            &[0x8b, 0xc8, 0x33, 0xc0, 0x8b, 0xc1],
            Received,
        ),
        // mov ecx, eax; xor eax, eax; and lea eax, [ecx]; add eax, ecx; or eax, eax
        ("by lea", &[0x8b, 0xc8, 0x33, 0xc0, 0x8d, 0x01], Received),
        ("by or", &[0x0b, 0xc0], Received),
        ("by add", &[0x8b, 0xc8, 0x33, 0xc0, 0x03, 0xc1], Received),
        // mov ecx, eax; cmove eax, ecx
        ("by cmov", &[0x8b, 0xc8, 0x0f, 0x44, 0xc1], Received),
        // push eax; mov al, 1; pop eax
        ("kept in the stack", &[0x50, 0xb0, 1, 0x58], Received),
        ("a part", &[0xb0, 1], Unshown),              // mov al, 1
        ("a load", &[0x8b, 0x00], Unshown),           // mov eax, [eax]
        ("another register", &[0x8b, 0xc2], Unshown), // mov eax, edx
        ("a sum", &[0x83, 0xc0, 4], Unshown),         // add eax, 4
        ("another number", &[0x83, 0xc8, 0xff], Number(u32::MAX)), // or eax, -1
    ];
    for (name, code, gives) in cases {
        let plain = [code, &[0xc3]].concat();
        for body in [plain, framed(code)] {
            let found = one(&mut Pe::new(), CALLEE, &body).summary().gives_eax;
            assert_eq!(found, gives, "{name}, {body:02x?}");
        }
    }
    let around = |before: &[u8], after: &[u8]| with_call(before, after).summary().gives_eax;
    assert_eq!(around(&[], &[0xc3]), Unshown);
    assert_eq!(around(&[], &[&number[..], &[0xc3]].concat()), Number(5));
    // push eax; the call, which may have it as an argument; pop eax; ret
    assert_eq!(around(&[0x50], &[0x58, 0xc3]), Unshown);
    // What the call leaves in EBX is supposed by the convention.
    // push ebx; mov ebx, eax; the call; mov eax, ebx; pop ebx; ret
    let kept = around(&[0x53, 0x8b, 0xd8], &[0x8b, 0xc3, 0x5b, 0xc3]);
    assert_eq!(kept, Received);
    // What a body puts in the dword whose address it gives back.
    const AT: u32 = 0x0050_0000;
    let put = [0xc7, 0x05, 0, 0, 0x50, 0, 5, 0, 0, 0]; // mov dword [AT], 5
    let six = [0xc7, 0x05, 0, 0, 0x50, 0, 6, 0, 0, 0]; // mov dword [AT], 6
    let give = [0xb8, 0, 0, 0x50, 0]; // mov eax, AT
    let ret = [0xc3];
    let cases: [(&str, &[&[u8]], GivesBack); 17] = [
        ("a number", &[&put, &give], Object(5)),
        ("the last one", &[&six, &put, &give], Object(5)),
        // mov ecx, 5; mov [AT], ecx
        (
            "by ecx",
            &[&[0xb9, 5, 0, 0, 0, 0x89, 0x0d, 0, 0, 0x50, 0], &give],
            Object(5),
        ),
        // push ecx; pop ecx
        (
            "then one in the frame",
            &[&put, &[0x51, 0x59], &give],
            Object(5),
        ),
        // mov [edx], ecx
        (
            "then one anywhere",
            &[&put, &[0x89, 0x0a], &give],
            Number(AT),
        ),
        // mov [AT], ecx
        (
            "then an unknown one",
            &[&put, &[0x89, 0x0d, 0, 0, 0x50, 0], &give],
            Number(AT),
        ),
        // mov word [AT], 5
        (
            "half of it",
            &[&[0x66, 0xc7, 0x05, 0, 0, 0x50, 0, 5, 0], &give],
            Number(AT),
        ),
        // mov dword [AT+4], 5
        (
            "the next dword",
            &[&[0xc7, 0x05, 4, 0, 0x50, 0, 5, 0, 0, 0], &give],
            Number(AT),
        ),
        // test edx, edx; je past it
        (
            "on one path",
            &[&[0x85, 0xd2, 0x74, 10], &put, &give],
            Number(AT),
        ),
        ("nothing", &[&give], Number(AT)),
        // test edx, edx; jne past the ret
        (
            "an object or what was received",
            &[&[0x85, 0xd2, 0x75, 1], &ret, &put, &give],
            ObjectOrReceived(5),
        ),
        // test edx, edx; je past the ret
        (
            "the same in the other order",
            &[&[0x85, 0xd2, 0x74, 16], &put, &give, &ret],
            ObjectOrReceived(5),
        ),
        (
            "a number or what was received",
            &[&[0x85, 0xd2, 0x75, 1], &ret, &number],
            NumberOrReceived(5),
        ),
        // mov ecx, 5; cmove eax, ecx
        (
            "the same by cmov",
            &[&[0xb9, 5, 0, 0, 0, 0x0f, 0x44, 0xc1]],
            NumberOrReceived(5),
        ),
        // test edx, edx; jne to mov eax, 6; mov eax, 5; ret
        (
            "one of two numbers",
            &[&[0x85, 0xd2, 0x75, 6], &number, &ret, &[0xb8, 6, 0, 0, 0]],
            Unshown,
        ),
        // the same with add eax, 4 in the place of the last one
        (
            "a number or a sum",
            &[&[0x85, 0xd2, 0x75, 6], &number, &ret, &[0x83, 0xc0, 4]],
            Unshown,
        ),
        // two jumps, a number, what was received and the number again
        (
            "a number, what was received and the number",
            &[
                &[0x85, 0xd2, 0x75, 6],
                &number,
                &ret,
                &[0x85, 0xc9, 0x75, 1],
                &ret,
                &number,
            ],
            NumberOrReceived(5),
        ),
    ];
    for (name, code, gives) in cases {
        let body = [&code.concat()[..], &ret].concat();
        let found = one(&mut Pe::new(), CALLEE, &body).summary().gives_eax;
        assert_eq!(found, gives, "{name}");
    }
    assert_eq!(around(&put, &[&give[..], &ret].concat()), Number(AT));
}

/// A body also leaves what it received, with a number added to it.
#[test]
fn a_body_tells_what_it_leaves_of_what_it_received() {
    let of = |bytes: &[u8]| {
        let left = one(&mut Pe::new(), CALLEE, bytes).summary().left;
        let found = left.writes().iter().map(|one| (one.disp, one.value));
        (left.base(), found.collect::<Vec<_>>())
    };
    let put = |from, more| Some(Put::Received(from, more));
    let [eax, ecx, edx] = [EAX, ECX, EDX].map(Received::Register);
    let (esp, record) = (Received::Register(ESP), Received::Record);
    let nothing = (esp, vec![]);
    // mov [eax+8], ecx; ret
    assert_eq!(of(&[0x89, 0x48, 8, 0xc3]), (eax, vec![(8, put(ecx, 0))]));
    // xchg [eax+8], ecx; ret
    assert_eq!(of(&[0x87, 0x48, 8, 0xc3]), (eax, vec![(8, put(ecx, 0))]));
    // mov edx, ecx; mov [eax+8], edx; ret
    let copied = [0x8b, 0xd1, 0x89, 0x50, 8, 0xc3];
    assert_eq!(of(&copied), (eax, vec![(8, put(ecx, 0))]));
    // mov ecx, fs:[0]; mov [eax+8], ecx; ret
    let of_fs = [0x64, 0x8b, 0x0d, 0, 0, 0, 0, 0x89, 0x48, 8, 0xc3];
    assert_eq!(of(&of_fs), (eax, vec![(8, put(record, 0))]));
    // mov [esp+4], ecx; ret
    let argument = [0x89, 0x4c, 0x24, 4, 0xc3];
    assert_eq!(of(&argument), (esp, vec![(4, put(ecx, 0))]));
    // add esp, 12 or lea esp, [esp+12]; push ecx; sub esp, 8; ret
    for up in [&[0x83, 0xc4, 12][..], &[0x8d, 0x64, 0x24, 12]] {
        let pushed = [up, &[0x51, 0x83, 0xec, 8, 0xc3]].concat();
        assert_eq!(of(&pushed), (esp, vec![(8, put(ecx, 0))]));
    }
    // push ebp; mov ebp, esp; leave; add esp, 12; push ecx; sub esp, 8; ret
    let left = [
        0x55, 0x8b, 0xec, 0xc9, 0x83, 0xc4, 12, 0x51, 0x83, 0xec, 8, 0xc3,
    ];
    assert_eq!(of(&left), (esp, vec![(8, put(ecx, 0))]));
    // lea ecx, [esp+8]; mov [esp+12], ecx; ret
    let by_esp = [0x8d, 0x4c, 0x24, 8, 0x89, 0x4c, 0x24, 12, 0xc3];
    assert_eq!(of(&by_esp), (esp, vec![(12, put(esp, 8))]));
    // push ebp; mov ebp, esp; lea ecx, [ebp+16]; mov [ebp+12], ecx; pop ebp; ret
    let by_ebp = [0x55, 0x8b, 0xec, 0x8d, 0x4d, 16, 0x89, 0x4d, 12, 0x5d, 0xc3];
    assert_eq!(of(&by_ebp), (esp, vec![(8, put(esp, 12))]));
    // mov ecx, [esp+4]; add ecx, 4; mov [edx], ecx; ret
    let argument = [0x8b, 0x4c, 0x24, 4, 0x83, 0xc1, 4, 0x89, 0x0a, 0xc3];
    let given = put(Received::Argument(4), 4);
    assert_eq!(of(&argument), (edx, vec![(0, given)]));
    // mov ecx, [esp+4]; mov [edx], ecx; ret
    let as_given = [0x8b, 0x4c, 0x24, 4, 0x89, 0x0a, 0xc3];
    let given = put(Received::Argument(4), 0);
    assert_eq!(of(&as_given), (edx, vec![(0, given)]));
    // push ebp; mov ebp, esp; push ecx; mov ecx, [ebp-4]; mov [edx], ecx; mov esp, ebp; pop ebp; ret
    let kept = [
        0x55, 0x8b, 0xec, 0x51, 0x8b, 0x4d, 0xfc, 0x89, 0x0a, 0x8b, 0xe5, 0x5d, 0xc3,
    ];
    assert_eq!(of(&kept), (edx, vec![(0, put(ecx, 0))]));
    // mov ecx, fs:[0]; lea edx, [ecx+4]; sub edx, 8; mov [ecx+8], edx; ret
    let load = [0x64, 0x8b, 0x0d, 0, 0, 0, 0];
    let of_record = [0x8d, 0x51, 4, 0x83, 0xea, 8, 0x89, 0x51, 8, 0xc3];
    let by_record = [&load[..], &of_record].concat();
    assert_eq!(of(&by_record), (record, vec![(8, put(record, -4))]));
    // The same with mov dword fs:[0], 0 before it, so the load gives another record.
    let written = [0x64, 0xc7, 0x05, 0, 0, 0, 0, 0, 0, 0, 0];
    assert_eq!(of(&[&written[..], &by_record].concat()), nothing);
    // mov ecx, fs:[0]; lea edx, [ecx+4]; movzx edx, byte [eax]; mov [ecx+8], edx; ret
    let replaced = [0x8d, 0x51, 4, 0x0f, 0xb6, 0x10, 0x89, 0x51, 8, 0xc3];
    assert_eq!(of(&[&load[..], &replaced].concat()), nothing);
    // mov ecx, [esp+4]; mov [esp+4], ecx; ret, what was there
    let same = [0x8b, 0x4c, 0x24, 4, 0x89, 0x4c, 0x24, 4, 0xc3];
    assert_eq!(of(&same), nothing);
    // mov byte [edx], 1; mov ecx, [esp+4]; mov [edx+8], ecx; ret, where the argument may be another
    // and only the byte is told
    let supposed = [0xc6, 0x02, 1, 0x8b, 0x4c, 0x24, 4, 0x89, 0x4a, 8, 0xc3];
    assert_eq!(of(&supposed), (edx, vec![(0, None)]));
    // mov ecx, [ecx]; mov [eax+8], ecx; ret, a value of the memory
    assert_eq!(of(&[0x8b, 0x09, 0x89, 0x48, 8, 0xc3]), nothing);
    // test edx, edx; je +4; mov [eax+8], ecx; ret; mov [eax+8], edx; ret, where the caller has to
    // know both
    let either = [
        0x85, 0xd2, 0x74, 4, 0x89, 0x48, 8, 0xc3, 0x89, 0x50, 8, 0xc3,
    ];
    let both = vec![(8, put(ecx, 0)), (8, put(edx, 0))];
    assert_eq!(of(&either), (eax, both));
    // push ebp; mov ebp, esp; push ecx; mov [ebp-4], edx; mov esp, ebp; pop ebp; ret
    let own = [
        0x55, 0x8b, 0xec, 0x51, 0x89, 0x55, 0xfc, 0x8b, 0xe5, 0x5d, 0xc3,
    ];
    assert_eq!(of(&own), nothing);
}

/// What a body leaves for certain is told by what it received, and what may change it hides it.
#[test]
fn a_body_tells_the_numbers_that_it_leaves_in_what_it_received() {
    let eax = [0xc7, 0x40, 8, 5, 0, 0, 0]; // mov dword [eax+8], 5
    let other = [0xc7, 0x40, 8, 6, 0, 0, 0]; // mov dword [eax+8], 6
    let load = [0x64, 0x8b, 0x0d, 0, 0, 0, 0]; // mov ecx, fs:[0]
    let record = [0xc7, 0x41, 8, 5, 0, 0, 0]; // mov dword [ecx+8], 5
    let ret = [0xc3];
    // test edx, edx; je +8
    let branch = [0x85, 0xd2, 0x74, 8];
    let five = Some((8, Some(5)));
    // the base, and the distance and the value of the only write
    type Leaves = (Received, Option<(i32, Option<u32>)>);
    let nothing: Leaves = (Received::Register(ESP), None);
    let cases: [(&str, Vec<u8>, Leaves); 29] = [
        (
            "a register",
            [&eax[..], &ret].concat(),
            (Received::Register(EAX), five),
        ),
        // xor ecx, ecx; mov [eax+8], ecx
        (
            "a zero",
            vec![0x31, 0xc9, 0x89, 0x48, 8, 0xc3],
            (Received::Register(EAX), Some((8, Some(0)))),
        ),
        // mov dword [esp+4], 5; mov [edx], eax; mov ecx, [esp+4]; mov [eax+8], ecx, where the second
        // store may be over the 5
        (
            "a number under a hypothesis",
            vec![
                0xc7, 0x44, 0x24, 4, 5, 0, 0, 0, 0x89, 0x02, 0x8b, 0x4c, 0x24, 4, 0x89, 0x48, 8,
                0xc3,
            ],
            nothing,
        ),
        // mov [esp+4], eax; mov [edx], ecx; mov ecx, [esp+4]; mov dword [ecx+8], 5, where the second
        // store may be over the EAX
        (
            "an address under a hypothesis",
            [
                &[0x89, 0x44, 0x24, 4, 0x89, 0x0a, 0x8b, 0x4c, 0x24, 4][..],
                &record,
                &ret,
            ]
            .concat(),
            nothing,
        ),
        // mov byte [eax+8], 5
        (
            "a byte",
            vec![0xc6, 0x40, 8, 5, 0xc3],
            (Received::Register(EAX), Some((8, None))),
        ),
        // mov [eax+4], ecx
        (
            "a value right before it",
            [&eax[..], &[0x89, 0x48, 4], &ret].concat(),
            (Received::Register(EAX), five),
        ),
        // mov dword [edi+8], 5; rep stosd
        (
            "a fill of any length before it",
            vec![0xc7, 0x47, 8, 5, 0, 0, 0, 0xf3, 0xab, 0xc3],
            nothing,
        ),
        // sub esp, 10h; mov edi, esp; rep stosd; add esp, 10h
        (
            "a fill of any length in the frame",
            [
                &eax[..],
                &[0x83, 0xec, 16, 0x8b, 0xfc, 0xf3, 0xab, 0x83, 0xc4, 16],
                &ret,
            ]
            .concat(),
            nothing,
        ),
        // pop ecx; pop edx; push 5; push ecx
        (
            "a push over an argument",
            vec![0x59, 0x5a, 0x6a, 5, 0x51, 0xc3],
            (Received::Register(ESP), Some((4, Some(5)))),
        ),
        // push 5; pop ecx; mov [eax+8], ecx
        (
            "a register given back",
            vec![0x6a, 5, 0x59, 0x89, 0x48, 8, 0xc3],
            (Received::Register(EAX), five),
        ),
        // push 5; mov ecx, [esp]; pop edx; mov [eax+8], ecx
        (
            "a number of the frame",
            vec![0x6a, 5, 0x8b, 0x0c, 0x24, 0x5a, 0x89, 0x48, 8, 0xc3],
            (Received::Register(EAX), five),
        ),
        // push 5; mov edx, esp; mov ecx, [edx]; pop edx; mov [eax+8], ecx
        (
            "a number of the frame by another register",
            vec![0x6a, 5, 0x8b, 0xd4, 0x8b, 0x0a, 0x5a, 0x89, 0x48, 8, 0xc3],
            (Received::Register(EAX), five),
        ),
        // push 5; lea edx, [esp]; mov ecx, [edx]; pop edx; mov [eax+8], ecx
        (
            "a number of the frame by an address",
            vec![
                0x6a, 5, 0x8d, 0x14, 0x24, 0x8b, 0x0a, 0x5a, 0x89, 0x48, 8, 0xc3,
            ],
            (Received::Register(EAX), five),
        ),
        // mov ecx, 5; jmp +0; xchg [eax+8], ecx
        (
            "a number of another block",
            vec![0xb9, 5, 0, 0, 0, 0xeb, 0, 0x87, 0x48, 8, 0xc3],
            (Received::Register(EAX), five),
        ),
        // push 5; pop ecx; mov ecx, [edx]; mov [eax+8], ecx
        (
            "a value of the memory",
            vec![0x6a, 5, 0x59, 0x8b, 0x0a, 0x89, 0x48, 8, 0xc3],
            nothing,
        ),
        // push ebp; mov ebp, esp; push edx; push edx; push edx; mov esp, ebp; pop ebp; pop ecx;
        // pop edx; push 5; push ecx
        (
            "a push after the frame",
            vec![
                0x55, 0x8b, 0xec, 0x52, 0x52, 0x52, 0x8b, 0xe5, 0x5d, 0x59, 0x5a, 0x6a, 5, 0x51,
                0xc3,
            ],
            (Received::Register(ESP), Some((4, Some(5)))),
        ),
        // mov ecx, 5; pushad; mov edx, [esp+18h]; add esp, 20h; mov [eax+8], edx
        (
            "a number of a pushad",
            vec![
                0xb9, 5, 0, 0, 0, 0x60, 0x8b, 0x54, 0x24, 0x18, 0x83, 0xc4, 0x20, 0x89, 0x50, 8,
                0xc3,
            ],
            (Received::Register(EAX), five),
        ),
        // pop ecx; pop edx; jmp +0; push 5; push ecx
        (
            "a push of another block",
            vec![0x59, 0x5a, 0xeb, 0, 0x6a, 5, 0x51, 0xc3],
            (Received::Register(ESP), Some((4, Some(5)))),
        ),
        // mov dword [esp+4], 5; ret 4
        (
            "an argument",
            vec![0xc7, 0x44, 0x24, 4, 5, 0, 0, 0, 0xc2, 4, 0],
            (Received::Register(ESP), Some((4, Some(5)))),
        ),
        // mov eax, [esp+4]; mov dword [eax+8], 5; ret
        (
            "by an argument",
            [&[0x8b, 0x44, 0x24, 4][..], &eax, &ret].concat(),
            (Received::Argument(4), five),
        ),
        (
            "one value or the other",
            [&branch[..], &eax, &ret, &other, &ret].concat(),
            (Received::Register(EAX), Some((8, None))),
        ),
        (
            "on one path",
            [&branch[..], &eax, &ret, &ret].concat(),
            nothing,
        ),
        // mov byte [eax+0Bh], 1
        (
            "a part of it after",
            [&eax[..], &[0xc6, 0x40, 0x0b, 1], &ret].concat(),
            (Received::Register(EAX), Some((8, None))),
        ),
        // mov ecx, [ecx] before it and mov [edx], ecx, a value of the memory that may go to the same
        // place
        (
            "another address after",
            [&[0x8b, 0x09][..], &eax, &[0x89, 0x0a], &ret].concat(),
            nothing,
        ),
        (
            "another address before",
            [&[0x89, 0x0a][..], &eax, &ret].concat(),
            (Received::Register(EAX), five),
        ),
        (
            "the record of the last frame",
            [&load[..], &record, &ret].concat(),
            (Received::Record, five),
        ),
        // xor eax, eax; mov ecx, fs:[eax]
        (
            "the record by a register",
            [&[0x31, 0xc0, 0x64, 0x8b, 0x08][..], &record, &ret].concat(),
            (Received::Record, five),
        ),
        // mov ecx, [edx]
        (
            "by another load",
            [&[0x8b, 0x0a][..], &record, &ret].concat(),
            nothing,
        ),
        // mov ecx, fs:[4], which is no record
        (
            "another field of the thread",
            [&[0x64, 0x8b, 0x0d, 4, 0, 0, 0][..], &record, &ret].concat(),
            nothing,
        ),
    ];
    for (name, bytes, (base, write)) in cases {
        let left = one(&mut Pe::new(), CALLEE, &bytes).summary().left;
        let number = |one: &dataflow::Write| match one.value {
            Some(Put::Number(number)) => Some((one.disp, Some(number))),
            Some(Put::Received(..)) => None,
            None => Some((one.disp, None)),
        };
        let found: Vec<_> = left.writes().iter().filter_map(number).collect();
        assert_eq!(found, write.into_iter().collect::<Vec<_>>(), "{name}");
        assert_eq!((left.base(), left.cut().is_some()), (base, false), "{name}");
    }
    let called = with_call(&eax, &ret).summary().left;
    assert!(called.is_empty());
    // push ebx; mov ebx, eax; the call; mov dword [ebx+8], 5; pop ebx; ret, where the address rests
    // on the convention of the call, as every position of the caller does
    let by_ebx = [0xc7, 0x43, 8, 5, 0, 0, 0, 0x5b, 0xc3];
    let supposed = with_call(&[0x53, 0x8b, 0xd8], &by_ebx).summary().left;
    assert_eq!(
        (supposed.base(), supposed.writes().len()),
        (Received::Register(EAX), 1)
    );
    // the routine called may leave another record there
    let after = [&load[..], &record, &ret].concat();
    assert!(with_call(&[], &after).summary().left.is_empty());
    let writes = |places: std::ops::Range<u32>| -> Vec<u8> {
        let one = |at: u32| {
            let place = (4 * at).to_le_bytes();
            // mov dword [eax+at], 5
            [&[0xc7, 0x80][..], &place, &5u32.to_le_bytes()].concat()
        };
        places.flat_map(one).collect()
    };
    // je over all the places but the last one, which every path writes
    for (count, cut) in [(512, false), (513, true)] {
        let some = writes(0..count - 1);
        let over = (some.len() as u32).to_le_bytes();
        let last = writes(count - 1..count);
        let body = [&[0x85, 0xd2, 0x0f, 0x84][..], &over, &some, &last, &ret].concat();
        let left = one(&mut Pe::new(), CALLEE, &body).summary().left;
        assert_eq!(
            (left.writes().len(), left.cut().is_some()),
            (usize::from(!cut), cut)
        );
    }
    for count in [MOST_LEFT, MOST_LEFT + 1] {
        let body = [writes(0..count as u32), ret.to_vec()].concat();
        let left = one(&mut Pe::new(), CALLEE, &body);
        let left = left.summary().left;
        assert_eq!(
            (left.writes().len(), left.cut().is_some()),
            (MOST_LEFT, count > MOST_LEFT)
        );
    }
    // on both sides of EAX, the nearest ones are told
    let around = |at: i32| [&[0xc7, 0x80][..], &(8 * at).to_le_bytes(), &[5, 0, 0, 0]].concat();
    let body = [(-20..20).flat_map(around).collect(), ret.to_vec()].concat();
    let left = one(&mut Pe::new(), CALLEE, &body).summary().left;
    let mut places: Vec<_> = left.writes().iter().map(|one| one.disp / 8).collect();
    places.sort_unstable();
    assert_eq!(places, (-16..16).collect::<Vec<_>>());
    // The numbers that follow each other are told by where they are when their values do not fit.
    let next = |at: i32| [&[0xc7, 0x80][..], &(4 * at).to_le_bytes(), &[5, 0, 0, 0]].concat();
    let body = [(-20..20).flat_map(next).collect(), ret.to_vec()].concat();
    let left = one(&mut Pe::new(), CALLEE, &body).summary().left;
    let five = Some(Put::Number(5));
    let ends = left.writes().iter().filter(|one| one.value != five);
    let ends: Vec<_> = ends.map(|one| (one.disp, one.size, one.value)).collect();
    assert_eq!(left.writes().len() - ends.len(), 31);
    assert_eq!(ends, [(-80, 160, None)]);
    assert!(left.cut().is_some());
}

// A restore needs the entry value at every normal return. The dataflow of the body proves it
// from the stack or from another register. A read followed by a reload that may bring back
// another value proves nothing, and one that brings back another value denies it.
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
            None,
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
    // push ebx; mov ebx, eax; call; pop ebx; ret. The reload proves something only when the routine
    // called tells what it takes out of the stack.
    for (inner, expected) in [
        (&[0xc3][..], Some(Preservation::BodyProvenUnderAbi)),
        (&[0xff, 0xe1], assumed), // jmp ecx
        (&[0xc2, 4, 0], assumed), // ret 4, past the save
    ] {
        let effect = with_call_of(inner, &[0x53, 0x8b, 0xd8], &[0x5b, 0xc3]);
        let found = effect.fields.preserved[0].value;
        assert_eq!(found, expected, "save across a call of {inner:x?}");
    }
}

/// A cell of the image, out of every frame.
const CELL: u32 = 0x3000;

/// `opcode` with `modrm`, whose operand in memory is [`CELL`].
fn with_cell(opcode: u8, modrm: u8) -> Vec<u8> {
    let mut bytes = vec![opcode, modrm];
    bytes.extend_from_slice(&(va(CELL).0 as u32).to_le_bytes());
    bytes
}

/// Returns that all have in EBX a value that nothing brings from the entry deny the convention for
/// it. What the body may have saved out of its frame and loads again, a calculation with the old
/// value, what a routine called gives back, what holds only under a hypothesis and a body that gives
/// EBX back on one of its paths may bring it, and EBX stays under the convention.
#[test]
fn a_register_whose_old_value_no_return_can_have_is_not_kept() {
    let assumed = Some(Preservation::Assumed);
    let proven = Some(Preservation::BodyProven);
    let load = || with_cell(0x8b, 0x1d); // mov ebx, [CELL]
    let save = || with_cell(0x89, 0x1d); // mov [CELL], ebx
    let swap = || with_cell(0x87, 0x1d); // xchg ebx, [CELL]
    let cases: [(&str, Vec<u8>, Option<Preservation>); 62] = [
        // push ebx; mov ebx, 1; mov [esp], ebx; pop ebx; ret
        (
            "a number",
            vec![0x53, 0xbb, 1, 0, 0, 0, 0x89, 0x1c, 0x24, 0x5b, 0xc3],
            None,
        ),
        // push ebx; mov ebx, [esp+8]; pop ecx; ret
        (
            "an argument",
            vec![0x53, 0x8b, 0x5c, 0x24, 8, 0x59, 0xc3],
            None,
        ),
        // push ebx; inc dword [esp]; pop ebx; ret writes what the position had plus one
        (
            "a position changed in place",
            vec![0x53, 0xff, 0x04, 0x24, 0x5b, 0xc3],
            assumed,
        ),
        // push ebx; pop ebx; inc ebx; ret
        ("itself plus one", vec![0x53, 0x5b, 0x43, 0xc3], None),
        // push ebx; pop ebx; and ebx, 1; ret, which gives back a 0 or a 1
        (
            "bits of the old value",
            vec![0x53, 0x5b, 0x83, 0xe3, 1, 0xc3],
            assumed,
        ),
        // push ebx; mov ebx, [ecx]; pop eax; mov ebx, edx; and ebx, 1; ret
        (
            "bits of another register",
            vec![0x53, 0x8b, 0x19, 0x58, 0x8b, 0xda, 0x83, 0xe3, 1, 0xc3],
            None,
        ),
        // push ebx; mov ebx, [ecx]; pop ebx; test ecx, ecx; je +2; mov ebx, edx; ret
        (
            "another register on one of two paths that meet",
            vec![
                0x53, 0x8b, 0x19, 0x5b, 0x85, 0xc9, 0x74, 2, 0x8b, 0xda, 0xc3,
            ],
            assumed,
        ),
        // push ebx; test ecx, ecx; je +8; mov ebx, [CELL]; pop eax; ret; xchg ebx, [CELL];
        // pop eax; ret, where the swap of a call saves what the load of another gives back
        (
            "two returns with a load and a swap",
            [
                vec![0x53, 0x85, 0xc9, 0x74, 8],
                load(),
                vec![0x58, 0xc3],
                swap(),
                vec![0x58, 0xc3],
            ]
            .concat(),
            assumed,
        ),
        // push ebx; xchg ebx, [CELL]; pop eax; test ecx, ecx; je +1; ret; ret
        (
            "two returns with one swap",
            [
                vec![0x53],
                swap(),
                vec![0x58, 0x85, 0xc9, 0x74, 1, 0xc3, 0xc3],
            ]
            .concat(),
            None,
        ),
        // push ebx; push esi; push edi; lea esi, [esp+8]; mov edi, CELL; movsd; pop edi; pop esi;
        // mov ebx, [CELL]; pop eax; ret
        (
            "saved in a cell from the stack",
            [
                vec![0x53, 0x56, 0x57, 0x8d, 0x74, 0x24, 8],
                with_cell(0x8d, 0x3d),
                vec![0xa5, 0x5f, 0x5e],
                load(),
                vec![0x58, 0xc3],
            ]
            .concat(),
            assumed,
        ),
        // mov ecx, 2; xchg ebx, [CELL]; dec ecx; jne -9; ret, which swaps twice
        (
            "a swap in a loop",
            [vec![0xb9, 2, 0, 0, 0], swap(), vec![0x49, 0x75, 0xf7, 0xc3]].concat(),
            assumed,
        ),
        // the same with jmp +0 after the swap, so the loop has two blocks
        (
            "a swap in a loop of two blocks",
            [
                vec![0xb9, 2, 0, 0, 0],
                swap(),
                vec![0xeb, 0, 0x49, 0x75, 0xf5, 0xc3],
            ]
            .concat(),
            assumed,
        ),
        // xchg ebx, [CELL]; test edx, edx; jne -10; ret, where the flag tells nothing of EBX
        (
            "a swap in a loop that another register ends",
            [swap(), vec![0x85, 0xd2, 0x75, 0xf6, 0xc3]].concat(),
            assumed,
        ),
        // dec ecx; jne -3; xchg ebx, [CELL]; ret
        (
            "a swap after a loop",
            [vec![0x49, 0x75, 0xfd], swap(), vec![0xc3]].concat(),
            None,
        ),
        // mov eax, esp; mov esp, CELL+4; push ebx; mov esp, eax; mov ebx, [CELL]; ret
        (
            "saved by a push over another stack",
            [
                vec![0x8b, 0xc4, 0xbc],
                (BASE as u32 + CELL + 4).to_le_bytes().to_vec(),
                vec![0x53, 0x8b, 0xe0],
                load(),
                vec![0xc3],
            ]
            .concat(),
            assumed,
        ),
        // the same with push edx
        (
            "another register by a push over another stack",
            [
                vec![0x8b, 0xc4, 0xbc],
                (BASE as u32 + CELL + 4).to_le_bytes().to_vec(),
                vec![0x52, 0x8b, 0xe0],
                load(),
                vec![0xc3],
            ]
            .concat(),
            None,
        ),
        // mov [esp+8], ebx; mov ebx, edx; mov eax, [esp+4]; mov ebx, [eax]; ret, where the caller
        // may have passed the address of the other argument
        (
            "saved in an argument and loaded through another",
            vec![
                0x89, 0x5c, 0x24, 8, 0x8b, 0xda, 0x8b, 0x44, 0x24, 4, 0x8b, 0x18, 0xc3,
            ],
            assumed,
        ),
        // mov ecx, [esp]; mov [esp], ebx; mov ebx, edx; mov eax, [esp+4]; mov ebx, [eax];
        // mov [esp], ecx; ret
        (
            "saved over the return address and loaded through an argument",
            vec![
                0x8b, 0x0c, 0x24, 0x89, 0x1c, 0x24, 0x8b, 0xda, 0x8b, 0x44, 0x24, 4, 0x8b, 0x18,
                0x89, 0x0c, 0x24, 0xc3,
            ],
            assumed,
        ),
        // mov ecx, [esp]; push ebx; pop [esp]; mov ebx, edx; mov eax, [esp+4]; mov ebx, [eax];
        // mov [esp], ecx; ret, where the pop writes over the return address
        (
            "popped over the return address and loaded through an argument",
            vec![
                0x8b, 0x0c, 0x24, 0x53, 0x8f, 0x04, 0x24, 0x8b, 0xda, 0x8b, 0x44, 0x24, 4, 0x8b,
                0x18, 0x89, 0x0c, 0x24, 0xc3,
            ],
            assumed,
        ),
        // mov ecx, [esp]; push ebp; mov ebp, esp; push ebx; pop [ebp+4]; mov ebx, [edx]; pop ebp;
        // mov [esp], ecx; ret
        (
            "popped over the return address by the frame pointer",
            vec![
                0x8b, 0x0c, 0x24, 0x55, 0x8b, 0xec, 0x53, 0x8f, 0x45, 4, 0x8b, 0x1a, 0x5d, 0x89,
                0x0c, 0x24, 0xc3,
            ],
            assumed,
        ),
        // mov ecx, [esp]; rep mov [esp], ebx; mov ebx, [edx]; mov [esp], ecx; ret, where the
        // processor ignores the prefix
        (
            "saved over the return address by a mov with a prefix",
            vec![
                0x8b, 0x0c, 0x24, 0xf3, 0x89, 0x1c, 0x24, 0x8b, 0x1a, 0x89, 0x0c, 0x24, 0xc3,
            ],
            assumed,
        ),
        // push eax; push ebx; pop [esp]; mov ebx, edx; mov eax, [esp+8]; mov ebx, [eax]; pop ecx;
        // ret, where the pop writes in the frame
        (
            "popped in the frame and loaded through an argument",
            vec![
                0x50, 0x53, 0x8f, 0x04, 0x24, 0x8b, 0xda, 0x8b, 0x44, 0x24, 8, 0x8b, 0x18, 0x59,
                0xc3,
            ],
            None,
        ),
        // lea edi, [esp-4]; mov eax, ebx; rep stosd; mov ebx, [CELL]; ret
        (
            "saved by a repeated store that may leave the frame",
            [
                vec![0x8d, 0x7c, 0x24, 0xfc, 0x8b, 0xc3, 0xf3, 0xab],
                load(),
                vec![0xc3],
            ]
            .concat(),
            assumed,
        ),
        // push ebx; mov ecx, [esp]; mov eax, esp; mov esp, CELL+4; push [eax]; mov esp, eax; mov ebx, [CELL];
        // pop ecx; ret
        (
            "a saved position pushed over another stack",
            [
                vec![0x53, 0x8b, 0x0c, 0x24, 0x8b, 0xc4, 0xbc],
                (BASE as u32 + CELL + 4).to_le_bytes().to_vec(),
                vec![0xff, 0x30, 0x8b, 0xe0],
                load(),
                vec![0x59, 0xc3],
            ]
            .concat(),
            assumed,
        ),
        // the same with mov [esp-4], ebx
        (
            "saved in the frame and loaded through an argument",
            vec![
                0x89, 0x5c, 0x24, 0xfc, 0x8b, 0xda, 0x8b, 0x44, 0x24, 4, 0x8b, 0x18, 0xc3,
            ],
            None,
        ),
        // push ebx; mov ebx, edx; test ecx, ecx; je +2; mov ebx, eax; pop eax; ret
        (
            "two other registers on two paths that meet",
            vec![
                0x53, 0x8b, 0xda, 0x85, 0xc9, 0x74, 2, 0x8b, 0xd8, 0x58, 0xc3,
            ],
            None,
        ),
        // push ebx; test ecx, ecx; je +4; mov ebx, edx; pop eax; ret; mov ebx, [CELL]; pop eax; ret
        (
            "two returns with other values",
            [
                vec![0x53, 0x85, 0xc9, 0x74, 4, 0x8b, 0xda, 0x58, 0xc3],
                load(),
                vec![0x58, 0xc3],
            ]
            .concat(),
            None,
        ),
        // push ebx; test ecx, ecx; je +4; xchg ebx, [CELL]; pop eax; ret; the same with [CELL].
        // Each load by itself would not count the other as a store.
        (
            "two returns with two swaps",
            [
                vec![0x53, 0x85, 0xc9, 0x74, 8],
                swap(),
                vec![0x58, 0xc3],
                swap(),
                vec![0x58, 0xc3],
            ]
            .concat(),
            assumed,
        ),
        // pop ecx; pop ebx; push ebx; push ecx; lea ebx, [eax+edx]; ret
        (
            "a calculation from other registers",
            vec![0x59, 0x5b, 0x53, 0x51, 0x8d, 0x1c, 0x10, 0xc3],
            None,
        ),
        // push ebx; mov ebx, [ecx]; pop ebx; add ebx, eax; sub ebx, eax; ret
        (
            "a calculation undone",
            vec![0x53, 0x8b, 0x19, 0x5b, 0x03, 0xd8, 0x2b, 0xd8, 0xc3],
            assumed,
        ),
        // push ebx; mov ebx, [ecx]; pop eax; mov ebx, edx; add ebx, eax; ret
        (
            "a calculation with a copy of the old value",
            vec![0x53, 0x8b, 0x19, 0x58, 0x8b, 0xda, 0x03, 0xd8, 0xc3],
            assumed,
        ),
        // push ebx; mov ebx, [ecx]; pop eax; mov eax, [CELL]; lea ebx, [eax+edx]; ret
        (
            "a calculation with a load",
            [
                vec![0x53, 0x8b, 0x19, 0x58],
                with_cell(0x8b, 0x05),
                vec![0x8d, 0x1c, 0x10, 0xc3],
            ]
            .concat(),
            None,
        ),
        // mov [CELL], ebx; mov ebx, [ecx]; mov eax, [CELL]; lea ebx, [eax+edx]; ret
        (
            "a calculation with a load of the old value",
            [
                save(),
                vec![0x8b, 0x19],
                with_cell(0x8b, 0x05),
                vec![0x8d, 0x1c, 0x10, 0xc3],
            ]
            .concat(),
            assumed,
        ),
        // push ebx; mov ebx, [ecx]; pop ebx; test ecx, ecx; cmove ebx, edx; ret
        (
            "a move that may not happen",
            vec![0x53, 0x8b, 0x19, 0x5b, 0x85, 0xc9, 0x0f, 0x44, 0xda, 0xc3],
            assumed,
        ),
        // push ebx; mov ebx, [ecx]; pop ebx; mov bl, 1; ret
        (
            "a part of the register",
            vec![0x53, 0x8b, 0x19, 0x5b, 0xb3, 1, 0xc3],
            assumed,
        ),
        // push ebx; mov ebx, [ecx]; pop eax; xchg eax, ecx; xchg ecx, ebx; ret
        (
            "two exchanges",
            vec![0x53, 0x8b, 0x19, 0x58, 0x91, 0x87, 0xcb, 0xc3],
            proven,
        ),
        // push ebx; mov ebx, [ecx]; pop eax; lea ebx, [edx+edx]; jmp +0; ret
        (
            "a calculation in another block",
            vec![0x53, 0x8b, 0x19, 0x58, 0x8d, 0x1c, 0x12, 0xeb, 0, 0xc3],
            assumed,
        ),
        // push ebx; mov ebx, [ecx]; pop ebx; test ecx, ecx; je +2; add ebx, eax; ret
        (
            "a calculation on one of two paths",
            vec![
                0x53, 0x8b, 0x19, 0x5b, 0x85, 0xc9, 0x74, 2, 0x03, 0xd8, 0xc3,
            ],
            assumed,
        ),
        // push ebx; add ebx, eax; mov edx, esp; sub esp, eax; pop ebx; lea esp, [edx+4]; ret
        (
            "a load from the frame after a calculation",
            vec![
                0x53, 0x03, 0xd8, 0x8b, 0xd4, 0x2b, 0xe0, 0x5b, 0x8d, 0x62, 4, 0xc3,
            ],
            assumed,
        ),
        // push ebx; mov [esp+8], edx; mov [ecx], eax; mov ebx, [esp+8]; pop eax; ret, where the
        // store may have changed the argument
        (
            "another register that rests on no alias",
            vec![
                0x53, 0x89, 0x54, 0x24, 8, 0x89, 0x01, 0x8b, 0x5c, 0x24, 8, 0x58, 0xc3,
            ],
            assumed,
        ),
        // push ebx; mov [esp+8], edx; mov [ecx], ebx; mov eax, [esp+8]; pop ecx; mov ebx, [ecx];
        // lea ebx, [eax+edx]; ret, where the store may have put EBX in the argument
        (
            "a calculation with a value that rests on no alias",
            vec![
                0x53, 0x89, 0x54, 0x24, 8, 0x89, 0x19, 0x8b, 0x44, 0x24, 8, 0x59, 0x8b, 0x19, 0x8d,
                0x1c, 0x10, 0xc3,
            ],
            assumed,
        ),
        // movd xmm0, ebx; movd [CELL], xmm0; mov ebx, [CELL]; ret
        (
            "saved in a cell from another set of registers",
            [
                vec![0x66, 0x0f, 0x6e, 0xc3, 0x66, 0x0f],
                with_cell(0x7e, 0x05),
                load(),
                vec![0xc3],
            ]
            .concat(),
            assumed,
        ),
        // mov ecx, ebx; bswap ecx; bswap ecx; mov [CELL], ecx; mov ebx, [CELL]; ret
        (
            "saved in a cell by a value that is not followed",
            [
                vec![0x8b, 0xcb, 0x0f, 0xc9, 0x0f, 0xc9],
                with_cell(0x89, 0x0d),
                load(),
                vec![0xc3],
            ]
            .concat(),
            assumed,
        ),
        // lea ecx, [ebx+ebx]; mov [CELL], ecx; mov ebx, [CELL]; ret
        (
            "saved in a cell by an address that is not followed",
            [
                vec![0x8d, 0x0c, 0x1b],
                with_cell(0x89, 0x0d),
                load(),
                vec![0xc3],
            ]
            .concat(),
            assumed,
        ),
        // mov [CELL], ebx; mov ebx, [ecx]; mov ebx, edx; and ebx, 1; ret
        (
            "a calculation beside a save",
            [save(), vec![0x8b, 0x19, 0x8b, 0xda, 0x83, 0xe3, 1, 0xc3]].concat(),
            None,
        ),
        // push ebx; pop ebx; mov [CELL], ecx; mov eax, ebx; inc eax; mov ebx, 1; ret, where nothing
        // chooses by the flag
        (
            "a number beside a store and a flag",
            [
                vec![0x53, 0x5b],
                with_cell(0x89, 0x0d),
                vec![0x8b, 0xc3, 0x40, 0xbb, 1, 0, 0, 0, 0xc3],
            ]
            .concat(),
            None,
        ),
        // lea ecx, [ebx+4]; mov [CELL], ecx; mov ebx, [CELL]; ret
        (
            "saved in a cell with a number added",
            [
                vec![0x8d, 0x4b, 4],
                with_cell(0x89, 0x0d),
                load(),
                vec![0xc3],
            ]
            .concat(),
            assumed,
        ),
        // mov ecx, edx; test eax, eax; je +2; mov ecx, ebx; mov [CELL], ecx; mov ebx, [CELL]; ret
        (
            "saved in a cell on one of two paths",
            [
                vec![0x8b, 0xca, 0x85, 0xc0, 0x74, 2, 0x8b, 0xcb],
                with_cell(0x89, 0x0d),
                load(),
                vec![0xc3],
            ]
            .concat(),
            assumed,
        ),
        // push ebx; mov ebx, [CELL]; pop ecx; ret
        (
            "a load",
            [vec![0x53], load(), vec![0x59, 0xc3]].concat(),
            None,
        ),
        // xchg ebx, [CELL]; ret
        ("a swap", [swap(), vec![0xc3]].concat(), None),
        // two swaps give EBX back
        ("two swaps", [swap(), swap(), vec![0xc3]].concat(), assumed),
        // mov [CELL], ebx; mov ebx, eax; mov ebx, [CELL]; ret
        (
            "saved in a cell",
            [save(), vec![0x8b, 0xd8], load(), vec![0xc3]].concat(),
            assumed,
        ),
        // mov ecx, ebx; mov [CELL], ecx; mov ebx, [CELL]; ret
        (
            "saved in a cell from another register",
            [vec![0x8b, 0xcb], with_cell(0x89, 0x0d), load(), vec![0xc3]].concat(),
            assumed,
        ),
        // push ebx; mov [CELL], ecx; mov ebx, [CELL]; pop eax; ret
        (
            "another register in the cell",
            [vec![0x53], with_cell(0x89, 0x0d), load(), vec![0x58, 0xc3]].concat(),
            None,
        ),
        // push ebx; mov [esp], ecx; mov ebx, [CELL]; pop eax; ret
        (
            "a store in the frame",
            [vec![0x53, 0x89, 0x0c, 0x24], load(), vec![0x58, 0xc3]].concat(),
            None,
        ),
        // push ebx; mov dword [CELL], 1; mov ebx, [CELL]; pop eax; ret
        (
            "a number in the cell",
            [
                vec![0x53],
                with_cell(0xc7, 0x05),
                vec![1, 0, 0, 0],
                load(),
                vec![0x58, 0xc3],
            ]
            .concat(),
            None,
        ),
        // push ebx; pop [CELL]; mov ebx, [CELL]; ret
        (
            "saved in a cell by the stack",
            [vec![0x53], with_cell(0x8f, 0x05), load(), vec![0xc3]].concat(),
            assumed,
        ),
        // add [CELL], ebx; mov ebx, [CELL]; ret
        (
            "added to a cell",
            [with_cell(0x01, 0x1d), load(), vec![0xc3]].concat(),
            assumed,
        ),
        // push ebx; inc dword [CELL]; mov ebx, [CELL]; pop eax; ret
        (
            "a counter",
            [vec![0x53], with_cell(0xff, 0x05), load(), vec![0x58, 0xc3]].concat(),
            None,
        ),
        // push ebx; mov [ecx], esp; mov edx, [ecx]; mov ebx, [edx]; pop eax; ret
        (
            "saved in the stack behind a pointer",
            vec![0x53, 0x89, 0x21, 0x8b, 0x11, 0x8b, 0x1a, 0x58, 0xc3],
            assumed,
        ),
        // push ebx; mov ebx, [ecx]; test ebx, ebx; pop ebx; ret loads it and gives EBX back
        (
            "a load before the restore",
            vec![0x53, 0x8b, 0x19, 0x85, 0xdb, 0x5b, 0xc3],
            proven,
        ),
        // push ebx; jmp +0; mov ebx, [CELL]; jmp +0; pop eax; ret, and the store in a block
        // that no path reaches does not count
        (
            "a load in another block",
            [vec![0x53, 0xeb, 0], load(), vec![0xeb, 0, 0x58, 0xc3]].concat(),
            None,
        ),
    ];
    for (name, bytes, expected) in cases {
        assert_eq!(ebx_of(&bytes), expected, "{name}");
    }

    // push ebx; call; mov ebx, [CELL]; add esp, 4; ret. The routine called may have saved it.
    let after = [load(), vec![0x83, 0xc4, 4, 0xc3]].concat();
    let kept = |effect: CallEffect| effect.fields.preserved[0].value;
    assert_eq!(kept(with_call(&[0x53], &after)), assumed, "a call");
    // the same with mov ebx, [ecx]; lea ebx, [eax+ecx], which may have what the routine called
    // gives back
    let after = [0x8b, 0x19, 0x8d, 0x1c, 0x08, 0x83, 0xc4, 4, 0xc3];
    assert_eq!(
        kept(with_call(&[0x53], &after)),
        assumed,
        "a call and a calculation"
    );
    // the same with a number, which no routine called gives back
    let after = [0x8b, 0x19, 0xbb, 1, 0, 0, 0, 0x83, 0xc4, 4, 0xc3];
    assert_eq!(
        kept(with_call(&[0x53], &after)),
        None,
        "a call and a number"
    );
    // and with mov ebx, esi, which is another register only if the routine called keeps it
    let after = [0x8b, 0x19, 0x8b, 0xde, 0x83, 0xc4, 4, 0xc3];
    assert_eq!(
        kept(with_call(&[0x53], &after)),
        assumed,
        "a call and another register"
    );
    // push ebx; mov ebx, [ecx]; lea ebx, [eax+ecx]; call; add esp, 4; ret, where ebx has the sum
    // only if the routine called keeps it
    let before = [0x53, 0x8b, 0x19, 0x8d, 0x1c, 0x08];
    assert_eq!(
        kept(with_call(&before, &[0x83, 0xc4, 4, 0xc3])),
        assumed,
        "a calculation and a call"
    );
    // push ebx; test ecx, ecx; je +14; call; mov ebx, 1; add esp, 4; ret; mov ebx, [ecx]; and then
    // the end of the case. The whole body has to call nothing.
    let before = [0x53, 0x85, 0xc9, 0x74, 14];
    for (name, end) in [
        ("a load", vec![0x58, 0xc3]),
        ("a calculation", vec![0x8d, 0x1c, 0x08, 0x58, 0xc3]),
    ] {
        let after = [vec![0xbb, 1, 0, 0, 0, 0x83, 0xc4, 4, 0xc3, 0x8b, 0x19], end];
        let effect = with_call(&before, &after.concat());
        assert_eq!(kept(effect), assumed, "{name} and a call on another path");
    }
}

/// A body that chooses what it leaves in EBX by the old value may leave the same one, so EBX stays
/// under the convention. One that chooses by something else does not.
#[test]
fn a_register_chosen_by_its_old_value_is_not_replaced() {
    let assumed = Some(Preservation::Assumed);
    let load = || with_cell(0x8b, 0x1d); // mov ebx, [CELL]
    let one = [0xbb, 1, 0, 0, 0]; // mov ebx, 1
    let two = [0xbb, 2, 0, 0, 0]; // mov ebx, 2
    let two_in_ecx = [0xb9, 2, 0, 0, 0]; // mov ecx, 2
    let saved = [0x53, 0x5b]; // push ebx; pop ebx
    let old = [0x83, 0xfb, 1]; // cmp ebx, 1
    let other = [0x83, 0xfa, 1]; // cmp edx, 1
    // je +6; mov ebx, 1; ret; mov ebx, 2; ret
    let numbers = [&[0x74, 6][..], &one, &[0xc3], &two, &[0xc3]].concat();
    // mov ebx, 1; mov ecx, 2; cmovne ebx, ecx; ret
    let moved = [&one[..], &two_in_ecx, &[0x0f, 0x45, 0xd9, 0xc3]].concat();
    // mov eax, 1; mov ecx, 2; cmovne eax, ecx; mov [CELL], eax; mov ebx, [CELL]; ret
    let stored = [
        &[0xb8, 1, 0, 0, 0][..],
        &two_in_ecx,
        &[0x0f, 0x45, 0xc1],
        &with_cell(0x89, 0x05),
        &load(),
        &[0xc3],
    ]
    .concat();
    // je +12; mov dword [CELL], 1; jmp +10; mov dword [CELL], 2; mov ebx, [CELL]; ret
    let cell = |value: u8| [with_cell(0xc7, 0x05), vec![value, 0, 0, 0]].concat();
    let branched = [
        &[0x74, 12][..],
        &cell(1),
        &[0xeb, 10],
        &cell(2),
        &load(),
        &[0xc3],
    ]
    .concat();
    // je +6; mov ebx, edx; and ebx, 1; ret; mov ebx, edx; or ebx, 2; ret
    let calculated = [
        0x74, 6, 0x8b, 0xda, 0x83, 0xe3, 1, 0xc3, 0x8b, 0xda, 0x83, 0xcb, 2, 0xc3,
    ]
    .to_vec();
    for (name, end) in [
        ("two numbers", &numbers),
        ("two calculations", &calculated),
        ("a conditional move", &moved),
        ("a conditional move to memory", &stored),
        ("two numbers in memory", &branched),
    ] {
        let by = |tested: &[u8]| ebx_of(&[&saved[..], tested, end].concat());
        assert_eq!(by(&old), assumed, "{name}");
        assert_eq!(by(&other), None, "{name} by another register");
        // mov eax, ebx; mov ebx, ecx; and al, 1, a calculation with the old value
        let copied = [0x8b, 0xc3, 0x8b, 0xd9, 0x24, 1];
        assert_eq!(by(&copied), assumed, "{name} by a copy");
        // cmp byte [ebx+CELL], 0
        let mut table = vec![0x80, 0xbb];
        table.extend((BASE as u32 + CELL).to_le_bytes());
        table.push(0);
        assert_eq!(by(&table), assumed, "{name} by a table");
        // mov eax, [ebx+CELL] or [ebx*4+CELL]; test eax, eax
        for address in [&[0x83][..], &[0x04, 0x9d]] {
            let cell = (BASE as u32 + CELL).to_le_bytes();
            let entry = [&[0x8b][..], address, &cell, &[0x85, 0xc0]].concat();
            assert_eq!(by(&entry), assumed, "{name} by a value of a table");
        }
        // lea ecx, [ebx-1]; mov dword [ecx*4+CELL], 1; cmp dword [CELL], 0, where the old value
        // chooses the place written
        let mark = [
            &[0x8d, 0x4b, 0xff, 0xc7, 0x04, 0x8d][..],
            &(BASE as u32 + CELL).to_le_bytes(),
            &[1, 0, 0, 0],
            &with_cell(0x83, 0x3d),
            &[0],
        ]
        .concat();
        assert_eq!(by(&mark), assumed, "{name} by the place of a store");
        // xor edx, ebx
        assert_eq!(by(&[0x33, 0xd3]), assumed, "{name} by a xor");
        // mov [CELL], ebx; cmp dword [CELL], 1
        let kept = [with_cell(0x89, 0x1d), with_cell(0x83, 0x3d), vec![1]].concat();
        assert_eq!(by(&kept), assumed, "{name} by a copy in memory");
        // cmp dword [CELL], 1
        let global = [with_cell(0x83, 0x3d), vec![1]].concat();
        assert_eq!(by(&global), None, "{name} by a global");
        // xor ebx, ebx, whose flags tell nothing of it
        assert_eq!(by(&[0x33, 0xdb]), None, "{name} by a zero");
        // cmp ebx, 1; jmp +0, so the flag comes from another block
        assert_eq!(by(&[0x83, 0xfb, 1, 0xeb, 0]), assumed, "{name} by a jump");
        // lea eax, [ebx*2+3]; jmp +0; cmp eax, 1, a value that the domain loses in the block
        let lost = [0x8d, 0x04, 0x5d, 3, 0, 0, 0, 0xeb, 0, 0x83, 0xf8, 1];
        assert_eq!(by(&lost), assumed, "{name} by a value of another block");
        // the same with edx
        let lost = [0x8d, 0x04, 0x55, 3, 0, 0, 0, 0xeb, 0, 0x83, 0xf8, 1];
        assert_eq!(by(&lost), None, "{name} by a value without it");
    }

    let kept = |effect: CallEffect| effect.fields.preserved[0].value;
    // the choice right after a call, by a flag that it leaves
    let start = [0x53, 0x8b, 0x19]; // push ebx; mov ebx, [ecx]
    // je +9; mov ebx, 1; add esp, 4; ret; mov ebx, 2; add esp, 4; ret
    let end = [
        &[0x74, 9][..],
        &one,
        &[0x83, 0xc4, 4, 0xc3],
        &two,
        &[0x83, 0xc4, 4, 0xc3],
    ]
    .concat();
    assert_eq!(kept(with_call(&start, &end)), assumed, "a call");
    // push ebx; mov ebx, [ecx]; test edx, edx; call and the same, where the call changes the flags
    let before = [&start[..], &[0x85, 0xd2]].concat();
    assert_eq!(kept(with_call(&before, &end)), assumed, "a flag lost");
    // the same with jmp +0 after the call
    let after = [&[0xeb, 0][..], &end].concat();
    assert_eq!(
        kept(with_call(&start, &after)),
        assumed,
        "a call and a jump"
    );
    // cmp dword [CELL], 1 after the call, which may have put EBX there
    let after = [&with_cell(0x83, 0x3d)[..], &[1], &end].concat();
    assert_eq!(
        kept(with_call(&start, &after)),
        assumed,
        "a call and a cell"
    );
    // push ebx; mov ebx, [ecx]; test edx, edx; je +14; call; mov ebx, 1; add esp, 4; ret;
    // mov ebx, 2; pop ecx; ret
    let before = [&start[..], &[0x85, 0xd2, 0x74, 14]].concat();
    let after = [&one[..], &[0x83, 0xc4, 4, 0xc3], &two, &[0x59, 0xc3]].concat();
    assert_eq!(kept(with_call(&before, &after)), None, "before a call");
    // the same after test esi, 1 with the ESI that the routine called keeps
    let after = [&[0xf7, 0xc6, 1, 0, 0, 0][..], &end].concat();
    assert_eq!(kept(with_call(&start, &after)), assumed, "after a call");

    // The search of the RTL for a dynamic method, which receives the index in EBX and gives the
    // address back there. The flag tells of the old value and chooses a place that the body does
    // not write.
    // push edi; xchg eax, ebx; jmp +2; mov ebx, [ebx]; mov edi, [ebx-30h]; test edi, edi; je +13;
    // movzx ecx, word [edi]; push ecx; add edi, 2; repne scasw; je +10; pop ecx;
    // mov ebx, [ebx-24h]; test ebx, ebx; jne -27; pop edi; ret; pop eax; add eax, eax;
    // sub eax, ecx; mov ebx, [edi+eax*2-4]; pop edi; ret
    let search = [
        0x57, 0x93, 0xeb, 2, 0x8b, 0x1b, 0x8b, 0x7b, 0xd0, 0x85, 0xff, 0x74, 13, 0x0f, 0xb7, 0x0f,
        0x51, 0x83, 0xc7, 2, 0x66, 0xf2, 0xaf, 0x74, 10, 0x59, 0x8b, 0x5b, 0xdc, 0x85, 0xdb, 0x75,
        0xe3, 0x5f, 0xc3, 0x58, 0x03, 0xc0, 0x2b, 0xc1, 0x8b, 0x5c, 0x47, 0xfc, 0x5f, 0xc3,
    ];
    assert_eq!(ebx_of(&search), None, "a dynamic method");
}

/// The switch of a fiber saves the registers in one stack and leaves by the `ret` of another, and
/// they come back only if the other one switches again. A `ret` that is not shown to find ESP where
/// the call left it proves no register kept, and one of a body that calls nothing gives back none
/// of those that the body writes.
#[test]
fn a_body_that_leaves_by_another_stack_gives_back_no_register_that_it_writes() {
    let load = with_cell(0x8b, 0x05); // mov eax, [CELL]
    let save = [vec![0xa3], (BASE as u32 + CELL).to_le_bytes().to_vec()].concat(); // mov [CELL], eax
    // each one ends with mov [CELL], eax; ret
    let cases: [(&str, &[u8], usize); 5] = [
        // push ebx; xchg eax, esp; pop ebx
        ("one register", &[0x53, 0x94, 0x5b], 0),
        // push esi; xchg eax, esp; pop esi
        ("another register", &[0x56, 0x94, 0x5e], 1),
        // push ebp; xchg eax, esp; pop ebp
        ("the frame pointer", &[0x55, 0x94, 0x5d], 3),
        // push ebx; mov ebx, 1; xchg eax, esp
        (
            "a register of the other side",
            &[0x53, 0xbb, 1, 0, 0, 0, 0x94],
            0,
        ),
        // push ebx; mov ebx, [eax]; lea ecx, [eax+4]; mov eax, esp; mov esp, ecx
        (
            "a load",
            &[0x53, 0x8b, 0x18, 0x8d, 0x48, 4, 0x8b, 0xc4, 0x8b, 0xe1],
            0,
        ),
    ];
    let assumed = Some(Preservation::Assumed);
    for (name, bytes, written) in cases {
        let bytes = [&load[..], bytes, &save, &[0xc3]].concat();
        let effect = one(&mut Pe::new(), CALLEE, &bytes);
        let values = effect.fields.preserved.map(|field| field.value);
        let mut expected = [assumed; 4];
        expected[written] = None;
        assert_eq!(values, expected, "{name}");
    }
    // push ebx; mov ecx, 3; sub esp, 1000h; dec ecx; jne back; lea esp, [esp+3000h]; pop ebx; ret,
    // which moves ESP only by amounts that it tells
    let pages = [
        0x53, 0xb9, 3, 0, 0, 0, 0x81, 0xec, 0, 0x10, 0, 0, 0x49, 0x75, 0xf7, 0x8d, 0xa4, 0x24, 0,
        0x30, 0, 0, 0x5b, 0xc3,
    ];
    assert_eq!(ebx_of(&pages), assumed, "a frame reserved page by page");
    // enter 8, 0; mov [ebp-4], ebx; mov ebx, 1; mov ebx, [ebp-4]; leave; ret
    let enters = [
        0xc8, 8, 0, 0, 0x89, 0x5d, 0xfc, 0xbb, 1, 0, 0, 0, 0x8b, 0x5d, 0xfc, 0xc9, 0xc3,
    ];
    assert_eq!(ebx_of(&enters), assumed, "an enter, which is not followed");
    // push ebx; push esi; the call; sub esp, eax; pop esi; mov ebx, 1; mov edi, 2; ret, where what
    // was saved may come back, and nothing reads EDI
    let moved = [0x2b, 0xe0, 0x5e, 0xbb, 1, 0, 0, 0, 0xbf, 2, 0, 0, 0, 0xc3];
    let effect = with_call(&[0x53, 0x56], &moved);
    let values = effect.fields.preserved.map(|field| field.value);
    assert_eq!(values, [assumed, assumed, None, assumed]);
}

/// ESP takes from EBP the frame of the body only when that is what EBP has there. A word that the body
/// takes from the stack may be the address of another one, and so may a place that is known.
#[test]
fn a_body_that_changes_to_another_stack_by_ebp_or_by_a_known_place_gives_back_nothing() {
    let push = with_cell(0xff, 0x35); // push dword [CELL]
    let load = with_cell(0x8b, 0x0d); // mov ecx, [CELL]
    let place = (BASE as u32 + CELL).to_le_bytes();
    let (all, over) = ([0x53, 0x5d], [0x8b, 0xe5]); // push ebx; pop ebp; and mov esp, ebp
    let back = [0x5b, 0x5d, 0xc3]; // pop ebx; pop ebp; ret
    let ways = [0x85, 0xc9, 0x74, 1, 0x90]; // test ecx, ecx; je over a nop
    // push ebp; mov ebp, esp; push ebx; ecx; mov [ebp], ecx; pop ebx; leave; leave; pop ebx; ret
    let twice = [
        &[0x55, 0x8b, 0xec, 0x53][..],
        &load,
        &[0x89, 0x4d, 0, 0x5b, 0xc9, 0xc9, 0x5b, 0xc3],
    ];
    let known = [&[0x68][..], &place].concat(); // push CELL
    let direct = [&[0xbc][..], &place].concat(); // mov esp, CELL
    // mov ecx, 3; push ecx; dec ecx; jnz to the push
    let deep = [0xb9, 3, 0, 0, 0, 0x51, 0x49, 0x75, 0xfc];
    // pop ecx; mov [ebp-24], ecx; mov [ebp-28], ebp; push ebx, so that the block of the caller has
    // the address where the call returns
    let moved = [0x59, 0x89, 0x4d, 0xe8, 0x89, 0x6d, 0xe4, 0x53];
    let cases: [(&str, Vec<u8>); 15] = [
        (
            "a word after a loop",
            [&all[..1], &deep, &push, &all[1..], &over, &back].concat(),
        ),
        // sub esp, 8; popad
        (
            "a word of popad after a loop",
            [
                &all[..1],
                &deep,
                &push,
                &[0x83, 0xec, 8, 0x61],
                &over,
                &back,
            ]
            .concat(),
        ),
        // lea esp, [ebp-32]
        (
            "the value received in ebp, never saved",
            [&moved[..], &[0x8d, 0x65, 0xe0], &back].concat(),
        ),
        // push ebp; pop ebp; lea esp, [ebp-32]
        (
            "a distance of the value received in ebp",
            [&moved[..], &[0x55, 0x5d, 0x8d, 0x65, 0xe0], &back].concat(),
        ),
        // push ebp; pop ebp; lea esp, [ebp-36]; mov ecx, 1; add esp, 4; dec ecx; jnz to the add
        (
            "the value received in ebp before a loop",
            [
                &moved[..],
                &[0x55, 0x5d, 0x8d, 0x65, 0xdc, 0xb9, 1, 0, 0, 0],
                &[0x83, 0xc4, 4, 0x49, 0x75, 0xfa],
                &back,
            ]
            .concat(),
        ),
        // sub ebp, 32; push ebp; pop ebp; mov esp, ebp
        (
            "a value calculated from the one received in ebp",
            [&moved[..], &[0x83, 0xed, 32, 0x55, 0x5d], &over, &back].concat(),
        ),
        // lea eax, [ebp-32]; push eax; mov ebp, esp; leave; mov esp, ebp
        (
            "a word by leave",
            [
                &moved[..],
                &[0x8d, 0x45, 0xe0, 0x50, 0x8b, 0xec, 0xc9],
                &over,
                &back,
            ]
            .concat(),
        ),
        // push ebp; pop ebp
        (
            "the value received in ebp",
            [&all[..1], &[0x55], &all[1..], &over, &back].concat(),
        ),
        (
            "a word",
            [&all[..1], &push, &all[1..], &over, &back].concat(),
        ),
        (
            "a word in another block",
            [&all[..1], &push, &all[1..], &ways, &over, &back].concat(),
        ),
        ("leave twice", twice.concat()),
        (
            "a known word",
            [&all[..1], &known, &all[1..], &over, &back].concat(),
        ),
        ("a known place", [&all[..1], &direct, &back].concat()),
        // mov esp, [esp+8]
        (
            "an argument",
            [&all[..1], &[0x8b, 0x64, 0x24, 8], &back].concat(),
        ),
        // mov ebp, [esp+8]
        (
            "an argument by ebp",
            [&all[..1], &[0x8b, 0x6c, 0x24, 8], &over, &back].concat(),
        ),
    ];
    for (name, bytes) in cases {
        assert_eq!(ebx_of(&bytes), None, "{name}");
    }
    let assumed = Some(Preservation::Assumed);
    // push ebx; mov ebp, esp; push ebp; pop ebp; mov esp, ebp, which is the frame; and mov ecx, 3;
    // sub esp, 1000h; dec ecx; jne back; lea esp, [esp+3000h]; pop ebx; ret
    let own = [
        0x53, 0x8b, 0xec, 0x55, 0x5d, 0x8b, 0xe5, 0xb9, 3, 0, 0, 0, 0x81, 0xec, 0, 0x10, 0, 0,
        0x49, 0x75, 0xf7, 0x8d, 0xa4, 0x24, 0, 0x30, 0, 0, 0x5b, 0xc3,
    ];
    assert_eq!(ebx_of(&own), assumed, "its own frame");
    // push ebx; test eax, eax; je over push eax; mov ebx, 1; pop ebx; ret
    let depths = [
        0x53, 0x85, 0xc0, 0x74, 1, 0x50, 0xbb, 1, 0, 0, 0, 0x5b, 0xc3,
    ];
    assert_eq!(ebx_of(&depths), assumed, "two depths of the same stack");
    let after = with_call(&all[..1], &[&direct[..], &back].concat());
    assert_eq!(after.fields.preserved[0].value, assumed, "after a call");
    // What looks at ESP after each instruction is paid for.
    let mut pe = Pe::new();
    pe.code(CALLEE, &own);
    caller(&mut pe, &[CALLEE]);
    assert_eq!(effects_and_work(&pe.build(), generous()).2, 3746);
}

/// What goes into a value that the domain does not follow, by each operand that can bring it.
#[test]
fn a_calculation_replaces_a_register_only_without_its_old_value() {
    let assumed = Some(Preservation::Assumed);
    // push ebx; mov ebx, [ecx]
    let start = [0x53, 0x8b, 0x19];
    let cases: [(&str, Vec<u8>, Option<Preservation>); 31] = [
        // mov eax, [esp+8]; lea ebx, [eax+edx]; pop eax
        (
            "an argument",
            vec![0x8b, 0x44, 0x24, 8, 0x8d, 0x1c, 0x10, 0x58],
            None,
        ),
        // pop ebx; shl ebx, cl
        ("the value shifted", vec![0x5b, 0xd3, 0xe3], assumed),
        // pop ecx; mov ebx, edx; shl ebx, cl
        (
            "the count of a shift",
            vec![0x59, 0x8b, 0xda, 0xd3, 0xe3],
            assumed,
        ),
        // pop eax; mov ebx, edx; shl ebx, cl
        (
            "a shift of others",
            vec![0x58, 0x8b, 0xda, 0xd3, 0xe3],
            None,
        ),
        // pop ebx; not ebx
        ("the value negated", vec![0x5b, 0xf7, 0xd3], assumed),
        // pop eax; mov ebx, edx; not ebx
        (
            "another value negated",
            vec![0x58, 0x8b, 0xda, 0xf7, 0xd3],
            None,
        ),
        // pop ebx; lea ebx, [ebx+edx]
        ("the base", vec![0x5b, 0x8d, 0x1c, 0x13], assumed),
        // pop ebx; lea ebx, [edx+2*ebx]
        ("the index", vec![0x5b, 0x8d, 0x1c, 0x5a], assumed),
        // pop ecx; not ecx; xchg ecx, ebx
        (
            "the first of an exchange",
            vec![0x59, 0xf7, 0xd1, 0x87, 0xd9],
            assumed,
        ),
        // pop ecx; not ecx; xchg ebx, ecx
        (
            "the second of an exchange",
            vec![0x59, 0xf7, 0xd1, 0x87, 0xcb],
            assumed,
        ),
        // pop ebx; imul ebx, edx
        ("a product", vec![0x5b, 0x0f, 0xaf, 0xda], assumed),
        // pop eax; mov ebx, edx; imul ebx, edx
        (
            "a product of others",
            vec![0x58, 0x8b, 0xda, 0x0f, 0xaf, 0xda],
            None,
        ),
        // pop ebx; bsf ebx, eax, which writes nothing for 0
        ("a search of a bit", vec![0x5b, 0x0f, 0xbc, 0xd8], assumed),
        // pop ebx; not ebx; test edx, edx; cmove ebx, edx
        (
            "a move that may not happen",
            vec![0x5b, 0xf7, 0xd3, 0x85, 0xd2, 0x0f, 0x44, 0xda],
            assumed,
        ),
        // shl [esp], 1; rcl edx, 1; mov ebx, edx; pop eax, one of the steps of a copy bit by bit
        (
            "a rotation through the carry",
            vec![0xd1, 0x24, 0x24, 0xd1, 0xd2, 0x8b, 0xda, 0x58],
            assumed,
        ),
        // add ecx, ecx; adc edx, 0; mov ebx, edx; pop eax
        (
            "a sum with the carry",
            vec![0x03, 0xc9, 0x83, 0xd2, 0, 0x8b, 0xda, 0x58],
            assumed,
        ),
        // add ecx, ecx; add edx, edx; mov ebx, edx; pop eax
        (
            "a sum without the carry",
            vec![0x03, 0xc9, 0x03, 0xd2, 0x8b, 0xda, 0x58],
            None,
        ),
        // xor edx, edx; setb dl; lea ebx, [edx+ecx]; pop eax
        (
            "a flag",
            vec![0x33, 0xd2, 0x0f, 0x92, 0xc2, 0x8d, 0x1c, 0x0a, 0x58],
            assumed,
        ),
        // lahf; lea ebx, [eax+ecx]; pop eax
        ("the flags", vec![0x9f, 0x8d, 0x1c, 0x08, 0x58], assumed),
        // mov edx, ecx; cmovb edx, eax; lea ebx, [edx+ecx]; pop eax
        (
            "a move by a flag",
            vec![0x8b, 0xd1, 0x0f, 0x42, 0xd0, 0x8d, 0x1c, 0x0a, 0x58],
            assumed,
        ),
        // setb [CELL]; mov ebx, [CELL]; pop eax
        (
            "a flag in a cell",
            [
                vec![0x0f],
                with_cell(0x92, 0x05),
                with_cell(0x8b, 0x1d),
                vec![0x58],
            ]
            .concat(),
            assumed,
        ),
        // mov edx, ds; lea ebx, [edx+ecx]; pop eax
        (
            "a register that is not followed",
            vec![0x8c, 0xda, 0x8d, 0x1c, 0x0a, 0x58],
            assumed,
        ),
        // mov [CELL], ds; mov ebx, [CELL]; pop eax
        (
            "a register that is not followed in a cell",
            [with_cell(0x8c, 0x1d), with_cell(0x8b, 0x1d), vec![0x58]].concat(),
            assumed,
        ),
        // mov [CELL], esp; mov eax, [CELL]; mov edx, [eax]; lea ebx, [edx+ecx]; pop eax
        (
            "a load through an address of the frame that was saved",
            [
                with_cell(0x89, 0x25),
                with_cell(0x8b, 0x05),
                vec![0x8b, 0x10, 0x8d, 0x1c, 0x0a, 0x58],
            ]
            .concat(),
            assumed,
        ),
        // pop ebx; sete bl
        ("a flag in a part", vec![0x5b, 0x0f, 0x94, 0xc3], assumed),
        // mov edx, ecx; add edx, [esp+eax]; lea ebx, [edx+ecx]; pop eax
        (
            "a load from the frame that is not known",
            vec![0x8b, 0xd1, 0x03, 0x14, 0x04, 0x8d, 0x1c, 0x0a, 0x58],
            assumed,
        ),
        // mov eax, esp; sub esp, ecx; mov edx, [esp]; mov esp, eax; lea ebx, [edx+ecx]; pop eax
        (
            "a load from the frame that is lost",
            vec![
                0x8b, 0xc4, 0x2b, 0xe1, 0x8b, 0x14, 0x24, 0x8b, 0xe0, 0x8d, 0x1c, 0x0a, 0x58,
            ],
            assumed,
        ),
        // pop ebx; mov [CELL], ebx; mov ebx, edx; add ebx, [CELL]
        (
            "a sum with the saved value",
            [
                vec![0x5b],
                with_cell(0x89, 0x1d),
                vec![0x8b, 0xda],
                with_cell(0x03, 0x1d),
            ]
            .concat(),
            assumed,
        ),
        // pop ebx; mov [CELL], ebx; mov ebx, edx; imul ebx, [CELL]
        (
            "a product with the saved value",
            [
                vec![0x5b],
                with_cell(0x89, 0x1d),
                vec![0x8b, 0xda, 0x0f],
                with_cell(0xaf, 0x1d),
            ]
            .concat(),
            assumed,
        ),
        // pop ebx; mov [CELL], ebx; mov ebx, edx; xchg bl, [CELL]
        (
            "an exchange of a part with the saved value",
            [
                vec![0x5b],
                with_cell(0x89, 0x1d),
                vec![0x8b, 0xda],
                with_cell(0x86, 0x1d),
            ]
            .concat(),
            assumed,
        ),
        // pop eax; mov ebx, edx; add ebx, [CELL]
        (
            "a sum with a load",
            [vec![0x58, 0x8b, 0xda], with_cell(0x03, 0x1d)].concat(),
            None,
        ),
    ];
    for (name, middle, expected) in cases {
        let body = [&start[..], &middle, &[0xc3]].concat();
        assert_eq!(ebx_of(&body), expected, "{name}");
    }
}

/// The other registers have the same rule, each by itself.
#[test]
fn each_register_that_the_returns_replace_is_told_alone() {
    let assumed = Some(Preservation::Assumed);
    let proven = Some(Preservation::BodyProven);
    // push REG; mov REG, [ecx]; pop eax; ret
    for (at, (push, modrm)) in [(0x53, 0x19), (0x56, 0x31), (0x57, 0x39), (0x55, 0x29)]
        .into_iter()
        .enumerate()
    {
        let mut pe = Pe::new();
        let effect = one(&mut pe, CALLEE, &[push, 0x8b, modrm, 0x58, 0xc3]);
        for (which, field) in effect.fields.preserved.iter().enumerate() {
            let expected = if which == at { None } else { proven };
            assert_eq!(field.value, expected, "{push:02x} {which}");
        }
        assert!(effect.conflicts.has(Conflicts::BODY_REGISTERS));
    }
    // push esi; mov [ecx], ebx; mov ebx, [ecx]; mov ebx, eax; mov esi, [ecx+4]; pop eax; ret. EBX may be saved where
    // ESI is loaded from, and has another value.
    let mut pe = Pe::new();
    let effect = one(
        &mut pe,
        CALLEE,
        &[
            0x56, 0x89, 0x19, 0x8b, 0x19, 0x8b, 0xd8, 0x8b, 0x71, 4, 0x58, 0xc3,
        ],
    );
    let values = effect.fields.preserved.map(|field| field.value);
    assert_eq!(values, [None, None, proven, proven]);
    // mov [edx], esi; mov ebx, [ecx]; mov esi, [ecx+4]; ret. ESI may be saved there.
    let mut pe = Pe::new();
    let effect = one(
        &mut pe,
        CALLEE,
        &[0x53, 0x89, 0x32, 0x8b, 0x19, 0x8b, 0x71, 4, 0x58, 0xc3],
    );
    let values = effect.fields.preserved.map(|field| field.value);
    assert_eq!(values, [None, assumed, proven, proven]);
}

/// The eight words of a `pushad` and a `popad` are followed one by one.
#[test]
fn a_body_that_saves_all_the_registers_keeps_what_it_gives_back() {
    let assumed = Some(Preservation::Assumed);
    let proven = Some(Preservation::BodyProven);
    let mut elsewhere = vec![0x8b, 0xc4, 0xbc];
    elsewhere.extend_from_slice(&(BASE as u32 + CELL + 32).to_le_bytes());
    elsewhere.extend([0x60, 0x8b, 0xe0]);
    elsewhere.extend(with_cell(0x8b, 0x1d));
    elsewhere.push(0xc3);
    type Kept = [Option<Preservation>; 4];
    let cases: [(&str, &[u8], Kept); 6] = [
        // pushad; mov ebx, 1; xor esi, esi; popad; ret
        (
            "given back",
            &[0x60, 0xbb, 1, 0, 0, 0, 0x33, 0xf6, 0x61, 0xc3],
            [proven; 4],
        ),
        // pushad; mov dword [esp+16], 1; popad; ret
        (
            "one word changed",
            &[0x60, 0xc7, 0x44, 0x24, 16, 1, 0, 0, 0, 0x61, 0xc3],
            [None, proven, proven, proven],
        ),
        // pushad; push eax; popad; pop ecx; ret, where each register gets the word of another
        ("one word more", &[0x60, 0x50, 0x61, 0x59, 0xc3], [None; 4]),
        // pushad; sub esp, eax; popad; add esp, eax; ret, which nobody shows to find ESP
        (
            "moved by a value",
            &[0x60, 0x2b, 0xe0, 0x61, 0x03, 0xe0, 0xc3],
            [None; 4],
        ),
        // pushad; mov [esp+eax], ecx; popad; ret
        (
            "a word that is not known changed",
            &[0x60, 0x89, 0x0c, 0x04, 0x61, 0xc3],
            [assumed; 4],
        ),
        // mov eax, esp; mov esp, CELL+32; pushad; mov esp, eax; mov ebx, [CELL]; ret
        (
            "saved over another stack",
            &elsewhere,
            [assumed, proven, proven, proven],
        ),
    ];
    for (name, bytes, expected) in cases {
        let mut pe = Pe::new();
        let effect = one(&mut pe, CALLEE, bytes);
        let values = effect.fields.preserved.map(|field| field.value);
        assert_eq!(values, expected, "{name}");
    }
}

/// Work of a step of the dataflow, and of a look at the values of one instruction.
const STEP: u64 = 8;
const LOOK: u64 = 32;

/// The registers that the body `code` cannot give back, with the work of reading it, which each
/// smaller quota refuses.
fn facts_and_work(code: &[u8]) -> (GprMask, u64) {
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
    let read = |session_work: u64| {
        let mut parent = Budget::new(generous().0);
        let limits = CfgLimits {
            session_work,
            ..CfgLimits::default()
        };
        let mut cfg = CfgBudget::new(&mut parent, limits);
        let facts = bpl_xref::abi::read_body(&mut cfg, &image, flow).unwrap();
        (facts, cfg.session_work())
    };
    let (facts, total) = read(CfgLimits::default().session_work);
    for work in 0..total {
        assert!(
            matches!(read(work).0, Err(BodyRefusal::Exhausted(_))),
            "{code:02x?} {work}"
        );
    }
    assert_eq!(read(total).0, facts, "{code:02x?}");
    (facts.unwrap().unrestored, total)
}

/// The search for a path back to a load that also writes pays for the marks of the blocks, and for
/// each block and each way out of it, before it looks at them.
#[test]
fn the_search_for_a_loop_is_charged_before_it_runs() {
    // push ebx; mov or xchg ebx, [CELL]; jmp +0 as many times as `jumps`; pop eax; ret
    let work = |opcode: u8, jumps: usize| {
        let body = [
            vec![0x53],
            with_cell(opcode, 0x1d),
            [0xeb, 0].repeat(jumps),
            vec![0x58, 0xc3],
        ];
        let (destroyed, work) = facts_and_work(&body.concat());
        assert_eq!(destroyed, GprMask(X86_EBX), "{opcode:02x} {jumps}");
        work
    };
    let blocks = |opcode| work(opcode, 6) - work(opcode, 2);
    // for each of four blocks its mark, itself and its way out
    assert_eq!(blocks(0x87), blocks(0x8b) + 4 * 3);
}

/// The search for what goes into a value that is not followed pays for each instruction as the one
/// for what saves a loaded value.
#[test]
fn the_search_for_what_goes_into_a_value_is_charged_before_it_runs() {
    // push ebx; mov ebx, [ecx]; jmp +0; pop eax; lea ebx or ecx, [edx+edx]; pop ebx or nop; ret
    let body = |lea: u8, last: u8| [0x53, 0x8b, 0x19, 0xeb, 0, 0x58, 0x8d, lea, 0x12, last, 0xc3];
    let (kept, before) = facts_and_work(&body(0x0c, 0x90));
    let (replaced, after) = facts_and_work(&body(0x1c, 0x90));
    assert_eq!([kept, replaced], [GprMask(X86_EBX); 2]);
    // the first also looks for the load, to see whether it writes
    assert_eq!(after + 8, before);
}

/// The values that two paths leave in a register are paid for before they are read.
#[test]
fn the_values_of_two_paths_are_charged_before_they_are_read() {
    // push ebx; mov ebx, edx; mov ecx, edx; test edx, edx; je +2; mov ebx or ecx, eax; pop eax; ret
    let body = |last: u8| {
        [
            0x53, 0x8b, 0xda, 0x8b, 0xca, 0x85, 0xd2, 0x74, 2, 0x8b, last, 0x58, 0xc3,
        ]
    };
    let (one, before) = facts_and_work(&body(0xc8));
    let (two, after) = facts_and_work(&body(0xd8));
    assert_eq!([one, two], [GprMask(X86_EBX); 2]);
    assert_eq!(after, before + 4);
}

/// The search for what saves a register or chooses its value pays for each block before it reads it,
/// only when no return has the value of the entry, and for each way out of a block. A quota that
/// stops it refuses the body.
#[test]
fn the_search_for_a_saved_register_is_charged_before_it_runs() {
    // push ebx; mov ebx, [ecx]; jmp +0; SECOND; pop LAST; ret
    let body = |second: [u8; 2], last: u8| {
        [&[0x53, 0x8b, 0x19, 0xeb, 0][..], &second, &[last, 0xc3]].concat()
    };
    // Six instructions in two blocks, the second with mov ecx, ecx, mov [edx], ecx or
    // mov [edx], ebx, where EBX no longer has the value of the caller. With pop ebx no register
    // waits.
    for (second, stores) in [([0x8b, 0xc9], 0), ([0x89, 0x0a], 1), ([0x89, 0x1a], 1)] {
        let (kept, before) = facts_and_work(&body(second, 0x5b));
        let (replaced, after) = facts_and_work(&body(second, 0x58));
        assert_eq!(kept, GprMask::default(), "{second:02x?}");
        assert_eq!(replaced, GprMask(X86_EBX), "{second:02x?}");
        // the values that the second reading looks for in the frame are paid for apart, and so is
        // the search for the load, to see whether it writes
        let frame = 13 + 8 + stores;
        let reading = 6 * (STEP + LOOK) + LOOK;
        assert_eq!(after, before + reading + frame, "{second:02x?}");
    }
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

/// A body uses what its first block reads before it writes it and before it calls. The bits are the
/// ones of the registers, 1 for EAX, 4 for ECX and 8 for EDX.
#[test]
fn a_body_says_which_registers_it_uses_as_it_receives_them() {
    let cases: [(&str, &[u8], u16); 7] = [
        ("ret", &[0xc3], 0),
        ("test ecx, edx; ret", &[0x85, 0xd1, 0xc3], 12),
        ("push ecx; pop ecx; ret", &[0x51, 0x59, 0xc3], 0),
        (
            "mov ecx, 1; test ecx, ecx; ret",
            &[0xb9, 1, 0, 0, 0, 0x85, 0xc9, 0xc3],
            0,
        ),
        (
            "test eax, eax; je over the next one; mov eax, 1; ret",
            &[0x85, 0xc0, 0x74, 5, 0xb8, 1, 0, 0, 0, 0xc3],
            1,
        ),
        (
            "jmp to the next one; test edx, edx; ret",
            &[0xeb, 0, 0x85, 0xd2, 0xc3],
            0,
        ),
        (
            "test ecx, ecx; call itself; test edx, edx; ret",
            &[0x85, 0xc9, 0xe8, 0xf9, 0xff, 0xff, 0xff, 0x85, 0xd2, 0xc3],
            4,
        ),
    ];
    for (name, bytes, uses) in cases {
        let effect = one(&mut Pe::new(), CALLEE, bytes);
        assert_eq!(effect.summary().uses.0, uses, "{name}");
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
