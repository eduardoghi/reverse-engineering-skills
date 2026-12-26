//! The definitions of stack positions through a session. The answers and their evidence, who is
//! refused and why, and the quotas, one by one from nothing to more than enough.

use super::super::local::{LocalAnswer, LocalQuery, LocalRefusal, answer_locals, form};
use super::*;
use crate::analysis::Analysis;
use crate::dataflow::Hypothesis;
use crate::dataflow::frame::{LocalRead, LocalSite, LocalStats, StoredFrom};
use crate::dataflow::points::Located;
use crate::program::Supposition;
use crate::x86::FlowControl;

const HOLDER: u32 = 0x1500;
const SEGMENTS: u32 = 0x1600;
/// The loads of [`HOLDER`], `mov eax, [ebp-8]`, the same after a call and `mov ecx, [eax]`.
const LOADS: [u32; 3] = [0x1509, 0x1511, 0x1514];

/// `push ebp; mov ebp, esp; sub esp, 16; mov [ebp-8], ebx; mov eax, [ebp-8]; call LEAF;
/// mov eax, [ebp-8]; mov ecx, [eax]; leave; ret`, and a function that writes FS and loads.
fn holders() -> Vec<u8> {
    let mut pe = Pe::new();
    pe.export("@Unit@Holder$qqrv", HOLDER);
    pe.export("@Unit@Segments$qqrv", SEGMENTS);
    pe.export("@Unit@Leaf$qqrv", LEAF);
    let end = BASE as u32 + 0x150c + 5;
    let mut call = vec![0xe8];
    call.extend_from_slice(&(BASE as u32 + LEAF).wrapping_sub(end).to_le_bytes());
    for (rva, bytes) in [
        (0x1500, &[0x55][..]),
        (0x1501, &[0x89, 0xe5]),
        (0x1503, &[0x83, 0xec, 0x10]),
        (0x1506, &[0x89, 0x5d, 0xf8]),
        (0x1509, &[0x8b, 0x45, 0xf8]),
        (0x150c, &call),
        (0x1511, &[0x8b, 0x45, 0xf8]),
        (0x1514, &[0x8b, 0x08]),
        (0x1516, &[0xc9, 0xc3]),
        // push ebp; mov ebp, esp; push ecx; mov fs, ax; mov eax, [ebp-4]; leave; ret
        (0x1600, &[0x55, 0x89, 0xe5, 0x51, 0x8e, 0xe0]),
        (0x1606, &[0x8b, 0x45, 0xfc, 0xc9, 0xc3]),
        (LEAF, &[0xb8, 7, 0, 0, 0, 0xc3]),
    ] {
        pe.code(rva, bytes);
    }
    pe.build()
}

fn at(function: u32, load: u32) -> LocalQuery {
    LocalQuery {
        function: va(function),
        load: va(load),
    }
}

/// The answers of `queries`, all of one function, to a new session, and the quota that ended it.
fn ask_locals(
    indexed: &Indexed<'_>,
    parent_work: u64,
    limits: CfgLimits,
    queries: &[LocalQuery],
) -> (Vec<LocalAnswer>, LocalStats, Option<Exhaustion>) {
    let mut parent = Budget::new(crate::Limits {
        work: parent_work,
        ..crate::Limits::default()
    });
    let mut cache = FlowCache::new();
    let mut cfg = CfgBudget::new(&mut parent, limits);
    let mut session = ValueSession::new();
    let mut out = Vec::new();
    let stop = answer_locals(
        &mut session,
        &tables(indexed),
        &mut cache,
        &mut cfg,
        queries,
        &mut Default::default(),
        &mut out,
    )
    .unwrap();
    assert_eq!(cfg.temp_bytes(), 0);
    assert_eq!(out.len(), queries.len());
    (out, session.locals, stop)
}

#[test]
fn a_load_of_the_frame_has_its_definition() {
    let data = holders();
    let mut parent = Budget::default();
    let indexed = indexed(&data, &mut parent);
    let queries = [
        at(HOLDER, LOADS[0]),
        at(HOLDER, LOADS[0] + 1),
        at(HOLDER, LOADS[1]),
        at(HOLDER, LOADS[2]),
        at(HOLDER, LEAF),
    ];
    let (answers, stats, _) = ask_locals(&indexed, u64::MAX, large(), &queries);
    let stored = LocalSite::Stored(va(0x1506), StoredFrom::Register(EBX));
    let hypotheses = HypothesisSet::of(Hypothesis::AbiAssumed);
    let private = ProgramSet::of(Supposition::PrivateLocals);
    let of = |answer: &LocalAnswer, values, program| {
        let sites = answer.assert_under(values, program)?;
        Some((answer.position(), sites.single()))
    };
    let found = Some((Some(-12), Some(stored)));
    let (none, nothing) = (HypothesisSet::EMPTY, ProgramSet::EMPTY);
    assert_eq!(of(&answers[0], none, nothing), found);
    // After the call only with what says that the callee leaves the position alone.
    let held = answers[2].evidence();
    let DefEvidence::Proven {
        values, program, ..
    } = held
    else {
        panic!("{held:?}");
    };
    assert!(
        values.contains(Hypothesis::AbiAssumed) && program == private,
        "{held:?}"
    );
    assert_eq!(of(&answers[2], none, private), None);
    assert_eq!(of(&answers[2], hypotheses, nothing), None);
    assert_eq!(of(&answers[2], values, private), found);
    let leaf = answers[2].leaves_under(values, private).unwrap();
    assert!(leaf.single().is_some() && !leaf.is_unknown());
    let not = |cause| Some(LocalRefusal::Evidence(DefEvidence::NotAnalyzed(cause)));
    assert_eq!(answers[1].refusal(), not(NotAnalyzed::InsideInstruction));
    assert_eq!(answers[3].refusal(), Some(LocalRefusal::Unplaced));
    assert_eq!(answers[4].refusal(), not(NotAnalyzed::NotInFlow));
    assert_eq!((stats.functions, stats.refused, stats.positions), (1, 0, 1));
    let (answers, ..) = ask_locals(&indexed, u64::MAX, large(), &[at(SEGMENTS, 0x1606)]);
    assert_eq!(answers[0].refusal(), Some(LocalRefusal::Segments));
}

/// The answers are in the order of the queries, a repeated one too, and a spent quota refuses the
/// functions after the one that it stopped.
#[test]
fn a_session_answers_in_the_order_of_the_queries() {
    let data = holders();
    let view = PeView::parse(&data, &mut Budget::default()).unwrap();
    let load = |at| LocalQuery {
        function: va(HOLDER),
        load: va(at),
    };
    let queries = [
        at(SEGMENTS, 0x1606),
        load(LOADS[1]),
        load(LOADS[0]),
        load(LOADS[1]),
    ];
    let ask = |session_work| {
        let mut budget = Budget::default();
        let limits = CfgLimits {
            session_work,
            ..large()
        };
        let mut analysis = Analysis::with_session_limits(&view, &mut budget, limits);
        assert_eq!(analysis.locals(&[]).unwrap(), []);
        analysis.locals(&queries).unwrap()
    };
    let found = ask(u64::MAX);
    assert_eq!(found[0].refusal(), Some(LocalRefusal::Segments));
    let evidence: Vec<_> = found[1..].iter().map(LocalAnswer::evidence).collect();
    assert_eq!((evidence[0], found[1]), (evidence[2], found[3]));
    assert_ne!(evidence[0], evidence[1]);
    assert_eq!(found[2].position(), Some(-12));
    let quota = DefEvidence::Incomplete(Exhaustion::Cfg(CfgResource::SessionWork));
    let refused = ask(0);
    assert_eq!(refused.len(), queries.len());
    assert!(refused.iter().all(|answer| answer.evidence() == quota));
}

/// A smaller limit gives the same answer or none, with the quota as its cause.
#[test]
fn a_quota_only_takes_answers_out() {
    let data = holders();
    let mut parent = Budget::default();
    let indexed = indexed(&data, &mut parent);
    let queries = [at(HOLDER, LOADS[0]), at(HOLDER, LOADS[1])];
    let session = |session_work| CfgLimits {
        session_work,
        ..large()
    };
    let redecode = |redecode_work| CfgLimits {
        redecode_work,
        ..large()
    };
    type Limited<'a> = &'a dyn Fn(u64) -> (u64, CfgLimits);
    let quotas: [Limited<'_>; 3] = [
        &|work| (work, large()),
        &|work| (u64::MAX, session(work)),
        &|work| (u64::MAX, redecode(work)),
    ];
    for (which, limits) in quotas.into_iter().enumerate() {
        let run = |limit| {
            let (parent, limits) = limits(limit);
            ask_locals(&indexed, parent, limits, &queries)
        };
        let (full, stats, stop) = run(1 << 40);
        assert_eq!(stop, None);
        assert!(full.iter().all(|answer| answer.refusal().is_none()));
        assert!(stats.work > 0);
        let (mut limit, mut enough, mut leaves) = (0, None, 0);
        while enough.is_none_or(|enough| limit < enough + 100) {
            let (found, stats, stop) = run(limit);
            for (now, full) in found.iter().zip(&full) {
                let refused = matches!(now.evidence(), DefEvidence::Incomplete(_));
                let short = matches!(now.leaves_evidence(), DefEvidence::Incomplete(_));
                assert!(now == full || refused || short, "{which} {limit}, {now:?}");
                assert!(!enough.is_some() || now == full, "{which} {limit}");
            }
            // Whoever asks learns here that the quota ended, not at the next function.
            let ended = |evidence| match evidence {
                DefEvidence::Incomplete(exhaustion) => Some(exhaustion),
                _ => None,
            };
            let cut = found.iter().find_map(|now| ended(now.leaves_evidence()));
            assert_eq!(stop, cut, "{which} {limit}");
            let sites = found.iter().all(|now| ended(now.evidence()).is_none());
            if sites && stop.is_some() {
                leaves += 1;
                assert_eq!(stats.refused, 1, "{which} {limit}");
            }
            if found == full {
                enough = enough.or(Some(limit));
            } else {
                assert!(which == 2 || stats.functions == 1, "{which} {limit}");
            }
            limit += 1;
        }
        // The two first quotas also end in the middle of the leaves.
        assert_eq!(leaves > 0, which < 2, "{which}");
    }
}

/// A load that nothing reaches is not analysed, unless the frame of a constructor is what says so.
#[test]
fn a_load_that_nothing_reaches_says_on_what_that_rests() {
    let start = Located::Start {
        block: 0,
        op: 0,
        control: FlowControl::Next,
    };
    let (unreached, frame) = (NotAnalyzed::Unreached, Supposition::ConstructorFrame);
    for (program, evidence) in [
        (ProgramSet::EMPTY, DefEvidence::NotAnalyzed(unreached)),
        (
            ProgramSet::of(frame),
            DefEvidence::Degraded(DegradeCause::FrameOrphans),
        ),
    ] {
        let answer = form(start, Some(LocalRead::Unreached), program);
        assert_eq!(answer.refusal(), Some(LocalRefusal::Evidence(evidence)));
    }
}
