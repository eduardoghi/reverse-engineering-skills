//! The definitions of stack positions through a session. The answers and their evidence, who is
//! refused and why, and the quotas, one by one from nothing to more than enough.

use super::super::local::{
    LocalAnswer, LocalQuery, LocalRefusal, answer_locals, form, managed_calls,
};
use super::exception_images::{self, Code, Mode, Rtl};
use super::*;
use crate::abi::{EffectCache, managed_type};
use crate::analysis::Analysis;
use crate::dataflow::Hypothesis;
use crate::dataflow::frame::cleanup::{Extent, Managed, ManagedType, TypeAt};
use crate::dataflow::frame::{LocalRead, LocalSite, LocalStats, StoredFrom};
use crate::dataflow::points::Located;
use crate::program::Supposition;
use crate::x86::FlowControl;

pub(super) const HOLDER: u32 = 0x1500;
const SEGMENTS: u32 = 0x1600;
/// The loads of [`HOLDER`], `mov eax, [ebp-8]`, the same after a call and `mov ecx, [eax]`.
const LOADS: [u32; 3] = [0x1509, 0x1511, 0x1514];

/// `push ebp; mov ebp, esp; sub esp, 16; mov [ebp-8], ebx; mov eax, [ebp-8]; call LEAF;
/// mov eax, [ebp-8]; mov ecx, [eax]; leave; ret`, and a function that writes FS and loads.
fn holders() -> Vec<u8> {
    holders_image().build()
}

fn holders_image() -> Pe {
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
    pe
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

/// `mov fs:[0], esp; ret`, and `push ebp; mov ebp, esp; sub esp, 16; mov [ebp-8], ebx;
/// call LINKER; mov eax, [ebp-8]; leave; ret`, besides the functions of [`holders`].
fn with_a_linked_frame() -> Vec<u8> {
    const LINKER: u32 = 0x1700;
    let mut pe = holders_image();
    pe.export("@Unit@Links$qqrv", LINKS);
    let end = BASE as u32 + 0x1809 + 5;
    let mut call = vec![0xe8];
    call.extend_from_slice(&(BASE as u32 + LINKER).wrapping_sub(end).to_le_bytes());
    for (rva, bytes) in [
        (LINKER, &[0x64, 0x89, 0x25, 0, 0, 0, 0, 0xc3][..]),
        (0x1800, &[0x55, 0x89, 0xe5, 0x83, 0xec, 0x10]),
        (0x1806, &[0x89, 0x5d, 0xf8]),
        (0x1809, &call),
        (LINKS_LOAD, &[0x8b, 0x45, 0xf8, 0xc9, 0xc3]),
    ] {
        pe.code(rva, bytes);
    }
    pe.build()
}

const LINKS: u32 = 0x1800;
const LINKS_LOAD: u32 = 0x180e;

/// A function that calls a routine that returns with a frame linked has no stack positions and no
/// definitions, the first time and the next.
#[test]
fn a_function_refused_for_a_linked_frame_has_no_positions() {
    let data = with_a_linked_frame();
    let mut parent = Budget::default();
    let indexed = indexed(&data, &mut parent);
    let (answers, stats, stop) = ask_locals(&indexed, u64::MAX, large(), &[at(LINKS, LINKS_LOAD)]);
    let cause = DefEvidence::Degraded(DegradeCause::FrameLinkedByCall);
    let refusal = Some(LocalRefusal::Evidence(cause));
    assert_eq!((answers[0].refusal(), stop), (refusal, None));
    assert_eq!(stats.analysed_again, 0);

    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut Budget::default()).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let definition = DefinitionQuery {
        function: va(LINKS),
        point: Point::Before(va(LINKS_LOAD)),
        reg: EBX,
    };
    for _ in 0..2 {
        let positions = analysis.locals(&[at(LINKS, LINKS_LOAD)]).unwrap();
        assert_eq!(positions[0].refusal(), refusal);
        let definitions = analysis.definitions(&[definition]).unwrap();
        assert_eq!(definitions.answers[0].evidence(), cause);
    }
}

/// Under a cache too small to keep a solution, the positions solve a function again, and only one
/// that was not refused. No size of the cache gives a position to the refused one.
#[test]
fn a_function_refused_for_a_linked_frame_is_not_solved_again() {
    let data = with_a_linked_frame();
    let mut parent = Budget::default();
    let indexed = indexed(&data, &mut parent);
    let cause = DefEvidence::Degraded(DegradeCause::FrameLinkedByCall);
    let (mut again, mut refused_where_again) = (0, 0);
    for step in 0..400u64 {
        let limits = CfgLimits {
            cache_live_bytes: step * 64,
            ..large()
        };
        let (exact, stats, _) = ask_locals(&indexed, u64::MAX, limits, &[at(HOLDER, LOADS[0])]);
        let solved_again = exact[0].refusal().is_none() && stats.analysed_again == 1;
        let (answers, stats, _) = ask_locals(&indexed, u64::MAX, limits, &[at(LINKS, LINKS_LOAD)]);
        assert_eq!(stats.analysed_again, 0, "{step}");
        match answers[0].refusal() {
            Some(LocalRefusal::Evidence(DefEvidence::Incomplete(_))) => {}
            refusal => {
                assert_eq!(refusal, Some(LocalRefusal::Evidence(cause)), "{step}");
                refused_where_again += u64::from(solved_again);
            }
        }
        again += u64::from(solved_again);
    }
    assert!(
        again > 0 && refused_where_again > 0,
        "{again} {refused_where_again}"
    );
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

/// The routines that clear, each a `ret`, and the records of the types, each with its cell before.
const CLEARS: [(&str, u32); 4] = [
    ("@System@@LStrClr$qqrpv", 0x1b00),
    ("@System@@LStrArrayClr$qqrpvi", 0x1b10),
    ("@System@@FinalizeRecord$qqrpvt1", 0x1b20),
    ("@System@@InitializeRecord$qqrpvt1", 0x1b30),
];
pub(super) const TYPE_CELL: u32 = 0x1b40;
const OTHER_CELL: u32 = 0x1b60;

/// A function that sets `[ebp-4]`, gives the address of `[ebp-given]` to a callee and reads
/// `[ebp-4]`, with a `finally` that has `last`. A part of `first` or of `last` is code, or the
/// place of a routine to call. Gives the image and the address of the load.
pub(super) fn clearing(first: &[Part], given: i8, last: &[Part]) -> (Vec<u8>, u32) {
    let mut code = Code::new(Mode::Name);
    let put = |code: &mut Code, mut pc: u32, parts: &[Part]| {
        for part in parts {
            pc = match part {
                Part::Code(bytes) => code.at(pc, bytes),
                Part::Call(target) => code.call(pc, *target),
            };
        }
        pc
    };
    // push ebp; mov ebp, esp; add esp, -32; mov [ebp-4], eax
    let pc = code.at(
        HOLDER,
        &[0x55, 0x89, 0xe5, 0x83, 0xc4, 0xe0, 0x89, 0x45, 0xfc],
    );
    let pc = put(&mut code, pc, first);
    let open = pc;
    let pc = code.open(open);
    let pc = code.at(pc, &[0x8d, 0x45, -given as u8]);
    let load = code.call(pc, LEAF);
    // mov ecx, [ebp-4]
    let pc = code.at(load, &[0x8b, 0x4d, 0xfc]);
    let push = code.close(pc);
    let body = push + 5;
    let pc = put(&mut code, body, last);
    let handler = code.at(pc, &[0xc3]);
    code.stub(handler, Rtl::HandleFinally);
    let end = code.short(handler + 5, 0xeb, body);
    code.set_handler(open, handler);
    code.push(push, end);
    // mov esp, ebp; pop ebp; ret
    code.at(end, &[0x89, 0xec, 0x5d, 0xc3]);
    code.at(LEAF, &[0xc3]);
    // The cell with the address of the record, and a record of twelve bytes with its name.
    code.dword(TYPE_CELL, BASE as u32 + TYPE_CELL + 4);
    code.at(TYPE_CELL + 4, b"\x0e\x02TR\x0c\0\0\0");
    // A class, which no variable has.
    code.dword(OTHER_CELL, BASE as u32 + OTHER_CELL + 4);
    code.at(OTHER_CELL + 4, b"\x07\x02TC\x0c\0\0\0");
    let mut pe = Pe::new();
    // The handler gives EBP back because the import says which routine it is.
    let finally = exception_images::NAMES[Rtl::HandleFinally as usize];
    pe.import = Some((finally.into(), exception_images::IAT_RVA));
    pe.text[..code.bytes.len()].copy_from_slice(&code.bytes);
    pe.export("@Unit@Holder$qqrv", HOLDER);
    pe.export("@Unit@Leaf$qqrv", LEAF);
    for (name, rva) in CLEARS {
        pe.code(rva, &[0xc3]);
        pe.export(name, rva);
    }
    (pe.build(), load)
}

pub(super) enum Part {
    Code(Vec<u8>),
    Call(u32),
}

/// `lea eax, [ebp-place]` and the call.
pub(super) fn clear(place: i8, routine: usize) -> Vec<Part> {
    let lea = Part::Code(vec![0x8d, 0x45, -place as u8]);
    vec![lea, Part::Call(CLEARS[routine].1)]
}

/// The same with `mov edx, number` before the call, or `mov edx, [cell]` for the cell of a type.
pub(super) fn typed(place: i8, routine: usize, cell: u32) -> Vec<Part> {
    let mut parts = clear(place, routine);
    let mut load = vec![0x8b, 0x15];
    load.extend_from_slice(&(BASE as u32 + cell).to_le_bytes());
    parts.insert(1, Part::Code(load));
    parts
}

/// From the bytes of an image, with the names and the records of the types. The field that the
/// function clears by itself, in the middle of a record or at its start, is of a record that a
/// callee changes whole, so the supposition is false and the definition lists it. Where the bytes
/// that it clears have the place read too, the supposition gives nothing.
#[test]
fn a_function_that_clears_a_field_by_itself_lists_the_supposition() {
    let group = |count: u8| {
        let mut parts = clear(8, 1);
        parts.insert(1, Part::Code(vec![0xba, count, 0, 0, 0]));
        parts
    };
    let nothing = Vec::new;
    let cases = [
        ("nothing", nothing(), 12, nothing(), false),
        ("a field in the middle", nothing(), 12, clear(8, 0), true),
        ("a field at the start", nothing(), 8, clear(8, 0), true),
        (
            "the whole record",
            nothing(),
            12,
            typed(12, 2, TYPE_CELL),
            false,
        ),
        ("two in the group", nothing(), 8, group(2), false),
        ("one in the group", nothing(), 8, group(1), true),
        // The initialization of the record says that the field is inside it.
        ("guard", typed(12, 3, TYPE_CELL), 12, clear(8, 0), false),
        // The record is finalized with a type that is not read, and one of its fields by itself.
        (
            "a field of it too",
            typed(12, 3, TYPE_CELL),
            12,
            typed(12, 2, OTHER_CELL)
                .into_iter()
                .chain(clear(8, 0))
                .collect(),
            false,
        ),
        (
            "another type",
            typed(12, 3, OTHER_CELL),
            12,
            clear(8, 0),
            true,
        ),
        (
            "a type not read",
            nothing(),
            12,
            typed(8, 2, OTHER_CELL),
            true,
        ),
        (
            "another routine",
            nothing(),
            12,
            {
                let mut parts = clear(8, 0);
                parts[1] = Part::Call(LEAF);
                parts
            },
            false,
        ),
    ];
    for (what, first, given, last, kept) in cases {
        let (data, load) = clearing(&first, given, &last);
        let mut parent = Budget::default();
        let indexed = indexed(&data, &mut parent);
        let (answers, ..) = ask_locals(&indexed, u64::MAX, large(), &[at(HOLDER, load)]);
        let DefEvidence::Proven {
            values, program, ..
        } = answers[0].evidence()
        else {
            panic!("{what}, {:?}", answers[0]);
        };
        let sites = answers[0].assert_under(values, program).unwrap();
        let stored = LocalSite::Stored(va(HOLDER + 6), StoredFrom::Register(EAX));
        assert_eq!(sites.single() == Some(stored), kept, "{what}, {sites:?}");
        assert_eq!(program.contains(Supposition::CleanupBounds), kept, "{what}");
        if kept {
            let others: ProgramSet = Supposition::ALL
                .into_iter()
                .filter(|&one| one != Supposition::CleanupBounds)
                .map(ProgramSet::of)
                .fold(ProgramSet::EMPTY, |all, one| all.union(one));
            assert!(answers[0].assert_under(values, others).is_none(), "{what}");
        }
    }
}

/// The calls that clear are read and paid before the pass, and a quota that ends there or later
/// refuses the answer whole.
#[test]
fn a_quota_never_changes_what_an_area_tells() {
    let (data, load) = clearing(&typed(20, 3, TYPE_CELL), 12, &clear(8, 0));
    let mut parent = Budget::default();
    let indexed = indexed(&data, &mut parent);
    let session = |session_work| CfgLimits {
        session_work,
        ..large()
    };
    type Limited<'a> = &'a dyn Fn(u64) -> (u64, CfgLimits);
    let quotas: [Limited<'_>; 2] = [&|work| (work, large()), &|work| (u64::MAX, session(work))];
    for limits in quotas {
        let run = |limit| {
            let (parent, limits) = limits(limit);
            let (answers, stats, stop) = ask_locals(&indexed, parent, limits, &[at(HOLDER, load)]);
            (answers[0], stats, stop)
        };
        let (full, ..) = run(1 << 40);
        let DefEvidence::Proven { program, .. } = full.evidence() else {
            panic!("{full:?}");
        };
        assert!(program.contains(Supposition::CleanupBounds));
        // The least limit that is enough.
        let (mut short, mut enough) = (0, 1 << 40);
        while enough - short > 1 {
            let middle = (short + enough) / 2;
            match run(middle).0 == full {
                true => enough = middle,
                false => short = middle,
            }
        }
        let mut before = 0;
        for limit in (0..enough).step_by(1 + enough as usize / 400) {
            let (found, stats, stop) = run(limit);
            let refused = matches!(found.evidence(), DefEvidence::Incomplete(_));
            let leaves = matches!(found.leaves_evidence(), DefEvidence::Incomplete(_));
            assert!(refused || leaves, "{limit} of {enough}, {found:?}");
            assert!(stop.is_some(), "{limit} of {enough}");
            before += u32::from(stats.refused == 1);
        }
        assert!(before > 0);
        assert!((enough..enough + 50).all(|limit| run(limit).0 == full));
    }
}

/// The list of the calls that clear takes a search for each call of the flow, and has its bytes.
#[test]
fn the_list_of_the_calls_that_clear_is_paid_before() {
    let (data, load) = clearing(&typed(20, 3, TYPE_CELL), 12, &clear(8, 0));
    let mut parent = Budget::default();
    let indexed = indexed(&data, &mut parent);
    let tables = tables(&indexed);
    let mut parent = Budget::default();
    let mut cache = FlowCache::new();
    let mut cfg = CfgBudget::new(&mut parent, large());
    let mut session = ValueSession::new();
    let queries = [at(HOLDER, load)];
    let buffers = &mut Default::default();
    let mut out = Vec::new();
    let stop = answer_locals(
        &mut session,
        &tables,
        &mut cache,
        &mut cfg,
        &queries,
        buffers,
        &mut out,
    );
    assert_eq!(stop.unwrap(), None);
    let flow = cache
        .get(
            tables.image,
            tables.index,
            tables.imports,
            va(HOLDER),
            FlowOptions::LOCATE,
            &mut cfg,
        )
        .unwrap();
    assert!(flow.calls.len() > 2);
    let paid = 2 * flow.calls.len() as u64;
    let before = cfg.session_work();
    let calls = managed_calls(&session.effects, flow, &mut cfg).unwrap();
    assert_eq!(calls.len(), 2);
    assert!(cfg.session_work() - before >= paid);
    assert_eq!(cfg.temp_bytes(), size_of_val(&*calls) as u64);
}

/// Which calls clear, by the names of a routine of the image and of an import, reached by a thunk
/// or straight.
#[test]
fn the_calls_that_clear_are_known_by_their_names() {
    const SLOT: u32 = 0x4f00;
    let mut code = Code::new(Mode::Signature);
    let mut calls = Vec::new();
    let mut pc = HOLDER;
    for (target, does) in [
        (0x1b00, Some(Managed::Clear(Extent::Bytes(4)))),
        // A name that is not of such a routine, and two that do not say the same.
        (0x1b10, Some(Managed::Clear(Extent::Bytes(4)))),
        (0x1b20, None),
        (0x1b30, Some(Managed::Clear(Extent::Bytes(16)))),
        (LEAF, None),
    ] {
        calls.extend(does.map(|does| (pc, does)));
        pc = code.call(pc, target);
    }
    // call dword ptr [SLOT]
    let slot = (BASE as u32 + SLOT).to_le_bytes();
    calls.push((pc, Managed::Clear(Extent::Bytes(16))));
    pc = code.at(pc, &[0xff, 0x15]);
    pc = code.at(pc, &slot);
    code.at(pc, &[0xc3]);
    code.at(0x1b30, &[0xff, 0x25]);
    code.at(0x1b32, &slot);
    let mut pe = Pe::new();
    pe.text[..code.bytes.len()].copy_from_slice(&code.bytes);
    pe.import = Some(("@Variants@@VarClr$qqrr8TVarData".into(), SLOT));
    pe.export("@Unit@Holder$qqrv", HOLDER);
    for (name, rva) in [
        ("@System@@LStrClr$qqrpv", 0x1b00),
        ("@System@@LStrClr$qqrpv2", 0x1b10),
        ("@System@@Other$qqrpv", 0x1b10),
        ("@System@@UStrClr$qqrpv", 0x1b20),
        ("@System@@VarClear$qqrpv", 0x1b20),
        ("@Unit@Leaf$qqrv", LEAF),
    ] {
        pe.export(name, rva);
        pe.code(rva, &[0xc3]);
    }
    let data = pe.build();
    let mut parent = Budget::default();
    let indexed = indexed(&data, &mut parent);
    let mut cfg = CfgBudget::new(&mut parent, large());
    let flow = lease(&indexed, &mut cfg, HOLDER);
    let mut effects = EffectCache::new();
    let mut cache = FlowCache::new();
    effects
        .prepare(
            &indexed.view,
            &indexed.index,
            &indexed.exports,
            &indexed.imports,
            &mut cache,
            &mut cfg,
            &flow.calls,
        )
        .unwrap();
    assert_eq!(effects.managed_calls(&flow).collect::<Vec<_>>(), calls);
}

/// The size of a type and whether it is of a record, from its own record or from a cell.
#[test]
fn a_type_is_read_only_from_the_code_of_the_image() {
    const RECORD: u32 = 0x1800;
    const CELL: u32 = 0x1900;
    const SLOT: u32 = 0x1910;
    const DATA: u32 = 0x4f00;
    let address = |rva: u32| BASE as u32 + rva;
    let read = |bytes: &[u8], at: TypeAt| {
        let mut pe = Pe::new();
        pe.code(RECORD, bytes);
        pe.code(CELL, &address(RECORD).to_le_bytes());
        pe.import = Some(("Beep".into(), SLOT));
        let of_data = (DATA - locate_images::DATA_RVA) as usize;
        pe.data[of_data..of_data + 4].copy_from_slice(&address(RECORD).to_le_bytes());
        pe.data[of_data + 4..of_data + 4 + bytes.len()].copy_from_slice(bytes);
        let mut data = pe.build();
        // A cell of an import that already has the address of something.
        let cell = locate_images::HEADERS + (SLOT - locate_images::TEXT_RVA) as usize;
        data[cell..cell + 4].copy_from_slice(&address(RECORD).to_le_bytes());
        let mut parent = Budget::default();
        let indexed = indexed(&data, &mut parent);
        managed_type(&indexed.view, &indexed.imports, at)
    };
    let of = |size, record| Some(ManagedType { size, record });
    let record = TypeAt::Record(address(RECORD));
    for (what, bytes, found) in [
        ("a record", &b"\x0e\x03TRe\x0c\0\0\0"[..], of(12, true)),
        ("an array", b"\x0d\x01A\x20\x01\0\0", of(0x120, true)),
        ("one with routines", b"\x16\x01A\x08\0\0\0", of(8, true)),
        ("a string", b"\x0a\x01S\0\0\0\0", of(4, false)),
        ("a dynamic array", b"\x11\x01D\0\0\0\0", of(4, false)),
        ("a variant", b"\x0c\x01V\0\0\0\0", of(16, false)),
        ("a class", b"\x07\x01C\x0c\0\0\0", None),
        ("no name", b"\x0e\0\x0c\0\0\0", None),
        ("no size", b"\x0e\x01T\0\0\0\0", None),
        ("a negative size", b"\x0e\x01T\0\0\0\x80", None),
    ] {
        assert_eq!(read(bytes, record), found, "{what}");
        let cell = TypeAt::Cell(address(CELL));
        assert_eq!(read(bytes, cell), found, "{what}, by a cell");
    }
    let bytes = b"\x0e\x03TRe\x0c\0\0\0";
    for (what, at) in [
        ("the cell of an import", TypeAt::Cell(address(SLOT))),
        ("a cell that anyone may write", TypeAt::Cell(address(DATA))),
        ("a record there", TypeAt::Record(address(DATA + 4))),
        ("out of the image", TypeAt::Record(address(0x9000))),
        ("the end of the code", TypeAt::Cell(address(0x2ffe))),
    ] {
        assert_eq!(read(bytes, at), None, "{what}");
    }
}
