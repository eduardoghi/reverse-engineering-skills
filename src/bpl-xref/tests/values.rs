#![forbid(unsafe_code)]
//! Value queries of `Analysis::values` over generated images. The answers
//! against the dataflow, the evidence of every flow and quota, the batch
//! policy, the kept facts and bodies, and images that share their RVAs.
//! Names are synthetic.

use bpl_xref::abi::{EffectCache, read_body};
use bpl_xref::analysis::Analysis;
use bpl_xref::cfg::{CfgBudget, CfgLimits, CfgResource, FlowCache, FlowOptions, UnresolvedReason};
use bpl_xref::claim::Weakness;
use bpl_xref::dataflow::{
    DataflowOptions, DegradeCause, EAX, EBP, EBX, ECX, EDI, EDX, ESI, ESP, GPRS, Gpr, Hypothesis,
    HypothesisSet, Kind, MOST_LEFT, OriginKind, Value as DataflowValue, VisitOrder,
};
use bpl_xref::locate::Exhaustion;
use bpl_xref::values::{
    Atom, Evidence, Location, NotAnalyzed, Point, Symbol, SymbolKind, TopCause, VALUE_BATCH, Value,
    ValueAnswer, ValueQuery, Width,
};
use bpl_xref::{Budget, ClassIndex, CodeIndex, ExportTable, ImportTable, Limits, PeView, Va};

#[path = "support/locate_images.rs"]
mod locate_images;
use locate_images::*;

#[path = "support/exception_images.rs"]
mod exception_images;

#[path = "values/definitions.rs"]
mod definitions;

#[path = "values/traces.rs"]
mod traces;

const CALLER: u32 = 0x1100;
const LEAF: u32 = 0x1200;
const WEAK: u32 = 0x1300;
const BIG: u32 = 0x1400;
const BIG_CALLER: u32 = 0x1a00;
const LOOP: u32 = 0x1b00;
const UNBALANCED: u32 = 0x1c00;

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

/// The instructions of `CALLER`, by start and length.
const CALLER_CODE: [(u32, u8); 13] = [
    (0x1100, 1), // push ebp
    (0x1101, 2), // mov ebp, esp
    (0x1103, 1), // push ebx
    (0x1104, 5), // mov eax, 5
    (0x1109, 5), // call LEAF
    (0x110e, 2), // mov ecx, eax
    (0x1110, 2), // xor edx, edx
    (0x1112, 2), // test ecx, ecx
    (0x1114, 2), // jz 0x1118
    (0x1116, 1), // inc ecx
    (0x1117, 1), // nop
    (0x1118, 1), // pop ebx
    (0x1119, 1), // pop ebp
];
/// The `ret` of `CALLER`.
const CALLER_RET: u32 = 0x111a;

/// An image with a caller of a leaf that destroys EBX when `clobber`, a
/// weak function, a large leaf with its caller and a loop.
fn image_with(clobber: bool) -> Vec<u8> {
    let mut pe = Pe::new();
    pe.export("@Unit@Caller$qqrv", CALLER);
    pe.export("@Unit@Leaf$qqrv", LEAF);
    pe.export("@Unit@Weak$qqrv", WEAK);
    pe.export("@Unit@Big$qqrv", BIG);
    pe.export("@Unit@BigCaller$qqrv", BIG_CALLER);
    pe.export("@Unit@Loop$qqrv", LOOP);
    pe.export("@Unit@Unbalanced$qqrv", UNBALANCED);
    pe.code(0x1100, &[0x55, 0x89, 0xe5, 0x53, 0xb8, 5, 0, 0, 0]);
    pe.code(0x1109, &call(0x1109, LEAF));
    pe.code(
        0x110e,
        &[
            0x89, 0xc1, 0x31, 0xd2, 0x85, 0xc9, 0x74, 0x02, 0x41, 0x90, 0x5b, 0x5d, 0xc3,
        ],
    );
    // mov eax, 7; mov ebx, eax when clobber; ret
    pe.code(LEAF, &[0xb8, 7, 0, 0, 0]);
    if clobber {
        pe.code(LEAF + 5, &[0x89, 0xc3, 0xc3]);
    } else {
        pe.code(LEAF + 5, &[0xc3]);
    }
    // je +2; jmp eax; ret, a path that no flow can follow
    pe.code(WEAK, &[0x74, 0x02, 0xff, 0xe0, 0xc3]);
    // a leaf of 1 200 instructions
    pe.code(BIG, &[0x90; 1200]);
    pe.code(BIG + 1200, &[0xc3]);
    // push esi; call BIG; pop esi; ret
    pe.code(BIG_CALLER, &[0x56]);
    pe.code(BIG_CALLER + 1, &call(BIG_CALLER + 1, BIG));
    pe.code(BIG_CALLER + 6, &[0x5e, 0xc3]);
    // xor ecx, ecx; inc ecx; cmp ecx, 10; jne -6; mov eax, ecx; ret
    pe.code(
        LOOP,
        &[
            0x31, 0xc9, 0x41, 0x83, 0xf9, 0x0a, 0x75, 0xfa, 0x89, 0xc8, 0xc3,
        ],
    );
    // push eax; ret, which returns to what EAX had
    pe.code(UNBALANCED, &[0x50, 0xc3]);
    pe.build()
}

fn generous() -> Limits {
    Limits {
        file_bytes: 1 << 20,
        read_bytes: 1 << 20,
        memory_bytes: 1 << 30,
        work: 1 << 40,
    }
}

fn reg(function: u32, point: Point, reg: Gpr) -> ValueQuery {
    ValueQuery {
        function: va(function),
        point,
        location: Location::Reg(reg),
    }
}

/// Every register before and after every instruction of `CALLER`.
fn caller_queries() -> Vec<ValueQuery> {
    let mut queries = Vec::new();
    for &(at, _) in &CALLER_CODE {
        for r in 0..GPRS as Gpr {
            queries.push(reg(CALLER, Point::Before(va(at)), r));
            queries.push(reg(CALLER, Point::After(va(at)), r));
        }
    }
    queries
}

/// Queries over every kind of point and function of the image.
fn mixed_queries() -> Vec<ValueQuery> {
    let mut queries = caller_queries();
    for r in [EAX, ECX, ESP, EBP] {
        queries.push(reg(CALLER, Point::Before(va(CALLER_RET)), r));
        queries.push(reg(CALLER, Point::After(va(CALLER_RET)), r));
        queries.push(reg(CALLER, Point::Before(va(0x1102)), r));
        queries.push(reg(CALLER, Point::Before(va(0x1180)), r));
        queries.push(reg(LEAF, Point::Before(va(LEAF)), r));
        queries.push(reg(LEAF, Point::After(va(LEAF)), r));
        queries.push(reg(WEAK, Point::Before(va(WEAK)), r));
        queries.push(reg(BIG_CALLER, Point::After(va(BIG_CALLER + 1)), r));
        queries.push(reg(BIG, Point::Before(va(BIG + 600)), r));
        queries.push(reg(LOOP, Point::Before(va(LOOP + 8)), r));
        queries.push(reg(LOOP, Point::After(va(LOOP + 2)), r));
        queries.push(reg(UNBALANCED, Point::After(va(UNBALANCED)), r));
    }
    // the other locations and the point after a call
    for (at, location) in [
        (0x1104, Location::Frame(-4)),
        (0x1104, Location::Stack(-12)),
        (0x1100, Location::Frame(0)),
        (0x1109, Location::Stack(-16)),
        (0x110e, Location::Frame(4)),
        (
            0x1104,
            Location::SubReg {
                reg: EAX,
                width: Width::Byte,
                high: true,
            },
        ),
    ] {
        queries.push(query(CALLER, Point::Before(va(at)), location));
        queries.push(query(CALLER, Point::After(va(at)), location));
    }
    for r in [EAX, EBX, ESP] {
        queries.push(reg(CALLER, Point::AfterCall(va(0x1109)), r));
        queries.push(reg(CALLER, Point::AfterCall(va(0x110e)), r));
        queries.push(reg(BIG_CALLER, Point::AfterCall(va(BIG_CALLER + 1)), r));
    }
    queries.push(query(LOOP, Point::After(va(LOOP + 2)), Location::Stack(-4)));
    queries.push(query(BIG, Point::Before(va(BIG + 600)), Location::Frame(0)));
    queries.push(reg(CALLER, Point::Before(va(CALLER)), 9));
    queries.push(ValueQuery {
        function: va(0x4010),
        point: Point::Before(va(0x4010)),
        location: Location::Reg(EAX),
    });
    queries
}

/// The answers of `queries` in a new session over `data` with `limits` and,
/// when given, the session limits.
fn answers(
    data: &[u8],
    limits: Limits,
    session: Option<CfgLimits>,
    queries: &[ValueQuery],
) -> Vec<ValueAnswer> {
    let mut budget = Budget::new(limits);
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = match session {
        Some(session) => Analysis::with_session_limits(&view, &mut budget, session),
        None => Analysis::new(&view, &mut budget),
    };
    analysis.values(queries).unwrap().answers
}

fn full(data: &[u8], queries: &[ValueQuery]) -> Vec<ValueAnswer> {
    answers(data, generous(), None, queries)
}

fn value(answer: &ValueAnswer) -> Value {
    *answer.assert().unwrap_or_else(|| panic!("{answer:?}"))
}

fn not_analyzed(answer: &ValueAnswer) -> NotAnalyzed {
    match answer.evidence() {
        Evidence::NotAnalyzed(cause) => cause,
        other => panic!("{other:?}"),
    }
}

/// The value of `reg` at `point` of `CALLER` among `caller_queries`.
fn at(list: &[ValueAnswer], point: Point, r: Gpr) -> ValueAnswer {
    let queries = caller_queries();
    let found = queries
        .iter()
        .position(|query| *query == reg(CALLER, point, r))
        .unwrap();
    list[found]
}

#[test]
fn an_empty_query_builds_nothing() {
    let data = image_with(false);
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let values = analysis.values(&[]).unwrap();
    assert!(values.answers.is_empty());
    assert_eq!(analysis.builds().sessions, 0);
    assert_eq!(analysis.builds().code_index, 0);
}

#[test]
fn the_registers_follow_the_code_and_the_effect_of_the_call() {
    let data = image_with(false);
    let list = full(&data, &caller_queries());
    let entry = |r| Value::Entry { reg: r, delta: 0 };
    assert_eq!(
        value(&at(&list, Point::Before(va(0x1100)), ESP)),
        entry(ESP)
    );
    assert_eq!(
        value(&at(&list, Point::After(va(0x1100)), ESP)),
        Value::Entry {
            reg: ESP,
            delta: -4
        }
    );
    // EBP is then the frame, so its own address of the frame is shown in
    // the coordinate of the frame too.
    assert_eq!(
        value(&at(&list, Point::After(va(0x1101)), EBP)),
        Value::FrameAddr {
            frame: 0,
            entry: -4
        }
    );
    assert_eq!(
        value(&at(&list, Point::After(va(0x1104)), EAX)),
        Value::Const(5)
    );
    // The body of the leaf removes nothing, so the stack is known past the
    // call, while EAX is its result. The body proves EBP kept with no
    // hypothesis, so the frame still gives its coordinate.
    let past = at(&list, Point::After(va(0x1109)), ESP);
    assert_eq!(
        value(&past),
        Value::FrameAddr {
            frame: -4,
            entry: -8
        }
    );
    // The point after the call is reached only if the leaf returns.
    assert_eq!(
        past.evidence(),
        Evidence::Proven {
            hypotheses: HypothesisSet::EMPTY,
            reach: HypothesisSet::of(Hypothesis::Returns),
        }
    );
    assert_eq!(
        value(&at(&list, Point::After(va(0x1109)), EAX)),
        Value::CallResult {
            site: va(0x1109),
            reg: EAX
        }
    );
    // EBX survives the call, and the body of the leaf, which never writes
    // it and calls nothing, proves so with no hypothesis.
    let ebx = at(&list, Point::After(va(0x1109)), EBX);
    assert_eq!(value(&ebx), entry(EBX));
    let Evidence::Proven { hypotheses, .. } = ebx.evidence() else {
        unreachable!()
    };
    assert_eq!(hypotheses, HypothesisSet::EMPTY);
    assert_eq!(
        value(&at(&list, Point::After(va(0x1110)), EDX)),
        Value::Const(0)
    );
    // A branch has no point after it.
    assert_eq!(
        not_analyzed(&at(&list, Point::After(va(0x1114)), ECX)),
        NotAnalyzed::OnBranch
    );
}

/// `After(I)` is `Before` of the next instruction of its block, and every
/// `Before` is the state that the dataflow of the same effects gives.
#[test]
fn after_an_instruction_is_before_the_next_and_before_is_the_dataflow() {
    let data = image_with(false);
    let list = full(&data, &caller_queries());
    for pair in CALLER_CODE.windows(2) {
        let ((at_rva, len), (next, _)) = (pair[0], pair[1]);
        // the end of a block, or a branch
        if at_rva + u32::from(len) != next || matches!(at_rva, 0x1114 | 0x1117) {
            continue;
        }
        for r in 0..GPRS as Gpr {
            assert_eq!(
                at(&list, Point::After(va(at_rva)), r),
                at(&list, Point::Before(va(next)), r),
                "{at_rva:#x} {r}"
            );
        }
    }
    // The dataflow over the same flow and effects, read by `state_before`.
    let mut budget = Budget::new(generous());
    let image = PeView::parse(&data, &mut budget).unwrap();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let classes = ClassIndex::discover(&image, &mut budget).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    let limits = CfgLimits::for_budget(&budget, u64::from(image.image_size()));
    let mut cfg = CfgBudget::new(&mut budget, limits);
    let mut flows = FlowCache::new();
    let flow = cfg
        .build_flow(
            &image,
            &index,
            &imports,
            va(CALLER),
            FlowOptions::LOCATE,
            bpl_xref::cfg::BuildKind::InitialDecode,
        )
        .unwrap();
    let mut effects = EffectCache::new();
    effects
        .prepare(
            &image,
            &index,
            &exports,
            &imports,
            &mut flows,
            &mut cfg,
            &flow.calls,
        )
        .unwrap();
    let options = DataflowOptions {
        diagnostics: false,
        order: VisitOrder::ReversePostorder,
    };
    let result = effects.analyse(&mut cfg, &image, &flow, options).unwrap();
    let solution = result.facts().unwrap();
    for &(rva, _) in &CALLER_CODE {
        let view = solution
            .state_before(&mut cfg, &image, &flow, va(rva))
            .unwrap();
        for r in 0..GPRS as Gpr {
            let answer = at(&list, Point::Before(va(rva)), r);
            let expected = view.reg(r);
            let rva_of = |site: Va| (site.0 - BASE) as u32;
            let atom = |atom: DataflowValue| match atom.kind() {
                Kind::Const(c) => Atom::Const(c),
                Kind::Entry { reg, delta } => Atom::Entry { reg, delta },
                Kind::Arg { offset, delta } => Atom::Arg { offset, delta },
                Kind::Origin {
                    site,
                    kind: OriginKind::Load,
                    ..
                } => Atom::LoadOf { site: va(site) },
                Kind::Origin { site, .. } => Atom::CallResult {
                    site: va(site),
                    reg: EAX,
                },
                other => panic!("{other:?}"),
            };
            match (value(&answer), expected.kind()) {
                (Value::Set(atoms), Kind::Set(id)) => {
                    let mine: Vec<Atom> =
                        solution.sets().atoms(id).iter().map(|&a| atom(a)).collect();
                    assert_eq!(atoms.as_slice(), mine.as_slice(), "{rva:#x} {r}");
                }
                (answer, expected) => {
                    let kind = match answer {
                        Value::Const(c) => Kind::Const(c),
                        Value::Symbol(symbol) => Kind::Const(symbol.va.0 as u32),
                        Value::Entry { reg, delta } => Kind::Entry { reg, delta },
                        // the frame coordinate needs no hypothesis the
                        // value does not list
                        Value::FrameAddr { entry, .. } => Kind::Entry {
                            reg: ESP,
                            delta: entry,
                        },
                        Value::LoadOf { site } => Kind::Origin {
                            site: rva_of(site),
                            kind: OriginKind::Load,
                            frame: false,
                        },
                        Value::CallResult { site, reg } => {
                            assert_eq!(reg, EAX);
                            Kind::Origin {
                                site: rva_of(site),
                                kind: OriginKind::CallResult,
                                frame: false,
                            }
                        }
                        Value::Arg { offset, delta } => Kind::Arg { offset, delta },
                        Value::Bits { mask, value } => Kind::Bits { mask, value },
                        Value::Top(TopCause::NotFrame) => Kind::Top,
                        Value::Top(TopCause::Any) => Kind::TopF,
                        Value::Top(TopCause::Load { site, frame }) => Kind::Origin {
                            site: rva_of(site),
                            kind: OriginKind::Load,
                            frame,
                        },
                        Value::Top(TopCause::CallResult { site, frame }) => Kind::Origin {
                            site: rva_of(site),
                            kind: OriginKind::CallResult,
                            frame,
                        },
                        other => panic!("{other:?}"),
                    };
                    assert_eq!(kind, expected, "{rva:#x} {r}");
                }
            }
            // any value rests on no hypothesis
            let hypotheses = if expected.kind() == Kind::TopF {
                HypothesisSet::EMPTY
            } else {
                expected.hypotheses()
            };
            assert_eq!(
                answer.evidence(),
                Evidence::Proven {
                    hypotheses,
                    reach: view.reach_hypotheses(),
                },
                "{rva:#x} {r}"
            );
        }
    }
}

#[test]
fn points_outside_the_instructions_or_the_flow_are_not_analyzed() {
    let data = image_with(false);
    let queries = mixed_queries();
    let list = full(&data, &queries);
    let find = |query: ValueQuery| list[queries.iter().position(|q| *q == query).unwrap()];
    // inside `mov ebp, esp`
    assert_eq!(
        not_analyzed(&find(reg(CALLER, Point::Before(va(0x1102)), EAX))),
        NotAnalyzed::InsideInstruction
    );
    // code that no path of the function reaches
    assert_eq!(
        not_analyzed(&find(reg(CALLER, Point::Before(va(0x1180)), EAX))),
        NotAnalyzed::NotInFlow
    );
    assert_eq!(
        not_analyzed(&find(reg(CALLER, Point::After(va(CALLER_RET)), EAX))),
        NotAnalyzed::OnBranch
    );
    assert_eq!(
        not_analyzed(&find(reg(CALLER, Point::Before(va(CALLER)), 9))),
        NotAnalyzed::InvalidRegister
    );
    // a function in data, where no flow starts
    let data_start = find(ValueQuery {
        function: va(0x4010),
        point: Point::Before(va(0x4010)),
        location: Location::Reg(EAX),
    });
    assert_eq!(
        data_start.evidence(),
        Evidence::NotAnalyzed(NotAnalyzed::InvalidStart)
    );
    assert!(data_start.hint().is_none());
    // a weak flow answers with its weakness and no value, at every point
    let weak = find(reg(WEAK, Point::Before(va(WEAK)), ESP));
    assert!(
        matches!(weak.evidence(), Evidence::Degraded(DegradeCause::Flow(_))),
        "{weak:?}"
    );
    assert!(weak.assert().is_none() && weak.hint().is_none());
    // a return to what a register had
    assert_eq!(
        find(reg(UNBALANCED, Point::After(va(UNBALANCED)), ESP)).evidence(),
        Evidence::Degraded(DegradeCause::ReturnsElsewhere)
    );
    // the loop joins ECX, while ESP stays known
    let joined = find(reg(LOOP, Point::Before(va(LOOP + 8)), ECX));
    assert!(matches!(value(&joined), Value::Top(_)), "{joined:?}");
    assert_eq!(
        value(&find(reg(LOOP, Point::Before(va(LOOP + 8)), ESP))),
        Value::Entry { reg: ESP, delta: 0 }
    );
}

/// The stub of an exception frame is not an instruction of the frame's
/// exact flow, and a flow from the stub leaves by the stub, a path that the
/// query cannot follow.
#[test]
fn the_stub_of_a_frame_is_not_a_point_of_its_function() {
    use exception_images::{Code, Mode, Rtl};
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
    let data = exception_images::image(&code, None);
    let at = |rva: u32| Va(u64::from(exception_images::BASE + rva));
    let query = |function: u32, point: Point, r: Gpr| ValueQuery {
        function: at(function),
        point,
        location: Location::Reg(r),
    };
    let queries = [
        query(FRAME, Point::Before(at(FRAME)), ESP),
        query(FRAME, Point::Before(at(HANDLER)), EBP),
        query(FRAME, Point::Before(at(HANDLER + 1)), EBP),
        query(FRAME, Point::After(at(HANDLER)), EBP),
        query(HANDLER, Point::Before(at(HANDLER)), ESP),
    ];
    let list = full(&data, &queries);
    assert_eq!(
        value(&list[0]),
        Value::Entry { reg: ESP, delta: 0 },
        "{list:?}"
    );
    for answer in &list[1..4] {
        assert_eq!(not_analyzed(answer), NotAnalyzed::NotInFlow);
    }
    assert!(
        matches!(
            list[4].evidence(),
            Evidence::Degraded(DegradeCause::Flow(Weakness::OpenPath {
                edge: Some(UnresolvedReason::ExceptionStub)
            }))
        ),
        "{:?}",
        list[4]
    );
}

/// A simple permutation, the same for every run.
fn shuffled(queries: &[ValueQuery], seed: u64) -> Vec<ValueQuery> {
    let mut list: Vec<ValueQuery> = queries
        .iter()
        .chain(queries.iter().step_by(3))
        .copied()
        .collect();
    let mut state = seed | 1;
    for at in (1..list.len()).rev() {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        list.swap(at, (state >> 33) as usize % (at + 1));
    }
    list
}

/// Session limits from the default ones with `session_work`.
fn session(session_work: u64) -> CfgLimits {
    CfgLimits {
        session_work,
        flow_work: session_work,
        redecode_work: session_work,
        ..CfgLimits::default()
    }
}

#[test]
fn the_answers_do_not_depend_on_the_order_or_the_repetition_of_the_queries() {
    let data = image_with(false);
    let queries = mixed_queries();
    for limits in [
        None,
        Some(session(2_000)),
        Some(session(20_000)),
        Some(session(60_000)),
    ] {
        let reference = answers(&data, generous(), limits, &queries);
        for seed in 1..4 {
            let list = shuffled(&queries, seed);
            let got = answers(&data, generous(), limits, &list);
            for (query, answer) in list.iter().zip(&got) {
                let at = queries.iter().position(|q| q == query).unwrap();
                assert_eq!(*answer, reference[at], "{limits:?} {query:?}");
            }
        }
    }
}

/// Session work from nothing to enough, in steps that stop the flows, the
/// preparation, the fixed point and the points.
fn sweep() -> impl Iterator<Item = u64> {
    (0..240u64).map(|step| step * step * 3)
}

#[test]
fn more_budget_never_changes_a_proven_answer() {
    let data = image_with(false);
    let queries = mixed_queries();
    let reference = full(&data, &queries);
    let mut seen = [0u32; 4];
    let mut check = |list: &[ValueAnswer], context: &str| {
        for (answer, expected) in list.iter().zip(&reference) {
            match answer.evidence() {
                Evidence::Proven { .. } => {
                    seen[0] += 1;
                    assert_eq!(answer, expected, "{context}");
                }
                Evidence::Incomplete(_) => {
                    seen[1] += 1;
                    assert!(answer.assert().is_none() && answer.hint().is_none());
                }
                Evidence::Degraded(_) => {
                    seen[2] += 1;
                    assert!(answer.assert().is_none());
                    assert!(matches!(expected.evidence(), Evidence::Degraded(_)));
                }
                Evidence::NotAnalyzed(_) => {
                    seen[3] += 1;
                    assert_eq!(answer, expected, "{context}");
                }
                other => panic!("{other:?}"),
            }
        }
    };
    for work in sweep() {
        let list = answers(&data, generous(), Some(session(work)), &queries);
        check(&list, &format!("session {work}"));
    }
    let base = CfgLimits::for_budget(&Budget::new(generous()), 1 << 16);
    for bytes in [0u64, 64, 256, 1 << 10, 4 << 10, 16 << 10, 64 << 10] {
        for limits in [
            CfgLimits {
                temp_live_bytes: bytes,
                ..base
            },
            CfgLimits {
                cache_live_bytes: bytes,
                single_flow_bytes: bytes,
                ..base
            },
            CfgLimits {
                total_live_bytes: bytes,
                ..base
            },
            CfgLimits {
                redecode_work: bytes,
                ..base
            },
            CfgLimits {
                flow_work: bytes,
                ..base
            },
        ] {
            let list = answers(&data, generous(), Some(limits), &queries);
            check(&list, &format!("{limits:?}"));
        }
    }
    for work in [0u64, 1 << 10, 8 << 10, 32 << 10, 128 << 10, 1 << 20] {
        for memory in [16u64 << 10, 64 << 10, 256 << 10, 1 << 20, 4 << 20] {
            let limits = Limits {
                work,
                memory_bytes: memory,
                ..generous()
            };
            let mut budget = Budget::new(limits);
            let Ok(view) = PeView::parse(&data, &mut budget) else {
                continue;
            };
            let mut analysis = Analysis::new(&view, &mut budget);
            let Ok(values) = analysis.values(&queries) else {
                continue;
            };
            check(&values.answers, &format!("parent {work} {memory}"));
        }
    }
    assert!(seen.iter().all(|&count| count > 0), "{seen:?}");
}

/// A quota of the flow of a callee refuses its body, so with more budget
/// the call could have another effect and every answer of its caller is
/// incomplete.
#[test]
fn a_call_whose_body_a_quota_refused_leaves_its_caller_incomplete() {
    let data = image_with(false);
    let queries = [
        reg(BIG_CALLER, Point::Before(va(BIG_CALLER)), ESP),
        reg(BIG_CALLER, Point::After(va(BIG_CALLER + 1)), ESP),
    ];
    let reference = full(&data, &queries);
    assert_eq!(
        value(&reference[1]),
        Value::Entry {
            reg: ESP,
            delta: -4
        }
    );
    let mut refused = 0;
    for flow_work in (0..200).map(|step| step * 400) {
        let limits = CfgLimits {
            flow_work,
            ..CfgLimits::default()
        };
        let list = answers(&data, generous(), Some(limits), &queries);
        if list[0].evidence() == Evidence::Incomplete(Exhaustion::Cfg(CfgResource::FlowWork))
            && list[1] == list[0]
        {
            refused += 1;
        } else {
            assert_eq!(list, reference, "{flow_work}");
        }
    }
    assert!(refused > 0);
}

/// Session limits from one value.
type Family = fn(u64) -> CfgLimits;

/// Every quota, wherever it stops the work (the flow, the effects, the
/// decoding of the analysis, its fixed point or the points), gives the same
/// `Incomplete` to the next query of the same function. A quota that comes back with the
/// next flow (memory, the quotas of one flow) never changes another answer,
/// and only a spent cumulative quota of the session changes an answer of the
/// first query, into an `Incomplete` one.
#[test]
fn a_refused_query_is_refused_again_with_the_same_quota() {
    let data = image_with(false);
    let large = mixed_queries();
    // One batch, so every function is asked by both queries.
    let small = &large[caller_queries().len()..];
    assert!(small.len() <= VALUE_BATCH);
    let mut stops = std::collections::BTreeSet::new();
    // the limits from one value, and whether their quota is cumulative
    let families: [(Family, bool); 4] = [
        (session, true),
        (
            |work| CfgLimits {
                redecode_work: work,
                ..CfgLimits::default()
            },
            true,
        ),
        (
            |work| CfgLimits {
                flow_work: work,
                ..CfgLimits::default()
            },
            false,
        ),
        (
            |bytes| CfgLimits {
                temp_live_bytes: bytes,
                ..CfgLimits::default()
            },
            false,
        ),
    ];
    let mut spent = 0;
    // Refusals of the flow, the effects, the decoding of the analysis, its
    // fixed point, the points and the answers.
    let mut phases = [0u64; 6];
    for (family, cumulative) in families {
        for (work, queries) in sweep().flat_map(|work| [(work, small), (work, &large[..])]) {
            let mut budget = Budget::new(generous());
            let view = PeView::parse(&data, &mut budget).unwrap();
            let mut analysis = Analysis::with_session_limits(&view, &mut budget, family(work));
            let first = analysis.values(queries).unwrap();
            let stats = analysis.value_stats();
            for (phase, count) in phases.iter_mut().zip([
                stats.refused_flow,
                stats.refused_effects,
                stats.refused_decoding,
                stats.refused_fixpoint,
                stats.refused_points,
                stats.refused_answers,
            ]) {
                *phase += count;
            }
            let second = analysis.values(queries).unwrap();
            for (one, two) in first.answers.iter().zip(&second.answers) {
                if let Evidence::Incomplete(cause) = one.evidence() {
                    stops.insert(format!("{cause:?}"));
                }
                if one == two {
                    continue;
                }
                // A batch after the one that a cumulative quota refused is
                // not asked, so its function was not refused and the next
                // query may ask it, or end before it.
                assert!(cumulative, "{work} {one:?} {two:?}");
                let spent_quota = |answer: &ValueAnswer| {
                    matches!(
                        answer.evidence(),
                        Evidence::Incomplete(Exhaustion::Cfg(
                            CfgResource::SessionWork | CfgResource::Redecode
                        ))
                    )
                };
                // A refused function is refused again with its quota, and
                // a spent quota of the session refuses the others now.
                if queries.len() == small.len() {
                    assert!(
                        !matches!(one.evidence(), Evidence::Incomplete(_)) && spent_quota(two),
                        "{work} {one:?} {two:?}"
                    );
                }
                assert!(
                    spent_quota(one) || spent_quota(two),
                    "{work} {one:?} {two:?}"
                );
                if matches!(one.evidence(), Evidence::Proven { .. }) {
                    spent += 1;
                }
            }
        }
    }
    assert!(stops.len() >= 3, "{stops:?}");
    assert!(spent > 0);
    assert!(phases.iter().all(|&count| count > 0), "{phases:?}");
}

/// The temporary memory that a large function lacks comes back when its
/// flow leaves, so it refuses that function alone and the next query of a
/// small one is answered as in a new session.
#[test]
fn a_memory_quota_of_one_function_leaves_the_next_one_alone() {
    let data = image_with(false);
    let big = [reg(BIG, Point::Before(va(BIG + 600)), ESP)];
    let small = [reg(CALLER, Point::Before(va(0x1117)), ECX)];
    let mut refused = 0;
    for bytes in (1..200u64).map(|step| step * 256) {
        let limits = CfgLimits {
            temp_live_bytes: bytes,
            ..CfgLimits::default()
        };
        let alone = answers(&data, generous(), Some(limits), &small);
        let mut budget = Budget::new(generous());
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::with_session_limits(&view, &mut budget, limits);
        let first = analysis.values(&big).unwrap().answers;
        if first[0].evidence() == Evidence::Incomplete(Exhaustion::Cfg(CfgResource::TempMemory)) {
            refused += 1;
        }
        assert_eq!(analysis.values(&small).unwrap().answers, alone, "{bytes}");
        assert_eq!(analysis.values(&big).unwrap().answers, first, "{bytes}");
    }
    assert!(refused > 0);
}

/// The same query asked again in a session gives the same answers, with a
/// large function refused by its memory beside a small one proven.
#[test]
fn repeating_a_query_never_turns_a_proven_answer_incomplete() {
    let data = image_with(false);
    let queries = [
        reg(CALLER, Point::Before(va(0x1117)), ECX),
        reg(BIG, Point::Before(va(BIG + 600)), ESP),
    ];
    let mut mixed = 0;
    for bytes in (1..200u64).map(|step| step * 256) {
        let limits = CfgLimits {
            temp_live_bytes: bytes,
            ..CfgLimits::default()
        };
        let mut budget = Budget::new(generous());
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::with_session_limits(&view, &mut budget, limits);
        let first = analysis.values(&queries).unwrap().answers;
        for _ in 0..3 {
            assert_eq!(analysis.values(&queries).unwrap().answers, first, "{bytes}");
        }
        if matches!(first[0].evidence(), Evidence::Proven { .. })
            && first[1].evidence() == Evidence::Incomplete(Exhaustion::Cfg(CfgResource::TempMemory))
        {
            mixed += 1;
        }
    }
    assert!(mixed > 0);
}

/// The work that a query charges to the session is the sum of its phases,
/// and every temporary byte is released, with the retained bytes held by
/// the flows and the facts of the cache.
#[test]
fn the_work_and_the_memory_of_the_queries_are_charged_as_spent() {
    let data = image_with(false);
    let queries = mixed_queries();
    for limits in [None, Some(session(20_000)), Some(session(60_000))] {
        let mut budget = Budget::new(generous());
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = match limits {
            Some(limits) => Analysis::with_session_limits(&view, &mut budget, limits),
            None => Analysis::new(&view, &mut budget),
        };
        // open the session first, so that its work starts from a count
        analysis.values(&queries[..1]).unwrap();
        for round in 0..2 {
            let before_stats = analysis.value_stats();
            let before = analysis.session_budget().unwrap().session_work();
            analysis.values(&queries).unwrap();
            let after_stats = analysis.value_stats();
            let cfg = analysis.session_budget().unwrap();
            let phases = (after_stats.flow_work - before_stats.flow_work)
                + (after_stats.prepare_work - before_stats.prepare_work)
                + (after_stats.analysis_work - before_stats.analysis_work)
                + (after_stats.point_work - before_stats.point_work)
                + (after_stats.answer_work - before_stats.answer_work);
            assert_eq!(cfg.session_work() - before, phases, "{limits:?} {round}");
            assert_eq!(cfg.temp_bytes(), 0);
            assert!(cfg.accounting_consistent());
            let cache = analysis.flow_cache().unwrap();
            assert_eq!(
                cfg.retained_bytes(),
                cache.retained_bytes() + cache.fact_bytes(),
                "{limits:?} {round}"
            );
        }
    }
}

/// A solution kept with its flow answers later points of the function as
/// the analysis does, decoding only the blocks of those points.
#[test]
fn a_kept_solution_answers_later_points_like_the_analysis() {
    let data = image_with(false);
    let queries = caller_queries();
    let (first, later) = queries.split_at(queries.len() / 2);
    let mut budget = Budget::new(generous());
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    analysis.values(first).unwrap();
    let analysed = analysis.value_stats();
    assert_eq!(analysed.analyses, 1);
    assert_eq!(analysed.facts_kept, 1);
    let got = analysis.values(later).unwrap().answers;
    let stats = analysis.value_stats();
    assert_eq!(stats.analyses, 1);
    assert_eq!(stats.facts_reused, 1);
    assert!(stats.point_redecode > 0);
    assert_eq!(got, full(&data, later));
    // one point decodes its block alone
    let one = [reg(CALLER, Point::Before(va(0x1117)), ECX)];
    let before = analysis.value_stats().point_redecode;
    assert_eq!(analysis.values(&one).unwrap().answers, full(&data, &one));
    let spent = analysis.value_stats().point_redecode - before;
    assert!(spent < stats.analysis_redecode, "{spent} {stats:?}");
}

/// The body that the analysis of a leaf read is the one the preparation of
/// its callers takes, without building its flow or reading it again.
#[test]
fn a_body_read_by_the_analysis_of_its_function_is_not_read_again() {
    let data = image_with(true);
    let leaf = [reg(LEAF, Point::Before(va(LEAF)), ESP)];
    let callers = caller_queries();
    let mut budget = Budget::new(generous());
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    analysis.values(&leaf).unwrap();
    let got = analysis.values(&callers).unwrap().answers;
    let effects = analysis.effect_stats();
    // the body of the leaf, and not the one of the caller, which makes a call
    assert_eq!(effects.bodies_kept, 1);
    assert_eq!(effects.bodies_reused, 1);
    assert_eq!(effects.bodies, 0);
    // the caller asked alone reads the body in the preparation
    assert_eq!(got, full(&data, &callers));
    // the kept facts are those of `read_body`
    let kept = *analysis.effects().kept_body(LEAF).unwrap();
    let mut budget = Budget::new(generous());
    let image = PeView::parse(&data, &mut budget).unwrap();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let classes = ClassIndex::discover(&image, &mut budget).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    let limits = CfgLimits::for_budget(&budget, u64::from(image.image_size()));
    let mut cfg = CfgBudget::new(&mut budget, limits);
    let mut flows = FlowCache::new();
    let flow = flows
        .get(
            &image,
            &index,
            &imports,
            va(LEAF),
            FlowOptions::LOCATE,
            &mut cfg,
        )
        .unwrap();
    let read = read_body(&mut cfg, &image, flow).unwrap().unwrap();
    assert_eq!(kept, read);
    // the leaf destroys EBX
    assert!(matches!(
        value(&at(&got, Point::After(va(0x1109)), EBX)),
        Value::Top(_)
    ));
}

/// The preparation goes three times over the stubs of the exception frames, each time with a
/// search, and a function that calls nothing pays for them alone.
#[test]
fn the_preparation_pays_for_each_stub_of_a_function_without_calls() {
    use exception_images::{Code, Mode, Terminal, finally, image, nop};
    let start = 0x1200;
    for (frames, search) in [(1u64, 2u64), (2, 3), (5, 4), (9, 5)] {
        let mut code = Code::new(Mode::Signature);
        let mut pc = code.at(start, &[0x55, 0x8b, 0xec]);
        for _ in 0..frames {
            pc = finally(&mut code, pc, Terminal::Ret, nop).cont;
        }
        code.at(pc, &[0x5d, 0xc3]);
        let data = image(&code, None);
        let mut budget = Budget::new(generous());
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        let query = [reg(start, Point::Before(va(pc)), EBP)];
        analysis.values(&query).unwrap();
        let paid = analysis.value_stats().prepare_work;
        assert_eq!(paid, 3 * search * frames, "{frames}");
    }
}

/// Two functions that call nothing and have an exception frame each. The second one prepares
/// its own stub, though the cache already has its image and no call asks for an effect.
#[test]
fn a_second_function_with_only_exception_frames_prepares_its_stub() {
    use exception_images::{Code, Mode, Terminal, finally, image, nop};
    let mut code = Code::new(Mode::Signature);
    let bodies = [0x1200, 0x1300].map(|start| {
        let open = code.at(start, &[0x55, 0x8b, 0xec]);
        let layout = finally(&mut code, open, Terminal::Ret, nop);
        code.at(layout.cont, &[0x5d, 0xc3]);
        (start, layout.body)
    });
    let data = image(&code, None);
    let mut budget = Budget::new(generous());
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    for (start, body) in bodies {
        let query = [reg(start, Point::Before(va(body)), EBP)];
        let got = analysis.values(&query).unwrap().answers;
        assert!(matches!(value(&got[0]), Value::Top(_)), "{got:?}");
    }
}

/// The facts that [`read_body`] gives of the function at `start`.
fn facts_of(data: &[u8], start: u32) -> bpl_xref::abi::BodyFacts {
    let mut budget = Budget::new(generous());
    let image = PeView::parse(data, &mut budget).unwrap();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let classes = ClassIndex::discover(&image, &mut budget).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    let limits = CfgLimits::for_budget(&budget, u64::from(image.image_size()));
    let mut cfg = CfgBudget::new(&mut budget, limits);
    let mut flows = FlowCache::new();
    let options = FlowOptions::LOCATE;
    let flow = flows
        .get(&image, &index, &imports, va(start), options, &mut cfg)
        .unwrap();
    read_body(&mut cfg, &image, flow).unwrap().unwrap()
}

/// The analysis of a function knows the frame pointer that its handler receives, which
/// [`read_body`] does not suppose. So it keeps no facts of the body, as it does of one without a
/// handler.
#[test]
fn the_body_of_a_function_with_a_handler_is_not_kept_from_its_analysis() {
    use exception_images::{Code, Mode, Rtl, except, image, nop};
    let start = 0x1200;
    let mut code = Code::new(Mode::Name);
    code.at(start, &[0x55, 0x8b, 0xec, 0x53, 0x33, 0xdb]);
    let layout = except(&mut code, start + 6, Rtl::HandleAnyException, nop, nop);
    // pop ebx; mov esp, ebp; pop ebp; ret
    code.at(layout.cont, &[0x5b, 0x8b, 0xe5, 0x5d, 0xc3]);
    // the same without the handler
    let plain = 0x1300;
    code.at(plain, &[0x55, 0x8b, 0xec, 0x53, 0x33, 0xdb]);
    code.at(plain + 6, &[0x5b, 0x8b, 0xe5, 0x5d, 0xc3]);
    let data = image(&code, None);
    let mut budget = Budget::new(generous());
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let query = [reg(start, Point::Before(va(layout.body)), EBP)];
    let got = analysis.values(&query).unwrap().answers;
    let Evidence::Proven { hypotheses, .. } = got[0].evidence() else {
        panic!("{got:?}");
    };
    assert!(hypotheses.contains(Hypothesis::EbpHandler));
    assert_eq!(analysis.effects().kept_body(start), None);
    let query = [reg(plain, Point::Before(va(plain + 6)), EBP)];
    analysis.values(&query).unwrap();
    let kept = *analysis.effects().kept_body(plain).unwrap();
    assert_eq!(kept, facts_of(&data, plain));
}

/// Two images with the same RVAs and leaves that remove different counts.
/// Each session answers with the effects of its own image, whatever the
/// other one asked before, and a cache of effects refuses the flows of the
/// other image.
#[test]
fn images_with_the_same_rvas_never_share_effects_or_facts() {
    let first = image_with(false);
    let second = image_with(true);
    let queries = caller_queries();
    let alone = [full(&first, &queries), full(&second, &queries)];
    assert_ne!(alone[0], alone[1]);
    let mut first_budget = Budget::new(generous());
    let mut second_budget = Budget::new(generous());
    let first_view = PeView::parse(&first, &mut first_budget).unwrap();
    let second_view = PeView::parse(&second, &mut second_budget).unwrap();
    let mut sessions = [
        Analysis::new(&first_view, &mut first_budget),
        Analysis::new(&second_view, &mut second_budget),
    ];
    for round in 0..2 {
        for (at, analysis) in sessions.iter_mut().enumerate() {
            let got = analysis.values(&queries).unwrap().answers;
            assert_eq!(got, alone[at], "{round} {at}");
        }
    }
    assert_eq!(
        value(&at(&alone[0], Point::After(va(0x1109)), EBX)),
        Value::Entry { reg: EBX, delta: 0 }
    );
    assert!(matches!(
        value(&at(&alone[1], Point::After(va(0x1109)), EBX)),
        Value::Top(_)
    ));
    // The effects of one session refuse a flow of the other image.
    let mut budget = Budget::new(generous());
    let image = PeView::parse(&second, &mut budget).unwrap();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let classes = ClassIndex::discover(&image, &mut budget).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    let limits = CfgLimits::for_budget(&budget, u64::from(image.image_size()));
    let mut cfg = CfgBudget::new(&mut budget, limits);
    let flow = cfg
        .build_flow(
            &image,
            &index,
            &imports,
            va(CALLER),
            FlowOptions::LOCATE,
            bpl_xref::cfg::BuildKind::InitialDecode,
        )
        .unwrap();
    let effects = sessions[0].effects();
    assert!(effects.effect_of(&flow, &flow.calls[0]).is_err());
    let options = DataflowOptions {
        diagnostics: false,
        order: VisitOrder::ReversePostorder,
    };
    assert!(effects.analyse(&mut cfg, &image, &flow, options).is_err());
}

/// Batches of `VALUE_BATCH` distinct queries, with the first refusal of a
/// quota of the session ending the batches after its own.
#[test]
fn a_quota_of_the_session_ends_the_later_batches() {
    let data = image_with(false);
    // more than two batches of distinct points of the large leaf
    let queries: Vec<ValueQuery> = (0..3 * VALUE_BATCH as u32)
        .map(|at| reg(BIG, Point::Before(va(BIG + at)), ESP))
        .chain(caller_queries())
        .collect();
    let mut stopped = 0;
    for work in sweep() {
        let mut budget = Budget::new(generous());
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::with_session_limits(&view, &mut budget, session(work));
        let values = analysis.values(&queries).unwrap();
        let Some((first, cause)) = values.first_refusal else {
            continue;
        };
        if !matches!(cause, Exhaustion::Cfg(CfgResource::SessionWork)) {
            continue;
        }
        stopped += 1;
        let mut sorted = queries.clone();
        sorted.sort();
        let at = sorted.iter().position(|query| *query == first).unwrap();
        let end = (at / VALUE_BATCH + 1) * VALUE_BATCH;
        for query in &sorted[end.min(sorted.len())..] {
            let answer = values.answers[queries.iter().position(|q| q == query).unwrap()];
            assert_eq!(answer.evidence(), Evidence::Incomplete(cause), "{work}");
        }
    }
    assert!(stopped > 0);
}

/// A function whose queries span several batches is analysed once, and its
/// answers are those of the same queries asked apart.
#[test]
fn a_function_over_several_batches_is_analysed_once() {
    let data = image_with(false);
    let queries: Vec<ValueQuery> = (0..1201)
        .flat_map(|at| {
            [
                reg(BIG, Point::Before(va(BIG + at)), ESP),
                reg(BIG, Point::After(va(BIG + at)), EAX),
            ]
        })
        .collect();
    assert!(queries.len() > 4 * VALUE_BATCH);
    let mut budget = Budget::new(generous());
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let got = analysis.values(&queries).unwrap().answers;
    let stats = analysis.value_stats();
    assert_eq!(stats.analyses, 1);
    assert_eq!(stats.facts_reused, 0);
    assert!(stats.batches > 4);
    for (n, chunk) in queries.chunks(97).enumerate() {
        let at = n * 97;
        assert_eq!(full(&data, chunk), got[at..at + chunk.len()]);
    }
}

/// A kept solution leaves the cache with its flow, so a function whose flow
/// was evicted is analysed again, with the same answers.
#[test]
fn a_kept_solution_leaves_with_its_flow() {
    let data = image_with(false);
    let one = [reg(CALLER, Point::Before(va(0x1117)), ECX)];
    let mut budget = Budget::new(generous());
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::with_session_limits(&view, &mut budget, session(1 << 32));
    let first = analysis.values(&one).unwrap().answers;
    assert_eq!(analysis.values(&one).unwrap().answers, first);
    assert_eq!(analysis.value_stats().analyses, 1);
    assert_eq!(analysis.value_stats().facts_reused, 1);
    // more functions than the cache holds, each a tail of the large leaf
    let others: Vec<ValueQuery> = (0..40)
        .map(|at| reg(BIG + 10 * at, Point::Before(va(BIG + 10 * at)), ESP))
        .collect();
    analysis.values(&others).unwrap();
    let evicted = analysis.flow_cache().unwrap().stats.facts_evicted;
    assert!(evicted > 0);
    assert_eq!(analysis.values(&one).unwrap().answers, first);
    let stats = analysis.value_stats();
    assert_eq!(stats.analyses, 42);
    assert_eq!(stats.facts_reused, 1);
}

/// After a cumulative quota stopped a query, the session keeps no refusal of
/// the functions after it, which give their own cause. Only the functions
/// refused up to the stop are kept, and a repeated query repeats them.
#[test]
fn a_query_stopped_by_a_spent_quota_keeps_no_more_refusals() {
    let data = image_with(false);
    let functions = [CALLER, LEAF, WEAK, BIG, BIG_CALLER, LOOP, UNBALANCED];
    let queries: Vec<ValueQuery> = functions
        .iter()
        .map(|&function| reg(function, Point::Before(va(function)), ESP))
        .collect();
    assert!(queries.len() <= VALUE_BATCH);
    let mut sorted = queries.clone();
    sorted.sort();
    let mut stopped = 0;
    for work in sweep() {
        let mut budget = Budget::new(generous());
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::with_session_limits(&view, &mut budget, session(work));
        let first = analysis.values(&sorted).unwrap().answers;
        let cause = |answer: &ValueAnswer| match answer.evidence() {
            Evidence::Incomplete(cause) => Some(cause),
            _ => None,
        };
        let Some(stop) = first
            .iter()
            .position(|answer| cause(answer).is_some_and(Exhaustion::spent))
        else {
            continue;
        };
        stopped += 1;
        let kept = first[..=stop]
            .iter()
            .filter(|answer| cause(answer).is_some())
            .count();
        assert_eq!(analysis.value_stats().refusals_kept, kept as u64, "{work}");
        // Functions after the stop give the quota that refused them.
        for answer in &first[stop + 1..] {
            if let Some(cause) = cause(answer) {
                assert!(cause.spent(), "{work} {cause:?}");
            }
        }
        let again = analysis.values(&sorted).unwrap().answers;
        for (n, (before, after)) in first.iter().zip(&again).enumerate() {
            if n <= stop && cause(before).is_some() {
                assert_eq!(before, after, "{work}");
            }
        }
    }
    assert!(stopped > 0);
}

/// A call whose body the temporary memory refused leaves that caller
/// `Incomplete`, and the callers of other targets as in a session of their
/// own, in either order. The preparation is not stopped, and asking again
/// prepares nothing.
#[test]
fn a_callee_refused_by_the_temporary_memory_leaves_other_callers_alone() {
    let data = image_with(false);
    let big = [reg(BIG_CALLER, Point::After(va(BIG_CALLER + 1)), ESP)];
    let small = [reg(CALLER, Point::Before(va(0x1117)), ECX)];
    let temp = Evidence::Incomplete(Exhaustion::Cfg(CfgResource::TempMemory));
    let mut seen = [0; 2];
    for bytes in (1..200u64).map(|step| step * 256) {
        let limits = CfgLimits {
            temp_live_bytes: bytes,
            ..CfgLimits::default()
        };
        let big_alone = answers(&data, generous(), Some(limits), &big);
        let small_alone = answers(&data, generous(), Some(limits), &small);
        if big_alone[0].evidence() != temp
            || !matches!(small_alone[0].evidence(), Evidence::Proven { .. })
        {
            continue;
        }
        for (n, order) in [[&big[..], &small[..]], [&small[..], &big[..]]]
            .iter()
            .enumerate()
        {
            let mut budget = Budget::new(generous());
            let view = PeView::parse(&data, &mut budget).unwrap();
            let mut analysis = Analysis::with_session_limits(&view, &mut budget, limits);
            for queries in order {
                let alone = if queries[0] == big[0] {
                    &big_alone
                } else {
                    &small_alone
                };
                assert_eq!(
                    &analysis.values(queries).unwrap().answers,
                    alone,
                    "{bytes} {n}"
                );
            }
            assert_eq!(analysis.effects().refused(), None, "{bytes} {n}");
            let effects = analysis.effect_stats();
            let prepare = analysis.value_stats().prepare_work;
            for queries in order.iter().chain(order) {
                let alone = if queries[0] == big[0] {
                    &big_alone
                } else {
                    &small_alone
                };
                assert_eq!(
                    &analysis.values(queries).unwrap().answers,
                    alone,
                    "{bytes} {n}"
                );
            }
            // the refused callee is not prepared again
            assert_eq!(analysis.effect_stats(), effects, "{bytes} {n}");
            assert_eq!(analysis.value_stats().prepare_work, prepare, "{bytes} {n}");
            seen[n] += 1;
        }
    }
    assert!(seen.iter().all(|&count| count > 0), "{seen:?}");
}

/// Functions of [`locations_image`].
const FRAMED: u32 = 0x1100;
const PLAIN_CODE: u32 = 0x1180;
const SLOT: u32 = DATA_RVA + 0x900;

/// `FRAMED` builds a frame, keeps 7 in it, loads addresses of the image and
/// a value of memory, and passes an address of the frame to a call it
/// cannot follow. `LEAF` returns 7.
fn locations_image() -> Vec<u8> {
    let mut pe = Pe::new();
    pe.export("@Unit@Framed$qqrv", FRAMED);
    pe.export("@Unit@Leaf$qqrv", LEAF);
    pe.import = Some(("Sleep".to_owned(), SLOT));
    let imm = |opcode: &[u8], rva: u32| {
        let mut bytes = opcode.to_vec();
        bytes.extend_from_slice(&(va(rva).0 as u32).to_le_bytes());
        bytes
    };
    pe.code(0x1100, &[0x55, 0x89, 0xe5, 0x6a, 0x07]);
    pe.code(0x1105, &imm(&[0xb8], LEAF));
    pe.code(0x110a, &imm(&[0xbb], PLAIN_CODE));
    pe.code(0x110f, &imm(&[0xb9], DATA_RVA + 0x40));
    pe.code(0x1114, &imm(&[0xba], SLOT));
    pe.code(0x1119, &imm(&[0x8b, 0x35], DATA_RVA + 0x44));
    pe.code(0x111f, &[0x8d, 0x7d, 0xfc, 0x57]);
    pe.code(0x1123, &imm(&[0xff, 0x15], DATA_RVA + 0x48));
    pe.code(0x1129, &[0x8b, 0x4d, 0xfc, 0xc9, 0xc3]);
    pe.code(PLAIN_CODE, &[0xc3]);
    pe.code(LEAF, &[0xb8, 7, 0, 0, 0, 0xc3]);
    pe.build()
}

fn query(function: u32, point: Point, location: Location) -> ValueQuery {
    ValueQuery {
        function: va(function),
        point,
        location,
    }
}

/// The positions of the stack and of the frame, the addresses of the image
/// and the provenance of a load, before and after a call that receives an
/// address of the frame and whose target the flow cannot follow.
#[test]
fn the_locations_read_the_frame_the_image_and_the_escape_of_a_call() {
    let data = locations_image();
    let call = 0x1123;
    let wanted = [
        // no frame before `mov ebp, esp`
        (Point::Before(va(0x1101)), Location::Frame(-4), None),
        (
            Point::Before(va(0x1105)),
            Location::Frame(-4),
            Some((Value::Const(7), HypothesisSet::EMPTY)),
        ),
        (
            Point::Before(va(0x1105)),
            Location::Stack(-8),
            Some((Value::Const(7), HypothesisSet::EMPTY)),
        ),
        (
            Point::After(va(0x1105)),
            Location::Reg(EAX),
            Some((
                Value::Symbol(Symbol {
                    va: va(LEAF),
                    kind: SymbolKind::Export,
                }),
                HypothesisSet::EMPTY,
            )),
        ),
        (
            Point::After(va(0x110a)),
            Location::Reg(EBX),
            Some((
                Value::Symbol(Symbol {
                    va: va(PLAIN_CODE),
                    kind: SymbolKind::Code,
                }),
                HypothesisSet::EMPTY,
            )),
        ),
        (
            Point::After(va(0x110f)),
            Location::Reg(ECX),
            Some((
                Value::Symbol(Symbol {
                    va: va(DATA_RVA + 0x40),
                    kind: SymbolKind::Data,
                }),
                HypothesisSet::EMPTY,
            )),
        ),
        (
            Point::After(va(0x1114)),
            Location::Reg(EDX),
            Some((
                Value::Symbol(Symbol {
                    va: va(SLOT),
                    kind: SymbolKind::Import,
                }),
                HypothesisSet::EMPTY,
            )),
        ),
        (
            Point::After(va(0x1119)),
            Location::Reg(ESI),
            Some((Value::LoadOf { site: va(0x1119) }, HypothesisSet::EMPTY)),
        ),
        (
            Point::After(va(0x111f)),
            Location::Reg(EDI),
            Some((
                Value::FrameAddr {
                    frame: -4,
                    entry: -8,
                },
                HypothesisSet::EMPTY,
            )),
        ),
        (
            Point::Before(va(call)),
            Location::Stack(-12),
            Some((
                Value::FrameAddr {
                    frame: -4,
                    entry: -8,
                },
                HypothesisSet::EMPTY,
            )),
        ),
        // The callee received an address of the frame, so the frame may hold
        // anything, the result of the call may be a frame address, and the
        // registers that the convention keeps, EBP included, rest on it.
        (
            Point::AfterCall(va(call)),
            Location::Frame(-4),
            Some((Value::Top(TopCause::Any), HypothesisSet::EMPTY)),
        ),
        (
            Point::AfterCall(va(call)),
            Location::Reg(EAX),
            Some((
                Value::Top(TopCause::CallResult {
                    site: va(call),
                    frame: true,
                }),
                HypothesisSet::of(Hypothesis::AbiAssumed),
            )),
        ),
        (
            Point::AfterCall(va(call)),
            Location::Reg(EBP),
            Some((
                Value::FrameAddr {
                    frame: 0,
                    entry: -4,
                },
                HypothesisSet::of(Hypothesis::AbiAssumed),
            )),
        ),
        (
            Point::AfterCall(va(call)),
            Location::Reg(ESI),
            Some((
                Value::LoadOf { site: va(0x1119) },
                HypothesisSet::of(Hypothesis::AbiAssumed),
            )),
        ),
    ];
    let queries: Vec<ValueQuery> = wanted
        .iter()
        .map(|&(point, location, _)| query(FRAMED, point, location))
        .collect();
    let answers = full(&data, &queries);
    for ((point, location, expected), answer) in wanted.into_iter().zip(&answers) {
        let context = format!("{point:?} {location:?} {answer:?}");
        match expected {
            None => assert_eq!(not_analyzed(answer), NotAnalyzed::NoFrame, "{context}"),
            Some((value, hypotheses)) => {
                assert_eq!(answer.assert(), Some(&value), "{context}");
                let Evidence::Proven {
                    hypotheses: listed, ..
                } = answer.evidence()
                else {
                    unreachable!()
                };
                assert_eq!(listed, hypotheses, "{context}");
            }
        }
    }
    // After a call is after it, while after any other instruction is no
    // point of this kind.
    let after = |point| full(&data, &[query(FRAMED, point, Location::Reg(EBX))])[0];
    assert_eq!(
        after(Point::AfterCall(va(call))),
        after(Point::After(va(call)))
    );
    assert_eq!(
        not_analyzed(&after(Point::AfterCall(va(0x1105)))),
        NotAnalyzed::NotCall
    );
    assert_eq!(
        not_analyzed(&after(Point::AfterCall(va(0x1106)))),
        NotAnalyzed::InsideInstruction
    );
    assert_eq!(
        not_analyzed(&after(Point::AfterCall(va(0x112d)))),
        NotAnalyzed::NotCall
    );
}

/// The parts of a register read its bits, a part that no register has is
/// refused, and a part of an address of the frame is any value.
#[test]
fn the_parts_of_a_register_read_its_bits() {
    let data = image_with(false);
    let part = |reg, width, high| Location::SubReg { reg, width, high };
    let wanted = [
        (part(EAX, Width::Byte, false), Some(Value::Const(5))),
        (part(EAX, Width::Byte, true), Some(Value::Const(0))),
        (part(EAX, Width::Word, false), Some(Value::Const(5))),
        (
            part(ESP, Width::Word, false),
            Some(Value::Top(TopCause::Any)),
        ),
        // the bits above a part are zero
        (
            part(EBX, Width::Byte, false),
            Some(Value::Bits {
                mask: 0xffff_ff00,
                value: 0,
            }),
        ),
        (part(ESP, Width::Byte, false), None),
        (part(EAX, Width::Word, true), None),
        (part(9, Width::Word, false), None),
    ];
    let queries: Vec<ValueQuery> = wanted
        .iter()
        .map(|&(location, _)| query(CALLER, Point::After(va(0x1104)), location))
        .collect();
    let answers = full(&data, &queries);
    for ((location, expected), answer) in wanted.into_iter().zip(&answers) {
        match expected {
            Some(value) => assert_eq!(answer.assert(), Some(&value), "{location:?}"),
            None => assert_eq!(
                not_analyzed(answer),
                NotAnalyzed::InvalidRegister,
                "{location:?}"
            ),
        }
    }
    // A part that no register has is refused before its function, even one
    // the flow does not begin at.
    let nowhere = query(
        0x4010,
        Point::Before(va(0x4010)),
        part(ESI, Width::Byte, true),
    );
    assert_eq!(
        not_analyzed(&full(&data, &[nowhere])[0]),
        NotAnalyzed::InvalidRegister
    );
}

/// After an instruction that goes on to the next one, every location holds
/// what it holds before the next, and after a call what it holds after it.
#[test]
fn after_an_instruction_every_location_is_before_the_next() {
    let data = image_with(false);
    let locations = [
        Location::Stack(-4),
        Location::Stack(-8),
        Location::Stack(4),
        Location::Frame(0),
        Location::Frame(-4),
        Location::Frame(6),
        Location::SubReg {
            reg: ECX,
            width: Width::Byte,
            high: false,
        },
        Location::SubReg {
            reg: EBP,
            width: Width::Word,
            high: false,
        },
    ];
    let mut queries = Vec::new();
    for &(at, _) in &CALLER_CODE {
        for location in locations {
            queries.push(query(CALLER, Point::Before(va(at)), location));
            queries.push(query(CALLER, Point::After(va(at)), location));
            queries.push(query(CALLER, Point::AfterCall(va(at)), location));
        }
    }
    let answers = full(&data, &queries);
    let find = |point, location| {
        answers[queries
            .iter()
            .position(|query| query.point == point && query.location == location)
            .unwrap()]
    };
    let mut compared = 0;
    for pair in CALLER_CODE.windows(2) {
        let ((at, len), (next, _)) = (pair[0], pair[1]);
        if at + u32::from(len) != next || matches!(at, 0x1114 | 0x1117) {
            continue;
        }
        for location in locations {
            let after = find(Point::After(va(at)), location);
            assert_eq!(after, find(Point::Before(va(next)), location), "{at:#x}");
            let after_call = find(Point::AfterCall(va(at)), location);
            if at == 0x1109 {
                assert_eq!(after_call, after);
            } else {
                assert_eq!(
                    after_call.evidence(),
                    Evidence::NotAnalyzed(NotAnalyzed::NotCall)
                );
            }
            compared += 1;
        }
    }
    assert!(compared > 50);
}

/// Functions of [`origins_image`].
const KEEPER: u32 = 0x1100;
const PLAIN: u32 = 0x1180;
const SERIAL: u32 = 0x1200;
const PLAIN_ONLY: u32 = 0x1280;
const JOINED: u32 = 0x1300;

/// `KEEPER` never writes EBX and makes a call it cannot follow, so its body
/// proves the preservation under the convention, `PLAIN` keeps EBX with no
/// call, and
/// `SERIAL`, `PLAIN_ONLY` and `JOINED` set EBX to 5 and cross them and a
/// call through memory, in a row or on two paths that join.
fn origins_image() -> Vec<u8> {
    let mut pe = Pe::new();
    for (name, at) in [
        ("@Unit@Keeper$qqrv", KEEPER),
        ("@Unit@Plain$qqrv", PLAIN),
        ("@Unit@Serial$qqrv", SERIAL),
        ("@Unit@PlainOnly$qqrv", PLAIN_ONLY),
        ("@Unit@Joined$qqrv", JOINED),
    ] {
        pe.export(name, at);
    }
    let through = |at: u32| {
        let mut bytes = vec![0xff, 0x15];
        bytes.extend_from_slice(&(va(DATA_RVA + 0x48).0 as u32).to_le_bytes());
        (at, bytes)
    };
    let (at, bytes) = through(KEEPER);
    pe.code(at, &bytes).code(KEEPER + 6, &[0xc3]);
    pe.code(PLAIN, &[0xc3]);
    pe.code(SERIAL, &[0xbb, 5, 0, 0, 0]);
    pe.code(SERIAL + 5, &call(SERIAL + 5, KEEPER));
    let (at, bytes) = through(SERIAL + 10);
    pe.code(at, &bytes);
    pe.code(SERIAL + 16, &call(SERIAL + 16, PLAIN));
    pe.code(SERIAL + 21, &[0x89, 0xd8, 0xc3]);
    pe.code(PLAIN_ONLY, &[0xbb, 5, 0, 0, 0]);
    pe.code(PLAIN_ONLY + 5, &call(PLAIN_ONLY + 5, PLAIN));
    pe.code(PLAIN_ONLY + 10, &[0x89, 0xd8, 0xc3]);
    // mov ebx, 5, test eax, eax and jz to the call through memory, else call
    // KEEPER and jmp to the join after it.
    pe.code(JOINED, &[0xbb, 5, 0, 0, 0, 0x85, 0xc0, 0x74, 7]);
    pe.code(JOINED + 9, &call(JOINED + 9, KEEPER));
    pe.code(JOINED + 14, &[0xeb, 6]);
    let (at, bytes) = through(JOINED + 16);
    pe.code(at, &bytes);
    pe.code(JOINED + 22, &[0x89, 0xd8, 0xc3]);
    pe.build()
}

/// A value kept across calls with different evidence of their preservation,
/// in a row or on paths that join, rests on every kind of that evidence, and
/// one kept only by a body that proves it with no hypothesis rests on none.
/// A value that rests on the convention never comes out without it.
#[test]
fn a_value_kept_across_calls_rests_on_every_kind_of_their_evidence() {
    let data = origins_image();
    let under = HypothesisSet::of(Hypothesis::AbiBodyUnderAbi);
    let both = under.with(Hypothesis::AbiAssumed);
    let wanted = [
        (Point::AfterCall(va(SERIAL + 5)), under),
        (Point::AfterCall(va(SERIAL + 10)), both),
        (Point::AfterCall(va(SERIAL + 16)), both),
        (Point::Before(va(SERIAL + 21)), both),
        (Point::AfterCall(va(PLAIN_ONLY + 5)), HypothesisSet::EMPTY),
        (Point::Before(va(JOINED + 22)), both),
    ];
    let queries: Vec<ValueQuery> = wanted
        .iter()
        .map(|&(point, _)| {
            let function = [JOINED, PLAIN_ONLY, SERIAL]
                .into_iter()
                .find(|&start| point.va() >= va(start))
                .unwrap();
            query(function, point, Location::Reg(EBX))
        })
        .collect();
    let answers = full(&data, &queries);
    for ((point, hypotheses), answer) in wanted.iter().zip(&answers) {
        assert_eq!(value(answer), Value::Const(5), "{point:?}");
        match answer.evidence() {
            Evidence::Proven {
                hypotheses: found, ..
            } => assert_eq!(found, *hypotheses, "{point:?}"),
            other => panic!("{point:?} {other:?}"),
        }
    }
}

/// The values of `[ebp-8]` and `[ebp-16]`, which hold 7 and 9, after `bytes`,
/// which run after `mov ecx, offset`.
fn after_bit(offset: i32, bytes: &[u8]) -> [Value; 2] {
    let mut pe = Pe::new();
    pe.export("@Unit@Bits$qqrv", 0x1100);
    let code: Vec<u8> = [
        &[0x55, 0x89, 0xe5, 0x83, 0xc4, 0xf0][..],
        &[0xc7, 0x45, 0xf8, 7, 0, 0, 0],
        &[0xc7, 0x45, 0xf0, 9, 0, 0, 0],
        &[0xb9],
        &offset.to_le_bytes(),
        bytes,
        &[0x8b, 0x45, 0xf8, 0x8b, 0x55, 0xf0, 0xc9, 0xc3],
    ]
    .concat();
    pe.code(0x1100, &code);
    let read = 0x1100 + code.len() as u32 - 8;
    let answers = full(
        &pe.build(),
        &[
            reg(0x1100, Point::Before(va(read + 6)), EAX),
            reg(0x1100, Point::Before(va(read + 6)), EDX),
        ],
    );
    [value(&answers[0]), value(&answers[1])]
}

/// `bts`, `btr` and `btc` with the offset in a register change a dword or a
/// word away from the address, on both sides of it, so no position of the
/// frame keeps its value. With the offset in the instruction they change the
/// operand at the address, and `bt` changes nothing.
#[test]
fn a_bit_instruction_with_its_offset_in_a_register_writes_away_from_its_address() {
    let known = [Value::Const(7), Value::Const(9)];
    let modrm = [0x4d, 0xf4]; // [ebp-12], ecx
    for prefixes in [&[][..], &[0x66], &[0xf0], &[0xf0, 0x66]] {
        for opcode in [0xab, 0xb3, 0xbb] {
            let bytes = [prefixes, &[0x0f, opcode], &modrm].concat();
            // The first bit of the position above and of the one below, and one inside.
            for offset in [32, -32, 5] {
                let found = after_bit(offset, &bytes);
                assert!(
                    found.iter().all(|value| matches!(value, Value::Top(_))),
                    "{bytes:02x?} {offset} {found:?}"
                );
            }
        }
        // bts, btr and btc with the offset 37 in the instruction.
        for extension in [5, 6, 7] {
            let bytes = [prefixes, &[0x0f, 0xba, 0x45 | extension << 3, 0xf4, 37]].concat();
            assert_eq!(after_bit(0, &bytes), known, "{bytes:02x?}");
        }
    }
    for prefixes in [&[][..], &[0x66]] {
        let bytes = [prefixes, &[0x0f, 0xa3], &modrm].concat();
        assert_eq!(after_bit(32, &bytes), known, "{bytes:02x?}");
    }
}

/// ECX and EDX after `bytes`, which run where the dword below ESP holds an
/// address of the frame, also in ECX, and EDX is zero.
fn over_an_address(bytes: &[u8]) -> [Value; 2] {
    let mut pe = Pe::new();
    pe.export("@Unit@Pushes$qqrv", 0x1100);
    let code = [
        // xor edx, edx; lea eax, [esp]; push eax; pop ecx
        &[0x31, 0xd2, 0x8d, 0x04, 0x24, 0x50, 0x59][..],
        bytes,
        &[0xc3],
    ]
    .concat();
    pe.code(0x1100, &code);
    let end = Point::Before(va(0x1100 + code.len() as u32 - 1));
    let answers = full(&pe.build(), &[reg(0x1100, end, ECX), reg(0x1100, end, EDX)]);
    [value(&answers[0]), value(&answers[1])]
}

/// `push` of the six segment registers.
const PUSH_SEGMENT: [&[u8]; 6] = [
    &[0x06],
    &[0x0e],
    &[0x16],
    &[0x1e],
    &[0x0f, 0xa0],
    &[0x0f, 0xa8],
];

/// A `push` of a segment register writes the low word of its slot, so the
/// dword it leaves there may still be the address that the slot held.
#[test]
fn a_push_of_a_segment_register_keeps_the_high_half_of_its_slot() {
    for push in PUSH_SEGMENT {
        let [address, found] = over_an_address(&[push, &[0x5a]].concat());
        assert_eq!(address, Value::Entry { reg: ESP, delta: 0 });
        assert_eq!(found, Value::Top(TopCause::Any), "{push:02x?}");

        // With 16 bits, the dword of the word and of the low half of the
        // address, after sub esp, 2.
        let word = [&[0x66], push].concat();
        let [_, found] = over_an_address(&[&word, &[0x83, 0xec, 2, 0x5a][..]].concat());
        assert_eq!(found, Value::Top(TopCause::Any), "{word:02x?}");
    }
    // The flags fill their slot, pushfd.
    let [_, found] = over_an_address(&[0x9c, 0x5a]);
    assert_eq!(found, Value::Top(TopCause::NotFrame));
}

/// The shape of `IntToStr`, which gives a helper in ESI the end of a buffer in its frame. The
/// helper writes the digits backwards and gives ESI back lower, still in the frame, so what
/// the function then passes in EDX is a frame address and the frame escapes. The ESI that
/// the function saved is no longer known at its `ret`, and neither is what it returns.
#[test]
fn a_pointer_that_a_helper_moves_back_in_a_saved_register_is_a_frame_address() {
    const HELPER: u32 = 0x1200;
    const OTHER: u32 = 0x1300;
    let mut pe = Pe::new();
    pe.export("@Unit@Text$qqrv", 0x1100);
    pe.export("@Unit@Helper$qqrv", HELPER);
    pe.export("@Unit@Other$qqrv", OTHER);
    // push esi; mov esi, esp; sub esp, 16; xor ecx, ecx; push edx; xor edx, edx
    pe.code(
        0x1100,
        &[
            0x56, 0x89, 0xe6, 0x83, 0xec, 16, 0x31, 0xc9, 0x52, 0x31, 0xd2,
        ],
    );
    pe.code(0x110b, &call(0x110b, HELPER));
    // mov edx, esi; pop eax
    pe.code(0x1110, &[0x89, 0xf2, 0x58]);
    pe.code(0x1113, &call(0x1113, OTHER));
    // add esp, 16; pop esi; ret
    pe.code(0x1118, &[0x83, 0xc4, 16, 0x5e, 0xc3]);
    // dec esi; mov byte [esi], 0x30; ret
    pe.code(HELPER, &[0x4e, 0xc6, 0x06, 0x30, 0xc3]);
    // mov dword [edx], 0; ret
    pe.code(OTHER, &[0xc7, 0x02, 0, 0, 0, 0, 0xc3]);
    let before = |at: u32, of: Gpr| reg(0x1100, Point::Before(va(at)), of);
    let found = full(
        &pe.build(),
        &[
            before(0x1110, ESI),
            before(0x1113, EDX),
            before(0x1118, EAX),
            before(0x111c, ESI),
        ],
    );
    for (answer, name) in found.iter().zip(["helper", "passed", "result", "saved"]) {
        let frame = matches!(
            value(answer),
            Value::Top(TopCause::Any | TopCause::CallResult { frame: true, .. })
        );
        assert!(frame, "{name} {answer:?}");
    }
}

/// The functions of [`a_call_before_a_frame_marks_its_handler`], a frame after a call. Each has
/// its name, its image, its entry, the opening, the starts of the handler bodies (one twice when
/// it is the only one) and the code after the frame, and whether there is a call.
fn frames_after_calls() -> Vec<(String, Vec<u8>, [u32; 5], bool)> {
    use exception_images::{Code, Mode, Rtl, Terminal, except, finally, image, nop, on_clauses};
    // Not called, jmp eax, which nothing follows, and mov eax, 1; ret.
    let targets = [
        None,
        Some(&[0xff, 0xe0][..]),
        Some(&[0xb8, 1, 0, 0, 0, 0xc3]),
    ];
    let mut images = Vec::new();
    for form in 0..18 {
        let (target, apart, kind) = (targets[form / 6], form & 1 != 0, form / 2 % 3);
        let mut code = Code::new(Mode::Signature);
        // push ebp; mov ebp, esp; mov ebx, 1
        let mut pc = code.at(CALLER, &[0x55, 0x8b, 0xec, 0xbb, 1, 0, 0, 0]);
        if let Some(target) = target {
            code.at(LEAF, target);
            pc = code.call(pc, LEAF);
        }
        if apart {
            // test eax, eax; je to the next instruction
            pc = code.at(pc, &[0x85, 0xc0, 0x74, 0x00]);
        }
        let (layout, handlers) = match kind {
            0 => {
                let layout = finally(&mut code, pc, Terminal::Ret, nop);
                (layout, [layout.body; 2])
            }
            1 => {
                let layout = except(&mut code, pc, Rtl::HandleAnyException, nop, nop);
                (layout, [layout.body; 2])
            }
            // an `on` and an `else`
            _ => {
                let (layout, bodies) = on_clauses(&mut code, pc, &[(0x1800, 1), (0, 1)]);
                (layout, [bodies[0], bodies[1]])
            }
        };
        // nop; pop ebp; ret
        code.at(layout.cont, &[0x90, 0x5d, 0xc3]);
        images.push((
            format!(
                "{target:x?}, own block {apart}, {}",
                ["finally", "except", "on"][kind]
            ),
            image(&code, None),
            [CALLER, pc, handlers[0], handlers[1], layout.cont],
            target.is_some(),
        ));
    }
    images
}

/// A handler runs only after its frame is open, so a call before the opening, in the same block
/// or in one before it, may keep the handler from being reached, whatever the target. Without a
/// call no point of the function depends on one.
#[test]
fn a_call_before_a_frame_marks_its_handler() {
    for (name, data, points, called) in frames_after_calls() {
        let queries = points.map(|at| reg(CALLER, Point::Before(va(at)), EBX));
        for (at, answer) in full(&data, &queries).iter().enumerate() {
            let Evidence::Proven { reach, .. } = answer.evidence() else {
                panic!("{name}, {at} {answer:?}");
            };
            let marked = HypothesisSet::of(Hypothesis::Returns);
            let expected = if called && at > 0 {
                marked
            } else {
                HypothesisSet::EMPTY
            };
            assert_eq!(reach, expected, "{name}, {at}");
        }
    }
}

/// What the call of [`left_by_a_call`] reaches.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Leaving {
    /// `TryFinallyExit`, by a direct call to its body or to the thunk of its import.
    Exit,
    /// `TryFinallyExit`, by a call through its import slot.
    ExitSlot,
    /// Another routine.
    Leaf,
}

/// A function with a try/finally whose protected body leaves by a call, and whose finally body
/// writes 3 in EBX, ESI, EDI and `[ebp-4]`, which hold 1 before the frame. When `opened` is false
/// a path that jumps over the opening of the frame is the only one to the call. The image and the
/// address of the call.
fn left_by_a_call(mode: exception_images::Mode, leaving: Leaving, opened: bool) -> (Vec<u8>, u32) {
    use exception_images::{Code, IAT_RVA, Rtl, image};
    let mut code = Code::new(mode);
    // ret
    code.at(LEAF, &[0xc3]);
    // push ebp; mov ebp, esp; push ecx; push ebx; push esi; push edi
    let pc = code.at(CALLER, &[0x55, 0x8b, 0xec, 0x51, 0x53, 0x56, 0x57]);
    // mov ebx, 1; mov esi, 1; mov edi, 1; mov dword [ebp-4], 1; test eax, eax
    let ones = |to: u8| {
        [
            0xbb, to, 0, 0, 0, 0xbe, to, 0, 0, 0, 0xbf, to, 0, 0, 0, 0xc7, 0x45, 0xfc, to, 0, 0, 0,
        ]
    };
    let pc = code.at(pc, &ones(1));
    let jump = code.at(pc, &[0x85, 0xc0]);
    let open = if opened { jump } else { jump + 2 };
    let pc = code.open(open);
    // je or jmp to the end of the protected body, over the call
    let over = if opened { pc + 2 } else { pc };
    let pc = if opened {
        code.at(pc, &[0x85, 0xc0])
    } else {
        pc
    };
    let site = pc + 2;
    let leave = match leaving {
        Leaving::Exit => code.call_rtl(site, Rtl::TryFinallyExit),
        Leaving::ExitSlot => {
            // call dword [slot]
            let slot = exception_images::BASE + IAT_RVA + 4 * Rtl::TryFinallyExit as u32;
            let pc = code.at(site, &[0xff, 0x15]);
            code.dword(pc, slot)
        }
        Leaving::Leaf => code.call(site, LEAF),
    };
    code.short(over, if opened { 0x74 } else { 0xeb }, leave + 5);
    if !opened {
        code.short(jump, 0x74, site);
    }
    let push = code.close(leave + 5);
    let handler = code.at(push + 5, &ones(3));
    let handler = code.at(handler, &[0xc3]);
    let end = handler + 7;
    code.push(push, end);
    code.stub(handler, Rtl::HandleFinally);
    code.short(handler + 5, 0xeb, push + 5);
    code.set_handler(open, handler);
    code.jmp(leave, end);
    // pop edi; pop esi; pop ebx; mov esp, ebp; pop ebp; ret
    code.at(end, &[0x5f, 0x5e, 0x5b, 0x8b, 0xe5, 0x5d, 0xc3]);
    (image(&code, None), site)
}

/// `TryFinallyExit` runs the finally body of the function that calls it, which may write EBX,
/// ESI, EDI and every position of the frame. Only the frame pointer is kept, under the
/// convention. Any other callee in its place keeps them all under it.
#[test]
fn a_call_that_runs_a_finally_body_keeps_only_the_frame_pointer() {
    use exception_images::Mode;
    for (mode, leaving, opened) in [
        (Mode::Signature, Leaving::Exit, true),
        (Mode::Name, Leaving::Exit, true),
        (Mode::Name, Leaving::ExitSlot, true),
        (Mode::Signature, Leaving::Exit, false),
        (Mode::Name, Leaving::Exit, false),
        (Mode::Name, Leaving::ExitSlot, false),
        (Mode::Signature, Leaving::Leaf, true),
        (Mode::Signature, Leaving::Leaf, false),
    ] {
        let (data, site) = left_by_a_call(mode, leaving, opened);
        let places = [EBX, ESI, EDI]
            .map(Location::Reg)
            .into_iter()
            .chain([Location::Frame(-4)]);
        let queries: Vec<_> = places
            .flat_map(|place| {
                [Point::Before(va(site)), Point::After(va(site))].map(|at| query(CALLER, at, place))
            })
            .collect();
        let found = full(&data, &queries);
        let name = format!("{leaving:?}, opened {opened}");
        for (query, answer) in queries.iter().zip(&found) {
            let before = matches!(query.point, Point::Before(_));
            // the opening of the frame lets every call reach its positions
            let kept =
                leaving == Leaving::Leaf && !(opened && query.location == Location::Frame(-4));
            if before || kept {
                assert_eq!(value(answer), Value::Const(1), "{name} {query:?}");
            } else {
                assert_eq!(value(answer), Value::Top(TopCause::Any), "{name} {query:?}");
            }
        }
        let pointer = full(
            &data,
            &[
                reg(CALLER, Point::Before(va(site)), EBP),
                reg(CALLER, Point::After(va(site)), EBP),
            ],
        );
        assert_eq!(value(&pointer[0]), value(&pointer[1]), "{name}");
        let Evidence::Proven { hypotheses, .. } = pointer[1].evidence() else {
            panic!("{name} {pointer:?}");
        };
        // the body of the other callee proves that it keeps EBP
        let expected = if leaving == Leaving::Leaf {
            HypothesisSet::EMPTY
        } else {
            HypothesisSet::of(Hypothesis::AbiAssumed)
        };
        assert_eq!(hypotheses, expected, "{name}");
    }
}

/// A routine that reserves a block of the stack for its caller ends with a plain `ret`, and a
/// `pop` after it takes a word of that block. No answer may name the word pushed before the
/// call. One that brings ESP back keeps it, and so does one with a call of its own, under the
/// convention.
#[test]
fn a_pop_after_a_callee_that_reserves_stack_does_not_take_the_word_pushed_before_it() {
    const DEEP: u32 = 0x1300;
    // pop ecx; mov edx, esp; sub esp, eax; push edx; push ecx; ret
    let reserves: &[u8] = &[0x59, 0x8b, 0xd4, 0x2b, 0xe0, 0x52, 0x51, 0xc3];
    // pop ecx; push eax; push ecx; ret, a word more
    let leaves: &[u8] = &[0x59, 0x50, 0x51, 0xc3];
    // push ebx; pop ebx; ret
    let back: &[u8] = &[0x53, 0x5b, 0xc3];
    let calls = [call(LEAF, DEEP), vec![0xc3]].concat();
    for (name, body, stack) in [
        ("reserves", reserves, None),
        ("leaves a word", leaves, None),
        ("brings it back", back, Some(HypothesisSet::EMPTY)),
        (
            "calls",
            &calls,
            Some(HypothesisSet::of(Hypothesis::AbiAssumed)),
        ),
    ] {
        let mut pe = Pe::new();
        pe.export("@Unit@Caller$qqrv", CALLER);
        // push eax; the call; pop eax; ret
        pe.code(CALLER, &[0x50]);
        let site = CALLER + 1;
        pe.code(site, &call(site, LEAF));
        pe.code(site + 5, &[0x58, 0xc3]);
        pe.code(LEAF, body);
        pe.code(DEEP, &[0xc3]);
        let found = full(
            &pe.build(),
            &[
                reg(CALLER, Point::Before(va(site + 6)), EAX),
                reg(CALLER, Point::Before(va(site + 5)), ESP),
            ],
        );
        let popped = Value::Entry { reg: EAX, delta: 0 };
        let pushed = Value::Entry {
            reg: ESP,
            delta: -4,
        };
        let kept = stack.is_some();
        assert_eq!(value(&found[0]) == popped, kept, "{name}");
        assert_eq!(value(&found[1]) == pushed, kept, "{name}");
        if let Some(expected) = stack {
            let Evidence::Proven { hypotheses, .. } = found[1].evidence() else {
                panic!("{name} {found:?}");
            };
            assert_eq!(hypotheses, expected, "{name}");
        }
    }
}

/// A local routine that writes by the EBP it receives changes the positions of its caller, and the
/// one that it leaves with a number on every path has that number. So does one that reads the EBP
/// that its own frame saved. Any other one with a frame of its own keeps them under the convention,
/// and so does one that leaves the received EBP to a routine that it calls, which no reading of its
/// body alone shows.
#[test]
fn a_callee_without_a_frame_that_uses_the_frame_pointer_keeps_no_position_of_its_caller() {
    const DEEP: u32 = 0x1300;
    // mov dword [ebp-4], 2; ret
    let writes: &[u8] = &[0xc7, 0x45, 0xfc, 2, 0, 0, 0, 0xc3];
    // test eax, eax; je +5; push ebp; mov ebp, esp; pop ebp; ret, and the write
    let branch = [&[0x85, 0xc0, 0x74, 5, 0x55, 0x8b, 0xec, 0x5d, 0xc3], writes].concat();
    // push ebp; mov ebp, esp; push ecx; mov dword [ebp-4], 2; pop ecx; pop ebp; ret
    let own = [
        0x55, 0x8b, 0xec, 0x51, 0xc7, 0x45, 0xfc, 2, 0, 0, 0, 0x59, 0x5d, 0xc3,
    ];
    // push ebp; mov ebp, esp; mov eax, [ebp]; mov dword [eax-4], 2; pop ebp; ret
    let saved = [
        0x55, 0x8b, 0xec, 0x8b, 0x45, 0, 0xc7, 0x40, 0xfc, 2, 0, 0, 0, 0x5d, 0xc3,
    ];
    let passes = [call(LEAF, DEEP), vec![0xc3]].concat();
    for (name, body, expected) in [
        ("writes", writes, Value::Const(2)),
        ("writes on one path", &branch, Value::Top(TopCause::Any)),
        ("frame of its own", &own, Value::Const(1)),
        ("by the one that its frame saved", &saved, Value::Const(2)),
        ("passes it on", &passes, Value::Const(1)),
    ] {
        let mut pe = Pe::new();
        pe.export("@Unit@Caller$qqrv", CALLER);
        // push ebp; mov ebp, esp; push ecx; push ebx; mov ebx, 1; mov dword [ebp-4], 1
        pe.code(
            CALLER,
            &[
                0x55, 0x8b, 0xec, 0x51, 0x53, 0xbb, 1, 0, 0, 0, 0xc7, 0x45, 0xfc, 1, 0, 0, 0,
            ],
        );
        let site = CALLER + 17;
        pe.code(site, &call(site, LEAF));
        // mov eax, [ebp-4]; pop ebx; mov esp, ebp; pop ebp; ret
        pe.code(site + 5, &[0x8b, 0x45, 0xfc, 0x5b, 0x8b, 0xe5, 0x5d, 0xc3]);
        pe.code(LEAF, body);
        pe.code(DEEP, writes);
        let after = Point::Before(va(site + 5));
        let found = full(
            &pe.build(),
            &[
                query(CALLER, after, Location::Frame(-4)),
                reg(CALLER, after, EBX),
            ],
        );
        assert_eq!(value(&found[0]), expected, "{name}");
        // the body does not write EBX
        assert_eq!(value(&found[1]), Value::Const(1), "{name}");
    }
}

/// What a callee may leave in its argument on one path is an address of the frame of its caller only
/// when it puts one there.
#[test]
fn an_argument_that_the_callee_may_change_can_have_an_address_of_the_frame() {
    let number: &[u8] = &[0xc7, 0x44, 0x24, 4, 5, 0, 0, 0]; // mov dword [esp+4], 5
    for (push, write, expected) in [
        (&[0x6a, 1][..], number, TopCause::NotFrame), // push 1
        (&[0x55], number, TopCause::Any),             // push ebp
        (&[0x6a, 1], &[0x89, 0x6c, 0x24, 4], TopCause::Any), // mov [esp+4], ebp
    ] {
        let mut pe = Pe::new();
        pe.export("@Unit@Caller$qqrv", CALLER);
        // push ebp; mov ebp, esp; the push
        pe.code(CALLER, &[&[0x55, 0x8b, 0xec], push].concat());
        let site = CALLER + 3 + push.len() as u32;
        pe.code(site, &call(site, LEAF));
        // mov esp, ebp; pop ebp; ret
        pe.code(site + 5, &[0x8b, 0xe5, 0x5d, 0xc3]);
        // test edx, edx; je over the write; ret
        let over = [0x85, 0xd2, 0x74, write.len() as u8];
        pe.code(LEAF, &[&over[..], write, &[0xc3]].concat());
        let after = Point::Before(va(site + 5));
        let found = full(&pe.build(), &[query(CALLER, after, Location::Frame(-4))]);
        assert_eq!(value(&found[0]), Value::Top(expected), "{write:x?}");
    }
}

/// Where a callee writes by registers that have one address, no number but the last one is left.
#[test]
fn a_callee_that_writes_by_many_registers_in_one_place_leaves_the_last() {
    // mov dword [eax], 5, by edx 6 and by ecx 7
    let puts: [&[u8]; 3] = [&[0xc7, 0], &[0xc7, 2], &[0xc7, 1]];
    for order in [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ] {
        let mut pe = Pe::new();
        pe.export("@Unit@Caller$qqrv", CALLER);
        // push ebp; mov ebp, esp; push 1; lea eax, [ebp-4]; mov edx, eax; mov ecx, eax
        let before = [
            0x55, 0x8b, 0xec, 0x6a, 1, 0x8d, 0x45, 0xfc, 0x8b, 0xd0, 0x8b, 0xc8,
        ];
        pe.code(CALLER, &before);
        let site = CALLER + before.len() as u32;
        pe.code(site, &call(site, LEAF));
        // mov esp, ebp; pop ebp; ret
        pe.code(site + 5, &[0x8b, 0xe5, 0x5d, 0xc3]);
        let writes = order.map(|at| [puts[at], &[5 + at as u8, 0, 0, 0]].concat());
        pe.code(LEAF, &[&writes.concat()[..], &[0xc3]].concat());
        let after = Point::Before(va(site + 5));
        let found = full(&pe.build(), &[query(CALLER, after, Location::Frame(-4))]);
        let last = Value::Const(5 + order[2] as u32);
        let found = value(&found[0]);
        assert!(
            found == last || matches!(found, Value::Top(_)),
            "{order:?} {found:?}"
        );
    }
}

/// A callee that writes over its argument and removes it leaves nothing there for its caller.
#[test]
fn an_argument_that_the_callee_removes_has_no_value_after_the_call() {
    for (pops, kept) in [(0, true), (4, false)] {
        let mut pe = Pe::new();
        pe.export("@Unit@Caller$qqrv", CALLER);
        // push ebp; mov ebp, esp; push 1
        pe.code(CALLER, &[0x55, 0x8b, 0xec, 0x6a, 1]);
        let site = CALLER + 5;
        pe.code(site, &call(site, LEAF));
        // mov eax, [ebp-4]; mov esp, ebp; pop ebp; ret
        pe.code(site + 5, &[0x8b, 0x45, 0xfc, 0x8b, 0xe5, 0x5d, 0xc3]);
        // mov dword [esp+4], 5; ret pops
        pe.code(LEAF, &[0xc7, 0x44, 0x24, 4, 5, 0, 0, 0, 0xc2, pops, 0]);
        let after = Point::Before(va(site + 8));
        let eax = Location::Reg(EAX);
        let found = full(&pe.build(), &[query(CALLER, after, eax)]);
        assert_eq!(
            value(&found[0]) == Value::Const(5),
            kept,
            "{pops} {found:?}"
        );
        assert_ne!(value(&found[0]), Value::Const(1), "{pops}");
    }
}

/// A number that a callee leaves over part of a position is not the value of the position.
#[test]
fn a_number_over_part_of_a_position_leaves_it_without_a_value() {
    let mut pe = Pe::new();
    pe.export("@Unit@Caller$qqrv", CALLER);
    // push ebp; mov ebp, esp; push 1; push 1
    pe.code(CALLER, &[0x55, 0x8b, 0xec, 0x6a, 1, 0x6a, 1]);
    let site = CALLER + 7;
    pe.code(site, &call(site, LEAF));
    // mov esp, ebp; pop ebp; ret
    pe.code(site + 5, &[0x8b, 0xe5, 0x5d, 0xc3]);
    // mov dword [esp+6], 5; ret
    pe.code(LEAF, &[0xc7, 0x44, 0x24, 6, 5, 0, 0, 0, 0xc3]);
    let after = Point::Before(va(site + 5));
    for at in [-4, -8] {
        let found = full(&pe.build(), &[query(CALLER, after, Location::Frame(at))]);
        assert!(
            !matches!(value(&found[0]), Value::Const(_)),
            "{at} {found:?}"
        );
    }
}

/// A callee that leaves more values in the frame of its caller than its summary holds may have
/// left one in any position, so one that is not known there is not known because of that ceiling.
#[test]
fn a_value_that_the_summary_of_a_callee_may_leave_out_is_incomplete() {
    for (count, cut) in [(MOST_LEFT, false), (MOST_LEFT + 1, true)] {
        let mut pe = Pe::new();
        pe.export("@Unit@Caller$qqrv", CALLER);
        // push ebp; mov ebp, esp; push ecx; mov dword [ebp-4], 1
        pe.code(
            CALLER,
            &[0x55, 0x8b, 0xec, 0x51, 0xc7, 0x45, 0xfc, 1, 0, 0, 0],
        );
        let site = CALLER + 11;
        pe.code(site, &call(site, LEAF));
        // mov eax, [ebp-4]; mov esp, ebp; pop ebp; ret
        pe.code(site + 5, &[0x8b, 0x45, 0xfc, 0x8b, 0xe5, 0x5d, 0xc3]);
        // mov dword [esp+at], 5 for every other position above the frame of the caller, and ret
        let mut body = Vec::new();
        for at in 0..count as u32 {
            body.extend([0xc7, 0x84, 0x24]);
            body.extend([0x10 + 8 * at, 5].map(u32::to_le_bytes).concat());
        }
        body.push(0xc3);
        pe.code(LEAF, &body);
        let after = Point::Before(va(site + 5));
        let found = full(
            &pe.build(),
            &[
                query(CALLER, after, Location::Frame(-4)),
                reg(CALLER, after, ESP),
            ],
        );
        if cut {
            let cause = Exhaustion::Cfg(CfgResource::Dataflow);
            assert_eq!(found[0].evidence(), Evidence::Incomplete(cause));
        } else {
            assert_eq!(value(&found[0]), Value::Const(1));
        }
        assert!(matches!(
            value(&found[1]),
            Value::FrameAddr { .. } | Value::Entry { .. }
        ));
    }
}

/// The finally body that `TryFinallyExit` runs may write a register that the function never
/// saves, so the function does not keep it for its callers, even when its only return follows
/// that call. With another callee in its place the convention keeps it.
#[test]
fn a_function_that_runs_its_finally_body_by_a_call_keeps_no_register_that_it_does_not_save() {
    use bpl_xref::x86::Register;
    use exception_images::{Code, Mode, Rtl, image};
    for leaves in [true, false] {
        let mut code = Code::new(Mode::Signature);
        code.at(LEAF, &[0xc3]);
        // push ebp; mov ebp, esp; call LEAF, whose body proves more than the convention
        let pc = code.at(CALLER, &[0x55, 0x8b, 0xec]);
        let open = code.call(pc, LEAF);
        let pc = code.open(open);
        // test eax, eax; je over the call that leaves the frame
        let jump = code.at(pc, &[0x85, 0xc0]);
        let site = jump + 2;
        let leave = if leaves {
            code.call_rtl(site, Rtl::TryFinallyExit)
        } else {
            code.call(site, LEAF)
        };
        code.short(jump, 0x74, leave + 5);
        let push = code.close(leave + 5);
        // mov ebx, 3; ret, or two nops and the ret, the finally body
        let body = push + 5;
        let handler = if leaves {
            code.at(body, &[0xbb, 3, 0, 0, 0, 0xc3])
        } else {
            code.at(body, &[0x90, 0x90, 0xc3])
        };
        code.stub(handler, Rtl::HandleFinally);
        let after = code.short(handler + 5, 0xeb, body);
        code.push(push, after);
        code.set_handler(open, handler);
        // jmp to itself, where the real routine goes on
        code.at(code.rtl(Rtl::RaiseExcept) + 0x23, &[0xeb, 0xfe]);
        // the end of the frame raises, and only the call returns
        let end = code.call_rtl(after, Rtl::RaiseExcept);
        code.jmp(leave, end);
        // mov esp, ebp; pop ebp; ret
        code.at(end, &[0x8b, 0xe5, 0x5d, 0xc3]);
        let data = image(&code, None);
        let mut budget = Budget::new(generous());
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        let query = reg(CALLER, Point::Before(va(end + 3)), EBX);
        let answer = analysis.values(&[query]).unwrap().answers[0];
        assert_eq!(
            matches!(value(&answer), Value::Top(TopCause::Any)),
            leaves,
            "{answer:?}"
        );
        let facts = facts_of(&data, CALLER);
        assert_eq!(facts.returns, 1);
        assert!(!facts.kept.contains(Register::EBX), "{facts:?}");
        let kept = facts.kept_under_abi.contains(Register::EBX);
        assert_eq!(kept, !leaves, "{facts:?}");
    }
}

#[path = "support/class_images.rs"]
mod class_images;

/// The constructor of a record has the name form of the one of a class, so the name of an
/// imported one with two parameters counts only when the image imports the VMT of its owner from
/// the same module. A count that the two readings share needs no VMT.
#[test]
fn the_stack_after_an_imported_constructor_needs_the_vmt_of_its_class() {
    const POINT: &str = "@System@Types@TPoint@$bctr$qqrxixi";
    const VMT: &str = "@System@Types@TPoint@";
    let assumed = HypothesisSet::of(Hypothesis::AbiAssumed);
    for (name, symbol, expected) in [
        (POINT, None, None),
        (POINT, Some(("rtl290.bpl", VMT)), Some(-4)),
        (POINT, Some(("RTL290.BPL", VMT)), Some(-4)),
        (POINT, Some(("vcl290.bpl", VMT)), None),
        (POINT, Some(("rtl290.bpl", "@System@Types@TPoinT@")), None),
        (POINT, Some(("rtl290.bpl", "@System@Types@TPoint@X")), None),
        ("@System@Types@TPoint@$bctr$qqrxi", None, Some(-8)),
    ] {
        let mut app = class_images::Package::new("app.bpl");
        let slot = app.import("rtl290.bpl", name);
        if let Some((module, symbol)) = symbol {
            app.import(module, symbol);
        }
        app.align();
        // jmp dword [slot]
        let thunk = app.put(&[0xff, 0x25]);
        app.pointer(slot);
        app.align();
        // push ebp; mov ebp, esp; push 5; push 7; mov edx, 1; mov ecx, 2; mov eax, esp
        let start = app.put(&[
            0x55, 0x8b, 0xec, 0x6a, 5, 0x6a, 7, 0xba, 1, 0, 0, 0, 0xb9, 2, 0, 0, 0, 0x8b, 0xc4,
        ]);
        app.put(&[0xe8]);
        let after = app.here() + 4;
        app.dword(thunk.wrapping_sub(after));
        // pop ecx; mov esp, ebp; pop ebp; ret
        let pop = app.put(&[0x59, 0x8b, 0xe5, 0x5d, 0xc3]);
        app.export("@App@Run$qqrv", start);
        let ask = |at: u32| ValueQuery {
            function: Va(u64::from(start)),
            point: Point::Before(Va(u64::from(at))),
            location: Location::Reg(ESP),
        };
        // the end of the frame does not depend on the call
        let list = full(&app.build(), &[ask(pop), ask(pop + 1), ask(pop + 3)]);
        let found = value(&list[0]);
        let at = |frame| Value::FrameAddr {
            entry: frame - 4,
            frame,
        };
        match expected {
            Some(frame) => {
                assert_eq!(found, at(frame), "{name} {symbol:?}");
                let Evidence::Proven { hypotheses, .. } = list[0].evidence() else {
                    panic!("{name} {symbol:?} {:?}", list[0]);
                };
                assert_eq!(hypotheses, assumed, "{name} {symbol:?}");
            }
            None => assert!(
                matches!(found, Value::Top(_)),
                "{name} {symbol:?} {found:?}"
            ),
        }
        assert_eq!(value(&list[2]), at(0), "{name}");
    }
}

/// A callee that changes to another stack gives back no register that it writes, whether its own
/// function was asked before or not.
#[test]
fn a_change_of_stack_is_seen_in_any_order_of_the_functions() {
    let mut pe = Pe::new();
    pe.export("@Unit@Caller$qqrv", CALLER);
    pe.export("@Unit@Leaf$qqrv", LEAF);
    // push ebx; mov ebx, 7
    pe.code(CALLER, &[0x53, 0xbb, 7, 0, 0, 0]);
    pe.code(CALLER + 6, &call(CALLER + 6, LEAF));
    pe.code(CALLER + 11, &[0x5b, 0xc3]);
    // push ebx; push dword [ecx]; pop ebp; mov esp, ebp; pop ebx; pop ebp; ret
    let leaf = [0x53, 0xff, 0x31, 0x5d, 0x8b, 0xe5, 0x5b, 0x5d, 0xc3];
    pe.code(LEAF, &leaf);
    let data = pe.build();
    let kept = reg(CALLER, Point::After(va(CALLER + 6)), EBX);
    let inside = reg(LEAF, Point::Before(va(LEAF)), ESP);
    let alone = full(&data, &[kept]);
    assert_ne!(value(&alone[0]), Value::Const(7));
    let mut budget = Budget::new(generous());
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    analysis.values(&[inside]).unwrap();
    assert_eq!(analysis.values(&[kept]).unwrap().answers, alone);
}

/// What a callee leaves in the frame of its caller is the same whether its own function was asked
/// before, asked in the same query or never asked.
#[test]
fn what_a_callee_leaves_is_the_same_in_any_order_of_the_functions() {
    let store = [0xc7, 0x44, 0x24, 28, 5, 0, 0, 0]; // mov dword [esp+28], 5
    let jump = |from: u32| -> Vec<u8> {
        let to = WEAK.wrapping_sub(from + 5).to_le_bytes();
        [&[0xe9][..], &to].concat()
    };
    let leaves = [&store[..], &[0xc3]].concat();
    let writes = [&store[..], &jump(LEAF + store.len() as u32)].concat();
    let cases: [(&str, &[u8], &[u8], Value); 3] = [
        ("only the jump", &jump(LEAF), &leaves, Value::Const(5)),
        ("a write and the jump", &writes, &[0xc3], Value::Const(5)),
        ("a jump to nothing", &jump(LEAF), &[0xc3], Value::Const(7)),
    ];
    // after mov eax, [ebp-8]
    let loaded = reg(CALLER, Point::After(va(CALLER + 18)), EAX);
    let leaf = reg(LEAF, Point::Before(va(LEAF)), ESP);
    for (name, callee, next, expected) in cases {
        for named in [false, true] {
            let mut pe = Pe::new();
            pe.export("@Unit@Caller$qqrv", CALLER);
            pe.export("@Unit@Leaf$qqrv", LEAF);
            if named {
                pe.export("@Unit@Weak$qqrv", WEAK);
            }
            // push ebp; mov ebp, esp; sub esp, 32; mov dword [ebp-8], 7
            let open = [
                0x55, 0x8b, 0xec, 0x83, 0xec, 32, 0xc7, 0x45, 0xf8, 7, 0, 0, 0,
            ];
            pe.code(CALLER, &open);
            pe.code(CALLER + 13, &call(CALLER + 13, LEAF));
            // mov eax, [ebp-8]; mov esp, ebp; pop ebp; ret
            pe.code(CALLER + 18, &[0x8b, 0x45, 0xf8, 0x8b, 0xe5, 0x5d, 0xc3]);
            pe.code(LEAF, callee);
            pe.code(WEAK, next);
            let data = pe.build();
            let alone = full(&data, &[loaded]);
            assert_eq!(value(&alone[0]), expected, "{name}, {named}");
            assert_eq!(full(&data, &[leaf, loaded])[1..], alone, "{name}, {named}");
            assert_eq!(full(&data, &[loaded, leaf])[..1], alone, "{name}, {named}");
            let mut budget = Budget::new(generous());
            let view = PeView::parse(&data, &mut budget).unwrap();
            let mut analysis = Analysis::new(&view, &mut budget);
            analysis.values(&[leaf]).unwrap();
            let after = analysis.values(&[loaded]).unwrap().answers;
            assert_eq!(after, alone, "{name}, {named}");
        }
    }
}
