//! Queries of `Analysis::definitions`. The answers and their evidence, the hypotheses one by
//! one, the quotas, and the values, which a query of definitions never changes.

use super::*;
use bpl_xref::dataflow::{DefSite, DefinitionStats, Definitions};
use bpl_xref::program::ProgramSet;
use bpl_xref::values::{DefEvidence, DefinitionAnswer, DefinitionQuery};

pub(super) fn of(function: u32, point: Point, reg: Gpr) -> DefinitionQuery {
    DefinitionQuery {
        function: va(function),
        point,
        reg,
    }
}

/// The register queries among `queries`, as queries of definitions.
fn registers(queries: &[ValueQuery]) -> Vec<DefinitionQuery> {
    let registers = queries.iter().filter_map(|query| match query.location {
        Location::Reg(reg) => Some(DefinitionQuery {
            function: query.function,
            point: query.point,
            reg,
        }),
        _ => None,
    });
    registers.collect()
}

fn definitions(
    data: &[u8],
    limits: CfgLimits,
    queries: &[DefinitionQuery],
) -> (Vec<DefinitionAnswer>, DefinitionStats) {
    let mut budget = Budget::new(generous());
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = Analysis::with_session_limits(&view, &mut budget, limits);
    let got = analysis.definitions(queries).unwrap();
    assert_eq!(got.answers.len(), queries.len());
    let refused =
        |answer: &DefinitionAnswer| matches!(answer.evidence(), DefEvidence::Incomplete(_));
    let mut sorted: Vec<(DefinitionQuery, DefinitionAnswer)> =
        queries.iter().copied().zip(got.answers.clone()).collect();
    sorted.sort_by_key(|(query, _)| *query);
    let first = sorted.iter().find(|(_, answer)| refused(answer));
    assert_eq!(
        got.first_refusal.map(|(query, _)| query),
        first.map(|(query, _)| *query)
    );
    // The work of the session never comes back, so the query ends at the function that it refused.
    if let Some((first, cause)) = got.first_refusal
        && matches!(cause, Exhaustion::Cfg(CfgResource::SessionWork))
    {
        let later = sorted
            .iter()
            .filter(|(query, _)| query.function > first.function);
        for (query, answer) in later.filter(|(query, _)| usize::from(query.reg) < GPRS) {
            assert_eq!(
                answer.evidence(),
                DefEvidence::Incomplete(cause),
                "{query:?}"
            );
        }
    }
    (got.answers, analysis.definition_stats())
}

/// The single definition of `answer` by the code alone.
fn single(answer: &DefinitionAnswer) -> Option<DefSite> {
    let found = answer.assert_under(HypothesisSet::EMPTY, ProgramSet::EMPTY)?;
    found.single()
}

fn cause(answer: &DefinitionAnswer) -> NotAnalyzed {
    match answer.evidence() {
        DefEvidence::NotAnalyzed(cause) => cause,
        other => panic!("{other:?}"),
    }
}

#[test]
fn the_definitions_of_a_small_function() {
    let data = image_with(false);
    let site = |at: u32, reg| Some(DefSite::Operation(va(at), reg));
    let after = |at: u32| Point::After(va(at));
    let before = |at: u32| Point::Before(va(at));
    let cases = [
        (before(CALLER), EAX, Some(DefSite::Entry(EAX))),
        (after(0x1101), EBP, site(0x1100, ESP)), // mov ebp, esp
        (after(0x1104), EAX, site(0x1104, EAX)),
        (after(0x1109), EAX, site(0x1109, EAX)), // the call
        (after(0x1109), EDX, site(0x1109, EDX)),
        (after(0x1109), ESP, site(0x1109, ESP)),
        // The body of the leaf proves that it keeps EBX.
        (after(0x1109), EBX, Some(DefSite::Entry(EBX))),
        (after(0x110e), ECX, site(0x1109, EAX)),
        (before(0x1116), ECX, site(0x1109, EAX)),
        (before(0x1117), ECX, site(0x1116, ECX)),
        (after(0x1118), EBX, site(0x1118, EBX)),
    ];
    let queries: Vec<DefinitionQuery> = cases
        .iter()
        .map(|&(point, reg, _)| of(CALLER, point, reg))
        .collect();
    let (answers, stats) = definitions(&data, CfgLimits::default(), &queries);
    for ((point, reg, expected), answer) in cases.iter().zip(&answers) {
        assert_eq!(single(answer), *expected, "{point:?} {reg} {answer:?}");
    }
    assert_eq!(
        (stats.functions, stats.refused, stats.analysed_again),
        (1, 0, 0)
    );
    // Where the branch that skips `inc ecx` joins, both definitions are listed.
    let joined = definitions(
        &data,
        CfgLimits::default(),
        &[of(CALLER, before(0x1118), ECX)],
    )
    .0;
    match joined[0].assert_under(HypothesisSet::EMPTY, ProgramSet::EMPTY) {
        Some(Definitions::Few(sites)) => assert_eq!(
            sites.as_slice(),
            [
                DefSite::Operation(va(0x1109), EAX),
                DefSite::Operation(va(0x1116), ECX),
            ]
        ),
        other => panic!("{other:?}"),
    }
}

/// A point without an answer has the cause that a value there has.
#[test]
fn the_points_without_definitions_have_the_cause_of_the_values() {
    let data = image_with(false);
    let values: Vec<ValueQuery> = mixed_queries()
        .into_iter()
        .filter(|query| matches!(query.location, Location::Reg(_)))
        .collect();
    let queries = registers(&values);
    let expected = full(&data, &values);
    let (answers, _) = definitions(&data, CfgLimits::default(), &queries);
    let mut causes = Vec::new();
    for ((query, value), answer) in queries.iter().zip(&expected).zip(&answers) {
        match (value.evidence(), answer.evidence()) {
            (Evidence::NotAnalyzed(value), DefEvidence::NotAnalyzed(answer)) => {
                assert_eq!(value, answer, "{query:?}");
                causes.push(value);
            }
            (Evidence::Degraded(value), DefEvidence::Degraded(answer)) => assert_eq!(value, answer),
            (Evidence::Proven { .. }, DefEvidence::Proven { .. }) => {}
            other => panic!("{query:?} {other:?}"),
        }
    }
    for expected in [
        NotAnalyzed::InsideInstruction,
        NotAnalyzed::NotInFlow,
        NotAnalyzed::OnBranch,
        NotAnalyzed::InvalidRegister,
    ] {
        assert!(causes.contains(&expected), "{expected:?} {causes:?}");
    }
    // The register is refused first, whatever the function has.
    let invalid = definitions(
        &data,
        CfgLimits::default(),
        &[of(WEAK, Point::Before(va(WEAK)), 8)],
    );
    assert_eq!(cause(&invalid.0[0]), NotAnalyzed::InvalidRegister);
}

/// The answer lists the hypothesis of the call that kept a register, and is an answer only for
/// who accepts it. The reach of the point is listed apart.
#[test]
fn a_kept_definition_is_asserted_only_under_its_hypotheses() {
    let mut pe = Pe::new();
    pe.export("@Unit@Indirect$qqrv", CALLER);
    // call [eax]; mov ecx, ebx; ret
    pe.code(CALLER, &[0xff, 0x10, 0x89, 0xd9, 0xc3]);
    let data = pe.build();
    let query = of(CALLER, Point::After(va(CALLER + 2)), ECX);
    let answer = definitions(&data, CfgLimits::default(), &[query]).0[0];
    let abi = HypothesisSet::of(Hypothesis::AbiAssumed);
    assert_eq!(
        answer.evidence(),
        DefEvidence::Proven {
            values: abi,
            reach: HypothesisSet::of(Hypothesis::Returns),
            program: ProgramSet::EMPTY,
        }
    );
    let entry = Definitions::One(DefSite::Entry(EBX));
    assert_eq!(answer.assert_under(abi, ProgramSet::EMPTY), Some(&entry));
    assert_eq!(
        answer.assert_under(HypothesisSet::ALL, ProgramSet::EMPTY),
        Some(&entry)
    );
    for other in [
        HypothesisSet::EMPTY,
        HypothesisSet::of(Hypothesis::RtlMeasured).with(Hypothesis::Returns),
    ] {
        assert_eq!(
            answer.assert_under(other, ProgramSet::EMPTY),
            None,
            "{other:?}"
        );
    }
}

#[test]
fn the_definitions_do_not_depend_on_the_order_or_the_repetition_of_the_queries() {
    let data = image_with(false);
    let queries = registers(&mixed_queries());
    let list = registers(&shuffled(&mixed_queries(), 5));
    for limits in [
        CfgLimits::default(),
        session(2_000),
        session(20_000),
        session(60_000),
    ] {
        let reference = definitions(&data, limits, &queries).0;
        for (query, answer) in list.iter().zip(definitions(&data, limits, &list).0) {
            let at = queries.iter().position(|q| q == query).unwrap();
            assert_eq!(answer, reference[at], "{limits:?} {query:?}");
        }
    }
    let mut budget = Budget::new(generous());
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    assert!(analysis.definitions(&[]).unwrap().answers.is_empty());
    assert_eq!(analysis.definition_stats(), DefinitionStats::default());
    assert!(analysis.session_budget().is_none());
}

/// With any quota an answer is the full one or an `Incomplete` without definitions.
#[test]
fn more_budget_never_changes_the_definitions() {
    let data = image_with(false);
    let queries = registers(&mixed_queries());
    let reference = definitions(&data, CfgLimits::default(), &queries).0;
    let base = CfgLimits::for_budget(&Budget::new(generous()), 1 << 16);
    let memory = (0..120u64).map(|step| CfgLimits {
        temp_live_bytes: step * 1024,
        ..base
    });
    let decoding = (0..60u64).map(|step| CfgLimits {
        redecode_work: step * 400,
        ..base
    });
    let kept = (0..20u64).map(|step| CfgLimits {
        cache_live_bytes: step * 2048,
        single_flow_bytes: step * 2048,
        ..base
    });
    let (mut proven, mut incomplete) = (0, 0);
    for limits in sweep()
        .map(session)
        .chain(memory)
        .chain(decoding)
        .chain(kept)
    {
        for (answer, expected) in definitions(&data, limits, &queries)
            .0
            .iter()
            .zip(&reference)
        {
            if matches!(answer.evidence(), DefEvidence::Incomplete(_)) {
                incomplete += 1;
                let all = answer.assert_under(HypothesisSet::ALL, ProgramSet::EMPTY);
                assert_eq!(all, None);
            } else {
                proven += 1;
                assert_eq!(answer, expected, "{limits:?}");
            }
        }
    }
    assert!(proven > 0 && incomplete > 0);
}

/// A query of definitions between two queries of values leaves every value and its evidence as
/// they are, with enough budget and with any quota of the memory of one function. A cumulative
/// quota that the definitions spent may only refuse a value.
#[test]
fn a_query_of_definitions_never_changes_a_value() {
    let data = image_with(false);
    let values = mixed_queries();
    let queries = registers(&values);
    let with = |limits: CfgLimits| {
        let mut budget = Budget::new(generous());
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::with_session_limits(&view, &mut budget, limits);
        analysis.definitions(&queries).unwrap();
        let first = analysis.values(&values).unwrap().answers;
        analysis.definitions(&queries).unwrap();
        assert_eq!(analysis.session_budget().unwrap().temp_bytes(), 0);
        (first, analysis.values(&values).unwrap().answers)
    };
    let reference = full(&data, &values);
    assert_eq!(
        with(CfgLimits::default()),
        (reference.clone(), reference.clone())
    );
    for bytes in (1..120u64).map(|step| step * 512) {
        let limits = CfgLimits {
            temp_live_bytes: bytes,
            ..CfgLimits::default()
        };
        let alone = answers(&data, generous(), Some(limits), &values);
        assert_eq!(with(limits), (alone.clone(), alone), "{bytes}");
    }
    for limits in sweep().map(|work| session(2 * work)) {
        let (first, second) = with(limits);
        for (answer, expected) in first.iter().chain(&second).zip(reference.iter().cycle()) {
            if !matches!(answer.evidence(), Evidence::Incomplete(_)) {
                assert_eq!(answer, expected, "{limits:?}");
            }
        }
    }
}

/// The finally body that `TryFinallyExit` runs may write EBX, ESI and EDI, so the call is the
/// definition of each after it, and the one before never crosses it. Another callee in its place
/// leaves the definitions before the frame.
#[test]
fn no_definition_of_a_saved_register_crosses_a_call_that_runs_a_finally_body() {
    use exception_images::Mode;
    for (mode, leaving) in [
        (Mode::Signature, Leaving::Exit),
        (Mode::Name, Leaving::Exit),
        (Mode::Name, Leaving::ExitSlot),
        (Mode::Signature, Leaving::Leaf),
    ] {
        for opened in [true, false] {
            let (data, site) = left_by_a_call(mode, leaving, opened);
            // mov ebx, 1; mov esi, 1; mov edi, 1, after seven bytes of the entry
            let before = [(EBX, 7), (ESI, 12), (EDI, 17)];
            for (reg, at) in before {
                let queries = [Point::Before(va(site)), Point::After(va(site))]
                    .map(|point| of(CALLER, point, reg));
                let answers = definitions(&data, CfgLimits::default(), &queries).0;
                let old = DefSite::Operation(va(CALLER + at), reg);
                let call = DefSite::Operation(va(site), reg);
                let after = if leaving == Leaving::Leaf { old } else { call };
                let found = answers.iter().map(single).collect::<Vec<_>>();
                let name = format!("{leaving:?}, opened {opened}, {reg}");
                assert_eq!(found, [Some(old), Some(after)], "{name}");
            }
        }
    }
}

/// A function whose solution the cache does not hold is analysed again, with the same answers.
#[test]
fn a_solution_that_was_not_kept_is_found_again() {
    let data = image_with(false);
    let queries = registers(&caller_queries());
    let (reference, stats) = definitions(&data, CfgLimits::default(), &queries);
    assert_eq!(stats.analysed_again, 0);
    let mut again = 0;
    for bytes in (1..64).map(|step| step * 256) {
        let limits = CfgLimits {
            cache_live_bytes: bytes,
            ..CfgLimits::default()
        };
        let (answers, stats) = definitions(&data, limits, &queries);
        if stats.analysed_again == 1 {
            again += 1;
            assert_eq!(answers, reference, "{bytes}");
        }
    }
    assert!(again > 0);
}

/// The reach of a definition past a frame is the one of a value there, a call before the opening
/// included.
#[test]
fn a_call_before_a_frame_marks_the_definitions_of_its_handler() {
    for (name, data, points, called) in frames_after_calls() {
        let queries = points.map(|at| of(CALLER, Point::Before(va(at)), EBX));
        let answers = definitions(&data, CfgLimits::default(), &queries).0;
        for (at, answer) in answers.iter().enumerate() {
            let DefEvidence::Proven { reach, .. } = answer.evidence() else {
                panic!("{name}, {at} {answer:?}");
            };
            assert_eq!(reach.is_empty(), !called || at == 0, "{name}, {at}");
        }
    }
}

/// Two functions with the same code, which calls through a table and then through the table of a
/// field of the same object, and queries of the registers of both calls out of order.
fn loading() -> (Vec<u8>, Vec<DefinitionQuery>) {
    let mut pe = Pe::new();
    pe.export("@Unit@Indirect$qqrv", CALLER);
    pe.export("@Unit@Other$qqrv", CALLER + 0x40);
    #[rustfmt::skip]
    let code = [
        0x89, 0xc3, // mov ebx, eax
        0x8b, 0x13, // mov edx, [ebx]
        0xff, 0x12, // call [edx]
        0x8b, 0x43, 0x08, // mov eax, [ebx+8]
        0x8b, 0x08, // mov ecx, [eax]
        0xff, 0x51, 0x04, // call [ecx+4]
        0xc3,
    ];
    pe.code(CALLER, &code);
    pe.code(CALLER + 0x40, &code);
    let queries = [CALLER + 0x40, CALLER].iter().flat_map(|&function| {
        [(4, EDX), (4, EAX), (11, ECX), (11, EAX), (11, 8), (12, ECX)]
            .map(|(at, reg)| of(function, Point::Before(va(function + at)), reg))
    });
    let queries = queries.collect();
    (pe.build(), queries)
}

/// A load of an answer has what a query of its register before it answers, in the order of the
/// addresses, and the answers are those without the loads, one decoding of each flow for both.
#[test]
fn the_loads_answer_as_a_second_query_does() {
    let (data, queries) = loading();
    let mut budget = Budget::new(generous());
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let apart = analysis.definitions(&queries).unwrap().answers;
    let redecoded = |analysis: &Analysis<'_, '_>| {
        let session = analysis.session_budget().unwrap();
        session.redecode_work()
    };
    let before = redecoded(&analysis);
    analysis.definitions(&queries).unwrap();
    let once = redecoded(&analysis) - before;
    let before = redecoded(&analysis);
    let (answers, loads) = analysis.definitions_and_loads(&queries).unwrap();
    assert_eq!(redecoded(&analysis) - before, once);
    assert_eq!(answers.answers, apart);
    let sites: Vec<_> = loads
        .as_slice()
        .iter()
        .map(|load| (load.function, load.site, load.base, load.offset))
        .collect();
    let expected = [CALLER, CALLER + 0x40].map(|function| {
        [(2, EBX, 0), (6, EBX, 8), (9, EAX, 0)]
            .map(|(at, base, offset)| (va(function), va(function + at), base, offset))
    });
    assert_eq!(sites, expected.concat());
    let mut supposed = 0;
    for load in loads.as_slice() {
        let query = DefinitionQuery {
            function: load.function,
            point: Point::Before(load.site),
            reg: load.base,
        };
        let answer = analysis.definitions(&[query]).unwrap().answers[0];
        assert_eq!(load.answer, answer);
        assert_eq!(loads.at(load.function, load.site), Some(load));
        let values = answer.assert_under(HypothesisSet::EMPTY, ProgramSet::EMPTY);
        supposed += u32::from(values.is_none());
    }
    assert!(supposed > 0);
    assert_eq!(loads.at(va(CALLER), va(CALLER)), None);
    let empty = analysis.definitions_and_loads(&[]).unwrap();
    assert!(empty.0.answers.is_empty() && empty.1.as_slice().is_empty());
}

/// With any quota a function has its answers with every load of theirs, or neither.
#[test]
fn a_quota_never_drops_a_load_alone() {
    let (data, queries) = loading();
    let with = |limits: CfgLimits, memory: u64| {
        let mut budget = Budget::new(Limits {
            memory_bytes: memory,
            ..generous()
        });
        let view = PeView::parse(&data, &mut budget).ok()?;
        let mut analysis = Analysis::with_session_limits(&view, &mut budget, limits);
        analysis.definitions_and_loads(&queries).ok()
    };
    let all = generous().memory_bytes;
    let (full, loads) = with(CfgLimits::default(), all).unwrap();
    let (mut complete, mut refused) = (0, 0);
    let runs = (0..200)
        .map(|step| (session(step * 100), all))
        .chain((0..100).map(|step| {
            let limits = CfgLimits {
                temp_live_bytes: step * 256,
                ..CfgLimits::default()
            };
            (limits, all)
        }))
        .chain((0..600).map(|step| (CfgLimits::default(), step * 256)));
    for (limits, memory) in runs {
        let Some((found, some)) = with(limits, memory) else {
            continue;
        };
        for function in [va(CALLER), va(CALLER + 0x40)] {
            let of = |all: &bpl_xref::analysis::Loads| {
                let loads = all.as_slice().iter().copied();
                loads
                    .filter(|load| load.function == function)
                    .collect::<Vec<_>>()
            };
            let answers = queries.iter().zip(&found.answers).zip(&full.answers);
            let mut stopped = false;
            for ((_, answer), expected) in
                answers.filter(|((query, _), _)| query.function == function)
            {
                match answer.evidence() {
                    DefEvidence::Incomplete(_) => stopped = true,
                    _ => assert_eq!(answer, expected),
                }
            }
            if stopped {
                refused += 1;
                assert_eq!(of(&some), []);
            } else {
                complete += 1;
                assert_eq!(of(&some), of(&loads));
            }
        }
    }
    assert!(complete > 0 && refused > 0, "{complete} {refused}");
}
