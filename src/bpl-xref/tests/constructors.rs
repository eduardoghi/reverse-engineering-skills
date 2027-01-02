#![forbid(unsafe_code)]
//! The answers of `Analysis::values` and of `Analysis::definitions`, and the lists of
//! `Analysis::traces`, about class constructors, whose exception frame a routine of the RTL links.
//! They suppose that the end of the constructor unlinks that frame, say so, and are the doubt of
//! the flow when the session refuses to suppose it.

use bpl_xref::abi::Target;
use bpl_xref::analysis::Analysis;
use bpl_xref::callers::{CLOSED, CallerState, Param, ReceivedState};
use bpl_xref::cfg::{CfgLimits, CfgResource};
use bpl_xref::dataflow::{
    DefSite, DegradeCause, EAX, EBP, EBX, ECX, EDI, ESI, ESP, Gpr, Hypothesis, HypothesisSet,
    Origin,
};
use bpl_xref::locate::Exhaustion;
use bpl_xref::program::{ProgramSet, Supposition};
use bpl_xref::values::{
    AskedValue, DefEvidence, DefinitionAnswer, DefinitionQuery, Evidence, Location, NotAnalyzed,
    Point, Refusal, TopCause, Trace, TraceReader, Traced, Value, ValueAnswer, ValueQuery,
};
use bpl_xref::{Budget, PeView, Va};

#[path = "support/constructor_images.rs"]
mod constructor_images;
#[path = "support/locate_images.rs"]
mod locate_images;

use constructor_images::{Code, closes_a_frame, closing, constructor, opening, opens_a_frame};

const SUPPOSED: ProgramSet = ProgramSet::of(Supposition::ConstructorFrame);
const ORPHAN: Evidence = Evidence::Degraded(DegradeCause::FrameOrphans);
const LINKED: Evidence = Evidence::Degraded(DegradeCause::FrameLinkedByCall);

/// A file, and the addresses that the tests ask about.
struct World {
    file: Vec<u8>,
    code: Code,
}

impl World {
    /// A constructor with `body` between its halves and a function that calls it.
    fn new(body: impl FnOnce(&mut Code)) -> Self {
        let mut code = Code::default();
        constructor(&mut code, |code| {
            // mov ecx, [esi+8]; mov ecx, [ecx+4]
            code.put(&[0x8b, 0x4e, 8]).place("load");
            code.put(&[0x8b, 0x49, 4]).place("loaded");
            body(code);
        });
        // push ebx; xor ebx, ebx; mov dl, 1; mov eax, 5; call start; mov ecx, eax; pop ebx; ret
        code.align().place("caller").put(&[0x53, 0x33, 0xdb]);
        code.put(&[0xb2, 1, 0xb8, 5, 0, 0, 0]).call("start");
        code.place("called").put(&[0x8b, 0xc8]);
        code.place("copied").put(&[0x5b, 0xc3]);
        code.runtime("handler", &[0xc3], &[0xc3]);
        let mut image = code.image(true);
        image.export("@Unit1@Make$qqrv", code.at("caller"));
        Self {
            file: image.build(),
            code,
        }
    }

    fn va(&self, place: &str) -> Va {
        Va(locate_images::BASE + u64::from(self.code.at(place)))
    }

    fn point(&self, function: &str, place: &str, reg: Gpr) -> ValueQuery {
        ValueQuery {
            function: self.va(function),
            point: Point::Before(self.va(place)),
            location: Location::Reg(reg),
        }
    }

    /// The registers of the constructor at its places.
    fn inside(&self) -> Vec<ValueQuery> {
        let places = ["start", "room", "body", "loaded", "unlink", "end"];
        let queries = places
            .iter()
            .flat_map(|place| [EAX, EBX, ECX, ESI, ESP].map(|reg| self.point("start", place, reg)));
        queries.collect()
    }

    /// The registers of its caller after the call.
    fn outside(&self) -> Vec<ValueQuery> {
        let places = ["called", "copied"];
        let queries = places
            .iter()
            .flat_map(|place| [EAX, EBX, ECX, ESP].map(|reg| self.point("caller", place, reg)));
        queries.collect()
    }

    /// Runs `ask` in a session that accepts `program`.
    fn session<R>(
        &self,
        program: ProgramSet,
        limits: CfgLimits,
        ask: impl FnOnce(Analysis<'_, '_>) -> R,
    ) -> R {
        let mut budget = Budget::default();
        let view = PeView::parse(&self.file, &mut budget).unwrap();
        let analysis = Analysis::with_session_limits(&view, &mut budget, limits);
        ask(analysis.supposing(program))
    }
}

fn plain() -> World {
    World::new(|_| {})
}

fn values(analysis: &mut Analysis<'_, '_>, queries: &[ValueQuery]) -> Vec<ValueAnswer> {
    analysis.values(queries).unwrap().answers
}

/// The questions about the definitions of the registers that `queries` ask the values of.
fn registers(queries: &[ValueQuery]) -> Vec<DefinitionQuery> {
    let registers = queries.iter().map(|query| match query.location {
        Location::Reg(reg) => DefinitionQuery {
            function: query.function,
            point: query.point,
            reg,
        },
        other => panic!("{other:?}"),
    });
    registers.collect()
}

fn definitions(analysis: &mut Analysis<'_, '_>, queries: &[ValueQuery]) -> Vec<DefinitionAnswer> {
    analysis.definitions(&registers(queries)).unwrap().answers
}

/// What a session gives of each function, with the questions, following what every call receives.
#[derive(Default)]
struct Lists(Vec<(Vec<DefinitionQuery>, Result<Trace, Refusal>)>);

impl TraceReader for Lists {
    fn wants(&mut self, _: Target, _: &mut Budget) -> bpl_xref::Result<bool> {
        Ok(true)
    }

    fn read(&mut self, traced: Traced<'_>, _: &mut Budget) -> bpl_xref::Result<()> {
        self.0.push((traced.queries.to_vec(), traced.list.cloned()));
        Ok(())
    }
}

/// The list of the only function of `queries`, with the questions in its order.
fn list(
    analysis: &mut Analysis<'_, '_>,
    queries: &[ValueQuery],
) -> (Vec<DefinitionQuery>, Result<Trace, Refusal>) {
    let mut lists = Lists::default();
    analysis.traces(&registers(queries), &mut lists).unwrap();
    assert_eq!(lists.0.len(), 1);
    lists.0.remove(0)
}

/// All that a list says.
type Told = (Vec<Result<AskedValue, Refusal>>, Vec<(DefSite, Origin)>);

fn told(list: &Trace) -> Told {
    (list.asked().to_vec(), list.origins().to_vec())
}

fn is_proven(answer: &ValueAnswer) -> bool {
    matches!(answer.evidence(), Evidence::Proven { .. })
}

fn supposed_by(answer: &DefinitionAnswer) -> Option<ProgramSet> {
    match answer.evidence() {
        DefEvidence::Proven { program, .. } => Some(program),
        _ => None,
    }
}

fn refuses_the_list(analysis: &mut Analysis<'_, '_>, queries: &[ValueQuery]) {
    let refusal = list(analysis, queries).1.unwrap_err();
    assert_eq!(refusal, Refusal::Degraded(DegradeCause::FrameOrphans));
}

/// What is said of the constructor comes with what it supposes, and nothing is given to who did
/// not accept it.
#[test]
fn an_answer_about_a_constructor_says_what_it_supposes() {
    let world = plain();
    world.session(SUPPOSED, CfgLimits::default(), |mut analysis| {
        for answer in values(&mut analysis, &world.inside()) {
            assert!(is_proven(&answer), "{answer:?}");
            assert_eq!(answer.program(), SUPPOSED);
            assert_eq!(answer.assert(), None);
            let given = ProgramSet::of(Supposition::GivenModules);
            assert_eq!(answer.assert_under(given), None);
            let value = answer.assert_under(SUPPOSED).unwrap();
            let hint = answer.hint().unwrap();
            assert_eq!(hint, (value, answer.evidence(), SUPPOSED));
        }
        for answer in definitions(&mut analysis, &world.inside()) {
            assert_eq!(supposed_by(&answer), Some(SUPPOSED), "{answer:?}");
            let any = HypothesisSet::ALL;
            assert_eq!(answer.assert_under(any, ProgramSet::EMPTY), None);
            assert!(answer.assert_under(any, SUPPOSED).is_some());
        }
        let asked = DefinitionQuery {
            function: world.va("start"),
            point: Point::Before(world.va("loaded")),
            reg: ECX,
        };
        let (_, loads) = analysis.definitions_and_loads(&[asked]).unwrap();
        let load = loads.at(asked.function, world.va("load")).unwrap();
        assert_eq!(supposed_by(&load.answer), Some(SUPPOSED));
    });
}

/// What `list` has of the call at `site`.
fn result_of(list: &Trace, site: Va) -> Origin {
    let result = DefSite::Operation(site, EAX);
    let found = list.origins().iter().find(|(site, _)| *site == result);
    found.unwrap().1
}

/// Each register of a list has the definitions, the evidence and the supposition that a query of
/// definitions gives. The call of `ClassCreate` has the object of the constructor, and the others
/// are followed as those of any function.
#[test]
fn a_list_of_a_constructor_says_what_it_supposes() {
    let world = plain();
    let mut asked = world.inside();
    let inside = Point::Before(Va(world.va("room").0 + 1));
    asked.push(ValueQuery {
        point: inside,
        ..asked[0]
    });
    world.session(SUPPOSED, CfgLimits::default(), |mut analysis| {
        let (asked, found) = list(&mut analysis, &asked);
        let found = found.unwrap();
        let answers = analysis.definitions(&asked).unwrap().answers;
        assert_eq!(found.asked().len(), answers.len());
        let mut refused = 0;
        for ((query, read), answer) in asked.iter().zip(found.asked()).zip(&answers) {
            let DefEvidence::Proven {
                values,
                reach,
                program,
            } = answer.evidence()
            else {
                let why = NotAnalyzed::InsideInstruction;
                assert_eq!(
                    (query.point, answer.evidence()),
                    (inside, DefEvidence::NotAnalyzed(why))
                );
                assert_eq!(*read, Err(Refusal::NotAnalyzed(why)));
                refused += 1;
                continue;
            };
            let read = read.unwrap();
            assert_eq!((read.read.values, read.reach), (values, reach));
            assert_eq!((read.program, program), (SUPPOSED, SUPPOSED));
            let from = answer.assert_under(HypothesisSet::ALL, SUPPOSED);
            assert_eq!(from, Some(&read.read.from));
        }
        assert_eq!(refused, 1);
        let create = Va(world.va("room").0 + 3);
        assert_eq!(result_of(&found, create), Origin::Created);
        let created = |(_, origin): &&(DefSite, Origin)| *origin == Origin::Created;
        assert_eq!(found.origins().iter().filter(created).count(), 1);
        let body = found.asked()[asked
            .iter()
            .position(|query| (query.point, query.reg) == (Point::Before(world.va("body")), EAX))
            .unwrap()];
        let object = [DefSite::Entry(EAX), DefSite::Operation(create, EAX)];
        assert_eq!(body.unwrap().read.sites(), object);
        // mov eax, esi; call after, which receives any of the two.
        let after = result_of(&found, Va(world.va("unlink").0 - 5));
        assert!(
            matches!(after, Origin::Call { arguments: Some(arguments), .. }
                if arguments.eax.sites() == object),
            "{after:?}"
        );
        let (_, caller) = list(&mut analysis, &world.outside());
        let caller = caller.unwrap();
        assert!(
            caller
                .asked()
                .iter()
                .all(|read| read.unwrap().program.is_empty())
        );
    });
}

/// With a copy of what the constructor received from before the call, that call is listed as any
/// other, and so is one that may not receive what the constructor did.
#[test]
fn a_call_that_may_not_give_the_object_back_is_followed_as_any_other() {
    // mov ecx, eax, and mov eax, 5
    for (before, received) in [(&[0x8b, 0xc8][..], true), (&[0xb8, 5, 0, 0, 0], false)] {
        let mut code = Code::default();
        code.place("start").put(&[0x53, 0x56]).put(before);
        opening(&mut code);
        // mov bl, dl; mov esi, eax
        code.put(&[0x8a, 0xda, 0x8b, 0xf0]);
        closing(&mut code);
        // mov eax, esi; pop esi; pop ebx; ret
        code.put(&[0x8b, 0xc6, 0x5e, 0x5b, 0xc3]);
        code.runtime("handler", &[0xc3], &[0xc3]);
        let world = World {
            file: code.image(true).build(),
            code,
        };
        let query = [world.point("start", "body", EAX)];
        world.session(SUPPOSED, CfgLimits::default(), |mut analysis| {
            let found = list(&mut analysis, &query).1.unwrap();
            let result = result_of(&found, Va(world.va("room").0 + 3));
            let Origin::Call {
                arguments: Some(arguments),
                ..
            } = result
            else {
                panic!("{result:?}")
            };
            let entry = [DefSite::Entry(EAX)];
            assert_eq!(arguments.eax.sites() == entry, received);
        });
    }
}

/// A session that does not accept the supposition does not look for the frame, whether it was
/// refused from the start or after the function was analysed, and takes it again.
#[test]
fn a_refused_supposition_leaves_the_doubt_of_the_flow() {
    let world = plain();
    let inside = world.inside();
    let doubt = |analysis: &mut Analysis<'_, '_>| {
        for answer in values(analysis, &inside) {
            assert_eq!(answer.evidence(), ORPHAN);
            assert_eq!((answer.hint(), answer.program()), (None, ProgramSet::EMPTY));
        }
        for answer in definitions(analysis, &inside) {
            let orphan = DefEvidence::Degraded(DegradeCause::FrameOrphans);
            assert_eq!(answer.evidence(), orphan);
        }
        refuses_the_list(analysis, &inside);
    };
    let limits = CfgLimits::default();
    world.session(ProgramSet::EMPTY, limits, |mut analysis| {
        refuses_the_list(&mut analysis, &inside);
    });
    let refused = world.session(ProgramSet::EMPTY, limits, |mut analysis| {
        doubt(&mut analysis);
        analysis.value_stats().flow_work
    });
    world.session(SUPPOSED, limits, |mut analysis| {
        let first = values(&mut analysis, &inside);
        let listed = told(&list(&mut analysis, &inside).1.unwrap());
        assert!(analysis.value_stats().flow_work > refused);
        assert_eq!(analysis.value_stats().facts_kept, 1);
        let mut analysis = analysis.supposing(ProgramSet::EMPTY);
        doubt(&mut analysis);
        let mut analysis = analysis.supposing(SUPPOSED);
        assert_eq!(values(&mut analysis, &inside), first);
        let again = definitions(&mut analysis, &inside);
        assert!(
            again
                .iter()
                .all(|answer| supposed_by(answer) == Some(SUPPOSED))
        );
        assert_eq!(told(&list(&mut analysis, &inside).1.unwrap()), listed);
        assert_eq!(analysis.value_stats().analyses, 1);
    });
}

/// A constructor whose flow or whose solution the cache does not hold is analysed with the same
/// frame when it is read again.
#[test]
fn a_constructor_that_the_cache_does_not_hold_has_the_same_answers() {
    let world = plain();
    let inside = world.inside();
    let ask = |cache_live_bytes| {
        let limits = CfgLimits {
            cache_live_bytes,
            ..CfgLimits::default()
        };
        world.session(SUPPOSED, limits, |mut analysis| {
            let answers = values(&mut analysis, &inside);
            let refetched = analysis.value_stats().refetched;
            let found = definitions(&mut analysis, &inside);
            let again = analysis.definition_stats().analysed_again;
            let listed = list(&mut analysis, &inside).1.map(|list| told(&list));
            let for_the_list = analysis.definition_stats().analysed_again - again;
            ((answers, refetched), (found, again), (listed, for_the_list))
        })
    };
    let whole = ask(CfgLimits::default().cache_live_bytes);
    assert_eq!((whole.0.1, whole.1.1, whole.2.1), (0, 0, 0));
    let (mut flows, mut solutions, mut lists) = (0, 0, 0);
    for cache_live_bytes in (0..64).map(|step| step * 128) {
        let ((answers, refetched), (found, again), (listed, for_the_list)) = ask(cache_live_bytes);
        if answers.iter().any(is_proven) {
            assert_eq!(answers, whole.0.0, "{cache_live_bytes}");
            flows += refetched;
        }
        if again > 0 {
            assert_eq!(found, whole.1.0, "{cache_live_bytes}");
            solutions += again;
        }
        if for_the_list > 0 {
            assert_eq!(listed, whole.2.0, "{cache_live_bytes}");
            lists += for_the_list;
        }
    }
    let seen = [flows, solutions, lists];
    assert!(seen.iter().all(|&seen| seen > 0), "{seen:?}");
}

/// What the constructor supposes is never passed on. Its caller counts on the convention, with the
/// same answers and the same work whether the session accepts the supposition or not, and whether
/// the constructor was asked before it or not.
#[test]
fn the_caller_of_a_constructor_takes_nothing_from_its_body() {
    let world = plain();
    let (inside, outside) = (world.inside(), world.outside());
    let mut seen = Vec::new();
    for (program, before) in [
        (ProgramSet::EMPTY, false),
        (SUPPOSED, false),
        (SUPPOSED, true),
    ] {
        world.session(program, CfgLimits::default(), |mut analysis| {
            if before {
                let asked = values(&mut analysis, &inside);
                assert!(asked.iter().all(is_proven));
            }
            let answers = values(&mut analysis, &outside);
            assert!(answers.iter().all(is_proven), "{answers:?}");
            assert!(answers.iter().all(|answer| answer.program().is_empty()));
            let found = definitions(&mut analysis, &outside);
            let listed = list(&mut analysis, &outside).1.unwrap();
            assert!(
                listed
                    .asked()
                    .iter()
                    .all(|read| read.unwrap().program.is_empty())
            );
            // No body is kept of a function that makes calls.
            let effect = analysis.effect_stats();
            assert_eq!((effect.bodies_kept, effect.bodies_reused), (0, 0));
            let work = analysis.session_budget().unwrap().session_work();
            seen.push((answers, (found, told(&listed)), (effect, work)));
        });
    }
    assert_eq!(seen[0], seen[1]);
    assert_eq!((&seen[0].0, &seen[0].1), (&seen[2].0, &seen[2].1));
}

/// No caller may take the body of a constructor, so its analysis does not read it, and the last unit
/// of the work is spent on the answers.
#[test]
fn the_analysis_of_a_constructor_ends_with_its_answers() {
    let world = plain();
    let ask = |session_work| {
        let limits = CfgLimits {
            session_work,
            ..CfgLimits::default()
        };
        world.session(SUPPOSED, limits, |mut analysis| {
            let answers = values(&mut analysis, &world.inside());
            let work = analysis.session_budget().unwrap().session_work();
            (answers.iter().all(is_proven), work)
        })
    };
    let (proven, whole) = ask(CfgLimits::default().session_work);
    assert!(proven);
    assert_eq!(ask(whole), (true, whole));
    assert!(!ask(whole - 1).0);
}

/// A program that the search takes for a constructor and that has another handler. In the mode
/// that allocates nothing a routine links a frame with it, so the constructor is refused, under
/// the supposition too.
#[test]
fn a_frame_that_a_called_routine_links_for_one_mode_refuses_the_constructor() {
    let mut code = Code::default();
    constructor(&mut code, |code| {
        // test bl, bl; jne linked; push 0; push 0; push H; call link; mov eax, [eax]; mov bl, 1
        code.put(&[0x84, 0xdb]).short(0x75, "linked");
        code.put(&[0x6a, 0, 0x6a, 0]).address(&[0x68], "H");
        code.call("link").put(&[0x8b, 0, 0xb3, 1]).place("linked");
    });
    // xor esi, esi; pop esi; pop ebx; ret
    code.place("H").put(&[0x33, 0xf6, 0x5e, 0x5b, 0xc3]);
    code.runtime("handler", &[0xc3], &[0xc3]);
    let world = World {
        file: code.image(true).build(),
        code,
    };
    let query = [world.point("start", "end", ESI)];
    for (program, refused) in [(SUPPOSED, LINKED), (ProgramSet::EMPTY, ORPHAN)] {
        world.session(program, CfgLimits::default(), |mut analysis| {
            assert_eq!(values(&mut analysis, &query)[0].evidence(), refused);
        });
    }
}

/// The function of the tests of handlers that the flow does not show, a constructor or one with
/// the same body that is none.
fn with_a_handler(constructor: bool, body: fn(&mut Code)) -> World {
    let mut code = Code::default();
    // push ebp; mov ebp, esp; push ebx; push esi; push edi
    code.place("start");
    code.put(&[0x55, 0x8b, 0xec, 0x53, 0x56, 0x57]);
    if constructor {
        opening(&mut code);
        // mov bl, dl; mov esi, eax
        code.put(&[0x8a, 0xda, 0x8b, 0xf0]);
    }
    // mov edi, 1
    code.put(&[0xbf, 1, 0, 0, 0]);
    body(&mut code);
    if constructor {
        closing(&mut code);
    }
    // lea esp, [ebp-0Ch]; pop edi; pop esi; pop ebx; pop ebp; ret
    code.put(&[0x8d, 0x65, 0xf4, 0x5f, 0x5e, 0x5b, 0x5d, 0xc3]);
    // mov edx, [esp+8]; mov eax, [edx]; mov fs:[0], eax; mov edi, 2
    code.place("H").put(&[0x8b, 0x54, 0x24, 8, 0x8b, 2]);
    code.put(&[0x64, 0xa3, 0, 0, 0, 0, 0xbf, 2, 0, 0, 0]);
    // mov ebp, [edx+8]; mov esi, [edx+0Ch]; mov ebx, [edx+10h]; lea esp, [edx+14h]; jmp read
    code.put(&[0x8b, 0x6a, 8, 0x8b, 0x72, 0x0c, 0x8b, 0x5a, 0x10]);
    code.put(&[0x8d, 0x62, 0x14]).jump("read");
    // mov edx, [esp+8]; mov edi, 2
    code.place("S")
        .put(&[0x8b, 0x54, 0x24, 8, 0xbf, 2, 0, 0, 0]);
    // mov ebp, [edx+8]; mov esi, [edx+0Ch]; mov ebx, [edx+10h]; mov esp, edx; jmp read
    code.put(&[0x8b, 0x6a, 8, 0x8b, 0x72, 0x0c, 0x8b, 0x5a, 0x10]);
    code.put(&[0x8b, 0xe2]).jump("read");
    // mov dword [esp+8], S; ret
    code.align().place("replace it");
    code.address(&[0xc7, 0x44, 0x24, 8], "S").put(&[0xc3]);
    // pop ecx; pop dword fs:[0]; add esp, 10h; jmp ecx
    code.align().place("unlink it");
    code.put(&[
        0x59, 0x64, 0x8f, 5, 0, 0, 0, 0, 0x83, 0xc4, 0x10, 0xff, 0xe1,
    ]);
    code.runtime("handler", &[0xc3], &[0xc3]);
    World {
        file: code.image(true).build(),
        code,
    }
}

/// A routine that `body` calls links a frame and returns with it linked, so the function is
/// refused, a constructor too, whose only explained call is the one of `ClassCreate`.
fn refuses_the_link_in(forms: &[bool], body: fn(&mut Code)) {
    refuses_for(LINKED, forms, body);
}

/// The same, with this evidence.
fn refuses_for(evidence: Evidence, forms: &[bool], body: fn(&mut Code)) {
    for &constructor in forms {
        let world = with_a_handler(constructor, body);
        let queries = ["read", "H", "S"].map(|place| world.point("start", place, EDI));
        world.session(SUPPOSED, CfgLimits::default(), |mut analysis| {
            let answers = values(&mut analysis, &queries);
            assert_eq!(answers[0].evidence(), evidence);
            for answer in &answers[1..] {
                let unseen = Evidence::NotAnalyzed(NotAnalyzed::NotInFlow);
                assert!(
                    [evidence, unseen].contains(&answer.evidence()),
                    "{answer:?}"
                );
            }
        });
    }
}

/// The engine supposes that the flow shows every handler in the function. Here `body` has a frame
/// with one that the flow does not show, and fails. The handler is H, which unlinks the frame, or S,
/// which leaves it linked. It puts 2 in EDI and goes on at `read`, where the engine says that EDI is
/// 1, in a constructor and in a function with the same body that is none. The test keeps a
/// supposition, and not a fact.
fn does_not_see_the_handler(body: fn(&mut Code)) {
    does_not_see_the_handler_in(&[true, false], body);
}

/// The same, in a constructor for `true` and in a function that is none for `false`.
fn does_not_see_the_handler_in(forms: &[bool], body: fn(&mut Code)) {
    for &constructor in forms {
        let program = if constructor {
            SUPPOSED
        } else {
            ProgramSet::EMPTY
        };
        let world = with_a_handler(constructor, body);
        let queries = ["read", "H", "S"].map(|place| world.point("start", place, EDI));
        world.session(SUPPOSED, CfgLimits::default(), |mut analysis| {
            let answers = values(&mut analysis, &queries);
            assert_eq!(answers[0].assert_under(program), Some(&Value::Const(1)));
            assert_eq!(answers[0].program(), program);
            let unseen = Evidence::NotAnalyzed(NotAnalyzed::NotInFlow);
            assert!(
                answers[1..]
                    .iter()
                    .all(|answer| answer.evidence() == unseen)
            );
        });
    }
}

/// Links the frame of H, with the registers that H gives back, and loads from address 0.
fn links_the_frame_of_h(code: &mut Code) {
    // push ebx; push esi; push ebp; push H; call link; mov eax, [0]
    code.put(&[0x53, 0x56, 0x55]).address(&[0x68], "H");
    code.call("link").put(&[0xa1, 0, 0, 0, 0]);
}

/// The function links the frame itself, by the address of the block of the thread.
#[test]
fn a_frame_that_the_block_of_the_thread_links_refuses_the_function() {
    let replaced = Evidence::Degraded(DegradeCause::HandlerReplaced(HypothesisSet::EMPTY));
    refuses_for(replaced, &[true, false], |code| {
        // push ebx; push esi; push ebp; push H; mov eax, fs:[18h]; push dword [eax]
        code.put(&[0x53, 0x56, 0x55]).address(&[0x68], "H");
        code.put(&[0x64, 0xa1, 0x18, 0, 0, 0, 0xff, 0x30]);
        // mov [eax], esp; mov eax, [0]
        code.put(&[0x89, 0x20, 0xa1, 0, 0, 0, 0]).place("read");
    });
}

/// The function links the frame itself inside a `try` of its own, where the write looks like the one
/// that closes the `try`.
#[test]
fn a_frame_that_shows_no_link_is_supposed_not_to_exist() {
    does_not_see_the_handler(|code| {
        opens_a_frame(code, "K");
        // push ebx; push esi; push ebp; push H; push dword fs:[eax]
        code.put(&[0x53, 0x56, 0x55]).address(&[0x68], "H");
        code.put(&[0x64, 0xff, 0x30]);
        // mov edx, esp; mov fs:[eax], edx; mov eax, [0]
        code.put(&[0x8b, 0xd4, 0x64, 0x89, 0x10, 0xa1, 0, 0, 0, 0]);
        code.place("read");
        closes_a_frame(code, ["K", "finally", "next"]);
    });
}

/// The function unlinks the frame inside a `try` of its own, and the flow takes the write for the
/// one that closes the `try`. The end of the constructor still unlinks the frame of `ClassCreate`,
/// as `constructor-frame` says.
#[test]
fn a_frame_of_a_called_routine_that_a_try_hides_refuses_the_function() {
    refuses_the_link_in(&[true, false], |code| {
        opens_a_frame(code, "K");
        links_the_frame_of_h(code);
        // xor eax, eax; pop edx; pop ecx, 4 times; mov fs:[eax], edx
        code.put(&[0x33, 0xc0, 0x5a, 0x59, 0x59, 0x59, 0x59, 0x64, 0x89, 0x10]);
        code.place("read");
        closes_a_frame(code, ["K", "finally", "next"]);
    });
}

/// The function replaces the handler in the frame of a `try` of its own.
#[test]
fn a_handler_that_the_code_replaces_refuses_the_function() {
    let replaced = Evidence::Degraded(DegradeCause::HandlerReplaced(HypothesisSet::EMPTY));
    refuses_for(replaced, &[true, false], |code| {
        // push ebx; push esi
        code.put(&[0x53, 0x56]);
        opens_a_frame(code, "K");
        // mov dword [esp+4], S; mov eax, [0]
        code.address(&[0xc7, 0x44, 0x24, 4], "S");
        code.put(&[0xa1, 0, 0, 0, 0]).place("read");
        closes_a_frame(code, ["K", "finally", "next"]);
        // add esp, 8
        code.put(&[0x83, 0xc4, 8]);
    });
    refuses_for(replaced, &[true, false], |code| {
        // push ebx; push esi
        code.put(&[0x53, 0x56]);
        opens_a_frame(code, "K");
        // push eax; mov dword [esp+8], S; pop eax; mov eax, [0]
        code.put(&[0x50]).address(&[0xc7, 0x44, 0x24, 8], "S");
        code.put(&[0x58, 0xa1, 0, 0, 0, 0]).place("read");
        closes_a_frame(code, ["K", "finally", "next"]);
        // add esp, 8
        code.put(&[0x83, 0xc4, 8]);
    });
}

/// A routine that the function calls replaces the handler of its `try`.
#[test]
fn a_handler_that_a_called_routine_replaces_refuses_the_function() {
    let replaced = Evidence::Degraded(DegradeCause::HandlerReplaced(HypothesisSet::EMPTY));
    refuses_for(replaced, &[true, false], |code| {
        // push ebx; push esi
        code.put(&[0x53, 0x56]);
        opens_a_frame(code, "K");
        // call replace it; mov eax, [0]
        code.call("replace it");
        code.put(&[0xa1, 0, 0, 0, 0]).place("read");
        closes_a_frame(code, ["K", "finally", "next"]);
        // add esp, 8
        code.put(&[0x83, 0xc4, 8]);
    });
}

/// No instruction unlinks the frame. The path that links it ends in a call that raises, and what
/// `constructor-frame` says is true here too, or the function returns with it linked, and
/// `constructor-frame` says that no constructor does so.
#[test]
fn a_frame_of_a_called_routine_that_is_never_unlinked_refuses_the_function() {
    refuses_the_link_in(&[true, false], |code| {
        // test ecx, ecx; jne next
        code.put(&[0x85, 0xc9]).short(0x75, "next");
        links_the_frame_of_h(code);
        // mov eax, edi; call raise
        code.place("read").put(&[0x8b, 0xc7]).call("raise");
        code.place("next");
    });
    refuses_the_link_in(&[false], |code| {
        links_the_frame_of_h(code);
        code.place("read");
    });
}

/// Another called routine unlinks the frame. The one that links returns with it linked, so the
/// function is refused all the same.
#[test]
fn a_frame_that_called_routines_link_and_unlink_refuses_the_function() {
    refuses_the_link_in(&[true, false], |code| {
        links_the_frame_of_h(code);
        code.call("unlink it").place("read");
    });
}

/// The chain of frames has the address of the one that `ClassCreate` linked in the stack of the
/// constructor. What the code reads of the chain may be that address, and no dword of the frame has
/// a known value after the call, neither where the end unlinks it. When the routine is not known the
/// same code is as doubtful as with any other orphan.
#[test]
fn the_chain_of_frames_leaves_no_value_in_the_frame() {
    let mut code = Code::default();
    // push ebp; mov ebp, esp; push 5; push ebx; push esi
    code.place("start")
        .put(&[0x55, 0x8b, 0xec, 0x6a, 5, 0x53, 0x56]);
    opening(&mut code);
    // mov bl, dl; mov esi, eax; mov ecx, fs:[0]
    code.put(&[0x8a, 0xda, 0x8b, 0xf0]).place("chain");
    code.put(&[0x64, 0x8b, 0x0d, 0, 0, 0, 0]).place("head");
    closing(&mut code);
    // lea esp, [ebp-0Ch]; pop esi; pop ebx; pop ecx; pop ebp; ret
    code.put(&[0x8d, 0x65, 0xf4, 0x5e, 0x5b, 0x59, 0x5d, 0xc3]);
    code.runtime("handler", &[0xc3], &[0xc3]);
    let world = World {
        file: code.image(true).build(),
        code,
    };
    let local = Location::Frame(-4);
    let queries = [
        ("test", local),
        ("body", local),
        ("end", local),
        ("body", Location::Reg(ESP)),
        ("end", Location::Reg(ESP)),
        ("head", Location::Reg(ECX)),
    ];
    let queries = queries.map(|(place, location)| ValueQuery {
        location,
        ..world.point("start", place, EAX)
    });
    let any = Value::Top(TopCause::Any);
    let chain = Value::Top(TopCause::Load {
        site: world.va("chain"),
        frame: true,
    });
    world.session(SUPPOSED, CfgLimits::default(), |mut analysis| {
        let answers = values(&mut analysis, &queries);
        let found = answers
            .iter()
            .map(|answer| *answer.assert_under(SUPPOSED).unwrap());
        assert_eq!(
            found.collect::<Vec<_>>(),
            [Value::Const(5), any, any, any, any, chain]
        );
        assert!(answers.iter().all(|answer| answer.program() == SUPPOSED));
    });
    let unknown = World {
        file: world.code.image(false).build(),
        code: world.code,
    };
    unknown.session(SUPPOSED, CfgLimits::default(), |mut analysis| {
        let answers = values(&mut analysis, &queries);
        assert!(answers.iter().all(|answer| answer.evidence() == ORPHAN));
        refuses_the_list(&mut analysis, &queries[3..]);
    });
}

/// The handler of a `try` inside a constructor receives the frame pointer of the constructor,
/// under the hypothesis of the routine of that frame. The frame that `ClassCreate` links is none
/// of those of the flow.
#[test]
fn a_handler_inside_a_constructor_has_its_frame_pointer() {
    let mut code = Code::default();
    // push ebp; mov ebp, esp; push ebx; push esi
    code.place("start").put(&[0x55, 0x8b, 0xec, 0x53, 0x56]);
    opening(&mut code);
    // mov bl, dl; mov esi, eax
    code.put(&[0x8a, 0xda, 0x8b, 0xf0]);
    opens_a_frame(&mut code, "H");
    code.call("other");
    closes_a_frame(&mut code, ["H", "finally", "next"]);
    closing(&mut code);
    // mov eax, esi; pop esi; pop ebx; pop ebp; ret
    code.put(&[0x8b, 0xc6, 0x5e, 0x5b, 0x5d, 0xc3]);
    code.runtime("handler", &[0xc3], &[0xc3]);
    let world = World {
        file: code.image(true).build(),
        code,
    };
    let queries = ["body", "finally"].map(|place| world.point("start", place, EBP));
    world.session(SUPPOSED, CfgLimits::default(), |mut analysis| {
        let answers = values(&mut analysis, &queries);
        let pointer = Value::FrameAddr {
            frame: 0,
            entry: -4,
        };
        for (answer, handled) in answers.iter().zip([false, true]) {
            assert_eq!(answer.assert_under(SUPPOSED), Some(&pointer));
            assert_eq!(answer.program(), SUPPOSED);
            let Evidence::Proven { hypotheses, .. } = answer.evidence() else {
                panic!("{answer:?}")
            };
            assert_eq!(hypotheses.contains(Hypothesis::EbpHandler), handled);
        }
        let mut analysis = analysis.supposing(ProgramSet::EMPTY);
        let answers = values(&mut analysis, &queries);
        assert!(answers.iter().all(|answer| answer.evidence() == ORPHAN));
    });
}

/// A quota that ends while the frame is looked for, or later, leaves the function `Incomplete`. The
/// doubt of the flow would say that there is no such frame.
#[test]
fn a_quota_never_says_that_a_constructor_has_an_orphan() {
    let world = plain();
    let (query, other) = ([world.point("start", "end", ESI)], world.outside());
    let quota = Exhaustion::Cfg(CfgResource::SessionWork);
    let limits = CfgLimits {
        session_work: 30_000,
        ..CfgLimits::default()
    };
    let mut searched = 0;
    for left in (0..).step_by(40) {
        // The flow is built before the session spends all that it has but `left` units.
        let with_the_rest = |ask: &mut dyn FnMut(&mut Analysis<'_, '_>)| {
            world.session(ProgramSet::EMPTY, limits, |mut analysis| {
                assert_eq!(values(&mut analysis, &query)[0].evidence(), ORPHAN);
                let spent =
                    |analysis: &Analysis<'_, '_>| analysis.session_budget().unwrap().session_work();
                while limits.session_work - spent(&analysis) > left {
                    let before = spent(&analysis);
                    values(&mut analysis, &other);
                    // a refused charge spends nothing, so the rest may stay above `left`
                    if spent(&analysis) == before {
                        break;
                    }
                }
                ask(&mut analysis.supposing(SUPPOSED));
            });
        };
        let mut proven = 0;
        with_the_rest(
            &mut |analysis| match values(analysis, &query)[0].evidence() {
                Evidence::Proven { .. } => proven += 1,
                evidence => {
                    assert_eq!(evidence, Evidence::Incomplete(quota), "{left}");
                    searched += analysis.value_stats().refused_flow;
                }
            },
        );
        with_the_rest(
            &mut |analysis| match definitions(analysis, &query)[0].evidence() {
                DefEvidence::Proven { .. } => proven += 1,
                evidence => assert_eq!(evidence, DefEvidence::Incomplete(quota), "{left}"),
            },
        );
        with_the_rest(&mut |analysis| match list(analysis, &query).1 {
            Ok(list) => {
                assert_eq!(list.asked()[0].unwrap().program, SUPPOSED);
                proven += 1;
            }
            Err(refusal) => assert_eq!(refusal, Refusal::Incomplete(quota), "{left}"),
        });
        if proven == 3 {
            break;
        }
    }
    assert!(searched > 10, "{searched}");
}

/// A constructor that nothing names, which calls a function with 5, or with what it received in
/// ECX when it `hands_on`, and an exported function that calls the constructor with 7 there.
fn calling(hands_on: bool) -> World {
    let mut code = Code::default();
    // mov dl, 1; mov ecx, 7; call made; ret
    code.place("start").put(&[0xb2, 1, 0xb9, 7, 0, 0, 0]);
    code.place("handed").call("made").put(&[0xc3]);
    // push ebx; push esi; push edi; mov edi, ecx
    code.align().place("made");
    code.put(&[0x53, 0x56, 0x57, 0x8b, 0xf9]);
    opening(&mut code);
    // mov bl, dl; mov esi, eax; then mov eax, edi or mov eax, 5; call function
    code.put(&[0x8a, 0xda, 0x8b, 0xf0]);
    let value: &[u8] = if hands_on {
        &[0x8b, 0xc7]
    } else {
        &[0xb8, 5, 0, 0, 0]
    };
    code.put(value).place("site").call("function");
    closing(&mut code);
    // mov eax, esi; pop edi; pop esi; pop ebx; ret
    code.put(&[0x8b, 0xc6, 0x5f, 0x5e, 0x5b, 0xc3]);
    // The flow of a constructor does not show every path of it, so it is no neighbour here.
    let fence = ["one", "two", "three", "four"];
    for name in fence {
        code.align().place(name).put(&[0xc3]);
    }
    // mov ecx, eax; ret
    code.align().place("function").put(&[0x89, 0xc1, 0xc3]);
    code.runtime("handler", &[0xc3], &[0xc3]);
    let mut image = code.image(true);
    for name in fence {
        image.export(&format!("@Unit1@{name}$qqrv"), code.at(name));
    }
    // A relocated address that is of no function.
    image.relocations.push(locate_images::DATA_RVA + 0x10);
    let address = locate_images::BASE as u32 + locate_images::DATA_RVA + 0x18;
    image.data[0x10..0x14].copy_from_slice(&address.to_le_bytes());
    World {
        file: image.build(),
        code,
    }
}

/// Who calls a function is known without what a constructor supposes. What the constructor passes
/// is not, and the answer says so, also when it only handed it on.
#[test]
fn what_a_constructor_passes_supposes_its_frame() {
    for hands_on in [false, true] {
        let world = calling(hands_on);
        let function = world.va("function");
        let site = world.va("site");
        for program in [SUPPOSED, ProgramSet::EMPTY] {
            let (callers, received) =
                world.session(program, CfgLimits::default(), |mut analysis| {
                    let set = analysis.callers(function).unwrap();
                    let known: Vec<_> = set
                        .known()
                        .iter()
                        .map(|one| (one.function, one.site))
                        .collect();
                    let callers = (set.state(), set.every(CLOSED).is_some(), known);
                    (callers, analysis.received(function, Param::Eax).unwrap())
                });
            let made = (world.va("made"), site);
            assert_eq!(callers, (CallerState::Closed, true, vec![made]));
            let all = HypothesisSet::ALL;
            assert!(received.every(all, CLOSED).is_none());
            assert_eq!(received.program(), program);
            let every = received.every(all, CLOSED.union(SUPPOSED));
            if program == ProgramSet::EMPTY {
                assert_eq!(received.state(), ReceivedState::Unnamed { site });
                assert!(every.is_none() && received.known().is_empty());
                continue;
            }
            assert_eq!(received.state(), ReceivedState::Every);
            let (parts, passed) = every.unwrap();
            assert!(passed.is_empty());
            let [part] = parts else { panic!("{parts:?}") };
            let (caller, supposed, value) = if hands_on {
                (("start", "handed"), ProgramSet::EMPTY, 7)
            } else {
                (("made", "site"), SUPPOSED, 5)
            };
            let (caller, at) = (world.va(caller.0), world.va(caller.1));
            assert_eq!((part.caller, part.site), (caller, at));
            assert_eq!(part.answer.program(), supposed);
            assert_eq!(
                part.answer.assert_under(supposed),
                Some(&Value::Const(value))
            );
        }
    }
}
