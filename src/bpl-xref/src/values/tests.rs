//! The value queries with the internals of a session. The charges of an
//! analysis against counts made apart, and two images with the same RVAs in
//! one flow cache and one session. Names are synthetic.

use super::definition::{TraceBuffers, trace_function};
use super::*;
use crate::abi::read_work;
use crate::cfg::{CfgLimits, CfgResource};
use crate::dataflow::{EAX, EBX, ECX, ESP, Gpr, Origin, Writes};
use crate::x86::decode_bytes;
use crate::{Budget, ClassIndex, CodeIndex, ExportTable, ImportTable, PeView};

#[allow(clippy::duplicate_mod)]
#[path = "../../tests/support/locate_images.rs"]
mod locate_images;

use locate_images::{BASE, Pe};

#[allow(clippy::duplicate_mod)]
#[path = "../../tests/support/exception_images.rs"]
mod exception_images;

mod local;
mod past;

const CALLER: u32 = 0x1100;
const LEAF: u32 = 0x1200;
const BRANCHY: u32 = 0x1300;

/// `push ebx; mov eax, 5; call LEAF; mov ecx, eax; 20 times add ecx, eax;
/// pop ebx; ret`, and a leaf `mov eax, 7; ret` that also writes EBX when
/// `clobber`.
fn code(clobber: bool) -> Vec<(u32, Vec<u8>)> {
    let end = BASE as u32 + 0x1106 + 5;
    let mut call = vec![0xe8];
    call.extend_from_slice(&(BASE as u32 + LEAF).wrapping_sub(end).to_le_bytes());
    let mut code = vec![
        (0x1100, vec![0x53]),
        (0x1101, vec![0xb8, 5, 0, 0, 0]),
        (0x1106, call),
        (0x110b, vec![0x89, 0xc1]),
    ];
    for step in 0..20 {
        code.push((0x110d + 2 * step, vec![0x01, 0xc1]));
    }
    code.extend([(0x1135, vec![0x5b]), (0x1136, vec![0xc3])]);
    // jz +1; nop, so each instruction is a block, and ret, longer when
    // `clobber`
    let mut branchy = [0x74, 0x01, 0x90].repeat(if clobber { 75 } else { 60 });
    branchy.push(0xc3);
    code.push((BRANCHY, branchy));
    code.push((LEAF, vec![0xb8, 7, 0, 0, 0]));
    if clobber {
        code.push((LEAF + 5, vec![0x89, 0xc3]));
        code.push((LEAF + 7, vec![0xc3]));
    } else {
        code.push((LEAF + 5, vec![0xc3]));
    }
    code
}

fn image(clobber: bool) -> Vec<u8> {
    let mut pe = Pe::new();
    pe.export("@Unit@Caller$qqrv", CALLER);
    pe.export("@Unit@Leaf$qqrv", LEAF);
    for (rva, bytes) in code(clobber) {
        pe.code(rva, &bytes);
    }
    pe.build()
}

fn va(rva: u32) -> Va {
    Va(BASE + u64::from(rva))
}

/// The instructions of `CALLER`, decoded apart from any flow.
fn caller_instructions() -> Vec<crate::x86::Instruction> {
    code(false)
        .into_iter()
        .filter(|&(rva, _)| (CALLER..LEAF).contains(&rva))
        .map(|(rva, bytes)| decode_bytes(&bytes, va(rva)).unwrap())
        .collect()
}

fn reg(function: u32, point: Point, reg: Gpr) -> ValueQuery {
    ValueQuery {
        function: va(function),
        point,
        location: Location::Reg(reg),
    }
}

fn large() -> CfgLimits {
    CfgLimits {
        session_work: 1 << 40,
        flow_work: 1 << 40,
        redecode_work: 1 << 40,
        ..CfgLimits::default()
    }
}

/// One image with its tables.
struct Indexed<'a> {
    view: PeView<'a>,
    exports: ExportTable<'a>,
    imports: ImportTable<'a>,
    index: CodeIndex<'a>,
}

fn indexed<'a>(data: &'a [u8], parent: &mut Budget) -> Indexed<'a> {
    let view = PeView::parse(data, parent).unwrap();
    let exports = ExportTable::parse(&view, parent).unwrap();
    let imports = ImportTable::parse(&view, parent).unwrap();
    let classes = ClassIndex::discover(&view, parent).unwrap();
    let index = CodeIndex::build(&view, &exports, &imports, &classes, parent).unwrap();
    Indexed {
        view,
        exports,
        imports,
        index,
    }
}

fn tables<'a>(indexed: &'a Indexed<'a>) -> FlowTables<'a, 'a> {
    FlowTables {
        image: &indexed.view,
        exports: &indexed.exports,
        imports: &indexed.imports,
        index: &indexed.index,
    }
}

/// The answers of `queries`, sorted and of one function, in `session`.
fn ask<'a>(
    session: &mut ValueSession,
    indexed: &'a Indexed<'a>,
    cache: &mut FlowCache,
    cfg: &mut CfgBudget<'_>,
    queries: &[ValueQuery],
) -> Vec<ValueAnswer> {
    let mut out = Vec::new();
    let mut buffers = Buffers::default();
    let refused = answer_function(
        session,
        &tables(indexed),
        cache,
        cfg,
        queries,
        &mut buffers,
        &mut out,
        false,
    )
    .unwrap();
    assert_eq!(refused, None);
    out
}

/// The `LOCATE` flow at `rva`, built outside any cache.
fn lease(indexed: &Indexed<'_>, cfg: &mut CfgBudget<'_>, rva: u32) -> crate::cfg::FlowLease {
    cfg.build_flow(
        &indexed.view,
        &indexed.index,
        &indexed.imports,
        va(rva),
        FlowOptions::LOCATE,
        crate::cfg::BuildKind::InitialDecode,
    )
    .unwrap()
}

fn caller_queries() -> Vec<ValueQuery> {
    let mut queries: Vec<ValueQuery> = caller_instructions()
        .iter()
        .flat_map(|instruction| {
            [EAX, EBX, ECX, ESP].into_iter().flat_map(move |r| {
                [
                    reg(CALLER, Point::Before(instruction.address), r),
                    reg(CALLER, Point::After(instruction.address), r),
                ]
            })
        })
        .collect();
    queries.sort();
    queries
}

/// The analysis of a function charges, beyond the dataflow of the same flow
/// with the same effects, the merge of every instruction decoded apart and
/// every point and the replay of the steps up to the last point of each block.
/// One that calls nothing pays the reading of its body and the proof of the
/// registers that it keeps too.
#[test]
fn an_analysis_charges_the_merge_the_body_and_the_replay_it_does() {
    let data = image(true);
    let instructions = caller_instructions();
    for (function, points) in [
        (CALLER, vec![0x1101u32]),
        (CALLER, vec![0x1100, 0x110b, 0x1110]),
        (CALLER, vec![0x1100, 0x1106, 0x1121, 0x1136, 0x1137]),
        (LEAF, vec![LEAF]),
    ] {
        let mut parent = Budget::default();
        let indexed = indexed(&data, &mut parent);
        let mut cache = FlowCache::new();
        let mut cfg = CfgBudget::new(&mut parent, large());
        let mut session = ValueSession::new();
        let flow = lease(&indexed, &mut cfg, function);
        session
            .effects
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
        let is_kept = flow.calls.is_empty();

        // the dataflow alone
        let before = cfg.stats();
        let alone = session
            .effects
            .analyse(&mut cfg, &indexed.view, &flow, OPTIONS)
            .unwrap();
        assert!(matches!(alone, DataflowResult::Exact(_)));
        drop(alone);
        let dataflow_alone = cfg.stats().dataflow_work - before.dataflow_work;

        // the proof of the registers that the body keeps, which reads the same
        // dataflow when the body calls nothing
        let before = cfg.stats();
        crate::abi::read_body(&mut cfg, &indexed.view, &flow)
            .unwrap()
            .unwrap();
        let read = cfg.stats().dataflow_work - before.dataflow_work;
        let proof = if is_kept { read - dataflow_alone } else { 0 };

        // the oracle
        let vas: Vec<Va> = points.iter().map(|&rva| va(rva)).collect();
        let last = vas
            .iter()
            .filter_map(|&point| {
                instructions
                    .iter()
                    .position(|instruction| instruction.address == point)
            })
            .max();
        assert_eq!(
            flow.blocks.len(),
            1,
            "one block, so the steps run from its start"
        );
        // the only point of the leaf is its first instruction
        let steps = last.map_or(1, |last| last as u64 + 1);
        let merge = u64::from(flow.blocks[0].instruction_count) + vas.len() as u64;

        let mut buffers = Buffers {
            vas: vas.clone(),
            located: vec![Located::Absent; vas.len()],
            states: vec![None; vas.len()],
            scratch: Vec::with_capacity(vas.len()),
            ..Buffers::default()
        };
        let before = cfg.stats();
        let replayed = crate::dataflow::replayed();
        let analysed = analyse(
            &mut session,
            &indexed.view,
            &flow,
            None,
            &mut cfg,
            &mut buffers,
            |_, _, _| Ok(Ok(())),
        )
        .unwrap();
        let positions = crate::dataflow::replayed() - replayed;
        let after = cfg.stats();
        assert!(analysed.is_ok());
        assert_eq!(session.effects.stats().bodies_kept, u64::from(is_kept));
        let body = if is_kept { read_work(&flow) } else { 0 };
        assert_eq!(
            after.query_work - before.query_work,
            merge + body,
            "{points:x?}"
        );
        assert_eq!(
            after.dataflow_work - before.dataflow_work,
            dataflow_alone + proof + steps * crate::dataflow::STEP_WORK + positions,
            "{points:x?}"
        );
        drop(analysed);
        assert_eq!(cfg.temp_bytes(), 0);
    }
}

/// A session whose effects a quota stopped before the stub of a function. The function is refused
/// with that quota, though the budget of the query pays for all of it.
#[test]
fn a_function_with_a_refused_stub_has_no_answer() {
    use exception_images::{Code, Mode, Terminal, finally, nop};
    const FRAMED: u32 = 0x1200;
    let mut code = Code::new(Mode::Signature);
    let open = code.at(FRAMED, &[0x55, 0x8b, 0xec]);
    let layout = finally(&mut code, open, Terminal::Ret, nop);
    code.at(layout.cont, &[0x5d, 0xc3]);
    let data = exception_images::image(&code, None);
    let mut parent = Budget::default();
    let indexed = indexed(&data, &mut parent);
    let mut cache = FlowCache::new();
    let mut cfg = CfgBudget::new(&mut parent, large());
    let query = [reg(FRAMED, Point::Before(va(open)), EAX)];
    let flow = lease(&indexed, &mut cfg, FRAMED);
    let stubs: Vec<_> = EffectCache::handler_stubs(&flow).collect();
    assert_eq!(stubs.len(), 1);

    let mut session = ValueSession::new();
    let limits = crate::Limits {
        work: 4,
        ..crate::Limits::default()
    };
    let mut spent = Budget::new(limits);
    let mut spent = CfgBudget::new(&mut spent, large());
    session
        .effects
        .prepare_handlers(&indexed.view, &mut spent, &stubs)
        .unwrap();
    let quota = session.effects.handler_refusal(&stubs).unwrap().unwrap();
    let mut got = Vec::new();
    let refused = answer_function(
        &mut session,
        &tables(&indexed),
        &mut cache,
        &mut cfg,
        &query,
        &mut Buffers::default(),
        &mut got,
        false,
    );
    assert_eq!(refused.unwrap(), Some(quota));
    assert_eq!(got[0].evidence(), Evidence::Incomplete(quota));

    let mut session = ValueSession::new();
    let got = ask(&mut session, &indexed, &mut cache, &mut cfg, &query);
    assert!(matches!(got[0].evidence(), Evidence::Proven { .. }));
}

/// Two images with the same RVAs and exports, whose leaf differs, share one
/// flow cache and one session. Each keeps its own flows, solutions, effects
/// and bodies, and a session of one image refuses to prepare or analyse a
/// flow of the other.
#[test]
fn two_images_in_one_cache_never_share_flows_facts_effects_or_bodies() {
    let (kept, clobbered) = (image(false), image(true));
    let queries = caller_queries();
    let alone = |data: &[u8]| {
        let mut parent = Budget::default();
        let indexed = indexed(data, &mut parent);
        let mut cache = FlowCache::new();
        let mut cfg = CfgBudget::new(&mut parent, large());
        ask(
            &mut ValueSession::new(),
            &indexed,
            &mut cache,
            &mut cfg,
            &queries,
        )
    };
    let (alone_a, alone_b) = (alone(&kept), alone(&clobbered));
    assert_ne!(alone_a, alone_b, "the leaf of one image writes EBX");

    let mut parent = Budget::default();
    let a = indexed(&kept, &mut parent);
    let b = indexed(&clobbered, &mut parent);
    assert_ne!(a.view.id(), b.view.id());
    let mut cache = FlowCache::new();
    let mut cfg = CfgBudget::new(&mut parent, large());
    let (mut session_a, mut session_b) = (ValueSession::new(), ValueSession::new());
    // the leaf first, whose analysis keeps its body for the caller, then an
    // analysis of each caller, and then the kept solution of each
    let leaf = [reg(LEAF, Point::Before(va(LEAF + 5)), EAX)];
    ask(&mut session_a, &a, &mut cache, &mut cfg, &leaf);
    ask(&mut session_b, &b, &mut cache, &mut cfg, &leaf);
    for round in 0..2 {
        let got_a = ask(&mut session_a, &a, &mut cache, &mut cfg, &queries);
        let got_b = ask(&mut session_b, &b, &mut cache, &mut cfg, &queries);
        assert_eq!(got_a, alone_a, "{round}");
        assert_eq!(got_b, alone_b, "{round}");
    }
    for session in [&session_a, &session_b] {
        assert_eq!(session.stats.analyses, 2);
        assert_eq!(session.stats.facts_reused, 1);
        assert_eq!(session.effects.stats().bodies_reused, 1);
    }

    // each flow keeps the solution of its own image
    for (indexed, other) in [(&a, &b), (&b, &a)] {
        let (flow, fact) = cache
            .get_with_fact(
                &indexed.view,
                &indexed.index,
                &indexed.imports,
                va(CALLER),
                FlowOptions::LOCATE,
                &mut cfg,
            )
            .unwrap();
        assert_eq!(flow.key.image_id, indexed.view.id());
        let fact = fact.expect("a kept solution");
        assert_eq!(fact.key(), flow.key);
        assert_ne!(fact.key().image_id, other.view.id());
    }

    // the bodies kept by each session are those of its image, and the
    // proof that the analysis made on its own program (the leaf that writes
    // EBX) gives what a new reading gives
    let body = |session: &ValueSession| *session.effects.kept_body(LEAF).unwrap();
    assert_ne!(body(&session_a), body(&session_b));
    for (session, indexed) in [(&session_a, &a), (&session_b, &b)] {
        let flow = lease(indexed, &mut cfg, LEAF);
        let read = crate::abi::read_body(&mut cfg, &indexed.view, &flow)
            .unwrap()
            .unwrap();
        assert_eq!(body(session), read);
        // what the calls of a body remove is not of its analysis
        assert!(session.effects.kept_body(CALLER).is_none());
    }
    assert!(!body(&session_b).kept.contains(crate::x86::Register::EBX));

    // a session of one image refuses the flows of the other
    let flow_b = lease(&b, &mut cfg, CALLER);
    assert!(matches!(
        session_a.effects.prepare(
            &b.view,
            &b.index,
            &b.exports,
            &b.imports,
            &mut cache,
            &mut cfg,
            &flow_b.calls
        ),
        Err(CfgError::ImageMismatch)
    ));
    assert!(matches!(
        session_a
            .effects
            .analyse(&mut cfg, &b.view, &flow_b, OPTIONS),
        Err(CfgError::ImageMismatch)
    ));
    assert!(matches!(
        session_a.effects.effect_of(&flow_b, &flow_b.calls[0]),
        Err(CfgError::ImageMismatch)
    ));
    let facts = *session_b.effects.kept_body(LEAF).unwrap();
    let mut fresh = ValueSession::new();
    fresh
        .effects
        .prepare(
            &a.view,
            &a.index,
            &a.exports,
            &a.imports,
            &mut cache,
            &mut cfg,
            &[],
        )
        .unwrap();
    assert!(
        !fresh
            .effects
            .keep_body(&b.view, &flow_b, facts, &Writes::default(), &mut cfg)
    );
    let mut buffers = Buffers {
        vas: vec![va(CALLER)],
        located: vec![Located::Absent],
        states: vec![None],
        scratch: Vec::with_capacity(1),
        ..Buffers::default()
    };
    assert!(matches!(
        analyse(
            &mut fresh,
            &b.view,
            &flow_b,
            None,
            &mut cfg,
            &mut buffers,
            |_, _, _| Ok(Ok(()))
        ),
        Err(CfgError::ImageMismatch)
    ));
    assert_eq!(cfg.temp_bytes(), 0);
    assert!(cfg.accounting_consistent());
}

/// The room for a flow counts the solution that an evicted entry releases
/// with it, so a flow that an empty cache would hold is held after the flow
/// and the solution of a smaller one of another image. A flow of many blocks
/// keeps a solution about as large as itself.
#[test]
fn an_evicted_entry_makes_room_with_its_solution() {
    let (kept, clobbered) = (image(false), image(true));
    let queries = [reg(BRANCHY, Point::Before(va(BRANCHY)), ESP)];
    let key = |indexed: &Indexed<'_>| crate::cfg::FlowKey {
        image_id: indexed.view.id(),
        start: va(BRANCHY),
        options: FlowOptions::LOCATE,
    };
    let mut evicted_with_fact = 0;
    for limit in (0..400u64).map(|step| step * 128) {
        let limits = CfgLimits {
            cache_live_bytes: limit,
            ..large()
        };
        let held_alone = {
            let mut parent = Budget::default();
            let b = indexed(&clobbered, &mut parent);
            let mut cache = FlowCache::new();
            let mut cfg = CfgBudget::new(&mut parent, limits);
            ask(&mut ValueSession::new(), &b, &mut cache, &mut cfg, &queries);
            cache.holds(&key(&b))
        };
        let mut parent = Budget::default();
        let a = indexed(&kept, &mut parent);
        let b = indexed(&clobbered, &mut parent);
        let mut cache = FlowCache::new();
        let mut cfg = CfgBudget::new(&mut parent, limits);
        ask(&mut ValueSession::new(), &a, &mut cache, &mut cfg, &queries);
        let had_fact = cache.fact_bytes() > 0;
        ask(&mut ValueSession::new(), &b, &mut cache, &mut cfg, &queries);
        assert_eq!(cache.holds(&key(&b)), held_alone, "{limit}");
        if had_fact && held_alone && !cache.holds(&key(&a)) {
            evicted_with_fact += 1;
        }
    }
    assert!(evicted_with_fact > 0);
}

/// Any value rests on no hypothesis, while every other value keeps those of
/// the dataflow.
#[test]
fn any_value_lists_no_hypothesis() {
    use crate::dataflow::{Hypothesis, HypothesisSet};
    let used = HypothesisSet::of(Hypothesis::NoAlias).with(Hypothesis::AbiAssumed);
    let reach = HypothesisSet::of(Hypothesis::Returns);
    let any = ValueAnswer::proven(Value::Top(TopCause::Any), used, reach);
    assert_eq!(
        any.evidence(),
        Evidence::Proven {
            hypotheses: HypothesisSet::EMPTY,
            reach
        }
    );
    for value in [Value::Const(3), Value::Top(TopCause::NotFrame)] {
        let answer = ValueAnswer::proven(value, used, reach);
        assert_eq!(
            answer.evidence(),
            Evidence::Proven {
                hypotheses: used,
                reach
            }
        );
    }
}

/// An image for the presentation that counts what it is asked. Numbers from
/// 0x1000 on are addresses of four ranges, and every call but the one at
/// `NO_RESULT` has EAX for its result.
#[derive(Default)]
struct Counted {
    symbols: std::cell::Cell<u64>,
    results: std::cell::Cell<u64>,
}

const NO_RESULT: u32 = 0x1666;

impl Resolve for Counted {
    fn base(&self) -> u64 {
        BASE
    }

    fn symbol_work(&self) -> u64 {
        3
    }

    fn result_work(&self) -> u64 {
        5
    }

    fn symbol(&self, value: u32) -> Option<Symbol> {
        self.symbols.set(self.symbols.get() + 1);
        let kind = match value >> 12 {
            1 => SymbolKind::Code,
            2 => SymbolKind::Data,
            3 => SymbolKind::Import,
            4 => SymbolKind::Export,
            _ => return None,
        };
        Some(Symbol {
            va: Va(u64::from(value)),
            kind,
        })
    }

    fn result(&self, site: u32) -> Option<Gpr> {
        self.results.set(self.results.get() + 1);
        (site != NO_RESULT).then_some(EAX)
    }
}

fn shown(value: crate::dataflow::Value, ebp: crate::dataflow::Value) -> Value {
    let atoms = crate::dataflow::with_test_sets(|sets| points::atoms_of(value, sets));
    let count = atoms.iter().take_while(|atom| !atom.is_bot()).count();
    present(
        value,
        &atoms[..count],
        ebp,
        HypothesisSet::EMPTY,
        &Counted::default(),
    )
    .unwrap()
    .0
}

/// A number is an address only where the image classifies it, an address of
/// the frame takes the coordinate of EBP only under the hypotheses the
/// answer lists, and a load or a call names its site only when its value is
/// no frame address and the call has one result register.
#[test]
fn the_presentation_names_what_the_image_classifies_and_keeps_provenance_apart() {
    use crate::dataflow::{Hypothesis, Kind, OriginKind, Value as Flow};
    let none = HypothesisSet::EMPTY;
    let assumed = HypothesisSet::of(Hypothesis::AbiAssumed);
    let frame = Flow::entry(ESP, -4);
    let not_frame = Flow::constant(7);
    for (number, kind) in [
        (0x1010, Some(SymbolKind::Code)),
        (0x2010, Some(SymbolKind::Data)),
        (0x3010, Some(SymbolKind::Import)),
        (0x4010, Some(SymbolKind::Export)),
        (0x5010, None),
        (7, None),
    ] {
        let expected = match kind {
            Some(kind) => Value::Symbol(Symbol {
                va: Va(number.into()),
                kind,
            }),
            None => Value::Const(number),
        };
        assert_eq!(shown(Flow::constant(number), frame), expected);
    }
    // the frame coordinate
    let esp = |delta, hypotheses| Flow::new(Kind::Entry { reg: ESP, delta }, hypotheses);
    assert_eq!(
        shown(esp(-12, none), frame),
        Value::FrameAddr {
            frame: -8,
            entry: -12
        }
    );
    assert_eq!(
        shown(esp(-12, assumed), esp(-4, assumed)),
        Value::FrameAddr {
            frame: -8,
            entry: -12
        }
    );
    // EBP under a hypothesis that the value does not list
    assert_eq!(
        shown(esp(-12, none), esp(-4, assumed)),
        Value::Entry {
            reg: ESP,
            delta: -12
        }
    );
    assert_eq!(
        shown(esp(-12, none), not_frame),
        Value::Entry {
            reg: ESP,
            delta: -12
        }
    );
    // provenance
    let origin = |site, kind, frame| Flow::new(Kind::Origin { site, kind, frame }, none);
    let at = |site: u32| va(site);
    assert_eq!(
        shown(origin(0x1100, OriginKind::Load, false), frame),
        Value::LoadOf { site: at(0x1100) }
    );
    assert_eq!(
        shown(origin(0x1100, OriginKind::Load, true), frame),
        Value::Top(TopCause::Load {
            site: at(0x1100),
            frame: true
        })
    );
    assert_eq!(
        shown(origin(0x1105, OriginKind::CallResult, false), frame),
        Value::CallResult {
            site: at(0x1105),
            reg: EAX
        }
    );
    assert_eq!(
        shown(origin(0x1105, OriginKind::CallResult, true), frame),
        Value::Top(TopCause::CallResult {
            site: at(0x1105),
            frame: true
        })
    );
    assert_eq!(
        shown(origin(NO_RESULT, OriginKind::CallResult, false), frame),
        Value::Top(TopCause::CallResult {
            site: at(NO_RESULT),
            frame: false
        })
    );
    // sets, with every atom shown or none
    let set = |atoms: &[Flow]| {
        atoms
            .iter()
            .copied()
            .reduce(|one, two| one.join(two))
            .unwrap()
    };
    let shown_set = shown(
        set(&[
            Flow::constant(0x1010),
            Flow::constant(3),
            origin(0x1100, OriginKind::Load, false),
        ]),
        frame,
    );
    let Value::Set(atoms) = shown_set else {
        panic!("{shown_set:?}")
    };
    assert_eq!(atoms.as_slice().len(), 3);
    assert!(atoms.as_slice().contains(&Atom::Symbol {
        va: Va(0x1010),
        kind: SymbolKind::Code
    }));
    assert!(atoms.as_slice().contains(&Atom::Const(3)));
    assert!(
        atoms
            .as_slice()
            .contains(&Atom::LoadOf { site: at(0x1100) })
    );
    assert_eq!(
        shown(
            set(&[
                Flow::constant(3),
                origin(NO_RESULT, OriginKind::CallResult, false)
            ]),
            frame
        ),
        Value::Top(TopCause::NotFrame)
    );
    // more than four values are no set
    let five = set(&[1, 2, 3, 4, 5].map(Flow::constant));
    assert!(!matches!(shown(five, frame), Value::Set(_)), "{five:?}");
    // the bottom of the domain has no answer
    assert_eq!(
        present(Flow::BOT, &[], frame, none, &Counted::default()),
        None
    );
}

/// The presentation keeps every hypothesis of the value and those it is
/// given, names an address of the frame in the coordinate of EBP only when
/// the answer lists the hypotheses of EBP, means what the value means, and
/// asks the image at most once per atom for a number and once for a call,
/// the work it is paid for.
#[test]
fn the_presentation_keeps_every_hypothesis_and_is_paid_for_what_it_asks() {
    use crate::dataflow::{Kind, OriginKind, Value as Flow, sample, xorshift};
    let mut random = 0x4c2_0b5e_u64;
    let (mut frames, mut sets, mut entries) = (0, 0, 0);
    for _ in 0..20_000 {
        let mut value = sample::value(&mut random);
        if xorshift(&mut random).is_multiple_of(4) {
            for _ in 0..1 + xorshift(&mut random) % 4 {
                value = value.join(sample::value(&mut random));
            }
        }
        if xorshift(&mut random).is_multiple_of(4) {
            value = Flow::new(
                Kind::Entry {
                    reg: ESP,
                    delta: (xorshift(&mut random) % 32) as i32 * 4 - 64,
                },
                value.hypotheses(),
            );
        }
        let ebp = match xorshift(&mut random) % 3 {
            0 => sample::value(&mut random),
            _ => Flow::new(
                Kind::Entry {
                    reg: ESP,
                    delta: -4 * (xorshift(&mut random) % 4) as i32,
                },
                HypothesisSet::from_bits((xorshift(&mut random) >> 9) as u8 & 0x3f),
            ),
        };
        let extra = HypothesisSet::from_bits((xorshift(&mut random) >> 3) as u8 & 0x3f);
        let atoms = crate::dataflow::with_test_sets(|sets| points::atoms_of(value, sets));
        let count = atoms.iter().take_while(|atom| !atom.is_bot()).count();
        let counted = Counted::default();
        let Some((public, hypotheses)) = present(value, &atoms[..count], ebp, extra, &counted)
        else {
            assert!(value.is_bot());
            continue;
        };
        // the work it is paid for
        let asked = counted.symbols.get() * counted.symbol_work()
            + counted.results.get() * counted.result_work();
        assert!(
            asked < present_work(value, &atoms[..count], &counted),
            "{value:?} {asked}"
        );
        // no hypothesis vanishes
        assert_eq!(hypotheses, value.hypotheses().union(extra), "{value:?}");
        let answer = ValueAnswer::proven(public, hypotheses, HypothesisSet::EMPTY);
        let Evidence::Proven {
            hypotheses: kept, ..
        } = answer.evidence()
        else {
            unreachable!()
        };
        if public != Value::Top(TopCause::Any) {
            assert_eq!(kept, hypotheses);
        }
        // the meaning
        let rva = |site: Va| (site.0 - BASE) as u32;
        let kind = value.kind();
        match public {
            Value::FrameAddr { frame, entry } => {
                frames += 1;
                let Kind::Entry { reg: ESP, delta } = ebp.kind() else {
                    panic!("{ebp:?}")
                };
                assert!(ebp.hypotheses().is_subset(hypotheses));
                assert_eq!(
                    kind,
                    Kind::Entry {
                        reg: ESP,
                        delta: entry
                    }
                );
                assert_eq!(frame, entry.wrapping_sub(delta));
            }
            Value::Entry { reg, delta } => {
                entries += u32::from(reg == ESP);
                if let (true, Kind::Entry { reg: ESP, .. }) = (reg == ESP, ebp.kind()) {
                    assert!(!ebp.hypotheses().is_subset(hypotheses));
                }
                assert_eq!(kind, Kind::Entry { reg, delta });
            }
            Value::Const(c) => assert_eq!(kind, Kind::Const(c)),
            Value::Symbol(symbol) => assert_eq!(kind, Kind::Const(symbol.va.0 as u32)),
            Value::Arg { offset, delta } => assert_eq!(kind, Kind::Arg { offset, delta }),
            Value::Bits { mask, value } => assert_eq!(kind, Kind::Bits { mask, value }),
            Value::LoadOf { site } => assert_eq!(
                kind,
                Kind::Origin {
                    site: rva(site),
                    kind: OriginKind::Load,
                    frame: false
                }
            ),
            Value::CallResult { site, .. } => assert_eq!(
                kind,
                Kind::Origin {
                    site: rva(site),
                    kind: OriginKind::CallResult,
                    frame: false
                }
            ),
            Value::Set(shown) => {
                sets += 1;
                assert!(matches!(kind, Kind::Set(_)));
                assert_eq!(shown.as_slice().len(), count);
            }
            Value::Top(TopCause::Load { site, frame }) => assert_eq!(
                kind,
                Kind::Origin {
                    site: rva(site),
                    kind: OriginKind::Load,
                    frame
                }
            ),
            Value::Top(TopCause::CallResult { site, frame }) => assert_eq!(
                kind,
                Kind::Origin {
                    site: rva(site),
                    kind: OriginKind::CallResult,
                    frame
                }
            ),
            Value::Top(TopCause::NotFrame) => {
                assert!(matches!(kind, Kind::Top | Kind::Set(_)), "{kind:?}")
            }
            Value::Top(TopCause::Any) => {
                assert!(matches!(kind, Kind::Byte | Kind::TopF), "{kind:?}")
            }
        }
    }
    assert!(
        frames > 0 && sets > 0 && entries > 0,
        "{frames} {sets} {entries}"
    );
}

fn at(function: u32, point: Point, location: Location) -> ValueQuery {
    ValueQuery {
        function: va(function),
        point,
        location,
    }
}

/// The list of the positions that the queries read is paid, a unit per
/// query, per point and one more, before it is built, and a quota leaves it
/// empty. Queries without positions pay nothing.
#[test]
fn the_list_of_the_positions_is_paid_before_it_is_built() {
    let mut queries = vec![
        at(CALLER, Point::Before(va(0x1100)), Location::Reg(EAX)),
        at(CALLER, Point::Before(va(0x1100)), Location::Stack(0)),
        at(CALLER, Point::After(va(0x1100)), Location::Stack(-4)),
        at(CALLER, Point::After(va(0x1101)), Location::Reg(ESP)),
        at(CALLER, Point::Before(va(0x110b)), Location::Frame(4)),
        at(CALLER, Point::AfterCall(va(0x110b)), Location::Stack(4)),
    ];
    queries.sort();
    let mut vas: Vec<Va> = queries.iter().map(|query| query.point.va()).collect();
    vas.dedup();
    let positions = 4;
    let paid = want_work(queries.len(), vas.len());
    for limit in [None, Some(paid - 1)] {
        let mut parent = Budget::default();
        let limits = match limit {
            None => large(),
            Some(work) => CfgLimits {
                session_work: work,
                ..large()
            },
        };
        let mut cfg = CfgBudget::new(&mut parent, limits);
        let mut buffers = Buffers {
            vas: vas.clone(),
            ..Buffers::default()
        };
        let memory = cfg.parent_mut().remaining_memory();
        let wanted = want(&mut cfg, &queries, &mut buffers, positions);
        if limit.is_some() {
            assert!(wanted.is_err());
            assert!(buffers.wanted.is_empty() && buffers.first.is_empty());
            continue;
        }
        wanted.unwrap();
        assert_eq!(cfg.session_work(), paid);
        assert_eq!(buffers.first, [0, 2, 2, 4]);
        assert_eq!(
            buffers.wanted,
            [
                points::Wanted {
                    after: false,
                    position: Position::Stack(0)
                },
                points::Wanted {
                    after: true,
                    position: Position::Stack(-4)
                },
                points::Wanted {
                    after: false,
                    position: Position::Frame(4)
                },
                points::Wanted {
                    after: true,
                    position: Position::Stack(4)
                },
            ]
        );
        assert_eq!(buffers.reads, [Read::Absent; 4]);
        // the buffers grow with a charge of the parent
        let charged = memory - cfg.parent_mut().remaining_memory();
        let bytes = |capacity: usize, size: usize| (capacity * size) as u64;
        assert!(
            charged
                >= bytes(buffers.wanted.capacity(), size_of::<points::Wanted>())
                    + bytes(buffers.reads.capacity(), size_of::<Read>())
                    + bytes(buffers.first.capacity(), size_of::<u32>()),
            "{charged}"
        );
        // no positions, no list and no work
        let before = cfg.session_work();
        let registers: Vec<ValueQuery> = queries
            .iter()
            .copied()
            .filter(|query| matches!(query.location, Location::Reg(_)))
            .collect();
        want(&mut cfg, &registers, &mut buffers, 0).unwrap();
        assert_eq!(cfg.session_work(), before);
        assert!(buffers.wanted.is_empty());
    }
}

/// Each answer pays, before it is formed, one unit and per atom the
/// classification of a number by the image and the search of the result
/// register of a call, and a part of a register the bits of a set. A quota
/// there refuses the whole function, which the next query of it repeats.
#[test]
fn each_answer_pays_its_presentation_before_it_is_formed() {
    let data = image(false);
    let mut queries = vec![
        at(CALLER, Point::Before(va(0x1100)), Location::Reg(EAX)),
        at(CALLER, Point::Before(va(0x1100)), Location::Stack(0)),
        at(CALLER, Point::After(va(0x1100)), Location::Stack(-4)),
        at(
            CALLER,
            Point::After(va(0x1101)),
            Location::SubReg {
                reg: EAX,
                width: Width::Byte,
                high: false,
            },
        ),
        at(CALLER, Point::AfterCall(va(0x1106)), Location::Reg(EAX)),
        at(CALLER, Point::AfterCall(va(0x1101)), Location::Reg(EAX)),
        at(CALLER, Point::Before(va(0x110b)), Location::Frame(0)),
        at(CALLER, Point::Before(va(0x110b)), Location::Stack(-4)),
    ];
    queries.sort();
    let mut parent = Budget::default();
    let indexed = indexed(&data, &mut parent);
    let mut cache = FlowCache::new();
    let mut cfg = CfgBudget::new(&mut parent, large());
    let calls = lease(&indexed, &mut cfg, CALLER).calls.len();
    let number = symbol_work(&indexed.view, &indexed.imports, &indexed.exports);
    let call = 1 + searched(calls);
    // what the presentation asks for one value or atom
    let asks = |value: &Value| match value {
        Value::Const(_) | Value::Symbol(_) => number,
        Value::CallResult { .. } | Value::Top(TopCause::CallResult { frame: false, .. }) => call,
        _ => 0,
    };
    let atom_asks = |atom: &Atom| match atom {
        Atom::Const(_) | Atom::Symbol { .. } => number,
        Atom::CallResult { .. } => call,
        _ => 0,
    };
    let mut session = ValueSession::new();
    let before = cfg.session_work();
    let answers = ask(&mut session, &indexed, &mut cache, &mut cfg, &queries);
    let total = cfg.session_work() - before;
    // the look at what the callee of the only call leaves
    let mut expected = 1;
    let mut proven = 0;
    for (query, answer) in queries.iter().zip(&answers) {
        let Some(value) = answer.assert() else {
            continue;
        };
        proven += 1;
        let asked = match value {
            Value::Set(atoms) => atoms.as_slice().iter().map(atom_asks).sum(),
            _ => asks(value),
        };
        let part = matches!(query.location, Location::SubReg { .. });
        expected += 1 + asked + if part { PART_WORK } else { 0 };
    }
    assert_eq!(proven, 6, "{answers:?}");
    assert_eq!(session.stats.answer_work, expected, "{answers:?}");
    let full = session.stats;
    let find = |location, point| {
        answers[queries
            .iter()
            .position(|query| query.location == location && query.point == point)
            .unwrap()]
    };
    assert_eq!(
        find(Location::Frame(0), Point::Before(va(0x110b))).evidence(),
        Evidence::NotAnalyzed(NotAnalyzed::NoFrame)
    );
    assert_eq!(
        find(Location::Reg(EAX), Point::AfterCall(va(0x1101))).evidence(),
        Evidence::NotAnalyzed(NotAnalyzed::NotCall)
    );
    assert_eq!(
        find(Location::Stack(-4), Point::After(va(0x1100))).assert(),
        Some(&Value::Entry { reg: EBX, delta: 0 })
    );
    // no instruction reads the return address, so it is no key of the flow
    assert_eq!(
        find(Location::Stack(0), Point::Before(va(0x1100))).assert(),
        Some(&Value::Top(TopCause::Any))
    );

    // a session that lacks the work of the last answer, after which a function with calls
    // has nothing to pay
    let mut parent = Budget::default();
    let indexed = self::indexed(&data, &mut parent);
    let within = |session_work| CfgLimits {
        session_work,
        ..large()
    };
    let (mut lacking, mut enough) = (0, total);
    while enough - lacking > 1 {
        let limit = lacking + (enough - lacking) / 2;
        if proven_in(&answers_within(&indexed, 1 << 40, within(limit), &queries)) == proven {
            enough = limit;
        } else {
            lacking = limit;
        }
    }
    assert_eq!(enough, total);
    let analysis = full.analysis_work;
    for limit in enough - full.answer_work..enough {
        let mut parent = Budget::default();
        let mut cfg = CfgBudget::new(&mut parent, within(limit));
        let mut session = ValueSession::new();
        answer_function(
            &mut session,
            &tables(&indexed),
            &mut FlowCache::new(),
            &mut cfg,
            &queries,
            &mut Buffers::default(),
            &mut Vec::new(),
            false,
        )
        .unwrap();
        assert_eq!(session.stats.refused_answers, 1, "{limit}");
        assert_eq!(session.stats.analysis_work, analysis, "{limit}");
    }
    let mut cache = FlowCache::new();
    let limits = within(lacking);
    let mut cfg = CfgBudget::new(&mut parent, limits);
    let mut session = ValueSession::new();
    let mut out = Vec::new();
    let mut buffers = Buffers::default();
    let refused = answer_function(
        &mut session,
        &tables(&indexed),
        &mut cache,
        &mut cfg,
        &queries,
        &mut buffers,
        &mut out,
        false,
    )
    .unwrap();
    let stop = Exhaustion::Cfg(crate::cfg::CfgResource::SessionWork);
    assert_eq!(refused, Some(stop));
    assert_eq!(session.stats.refused_answers, 1);
    assert_eq!(out.len(), queries.len());
    for (query, answer) in queries.iter().zip(&out) {
        assert_eq!(answer, &without(query, Evidence::Incomplete(stop)));
    }
    // the fixed point was paid, so its solution stays with the flow
    assert_eq!(session.stats.facts_kept, 1);
    assert!(cache.fact_bytes() > 0);
    // asked again, the function is refused with the same quota
    let mut again = Vec::new();
    answer_function(
        &mut session,
        &tables(&indexed),
        &mut cache,
        &mut cfg,
        &queries[..1],
        &mut buffers,
        &mut again,
        false,
    )
    .unwrap();
    assert_eq!(again, [ValueAnswer::without(Evidence::Incomplete(stop))]);
    assert_eq!(cfg.temp_bytes(), 0);
    assert!(cfg.accounting_consistent());
}

/// A position of the frame adds the hypotheses of EBP to those of its value,
/// a stack position and a register add none, and a part of a register reads
/// its bits with the hypotheses of the register.
#[test]
fn a_position_of_the_frame_rests_on_the_hypotheses_of_ebp() {
    use crate::dataflow::{EBP, Hypothesis, Kind, State, Value as Flow};
    let handler = HypothesisSet::of(Hypothesis::EbpHandler);
    let assumed = HypothesisSet::of(Hypothesis::AbiAssumed);
    let mut state = State::entry();
    state.regs[usize::from(EBP)] = Flow::new(
        Kind::Entry {
            reg: ESP,
            delta: -4,
        },
        handler,
    );
    state.regs[usize::from(EAX)] = Flow::new(Kind::Const(0x1234), assumed);
    let registers = crate::dataflow::with_test_sets(|sets| points::Registers::of(&state, sets));
    let seven = Flow::constant(7);
    let slot = Some(Read::Slot {
        value: seven,
        atoms: [Flow::BOT; crate::dataflow::SET_ATOMS],
    });
    let sets = crate::dataflow::Sets::default();
    let found = |location, read| found_at(location, read, &registers, &sets).unwrap();
    let frame = found(Location::Frame(-4), slot).unwrap();
    assert_eq!((frame.value, frame.extra), (seven, handler));
    let stack = found(Location::Stack(-8), slot).unwrap();
    assert_eq!((stack.value, stack.extra), (seven, HypothesisSet::EMPTY));
    assert_eq!(found(Location::Frame(-4), Some(Read::NoFrame)), None);
    let register = found(Location::Reg(EAX), None).unwrap();
    assert_eq!(
        (register.value, register.extra),
        (state.regs[0], HypothesisSet::EMPTY)
    );
    let high = Location::SubReg {
        reg: EAX,
        width: Width::Byte,
        high: true,
    };
    let part = found(high, None).unwrap();
    assert_eq!(part.value, Flow::new(Kind::Const(0x12), assumed));
    let word = Location::SubReg {
        reg: EAX,
        width: Width::Word,
        high: false,
    };
    assert_eq!(
        found(word, None).unwrap().value,
        Flow::new(Kind::Const(0x1234), assumed)
    );
    assert!(found_at(Location::Stack(0), Some(Read::Absent), &registers, &sets).is_err());
}

/// A PE32 image for the classification of numbers, with `imports`
/// imports of one module in consecutive slots, `exports` exports two bytes
/// apart in the code section, and `sections` sections, the code, the data
/// that holds the tables, and data sections after them. Returns the image
/// with the RVAs of the import slots, of the exports and of the sections.
fn classified_image(
    imports: u32,
    exports: u32,
    sections: u32,
) -> (Vec<u8>, Vec<u32>, Vec<u32>, Vec<u32>) {
    use locate_images::{put16, put32};
    const HEADERS: u32 = 0x1000;
    const TEXT: u32 = 0x1000;
    const TEXT_SIZE: u32 = 0x1000;
    const DATA: u32 = 0x2000;
    const DATA_SIZE: u32 = 0x10000;
    const EXTRA_SIZE: u32 = 0x200;
    const OPTIONAL: usize = 0x98;
    assert!(sections >= 2 && 2 * exports <= TEXT_SIZE);
    let extra = |at: u32| DATA + DATA_SIZE + 0x1000 * at;
    let image_size = extra(sections - 2);
    let file = (HEADERS + TEXT_SIZE + DATA_SIZE + EXTRA_SIZE * (sections - 2)) as usize;
    let mut data = vec![0u8; file];
    data[..2].copy_from_slice(b"MZ");
    put32(&mut data, 0x3c, 0x80);
    data[0x80..0x84].copy_from_slice(b"PE\0\0");
    put16(&mut data, 0x84, 0x14c);
    put16(&mut data, 0x86, sections as u16);
    let table = OPTIONAL + 96 + 16 * 8;
    put16(&mut data, 0x94, (table - OPTIONAL) as u16);
    put16(&mut data, 0x96, 0x2102);
    put16(&mut data, OPTIONAL, 0x10b);
    put32(&mut data, OPTIONAL + 28, BASE as u32);
    put32(&mut data, OPTIONAL + 32, 0x1000);
    put32(&mut data, OPTIONAL + 36, 0x200);
    put32(&mut data, OPTIONAL + 56, image_size);
    put32(&mut data, OPTIONAL + 60, HEADERS);
    put32(&mut data, OPTIONAL + 92, 16);
    let mut section = |index: u32, name: &[u8], rva: u32, size: u32, raw: u32, flags: u32| {
        let header = table + 40 * index as usize;
        data[header..header + name.len()].copy_from_slice(name);
        put32(&mut data, header + 8, size);
        put32(&mut data, header + 12, rva);
        put32(&mut data, header + 16, size);
        put32(&mut data, header + 20, raw);
        put32(&mut data, header + 36, flags);
    };
    section(0, b".text", TEXT, TEXT_SIZE, HEADERS, 0x6000_0020);
    section(
        1,
        b".data",
        DATA,
        DATA_SIZE,
        HEADERS + TEXT_SIZE,
        0xc000_0040,
    );
    let mut starts = vec![TEXT, DATA];
    for at in 0..sections - 2 {
        let raw = HEADERS + TEXT_SIZE + DATA_SIZE + EXTRA_SIZE * at;
        section(at + 2, b".more", extra(at), EXTRA_SIZE, raw, 0x4000_0040);
        starts.push(extra(at));
    }
    let at = |rva: u32| (HEADERS + TEXT_SIZE + rva - DATA) as usize;

    // The exports, after a directory at the start of the data.
    let export = DATA;
    let addresses: Vec<u32> = (0..exports).map(|index| TEXT + 2 * index).collect();
    put32(&mut data, OPTIONAL + 96, export);
    put32(&mut data, OPTIONAL + 100, 0x28);
    let eat = export + 0x40;
    let names = eat + 4 * exports;
    let ordinals = names + 4 * exports;
    let mut strings = ordinals + 2 * exports;
    put32(&mut data, at(export) + 16, 1);
    put32(&mut data, at(export) + 20, exports);
    put32(&mut data, at(export) + 24, exports);
    put32(&mut data, at(export) + 28, eat);
    put32(&mut data, at(export) + 32, names);
    put32(&mut data, at(export) + 36, ordinals);
    for (index, &rva) in addresses.iter().enumerate() {
        // Names in the order of the index, so already sorted.
        let name = format!("E{index:05}");
        put32(&mut data, at(eat + 4 * index as u32), rva);
        put32(&mut data, at(names + 4 * index as u32), strings);
        put16(&mut data, at(ordinals + 2 * index as u32), index as u16);
        let offset = at(strings);
        data[offset..offset + name.len()].copy_from_slice(name.as_bytes());
        strings += name.len() as u32 + 1;
    }

    // The imports, one module, after the exports.
    let import = (strings + 0xf) & !0xf;
    let lookup = import + 0x40;
    let slots = lookup + 4 * (imports + 1);
    let module = slots + 4 * (imports + 1);
    let mut hints = module + 0x10;
    put32(&mut data, OPTIONAL + 104, import);
    put32(&mut data, OPTIONAL + 108, 40);
    put32(&mut data, at(import), lookup);
    put32(&mut data, at(import + 12), module);
    put32(&mut data, at(import + 16), slots);
    let offset = at(module);
    data[offset..offset + 10].copy_from_slice(b"SYNTH.dll\0");
    let mut slot_rvas = Vec::new();
    for index in 0..imports {
        let name = format!("F{index:05}");
        put32(&mut data, at(lookup + 4 * index), hints);
        put32(&mut data, at(slots + 4 * index), hints);
        let offset = at(hints + 2);
        data[offset..offset + name.len()].copy_from_slice(name.as_bytes());
        hints += (2 + name.len() as u32 + 1 + 1) & !1;
        slot_rvas.push(slots + 4 * index);
    }
    assert!(hints < DATA + DATA_SIZE);
    (data, slot_rvas, addresses, starts)
}

/// The search for an import of one module reads every import of it, and pays for its looks.
#[test]
fn the_search_for_an_import_reaches_every_import_of_its_module() {
    for imports in [1, 2, 200] {
        let (data, ..) = classified_image(imports, 1, 2);
        let mut parent = Budget::default();
        let view = PeView::parse(&data, &mut parent).unwrap();
        let table = ImportTable::parse(&view, &mut parent).unwrap();
        for index in 0..=imports {
            let name = format!("F{index:05}");
            for (module, given) in [("synth.DLL", true), ("SYNTH.dl", false)] {
                let mut budget = Budget::default();
                crate::LOOKED.with(|looked| looked.set(0));
                let found = table
                    .imports_name(module.as_bytes(), name.as_bytes(), &mut budget)
                    .unwrap();
                assert_eq!(found, given && index < imports, "{module} {name}");
                assert!(crate::LOOKED.with(std::cell::Cell::get) <= budget.used().work);
            }
        }
    }
}

/// The classification of a number pays, before it runs, for every
/// comparison and look that the searches of the tables make, counted where
/// they make them. Each image has one table large enough that its search
/// costs more than the rest of the charge, so that each term of the charge
/// is needed.
#[test]
fn the_classification_of_a_number_pays_for_each_search() {
    let mut most = 0;
    for (imports, exports, sections) in [(1, 1, 2), (256, 1, 2), (1, 2048, 2), (1, 1, 64)] {
        let (data, slots, addresses, starts) = classified_image(imports, exports, sections);
        let mut parent = Budget::default();
        let view = PeView::parse(&data, &mut parent).unwrap();
        let exports_table = ExportTable::parse(&view, &mut parent).unwrap();
        let imports_table = ImportTable::parse(&view, &mut parent).unwrap();
        assert_eq!(imports_table.slot_records(), imports as usize);
        assert_eq!(exports_table.address_records(), exports as usize);
        assert_eq!(view.sections().len(), sections as usize);
        let paid = symbol_work(&view, &imports_table, &exports_table);
        let base = BASE as u32;
        let mut numbers = vec![
            (base + 0x10, None),
            (base + view.image_size(), None),
            (7, None),
            // The last byte of the code, odd and so no export.
            (base + 0x1fff, Some(SymbolKind::Code)),
        ];
        numbers.extend(
            slots
                .iter()
                .map(|&rva| (base + rva, Some(SymbolKind::Import))),
        );
        numbers.extend(
            addresses
                .iter()
                .map(|&rva| (base + rva, Some(SymbolKind::Export))),
        );
        numbers.extend(
            starts[1..]
                .iter()
                .map(|&rva| (base + rva + 0x100, Some(SymbolKind::Data))),
        );
        let mut worst = 0;
        for (number, kind) in numbers {
            crate::LOOKED.with(|looked| looked.set(0));
            let found = classify(&view, &imports_table, &exports_table, number);
            let looked = crate::LOOKED.with(std::cell::Cell::get);
            assert_eq!(found.map(|symbol| symbol.kind), kind, "{number:#x}");
            assert!(looked <= paid, "{number:#x} looked {looked} > {paid}");
            worst = worst.max(looked);
        }
        most = most.max(worst);
    }
    assert!(most > 0);
}

/// An answer keeps the size it had with registers alone, since the answers
/// of a query are held, and charged, in the memory of the parent.
#[test]
fn an_answer_keeps_the_size_of_the_answers_of_registers() {
    assert_eq!(size_of::<Atom>(), 16);
    assert_eq!(size_of::<Value>(), 72);
    assert_eq!(size_of::<ValueAnswer>(), 80);
}

/// That no execution reaches a point rests on what the analysis supposes, and an answer without a
/// value has nowhere to say it. The other reasons are those of the bytes and of the query.
#[test]
fn a_point_that_a_supposition_leaves_unreached_keeps_the_doubt() {
    let frame = ProgramSet::of(Supposition::ConstructorFrame);
    let unreached = NotAnalyzed::Unreached;
    assert_eq!(settled(unreached, ProgramSet::EMPTY), Ok(unreached));
    assert_eq!(settled(unreached, frame), Err(DegradeCause::FrameOrphans));
    for cause in [NotAnalyzed::NotInFlow, NotAnalyzed::NoFrame] {
        assert_eq!(settled(cause, frame), Ok(cause));
    }
}

/// A list has the reason of each point without definitions as the query of definitions gives it,
/// the doubt of the flow of a constructor among them.
#[test]
fn a_list_keeps_why_a_point_of_a_constructor_has_no_definitions() {
    let (doubt, why) = (DegradeCause::FrameOrphans, NotAnalyzed::Unreached);
    let quota = Exhaustion::Cfg(CfgResource::Dataflow);
    for (evidence, refusal) in [
        (DefEvidence::Degraded(doubt), Refusal::Degraded(doubt)),
        (DefEvidence::Incomplete(quota), Refusal::Incomplete(quota)),
        (DefEvidence::NotAnalyzed(why), Refusal::NotAnalyzed(why)),
    ] {
        let answer = DefinitionAnswer::without(evidence);
        assert_eq!(answer.listed(), Err(refusal));
    }
}

/// How many of `answers` are proven.
fn proven_in(answers: &[ValueAnswer]) -> usize {
    answers
        .iter()
        .filter(|answer| answer.assert().is_some())
        .count()
}

/// The answers of `queries`, sorted, to a new session over `indexed` with a parent of
/// `parent_work` and the session limits `limits`, one function at a time as a query asks them.
fn answers_within(
    indexed: &Indexed<'_>,
    parent_work: u64,
    limits: CfgLimits,
    queries: &[ValueQuery],
) -> Vec<ValueAnswer> {
    let mut parent = Budget::new(crate::Limits {
        work: parent_work,
        ..crate::Limits::default()
    });
    let mut cache = FlowCache::new();
    let mut cfg = CfgBudget::new(&mut parent, limits);
    let mut session = ValueSession::new();
    let mut buffers = Buffers::default();
    let mut out = Vec::new();
    let mut stopped = false;
    for group in queries.chunk_by(|a, b| a.function == b.function) {
        stopped |= answer_function(
            &mut session,
            &tables(indexed),
            &mut cache,
            &mut cfg,
            group,
            &mut buffers,
            &mut out,
            stopped,
        )
        .unwrap()
        .is_some();
    }
    assert_eq!(cfg.temp_bytes(), 0);
    out
}

/// Every limit of the work of the parent, of the session and of the decoding, one by one from
/// nothing to more than enough. An answer that one limit gives to a function asked alone, or
/// first, stands with every larger one, since the proof of the registers that the body keeps,
/// which only later callers read, is paid after the answers. A function asked after another
/// loses its answers only to the work of one before it that the smaller limit refused.
#[test]
fn a_larger_limit_never_takes_an_answer_back() {
    let data = image(true);
    let mut parent = Budget::default();
    let indexed = indexed(&data, &mut parent);
    let caller: Vec<ValueQuery> = vec![
        reg(CALLER, Point::Before(va(0x1106)), EAX),
        reg(CALLER, Point::Before(va(0x1106)), EBX),
        reg(CALLER, Point::AfterCall(va(0x1106)), EBX),
        reg(CALLER, Point::Before(va(0x1136)), EBX),
    ];
    let mut all = caller.clone();
    all.push(reg(LEAF, Point::Before(va(LEAF + 7)), EBX));
    type Limited = (&'static str, fn(u64) -> (u64, CfgLimits));
    let quotas: [Limited; 3] = [
        ("parent", |work| (work, large())),
        ("session", |session_work| {
            (
                u64::MAX,
                CfgLimits {
                    session_work,
                    ..large()
                },
            )
        }),
        ("redecode", |redecode_work| {
            (
                u64::MAX,
                CfgLimits {
                    redecode_work,
                    ..large()
                },
            )
        }),
    ];
    for queries in [&caller, &all] {
        for (quota, limits) in quotas {
            let run = |limit: u64| {
                let (parent_work, limits) = limits(limit);
                answers_within(&indexed, parent_work, limits, queries)
            };
            let full = run(1 << 40);
            assert_eq!(proven_in(&full), queries.len(), "{full:?}");
            let mut last = run(0);
            assert_eq!(proven_in(&last), 0, "{quota}");
            let (mut enough, mut limit) = (None, 0);
            while enough.is_none_or(|enough| limit < 2 * enough) {
                limit += 1;
                let now = run(limit);
                let first = proven_in(&last[..caller.len()]) == caller.len();
                for (at, (before, now)) in last.iter().zip(&now).enumerate() {
                    assert!(
                        before.assert().is_none() || before == now || at >= caller.len() && !first,
                        "{quota} {limit}, answer {at} goes from {before:?} to {now:?}"
                    );
                }
                if now == full && enough.is_none() {
                    enough = Some(limit);
                }
                last = now;
            }
            assert_eq!(last, full, "{quota}");
        }
    }
}

/// The entries that the loads of the frame read are paid for before they are kept, however many
/// blocks have one.
fn what_the_list_of_the_frame_pays(links: usize) -> u64 {
    const PLAIN: u32 = 0x1100;
    const FRAME: u32 = 0x1e00;
    const LOADS: usize = 40;
    const ENTER: [u8; 4] = [0x55, 0x89, 0xe5, 0x51];
    // `test edx, edx; je NEXT; the loads; NEXT: mov eax, [eax]`
    const LINK: usize = 6 + 3 * LOADS;
    let mut pe = Pe::new();
    // mov eax, [ebx]; nop, or mov eax, [ebp-4], which holds the ECX of the entry
    for (function, name, load) in [
        (PLAIN, "@Unit@Plain$qqrv", [0x8b, 0x03, 0x90]),
        (FRAME, "@Unit@Frame$qqrv", [0x8b, 0x45, 0xfc]),
    ] {
        pe.export(name, function);
        let test = [0x85, 0xd2, 0x74, 3 * LOADS as u8];
        let link = [&test[..], &load.repeat(LOADS), &[0x8b, 0]].concat();
        // The ceilings grow with the instructions, and these add nothing else.
        let code = [&ENTER[..], &link.repeat(links), &[0x90; 400], &[0xc9, 0xc3]].concat();
        pe.code(function, &code);
    }
    let data = pe.build();
    let mut parent = Budget::default();
    let indexed = indexed(&data, &mut parent);
    let mut cache = FlowCache::new();
    let mut cfg = CfgBudget::new(&mut parent, large());
    let mut session = ValueSession::new();
    let mut held = |function, buffers: &mut TraceBuffers| {
        let end = function + (ENTER.len() + LINK * links) as u32;
        let query = DefinitionQuery {
            function: va(function),
            point: Point::Before(va(end)),
            reg: EAX,
        };
        let before = cfg.parent_mut().used().memory_bytes;
        let list = trace_function(
            &mut session,
            &tables(&indexed),
            &mut cache,
            &mut cfg,
            &[query],
            &mut |_, _| Ok(false),
            None,
            buffers,
        );
        assert!(matches!(list, Ok(Ok(()))), "{list:?}");
        let paid = cfg.parent_mut().used().memory_bytes - before;
        let origins = buffers.trace.origins().iter();
        let held = origins.filter(|(_, origin)| matches!(origin, Origin::Held { .. }));
        (held.count(), paid)
    };
    // The first list pays for the flow, its solution and the most that the session has at once.
    assert_eq!(held(FRAME, &mut TraceBuffers::new()).0, links);
    // Then lists as long, without loads of the frame, leave only their buffer to grow. They are
    // two because one list and the next one exchange buffers.
    let mut buffers = TraceBuffers::new();
    for _ in 0..2 {
        assert_eq!(held(PLAIN, &mut buffers).0, 0);
    }
    let (found, paid) = held(FRAME, &mut buffers);
    assert_eq!(found, links);
    // Each one has the instruction, the register and two sets of hypotheses.
    let least =
        links * LOADS * (size_of::<u32>() + size_of::<Gpr>() + 2 * size_of::<HypothesisSet>());
    assert!(paid >= least as u64, "{paid} {least}");
    // The same list again finds room for all of them, so what it pays less is
    // what their list paid.
    held(FRAME, &mut buffers);
    let (_, again) = held(FRAME, &mut buffers);
    paid - again
}

#[test]
fn the_loads_of_the_frame_of_many_blocks_are_paid_for() {
    // A list that doubles pays about twice as much for twice the loads, and one
    // that pays a new buffer at each block about four times.
    let (short, long) = (
        what_the_list_of_the_frame_pays(10),
        what_the_list_of_the_frame_pays(20),
    );
    assert!(long < 3 * short, "{short} {long}");
}
