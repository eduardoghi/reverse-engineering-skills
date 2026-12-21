//! The value queries with the internals of a session. The charges of an
//! analysis against counts made apart, and two images with the same RVAs in
//! one flow cache and one session. Names are synthetic.

use super::*;
use crate::abi::read_work;
use crate::cfg::CfgLimits;
use crate::dataflow::{EAX, EBX, ECX, ESP, Gpr};
use crate::x86::decode_bytes;
use crate::{Budget, ClassIndex, CodeIndex, ExportTable, ImportTable, PeView};

#[allow(clippy::duplicate_mod)]
#[path = "../../tests/support/locate_images.rs"]
mod locate_images;

use locate_images::{BASE, Pe};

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
/// every point, the reading of its body, the dataflow that proves the
/// registers it keeps and the replay of the steps up to the last point of
/// each block.
#[test]
fn an_analysis_charges_the_merge_the_body_and_the_replay_it_does() {
    let data = image(true);
    let instructions = caller_instructions();
    for points in [
        vec![0x1101u32],
        vec![0x1100, 0x110b, 0x1110],
        vec![0x1100, 0x1106, 0x1121, 0x1136, 0x1137],
    ] {
        let mut parent = Budget::default();
        let indexed = indexed(&data, &mut parent);
        let mut cache = FlowCache::new();
        let mut cfg = CfgBudget::new(&mut parent, large());
        let mut session = ValueSession::new();
        let flow = lease(&indexed, &mut cfg, CALLER);
        session
            .effects
            .prepare(
                &indexed.view,
                &indexed.index,
                &indexed.imports,
                &mut cache,
                &mut cfg,
                &flow.calls,
            )
            .unwrap();

        // the dataflow alone
        let before = cfg.stats();
        let alone = session
            .effects
            .analyse(&mut cfg, &indexed.view, &flow, OPTIONS)
            .unwrap();
        assert!(matches!(alone, DataflowResult::Exact(_)));
        drop(alone);
        let dataflow_alone = cfg.stats().dataflow_work - before.dataflow_work;

        // the proof of the registers that the body keeps, the only dataflow
        // work of reading a body
        let before = cfg.stats();
        crate::abi::read_body(&mut cfg, &indexed.view, &flow)
            .unwrap()
            .unwrap();
        let proof = cfg.stats().dataflow_work - before.dataflow_work;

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
        let steps = last.map_or(0, |last| last as u64 + 1);
        let merge = instructions.len() as u64 + vas.len() as u64;

        let mut buffers = Buffers {
            vas: vas.clone(),
            located: vec![Located::Absent; vas.len()],
            states: vec![None; vas.len()],
            scratch: Vec::with_capacity(vas.len()),
            ..Buffers::default()
        };
        let before = cfg.stats();
        let replayed = crate::dataflow::replayed();
        let analysed = analyse(&mut session, &indexed.view, &flow, &mut cfg, &mut buffers).unwrap();
        let positions = crate::dataflow::replayed() - replayed;
        let after = cfg.stats();
        assert!(analysed.is_ok());
        assert_eq!(session.effects.stats().bodies_kept, 1);
        assert_eq!(
            after.query_work - before.query_work,
            merge + read_work(&flow),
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
    // EBX, the caller that saves it) gives what a new reading gives
    let body = |session: &ValueSession| *session.effects.kept_body(LEAF).unwrap();
    assert_ne!(body(&session_a), body(&session_b));
    for (session, indexed) in [(&session_a, &a), (&session_b, &b)] {
        for rva in [LEAF, CALLER] {
            let flow = lease(indexed, &mut cfg, rva);
            let read = crate::abi::read_body(&mut cfg, &indexed.view, &flow)
                .unwrap()
                .unwrap();
            assert_eq!(*session.effects.kept_body(rva).unwrap(), read, "{rva:x}");
        }
    }
    assert!(!body(&session_b).kept.contains(crate::x86::Register::EBX));

    // a session of one image refuses the flows of the other
    let flow_b = lease(&b, &mut cfg, CALLER);
    assert!(matches!(
        session_a.effects.prepare(
            &b.view,
            &b.index,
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
        .prepare(&a.view, &a.index, &a.imports, &mut cache, &mut cfg, &[])
        .unwrap();
    assert!(!fresh.effects.keep_body(&b.view, &flow_b, facts, &mut cfg));
    let mut buffers = Buffers {
        vas: vec![va(CALLER)],
        located: vec![Located::Absent],
        states: vec![None],
        scratch: Vec::with_capacity(1),
        ..Buffers::default()
    };
    assert!(matches!(
        analyse(&mut fresh, &b.view, &flow_b, &mut cfg, &mut buffers),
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
