//! The hypothesis `EbpHandler` through the effect cache. The bytes that give a routine without a
//! name its evidence are of the RTL, so no test carries them. Here the routines have the names of
//! an import, or only the first bytes, and a case with the evidence of the bytes sets it.

use super::*;
use crate::cfg::CfgLimits;
use crate::dataflow::{Asks, DataflowResult, ECX, EDX, KeptAtReturns, Kind, StateView, VisitOrder};
use crate::{Budget, ClassIndex, ExportTable};

#[allow(clippy::duplicate_mod)]
#[path = "../../tests/support/exception_images.rs"]
mod exception_images;

use exception_images::{
    BASE, Code, IDATA_RVA, Mode, Rtl, Terminal, except, finally, image, nop, on_clauses,
};

const FRAME: u32 = 0x1200;
/// Where the exception frame starts, after `push ebp; mov ebp, esp`.
const OPEN: u32 = FRAME + 3;
const SAVED_EBP: Kind = Kind::Entry {
    reg: ESP,
    delta: -4,
};

/// A function of one exception frame of `kind`, its stub and the handlers of the frame.
fn framed(mode: Mode, kind: FrameKind) -> (Vec<u8>, u32, Vec<u32>) {
    framed_in(Code::new(mode), kind)
}

/// [`framed`] in an image that already has `code`.
fn framed_in(mut code: Code, kind: FrameKind) -> (Vec<u8>, u32, Vec<u32>) {
    code.at(FRAME, &[0x55, 0x8b, 0xec]);
    let (layout, handlers) = match kind {
        FrameKind::Finally => {
            let layout = finally(&mut code, OPEN, Terminal::Ret, nop);
            (layout, vec![layout.body])
        }
        FrameKind::On => on_clauses(&mut code, OPEN, &[(0x1f80, 1), (0, 1)]),
        FrameKind::Except | FrameKind::SafeCall => {
            let routine = if kind == FrameKind::Except {
                Rtl::HandleAnyException
            } else {
                Rtl::HandleAutoException
            };
            let layout = except(&mut code, OPEN, routine, nop, nop);
            (layout, vec![layout.body])
        }
    };
    code.at(layout.cont, &[0x5d, 0xc3]);
    (image(&code, None), layout.handler, handlers)
}

/// Runs `body` with the flow of the function at `FRAME` of `data`.
fn with_flow<T>(data: &[u8], body: impl FnOnce(&PeView<'_>, &Flow, &mut CfgBudget<'_>) -> T) -> T {
    let mut budget = Budget::default();
    let image = PeView::parse(data, &mut budget).unwrap();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let classes = ClassIndex::discover(&image, &mut budget).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    let session = CfgLimits::for_budget(&budget, u64::from(image.image_size()));
    let mut cfg = CfgBudget::new(&mut budget, session);
    let mut flows = FlowCache::new();
    let start = Va(image.image_base().0 + u64::from(FRAME));
    let options = FlowOptions::LOCATE;
    let flow = flows
        .get(&image, &index, &imports, start, options, &mut cfg)
        .unwrap();
    body(&image, flow, &mut cfg)
}

/// The state at each of `points`, starts of blocks of `flow`, by the effects of `cache`.
fn states(
    cache: &EffectCache,
    image: &PeView<'_>,
    flow: &Flow,
    cfg: &mut CfgBudget<'_>,
    points: &[u32],
) -> Vec<StateView> {
    let options = DataflowOptions {
        diagnostics: false,
        order: VisitOrder::ReversePostorder,
    };
    let result = cache.analyse(cfg, image, flow, options).unwrap();
    let DataflowResult::Exact(solution) = result else {
        panic!("{result:?}");
    };
    let starts = flow.block_starts();
    points
        .iter()
        .map(|point| starts.binary_search(point).unwrap())
        .map(|at| solution.entry_view(at).unwrap())
        .collect()
}

/// The answer of the reading is kept before the flow is asked, so a flow that a quota refuses
/// does not have the routine read again.
#[test]
fn a_routine_is_read_once_whatever_becomes_of_its_flow() {
    let mut code = Code::new(Mode::Name);
    // mov fs:[0], esp; ret
    code.at(FRAME, &[0x64, 0x89, 0x25, 0, 0, 0, 0, 0xc3]);
    let data = image(&code, None);
    let mut budget = Budget::default();
    let image = PeView::parse(&data, &mut budget).unwrap();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let classes = ClassIndex::discover(&image, &mut budget).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    let limits = CfgLimits {
        temp_live_bytes: 0,
        ..CfgLimits::for_budget(&budget, u64::from(image.image_size()))
    };
    let mut cfg = CfgBudget::new(&mut budget, limits);
    let mut flows = FlowCache::new();
    let mut cache = EffectCache::new();
    cache.callees.push(FRAME);
    let first = cache.calls_a_linker(&image, &index, &imports, &mut flows, &mut cfg);
    assert!(matches!(first, Ok(Err(_))), "{first:?}");
    let read = Link {
        read: Some(true),
        flow: None,
    };
    assert_eq!(cache.links.get(&FRAME), Some(&read));
    cache.walk.seen.clear();
    let again = cache.calls_a_linker(&image, &index, &imports, &mut flows, &mut cfg);
    assert!(matches!(again, Ok(Err(_))), "{again:?}");
    assert!(cache.walk.seen.is_empty());
}

/// Every handler of a frame receives the frame pointer that the frame saved, under its
/// hypothesis, when the routine has a name, or the measured bytes for the kind of the frame.
/// The first bytes of the routine alone are no evidence. Nothing else is known there.
#[test]
fn a_handler_has_the_saved_frame_pointer_only_with_the_evidence_of_its_routine() {
    use FrameKind::{Except, Finally, On, SafeCall};
    let kinds = [Finally, Except, On, SafeCall];
    let conservative = [None, Some(None)];
    let measured = kinds.map(|kind| Some(Some(kind)));
    for kind in kinds {
        for mode in [Mode::Name, Mode::Signature] {
            let named = mode == Mode::Name;
            let (data, stub, handlers) = framed(mode, kind);
            with_flow(&data, |image, flow, cfg| {
                let stubs: Vec<_> = EffectCache::handler_stubs(flow).collect();
                let expected = [(stub, kind)];
                assert_eq!(stubs, &expected[usize::from(named)..]);
                let mut cache = EffectCache::new();
                assert_eq!(cache.needs_stubs(&stubs), !named);
                cache.prepare_handlers(image, cfg, &stubs).unwrap();
                assert!(!cache.needs_stubs(&stubs));
                assert_eq!(cache.handler_refusal(&stubs).unwrap(), None);
                let prepared = if named { None } else { Some(None) };
                assert_eq!(cache.stubs.get(&stub).copied(), prepared);
                for set in conservative.into_iter().chain(measured) {
                    cache.stubs.clear();
                    cache.stubs.extend(set.map(|set| (stub, set)));
                    let evidence = named || set == Some(Some(kind));
                    for view in states(&cache, image, flow, cfg, &handlers) {
                        let ebp = view.reg(EBP);
                        let hypothesis = HypothesisSet::of(Hypothesis::EbpHandler);
                        if evidence {
                            assert_eq!(ebp.kind(), SAVED_EBP, "{kind:?} {set:?}");
                            assert_eq!(ebp.hypotheses(), hypothesis);
                        } else {
                            assert_eq!(ebp.kind(), Kind::TopF, "{kind:?} {set:?}");
                        }
                        for register in (0..8).filter(|&register| register != EBP) {
                            assert_eq!(view.reg(register).kind(), Kind::TopF);
                        }
                        assert!(view.state().escaped());
                    }
                }
            });
        }
    }
}

/// A local that only the handler uses is no position, so what the code before it knows does not
/// depend on the evidence.
#[test]
fn an_access_under_the_frame_pointer_of_a_handler_names_no_position() {
    let mut code = Code::new(Mode::Signature);
    let pc = code.at(FRAME, &[0x55, 0x8b, 0xec, 0x83, 0xc4, 0xf8]);
    let body = |code: &mut Code, pc| code.at(pc, &[0x89, 0x45, 0xf8]);
    let layout = except(&mut code, pc, Rtl::HandleAnyException, nop, body);
    code.at(layout.cont, &[0x5d, 0xc3]);
    with_flow(&image(&code, None), |image, flow, cfg| {
        let stubs: Vec<_> = EffectCache::handler_stubs(flow).collect();
        let mut cache = EffectCache::new();
        cache.prepare_handlers(image, cfg, &stubs).unwrap();
        let options = DataflowOptions {
            diagnostics: false,
            order: VisitOrder::ReversePostorder,
        };
        let keys = [None, Some(FrameKind::Except)].map(|set| {
            cache.stubs.insert(layout.handler, set);
            let result = cache.analyse(cfg, image, flow, options).unwrap();
            let solution = result.facts().unwrap();
            let handler = Hypothesis::EbpHandler;
            assert_eq!(solution.hypotheses().contains(handler), set.is_some());
            solution.keys().to_vec()
        });
        assert_eq!(keys[0], keys[1]);
        assert!(!keys[1].contains(&-12) && !keys[1].is_empty());
    });
}

/// What a handler calculates with its frame pointer rests on the hypothesis too, and so does
/// what it reads through it. ESP is unknown there, so no position holds a value, neither the
/// one that the function wrote before nor the one that the handler writes.
#[test]
fn the_addresses_and_the_positions_of_a_handler_rest_on_its_hypothesis() {
    let mut code = Code::new(Mode::Name);
    // push ebp; mov ebp, esp; add esp, -8; mov dword [ebp-4], 7
    let prologue = [
        0x55, 0x8b, 0xec, 0x83, 0xc4, 0xf8, 0xc7, 0x45, 0xfc, 7, 0, 0, 0,
    ];
    let pc = code.at(FRAME, &prologue);
    // mov eax, [ebp-4]; mov dword [ebp-4], 5; mov ecx, [ebp-4]; lea edx, [ebp-4]; nop
    let read = [0x8b, 0x45, 0xfc, 0xc7, 0x45, 0xfc, 5, 0, 0, 0];
    let body = |code: &mut Code, pc| {
        let pc = code.at(pc, &read);
        code.at(pc, &[0x8b, 0x4d, 0xfc, 0x8d, 0x55, 0xfc, 0x90])
    };
    let layout = except(&mut code, pc, Rtl::HandleAnyException, nop, body);
    code.at(layout.cont, &[0x8b, 0xe5, 0x5d, 0xc3]);
    with_flow(&image(&code, None), |image, flow, cfg| {
        let options = DataflowOptions {
            diagnostics: false,
            order: VisitOrder::ReversePostorder,
        };
        let mut cache = EffectCache::new();
        cache.prepare_handlers(image, cfg, &[]).unwrap();
        let result = cache.analyse(cfg, image, flow, options).unwrap();
        let at = image.rva_to_va(Rva(layout.body + 16)).unwrap();
        let facts = result.facts().unwrap();
        let view = facts.state_before(cfg, image, flow, at).unwrap();
        assert_eq!(view.kind(EAX), Kind::TopF);
        assert_eq!(view.kind(ECX), Kind::TopF);
        let address = Kind::Entry {
            reg: ESP,
            delta: -8,
        };
        assert_eq!(view.kind(EDX), address);
        for register in [EAX, ECX, EDX] {
            let hypotheses = view.reg(register).hypotheses();
            assert!(hypotheses.contains(Hypothesis::EbpHandler), "{register}");
        }
    });
}

/// Two frames of one except body. Its EBP is the one that both saved, and is unknown when they
/// saved different ones.
#[test]
fn a_handler_of_two_frames_has_the_frame_pointer_that_both_saved() {
    for (between, agree) in [([0x90; 3], true), ([0x83, 0xc5, 0x04], false)] {
        let mut code = Code::new(Mode::Name);
        let pc = code.at(FRAME, &[0x55, 0x8b, 0xec]);
        let first = pc;
        let pc = code.open(first);
        let pc = code.close(pc);
        // `add ebp, 4`, or nothing
        let second = code.at(pc, &between);
        let pc = code.open(second);
        let jump = code.close(pc);
        let handler = jump + 5;
        code.stub(handler, Rtl::HandleAnyException);
        let end = code.call_rtl(handler + 5, Rtl::DoneExcept);
        code.jmp(jump, end);
        code.at(end, &[0x5d, 0xc3]);
        for open in [first, second] {
            code.set_handler(open, handler);
        }
        with_flow(&image(&code, None), |image, flow, cfg| {
            assert_eq!(flow.exception_frames.len(), 2);
            let mut cache = EffectCache::new();
            cache.prepare_handlers(image, cfg, &[]).unwrap();
            let ebp = states(&cache, image, flow, cfg, &[handler + 5])[0].reg(EBP);
            assert_eq!(ebp.kind() == SAVED_EBP, agree, "{ebp:?}");
        });
    }
}

/// A cumulative quota that closes before a stub or its routine is read leaves the stub without
/// an entry, and the handlers of the frame owe their frame pointer to that quota.
#[test]
fn a_quota_before_the_bytes_of_a_routine_is_the_refusal_of_the_handler() {
    // The five bytes of the stub, and those of the routine of each kind read and hashed.
    let mut rooms = Vec::new();
    for (kind, span) in [
        (FrameKind::Finally, 92),
        (FrameKind::Except, 260),
        (FrameKind::On, 352),
        (FrameKind::SafeCall, 188),
    ] {
        let whole = 5 + 2 * span;
        rooms.extend((0..=whole).step_by(23).map(|room| (kind, room, whole)));
        rooms.extend([4, 5, 4 + span, 5 + span, whole - 1, whole].map(|room| (kind, room, whole)));
    }
    for (kind, room, whole) in rooms {
        let (data, _, _) = framed(Mode::Signature, kind);
        with_flow(&data, |image, flow, cfg| {
            let stubs: Vec<_> = EffectCache::handler_stubs(flow).collect();
            let mut cache = EffectCache::new();
            let left = cfg.parent_mut().remaining_work();
            cfg.parent_mut().work(left - room).unwrap();
            cache.prepare_handlers(image, cfg, &stubs).unwrap();
            let refusal = cache.handler_refusal(&stubs).unwrap();
            assert_eq!(refusal.is_none(), room == whole, "{kind:?} {room}");
            assert_eq!(refusal, cache.refused);
            assert_eq!(cache.stubs.is_empty(), room < whole);
        });
    }
    let (data, _, _) = framed(Mode::Signature, FrameKind::Finally);
    with_flow(&data, |image, flow, cfg| {
        let stubs: Vec<_> = EffectCache::handler_stubs(flow).collect();
        let mut cache = EffectCache::new();
        let left = cfg.parent_mut().remaining_memory();
        cfg.parent_mut().reserve(left).unwrap();
        cache.prepare_handlers(image, cfg, &stubs).unwrap();
        assert!(cache.handler_refusal(&stubs).unwrap().is_some());
        // a stub without an entry and without a quota that explains it is an error
        assert!(EffectCache::new().handler_refusal(&stubs).is_err());
    });
}

/// A stub is read and charged once. Preparing it again takes nothing from the budget and adds no
/// bytes to the cache.
#[test]
fn a_stub_prepared_again_is_not_paid_again() {
    let (data, _, _) = framed(Mode::Signature, FrameKind::On);
    with_flow(&data, |image, flow, cfg| {
        let stubs: Vec<_> = EffectCache::handler_stubs(flow).collect();
        let mut cache = EffectCache::new();
        let before = cfg.parent_mut().remaining_work();
        cache.prepare_handlers(image, cfg, &stubs).unwrap();
        let parent = cfg.parent_mut();
        let left = (parent.remaining_work(), parent.remaining_memory());
        assert_eq!(before - left.0, 5 + 2 * 352);
        let bytes = cache.stats().bytes;
        cache.prepare_handlers(image, cfg, &stubs).unwrap();
        let parent = cfg.parent_mut();
        assert_eq!((parent.remaining_work(), parent.remaining_memory()), left);
        assert_eq!(cache.stats().bytes, bytes);
    });
}

/// A stub, or a routine, outside every section gives no evidence. It is an entry as any other,
/// and the cache counts the bytes that it reserves for each.
#[test]
fn a_stub_or_a_routine_outside_the_sections_gives_no_evidence() {
    const OUTSIDE: u32 = 0x9000;
    let mut code = Code::new(Mode::Signature);
    let away = 0x1300;
    code.jmp(away, OUTSIDE);
    let kind = FrameKind::Finally;
    let stubs = [(away, kind), (OUTSIDE, kind)];
    with_flow(&framed_in(code, kind).0, |image, _, cfg| {
        let mut cache = EffectCache::new();
        let before = cfg.parent_mut().remaining_memory();
        cache.prepare_handlers(image, cfg, &stubs).unwrap();
        assert_eq!(cache.handler_refusal(&stubs).unwrap(), None);
        assert_eq!(cache.stubs.get(&away), Some(&None));
        assert_eq!(cache.stubs.get(&OUTSIDE), Some(&None));
        let reserved = before - cfg.parent_mut().remaining_memory();
        assert!(reserved > 0);
        assert_eq!(cache.stats().bytes, reserved);
    });
}

/// The effects and the stubs are searched at the same price, that of the larger of the two.
#[test]
fn a_search_pays_for_the_stubs_when_they_are_more_than_the_effects() {
    let mut cache = EffectCache::new();
    for stub in 0..100 {
        cache.stubs.insert(stub, None);
        for more in [0, 1, 1000] {
            let most = cache.stubs.len() + more;
            assert_eq!(cache.search_work(more), crate::values::search_work(most));
        }
    }
}

/// A dataflow that reaches no return shows nothing of the stack or of a register, whatever the
/// returns that it does not reach would hold.
#[test]
fn a_proof_that_reaches_no_return_proves_nothing() {
    let (data, _, _) = framed(Mode::Name, FrameKind::Finally);
    let mut budget = Budget::default();
    let image = PeView::parse(&data, &mut budget).unwrap();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let classes = ClassIndex::discover(&image, &mut budget).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    let session = CfgLimits::for_budget(&budget, u64::from(image.image_size()));
    let mut cfg = CfgBudget::new(&mut budget, session);
    let mut flows = FlowCache::new();
    let start = Va(image.image_base().0 + u64::from(FRAME));
    let options = FlowOptions::LOCATE;
    let flow = flows
        .get(&image, &index, &imports, start, options, &mut cfg)
        .unwrap();
    let none = Some(HypothesisSet::EMPTY);
    for (reached, stack, kept) in [
        (0, ReturnStack::Assumed, 0),
        (1, ReturnStack::Proven, SAVED.len() as u32),
    ] {
        let facts = BodyFacts {
            returns: 1,
            pops: Some(0),
            stack_writes: StackWrites::Counted,
            ..BodyFacts::default()
        };
        let found = KeptAtReturns {
            reached,
            kept: [none; 4],
            stack: none,
            elsewhere: false,
            replaced: 0,
            left: crate::dataflow::Left::NOTHING,
            gives_eax: crate::dataflow::GivesBack::Unknown,
            switches: false,
        };
        let facts = crate::abi::with_proof(flow, facts, Some(found));
        assert_eq!((facts.stack, facts.kept.0.count_ones()), (stack, kept));
    }
}

/// A body whose frame is supposed private says so of its stack and of the registers that it keeps,
/// and so does what joins it with another.
#[test]
fn what_a_body_proves_says_that_its_frame_is_supposed_private() {
    let of = |source, private| Fields {
        stack: Sourced::new(StackDelta::CalleePops(4), source),
        private,
        ..Fields::CONSERVATIVE
    };
    let supposed = HypothesisSet::of(Hypothesis::PrivateFrame);
    let convention = HypothesisSet::of(Hypothesis::AbiBodyUnderAbi);
    for (source, alone) in [
        (EffectEvidence::BodyProven, HypothesisSet::EMPTY),
        (EffectEvidence::BodyUnderAbi, convention),
    ] {
        let (plain, private) = (of(source, false), of(source, true));
        assert_eq!(plain.summary().proof, HypothesisSet::EMPTY);
        assert_eq!(plain.summary().stack_hypotheses, alone);
        for fields in [private, private.join(&plain), plain.join(&private)] {
            let summary = fields.summary();
            assert_eq!(summary.proof, supposed);
            assert_eq!(summary.stack_hypotheses, alone.union(supposed));
        }
    }
    let assumed = of(EffectEvidence::AbiAssumed, true).summary();
    let abi = HypothesisSet::of(Hypothesis::AbiAssumed);
    assert_eq!(assumed.stack_hypotheses, abi);
}

/// Effects of callees that are read, which remove nothing, return and leave another EBX, with the
/// handlers of the frames given their EBP.
struct Read;

impl CallEffects for Read {
    fn effect(&self, _: &CallRef) -> CallSummary {
        let mut summary = CallSummary {
            stack: StackDelta::CalleePops(0),
            flow: CallFlow::Returns,
            ..ConservativeEffects::SUMMARY
        };
        summary.clobbers.0 |= 1 << EBX;
        summary
    }

    fn handler_ebp(&self, _: &Flow, _: &ExceptionFrame) -> bool {
        true
    }
}

/// What a body is proven to keep is the same by its own flow and by the program of an analysis that
/// knows more of what it calls.
#[test]
fn the_proof_of_a_body_is_the_same_by_a_program_of_other_effects() {
    const OTHER: u32 = 0x1300;
    const VARIABLE: [u8; 4] = (BASE + IDATA_RVA + 0x1c0).to_le_bytes();
    let guarded = |body: fn(&mut Code, u32) -> u32| {
        let mut code = Code::new(Mode::Name);
        code.at(FRAME, &[0x55, 0x8b, 0xec]);
        let layout = except(&mut code, OPEN, Rtl::HandleAnyException, body, nop);
        // mov esp, ebp; pop ebp; ret
        code.at(layout.cont, &[0x8b, 0xe5, 0x5d, 0xc3]);
        code
    };
    let plain = |body: fn(&mut Code, u32) -> u32| {
        let mut code = Code::new(Mode::Name);
        body(&mut code, FRAME);
        code
    };
    let cases = [
        // mov ebx, esp; call; mov [ebx+4], eax, which the convention puts over the handler
        (
            "a handler",
            guarded(|code, at| {
                let at = code.at(at, &[0x8b, 0xdc]);
                let at = code.rel32(at, 0xe8, OTHER);
                code.at(at, &[0x89, 0x43, 4])
            }),
            false,
        ),
        // call, and the handler comes back with the EBP that the RTL gives it
        (
            "an EBP that a handler receives",
            guarded(|code, at| code.rel32(at, 0xe8, OTHER)),
            true,
        ),
        // mov [esp+8], eax
        (
            "the EBP of a record",
            guarded(|code, at| code.at(at, &[0x89, 0x44, 0x24, 8])),
            true,
        ),
        // mov [variable], esp; mov eax, [variable]; sub eax, 4; call; ret
        (
            "an address below ESP",
            plain(|code, at| {
                let at = code.at(
                    at,
                    &[&[0x89, 0x25][..], &VARIABLE, &[0xa1], &VARIABLE].concat(),
                );
                let at = code.at(at, &[0x83, 0xe8, 4]);
                let at = code.rel32(at, 0xe8, OTHER);
                code.at(at, &[0xc3])
            }),
            true,
        ),
        // push ebp; mov ebp, esp; mov [ebp+8], eax; mov dword ptr [edx], 5; mov eax, [ebp+8]
        // test ecx, ecx; je over the next ones; call; push 1; lea edx, [esp]; call itself; jmp $
        // mov esp, ebp; pop ebp; ret
        (
            "an argument that it changes",
            plain(|code, at| {
                let at = code.at(at, &[0x55, 0x8b, 0xec, 0x89, 0x45, 8]);
                let at = code.at(at, &[0xc7, 2, 5, 0, 0, 0, 0x8b, 0x45, 8]);
                let at = code.at(at, &[0x85, 0xc9, 0x74, 17]);
                let at = code.rel32(at, 0xe8, OTHER);
                let at = code.at(at, &[0x6a, 1, 0x8d, 0x14, 0x24]);
                let at = code.rel32(at, 0xe8, FRAME);
                code.at(at, &[0xeb, 0xfe, 0x8b, 0xe5, 0x5d, 0xc3])
            }),
            true,
        ),
    ];
    for (name, mut code, proven) in cases {
        // ret
        code.at(OTHER, &[0xc3]);
        with_flow(&image(&code, None), |image, flow, cfg| {
            let asks = Asks {
                leaves: true,
                switches: true,
            };
            let own = dataflow::kept_at_returns(cfg, image, flow, asks);
            let own = own.unwrap().unwrap();
            assert_eq!(own.is_some(), proven, "{name}");
            let (result, found) = dataflow::analyse_with(
                cfg,
                image,
                flow,
                None,
                &Read,
                DataflowOptions::default(),
                &mut dataflow::Unobserved,
                |cfg, program, solution, _| {
                    dataflow::kept_in_program(cfg, flow, program, solution, asks)
                },
            )
            .unwrap();
            let found = found.unwrap_or_else(|| panic!("{name} {result:?}"));
            assert_eq!(found.unwrap(), own, "{name}");
        });
    }
}
