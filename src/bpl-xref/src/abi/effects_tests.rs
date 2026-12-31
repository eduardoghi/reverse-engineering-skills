//! H-EBP-HANDLER through the effect cache. The table row of `HandleFinally` holds bytes of
//! the corpus that the tests cannot carry, so a case with the evidence sets the table of the
//! prepared routine to the applied row, as the preparation does for those bytes.

use super::*;
use crate::cfg::CfgLimits;
use crate::dataflow::{DataflowResult, KeptAtReturns, VisitOrder};
use crate::{Budget, ClassIndex, ExportTable};

#[allow(clippy::duplicate_mod)]
#[path = "../../tests/support/exception_images.rs"]
mod exception_images;

use exception_images::{Code, Mode, Rtl, image};

const FRAME: u32 = 0x1200;
const HANDLER: u32 = 0x1226;

/// A function with a try/finally whose stub jumps to `HandleFinally`, and its finally body.
fn finally_image() -> (Vec<u8>, u32) {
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
    (image(&code, None), body)
}

/// EBP at the entry of the finally body, by the effects of a cache whose `HandleFinally`
/// routine has the applied row when `evidence`, and whether some value lists H-EBP-HANDLER.
fn finally_ebp(evidence: bool) -> (dataflow::Value, bool) {
    let (data, body) = finally_image();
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
    let flow = flows
        .get(
            &image,
            &index,
            &imports,
            start,
            FlowOptions::LOCATE,
            &mut cfg,
        )
        .unwrap();
    let stubs: Vec<u32> = EffectCache::finally_stubs(flow).collect();
    assert_eq!(stubs, [HANDLER]);
    let mut cache = EffectCache::new();
    let mut prepare = FlowCache::new();
    cache
        .prepare(
            &image,
            &index,
            &exports,
            &imports,
            &mut prepare,
            &mut cfg,
            &flow.calls,
        )
        .unwrap();
    assert!(cache.needs_stubs(&stubs));
    cache
        .prepare_handlers(
            &image,
            &index,
            &exports,
            &imports,
            &mut prepare,
            &mut cfg,
            &stubs,
        )
        .unwrap();
    assert!(!cache.needs_stubs(&stubs));
    assert_eq!(cache.handler_refusal(&stubs).unwrap(), None);
    let routine = exception_images::RTL_RVA + 0x40 * Rtl::HandleFinally as u32;
    assert_eq!(cache.stubs.get(&HANDLER), Some(&Some(routine)));
    // without its name the routine has no row
    assert!(matches!(
        cache.entries[&(0, routine)].table,
        TableInfo::NoRow
    ));
    if evidence {
        let row = rtl_table::row(HANDLE_FINALLY).expect("the row of HandleFinally");
        cache.entries.get_mut(&(0, routine)).unwrap().table = TableInfo::Applied(row);
    }
    let options = DataflowOptions {
        diagnostics: false,
        order: VisitOrder::ReversePostorder,
    };
    let DataflowResult::Exact(solution) = cache.analyse(&mut cfg, &image, flow, options).unwrap()
    else {
        panic!("an exact flow");
    };
    let at = flow.block_starts().binary_search(&body).unwrap();
    let ebp = solution.entry_view(at).unwrap().reg(EBP);
    (ebp, solution.hypotheses().contains(Hypothesis::EbpHandler))
}

#[test]
fn a_finally_body_has_the_saved_frame_pointer_only_with_the_row_of_its_routine() {
    let (ebp, listed) = finally_ebp(false);
    assert_eq!(ebp.kind(), dataflow::Kind::TopF);
    assert!(!listed);
    let (ebp, listed) = finally_ebp(true);
    assert_eq!(
        ebp.kind(),
        dataflow::Kind::Entry {
            reg: ESP,
            delta: -4
        }
    );
    assert!(ebp.hypotheses().contains(Hypothesis::EbpHandler));
    assert!(listed);
}

/// Another row applied at the routine of the stub is no evidence.
#[test]
fn another_row_at_the_routine_of_the_stub_is_no_evidence() {
    let frame = ExceptionFrame {
        open_rva: FRAME + 3,
        handler_rva: HANDLER,
        body_rva: 0,
        cont_rva: 0,
        terminal_rva: 0,
        region_start: 0,
        region_end: 0,
        entries_first: 0,
        parent: 0,
        entries_len: 0,
        kind: FrameKind::Finally,
        flags: 0,
    };
    let mut cache = EffectCache::new();
    cache.stubs.insert(HANDLER, Some(0x1c00));
    let mut effect = CallEffect::conservative(Target::Local(0x1c00));
    effect.table = TableInfo::Applied(rtl_table::ROWS.first().expect("a row"));
    cache.entries.insert((0, 0x1c00), effect);
    assert!(!cache.handler_evidence(&frame));
    effect.table = TableInfo::Applied(rtl_table::row(HANDLE_FINALLY).expect("the row"));
    cache.entries.insert((0, 0x1c00), effect);
    assert!(cache.handler_evidence(&frame));
    for kind in [FrameKind::Except, FrameKind::On] {
        assert!(!cache.handler_evidence(&ExceptionFrame { kind, ..frame }));
    }
    effect.table = TableInfo::Unverified(rtl_table::row(HANDLE_FINALLY).expect("the row"));
    cache.entries.insert((0, 0x1c00), effect);
    assert!(!cache.handler_evidence(&frame));
}

/// A cumulative quota that closes after the stub is read and before its routine is prepared
/// leaves the routine without an entry, and the finally bodies of the stub owe their frame
/// pointer to that quota. One that closes before the stub does the same.
#[test]
fn a_quota_between_the_stub_and_its_routine_is_the_refusal_of_the_handler() {
    let (data, _) = finally_image();
    let routine = exception_images::RTL_RVA + 0x40 * Rtl::HandleFinally as u32;
    let mut between = 0;
    let mut before = 0;
    for room in 0..4096u64 {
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
        let flow = flows
            .get(
                &image,
                &index,
                &imports,
                start,
                FlowOptions::LOCATE,
                &mut cfg,
            )
            .unwrap();
        let stubs: Vec<u32> = EffectCache::finally_stubs(flow).collect();
        let mut cache = EffectCache::new();
        let mut prepare = FlowCache::new();
        cache
            .prepare(
                &image,
                &index,
                &exports,
                &imports,
                &mut prepare,
                &mut cfg,
                &flow.calls,
            )
            .unwrap();
        // leave `room` bytes of the memory of the parent
        let left = cfg.parent_mut().remaining_memory();
        cfg.parent_mut().reserve(left - room).unwrap();
        cache
            .prepare_handlers(
                &image,
                &index,
                &exports,
                &imports,
                &mut prepare,
                &mut cfg,
                &stubs,
            )
            .unwrap();
        let refusal = cache.handler_refusal(&stubs).unwrap();
        match (
            cache.stubs.get(&HANDLER),
            cache.entries.contains_key(&(0, routine)),
        ) {
            (Some(Some(_)), true) => {
                assert_eq!(refusal, None);
                assert_eq!(cache.refused, None);
                break;
            }
            (Some(Some(_)), false) => {
                between += 1;
                assert!(cache.refused.is_some());
                assert_eq!(refusal, cache.refused);
            }
            (None, _) => {
                before += 1;
                assert!(cache.refused.is_some());
                assert_eq!(refusal, cache.refused);
            }
            other => panic!("{other:?}"),
        }
    }
    assert!(before > 0 && between > 0, "{before} {between}");
    // a stub without its routine and without a quota that explains it is an error
    let mut cache = EffectCache::new();
    cache.stubs.insert(HANDLER, Some(routine));
    assert!(cache.handler_refusal(&[HANDLER]).is_err());
}

/// A dataflow that reaches no return shows nothing of the stack or of a register, whatever the
/// returns that it does not reach would hold.
#[test]
fn a_proof_that_reaches_no_return_proves_nothing() {
    let (data, _) = finally_image();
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
        };
        let facts = crate::abi::with_proof(flow, facts, Some(found));
        assert_eq!((facts.stack, facts.kept.0.count_ones()), (stack, kept));
    }
}
