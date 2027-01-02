#![forbid(unsafe_code)]

//! Claims at and around the stubs of exception frames, over real flows.

use bpl_xref::analysis::{Analysis, BranchSite};
use bpl_xref::cfg::{CfgBudget, CfgLimits, CfgResource, FlowCache, FlowOptions, FlowStatus};
use bpl_xref::claim::{
    AddressClaim, Gap, Link, OwnerClaim, SiteClaim, SiteDoubt, SiteProof, StubCheck,
};
use bpl_xref::locate::{Coverage, Exhaustion, Strength};
use bpl_xref::{Budget, ClassIndex, CodeIndex, ExportTable, ImportTable, PeView, Va};

#[path = "support/exception_images.rs"]
mod exception_images;
use exception_images::*;

fn va(rva: u32) -> Va {
    Va(u64::from(BASE + rva))
}

/// Function with a try/finally.
const FRAME: u32 = 0x1200;
/// Where the stub of the frame starts.
const HANDLER: u32 = 0x1226;

/// A function at `FRAME` with a prologue and a try/finally whose protected
/// body is `protected`. The finally body is `mov al, 0xb8; nop`, then the
/// terminal `ret` and the stub, which jumps to `@HandleFinally` and back to
/// the finally body. From its second byte, the finally body decodes as
/// `mov eax, imm32` over the terminal and the stub start, and the bytes
/// after it run to the `pop ebp; ret` of the continuation.
fn frame(code: &mut Code, protected: &[u8]) {
    code.at(FRAME, &[0x55, 0x8b, 0xec]);
    let pc = code.open(FRAME + 3);
    let pc = code.at(pc, protected);
    let push = code.close(pc);
    let body = push + 5;
    let terminal = code.at(body, &[0xb0, 0xb8, 0x90]);
    assert_eq!(terminal + 1, HANDLER, "{terminal:#x}");
    code.at(terminal, &[0xc3]);
    code.stub(HANDLER, Rtl::HandleFinally);
    let cont = code.short(HANDLER + 5, 0xeb, body);
    code.push(push, cont);
    code.at(cont, &[0x5d, 0xc3]);
    code.set_handler(FRAME + 3, HANDLER);
}

/// The protected body of the frames, which pads them to put the stub at
/// `HANDLER`.
const PROTECTED: [u8; 4] = [0x90; 4];

/// `je` over `jmp eax`, a path that no flow can follow.
const OPEN: [u8; 4] = [0x74, 0x02, 0xff, 0xe0];

/// Where the reading of another start enters the finally body.
const INTO: u32 = HANDLER - 3;

/// Claims of `vas` as sites of a branch scan that read a jump to
/// `@HandleFinally` at each of them.
fn claims(data: &[u8], code: &Code, vas: &[Va]) -> Vec<AddressClaim> {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let target = handler_target(code);
    let sites: Vec<BranchSite> = vas
        .iter()
        .map(|&site| BranchSite { site, target })
        .collect();
    analysis.branch_claims(&sites).unwrap().claims
}

/// Status, frame orphans and traps of the flow of `start`.
fn flow_metrics(data: &[u8], start: Va) -> (FlowStatus, u16, u16) {
    let mut parent = Budget::default();
    let view = PeView::parse(data, &mut parent).unwrap();
    let exports = ExportTable::parse(&view, &mut parent).unwrap();
    let imports = ImportTable::parse(&view, &mut parent).unwrap();
    let classes = ClassIndex::discover(&view, &mut parent).unwrap();
    let index = CodeIndex::build(&view, &exports, &imports, &classes, &mut parent).unwrap();
    let limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    let flow = cache
        .get(
            &view,
            &index,
            &imports,
            start,
            FlowOptions::LOCATE,
            &mut budget,
        )
        .unwrap();
    (flow.status, flow.metrics.frame_orphans, flow.metrics.traps)
}

fn handler_target(code: &Code) -> Va {
    va(code.rtl(Rtl::HandleFinally))
}

#[test]
fn an_exact_frame_confirms_its_stub_start_and_holds_the_stub() {
    let mut code = Code::new(Mode::Signature);
    frame(&mut code, &PROTECTED);
    let data = image(&code, None);
    let [at_start, inside_jump, second] = claims(
        &data,
        &code,
        &[va(HANDLER), va(HANDLER + 1), va(HANDLER + 5)],
    )[..] else {
        unreachable!()
    };
    let target = handler_target(&code);
    assert_eq!(
        at_start.site,
        SiteClaim::Confirmed {
            len: 5,
            by: va(FRAME),
            proof: SiteProof::FrameStub {
                handler: va(HANDLER),
                target,
            },
            contested_by: None,
        },
        "{at_start:?}"
    );
    let link = Link::FrameStub {
        handler: va(HANDLER),
    };
    assert_eq!(at_start.owner.reached(), Some((va(FRAME), link)));
    // The stub belongs to the frame, but only its start is confirmed.
    for claim in [inside_jump, second] {
        assert_eq!(claim.owner.reached(), Some((va(FRAME), link)));
        assert_eq!(
            claim.site,
            SiteClaim::Unverified(SiteDoubt::Stub {
                handler: va(HANDLER),
                by: va(FRAME),
                check: StubCheck::NotStubStart,
            })
        );
    }
}

#[test]
fn a_branch_scan_checks_the_target_of_a_stub_start() {
    let mut code = Code::new(Mode::Signature);
    frame(&mut code, &PROTECTED);
    let data = image(&code, None);
    let target = handler_target(&code);
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let wrong = va(code.rtl(Rtl::HandleAnyException));
    let sites = [
        BranchSite {
            site: va(HANDLER),
            target,
        },
        BranchSite {
            site: va(HANDLER),
            target: wrong,
        },
    ];
    let claims = analysis.branch_claims(&sites).unwrap();
    assert!(
        claims.claims[0].site.is_confirmed(),
        "{:?}",
        claims.claims[0]
    );
    assert_eq!(
        claims.claims[1].site,
        SiteClaim::Unverified(SiteDoubt::Stub {
            handler: va(HANDLER),
            by: va(FRAME),
            check: StubCheck::TargetMismatch { target },
        })
    );
    assert_eq!(claims.attribution.sites.confirmed.frame_stub, 1);
    assert_eq!(claims.attribution.sites.confirmed.flow, 0);
    assert_eq!(claims.attribution.owners.exclusive.frame_stub, 2);
    assert_eq!(claims.attribution.sites.unverified, 1);
    // Without a target, the stub start is only associated with the frame.
    let plain = analysis.claims(&[va(HANDLER)]).unwrap();
    let link = Link::FrameStub {
        handler: va(HANDLER),
    };
    assert_eq!(plain.claims[0].owner.reached(), Some((va(FRAME), link)));
    assert_eq!(
        plain.claims[0].site,
        SiteClaim::Unverified(SiteDoubt::Stub {
            handler: va(HANDLER),
            by: va(FRAME),
            check: StubCheck::TargetUnchecked { target },
        })
    );
}

/// Another start jumps into the finally body, where `mov eax, imm32` takes
/// the terminal and the stub start as its immediate. Its exact flow holds
/// the stub start inside an instruction, while the frame pushes it as code.
/// The site is kept, as a conflict.
#[test]
fn a_stub_start_inside_an_instruction_of_another_exact_flow_is_a_conflict() {
    let mut code = Code::new(Mode::Signature);
    frame(&mut code, &PROTECTED);
    code.at(0x1100, &[0x55, 0x8b, 0xec]);
    code.jmp(0x1103, INTO);
    let data = image(&code, None);
    let [claim] = claims(&data, &code, &[va(HANDLER)])[..] else {
        unreachable!()
    };
    assert_eq!(
        claim.site,
        SiteClaim::Unverified(SiteDoubt::Conflict {
            first: va(FRAME),
            second: va(0x1100),
        }),
        "{claim:?}"
    );
    assert!(!claim.site.is_omitted());
}

/// The same reading of the finally body, from a start that also takes
/// `jmp eax`, a path it cannot follow. Its weak flow contests the stub start
/// without undoing it.
#[test]
fn a_weak_flow_that_holds_the_stub_start_inside_contests_it() {
    let mut code = Code::new(Mode::Signature);
    frame(&mut code, &PROTECTED);
    code.at(
        0x1100,
        &[0x55, 0x8b, 0xec, 0x85, 0xc0, 0x74, 0x02, 0xff, 0xe0],
    );
    code.jmp(0x1109, INTO);
    let data = image(&code, None);
    let [claim] = claims(&data, &code, &[va(HANDLER)])[..] else {
        unreachable!()
    };
    assert_eq!(
        claim.site,
        SiteClaim::Confirmed {
            len: 5,
            by: va(FRAME),
            proof: SiteProof::FrameStub {
                handler: va(HANDLER),
                target: handler_target(&code),
            },
            contested_by: Some(va(0x1100)),
        },
        "{claim:?}"
    );
}

/// A frame whose own flow leaves `jmp eax` open recognizes the stub, but a
/// weak flow confirms nothing.
#[test]
fn a_stub_that_no_exact_flow_recognized_is_not_confirmed() {
    let mut code = Code::new(Mode::Signature);
    frame(&mut code, &OPEN);
    let data = image(&code, None);
    let [claim] = claims(&data, &code, &[va(HANDLER)])[..] else {
        unreachable!()
    };
    assert!(
        matches!(
            claim.site,
            SiteClaim::Unverified(SiteDoubt::Stub {
                check: StubCheck::WeakFlow(_),
                ..
            })
        ),
        "{claim:?}"
    );
    assert!(
        matches!(claim.owner, OwnerClaim::Probable { .. }),
        "{claim:?}"
    );
}

/// A frame whose finally body starts with an aligned prologue, so the index
/// holds a start inside it. That start reaches the terminal `ret` of a frame it does
/// not hold. Its flow is complete and does not hold the continuation, but it
/// is not exhaustive, so the reading of the frame inside an instruction of
/// the continuation is kept and its owner is not exclusive.
#[test]
fn a_competitor_with_an_orphan_frame_transition_excludes_nothing() {
    let mut code = Code::new(Mode::Signature);
    code.at(FRAME, &[0x55, 0x8b, 0xec]);
    let pc = code.open(FRAME + 3);
    let pc = code.at(pc, &[0x90; 2]);
    let push = code.close(pc);
    let body = push + 5;
    let terminal = code.at(body, &[0x55, 0x8b, 0xec, 0x5d]);
    let handler = code.at(terminal, &[0xc3]);
    code.stub(handler, Rtl::HandleFinally);
    let cont = code.short(handler + 5, 0xeb, body);
    code.push(push, cont);
    code.at(cont, &[0xb8, 0x01, 0x00, 0x00, 0x00, 0x5d, 0xc3]);
    code.set_handler(FRAME + 3, handler);
    let data = image(&code, None);
    let metrics = flow_metrics(&data, va(body));
    assert_eq!(
        (metrics.0, metrics.1, metrics.2),
        (FlowStatus::Complete, 1, 0)
    );
    let [claim] = claims(&data, &code, &[va(cont + 1)])[..] else {
        unreachable!()
    };
    let gap = Gap::NotExhaustive {
        competitor: va(body),
    };
    assert_eq!(
        claim.site,
        SiteClaim::Unverified(SiteDoubt::ProbablyInside {
            by: va(FRAME),
            within: Coverage::Inside {
                start: va(cont),
                len: 5,
            },
            gap,
        }),
        "{claim:?}"
    );
    assert!(
        matches!(claim.owner, OwnerClaim::Reached { start, gap: found, .. }
            if start == va(FRAME) && found == gap),
        "{claim:?}"
    );
}

/// A re-decode quota too small for the stub start refuses only its
/// instruction. The exact flow still recognized the frame, so the owner
/// keeps the link to the stub, the site stays unverified with the refusal as
/// its check, and the claim keeps the refusal that stops the batches.
#[test]
fn a_refused_stub_decode_keeps_the_frame_and_the_refusal() {
    let mut code = Code::new(Mode::Signature);
    frame(&mut code, &PROTECTED);
    let data = image(&code, None);
    let link = Link::FrameStub {
        handler: va(HANDLER),
    };
    for redecode_work in [0, 1, 2, 1000] {
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut limits = CfgLimits::for_budget(&budget, TEXT_RAW as u64);
        limits.redecode_work = redecode_work;
        let mut analysis = Analysis::with_session_limits(&view, &mut budget, limits);
        let site = BranchSite {
            site: va(HANDLER),
            target: handler_target(&code),
        };
        let found = analysis.branch_claims(&[site]).unwrap();
        let [claim] = found.claims[..] else {
            unreachable!()
        };
        assert_eq!(claim.owner.reached(), Some((va(FRAME), link)), "{claim:?}");
        if redecode_work == 1000 {
            assert_eq!(claim.refusal, None);
            assert!(claim.site.is_confirmed(), "{claim:?}");
            continue;
        }
        let cause = Exhaustion::Cfg(CfgResource::Redecode);
        assert_eq!(claim.refusal, Some(cause), "{redecode_work}");
        assert_eq!(
            claim.site,
            SiteClaim::Unverified(SiteDoubt::Stub {
                handler: va(HANDLER),
                by: va(FRAME),
                check: StubCheck::Undecoded(cause),
            }),
            "{redecode_work}"
        );
        assert_eq!(
            found.attribution.first_refusal.map(|refusal| refusal.cause),
            Some(cause)
        );
    }
}

/// A frame that only its weak flow recognizes, whose stub start another
/// exact flow reads inside `mov eax, imm32`. The weak reading of the stub
/// start still counts against the exact inside reading, so the site is kept
/// as a conflict and nothing is dropped.
#[test]
fn a_stub_start_of_a_weak_frame_keeps_an_exact_inside_reading() {
    let mut code = Code::new(Mode::Signature);
    frame(&mut code, &OPEN);
    code.at(0x1100, &[0x55, 0x8b, 0xec]);
    code.jmp(0x1103, INTO);
    let data = image(&code, None);
    let [claim] = claims(&data, &code, &[va(HANDLER)])[..] else {
        unreachable!()
    };
    assert_eq!(
        claim.site,
        SiteClaim::Unverified(SiteDoubt::Conflict {
            first: va(0x1100),
            second: va(FRAME),
        }),
        "{claim:?}"
    );
    assert!(!claim.site.is_omitted());
    // The owner axis sees two holders of the same strength, one exact.
    assert_eq!(
        claim.owner,
        OwnerClaim::Conflict {
            first: va(0x1100),
            second: va(FRAME),
            strength: Strength::Weak,
            reached: 1,
        }
    );
}

/// With a near jump back, the finally stub keeps its 10 bytes.
#[test]
fn a_near_finally_stub_has_ten_bytes() {
    let mut code = Code::new(Mode::Signature);
    code.at(FRAME, &[0x55, 0x8b, 0xec]);
    let pc = code.open(FRAME + 3);
    let pc = code.at(pc, &PROTECTED);
    let push = code.close(pc);
    let body = push + 5;
    let terminal = code.at(body, &[0xb0, 0xb8, 0x90]);
    code.at(terminal, &[0xc3]);
    code.stub(HANDLER, Rtl::HandleFinally);
    let cont = code.jmp(HANDLER + 5, body);
    assert_eq!(cont, HANDLER + 10);
    code.push(push, cont);
    code.at(cont, &[0x5d, 0xc3]);
    code.set_handler(FRAME + 3, HANDLER);
    let data = image(&code, None);
    let link = Link::FrameStub {
        handler: va(HANDLER),
    };
    for claim in claims(&data, &code, &[va(HANDLER + 7), va(HANDLER + 9)]) {
        assert_eq!(claim.owner.reached(), Some((va(FRAME), link)), "{claim:?}");
    }
}

/// A finally stub at the end of the section, with its short jump back whole,
/// cut after the opcode or absent. Only the whole one makes a frame.
#[test]
fn a_finally_stub_cut_by_the_end_of_the_section_is_no_frame() {
    const START: u32 = 0x1fc0;
    const END: u32 = TEXT_RVA + TEXT_RAW as u32;
    for (handler, whole) in [(END - 7, true), (END - 6, false), (END - 5, false)] {
        let mut code = Code::new(Mode::Signature);
        code.at(START, &[0x55, 0x8b, 0xec]);
        let pc = code.open(START + 3);
        // Nops up to a jump to itself, so no continuation is needed.
        let pad = handler - 17 - pc;
        let pc = code.at(pc, &vec![0x90; pad as usize]);
        let pc = code.at(pc, &[0xeb, 0xfe]);
        let push = code.close(pc);
        let body = push + 5;
        assert_eq!(code.at(body, &[0x90, 0xc3]), handler);
        code.push(push, handler + 7);
        code.stub(handler, Rtl::HandleFinally);
        let back = [0xeb, body.wrapping_sub(handler + 7) as u8];
        let room = ((END - handler - 5) as usize).min(back.len());
        code.at(handler + 5, &back[..room]);
        code.set_handler(START + 3, handler);
        let data = image(&code, None);
        let [claim] = claims(&data, &code, &[va(handler)])[..] else {
            unreachable!()
        };
        let link = Link::FrameStub {
            handler: va(handler),
        };
        assert_eq!(
            claim.owner.reached() == Some((va(START), link)),
            whole,
            "{handler:#x} {claim:?}"
        );
    }
}

/// A finally stub ends with its second jump, at 7 bytes when it is short and
/// at 10 when it is near. No path of the protected body ends, so the flow does
/// not read the continuation, which starts right after the stub.
#[test]
fn a_finally_stub_has_no_byte_after_its_second_jump() {
    let link = Link::FrameStub {
        handler: va(HANDLER),
    };
    for (near, len) in [(false, 7), (true, 10)] {
        let mut code = Code::new(Mode::Signature);
        // nop; nop; jmp to itself
        frame(&mut code, &[0x90, 0x90, 0xeb, 0xfe]);
        if near {
            let body = HANDLER - 4;
            let cont = code.jmp(HANDLER + 5, body);
            code.push(body - 5, cont);
            code.at(cont, &[0x5d, 0xc3]);
        }
        let end = HANDLER + len;
        let data = image(&code, None);
        let [last, after] = claims(&data, &code, &[va(end - 1), va(end)])[..] else {
            unreachable!()
        };
        assert_eq!(last.owner.reached(), Some((va(FRAME), link)), "{last:?}");
        assert_eq!(after.owner.reached(), None, "{after:?}");
    }
}
