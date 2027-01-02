//! The search for the frame of a constructor in images assembled here, and what the dataflow
//! makes of the frame that it finds.

use super::*;
use crate::cfg::{CallRef, CfgLimits, CfgResource, FlowCache, FlowOptions};
use crate::dataflow::{
    self, CallEffects, CallFlow, CallSummary, ConservativeEffects, DataflowOptions, DataflowResult,
    DegradeCause, EAX, EBP, EBX, ECX, ESP, FlowEvidence, Hypothesis, HypothesisSet, Kind, Solution,
    StackDelta, Unobserved,
};
use crate::program::{ProgramSet, Supposition};
use crate::{Budget, ClassIndex, ExportTable};

#[allow(clippy::duplicate_mod)]
#[path = "../../tests/support/constructor_images.rs"]
mod constructor_images;
#[allow(clippy::duplicate_mod)]
#[path = "../../tests/support/exception_images.rs"]
mod exception_images;
#[allow(clippy::duplicate_mod)]
#[path = "../../tests/support/locate_images.rs"]
mod locate_images;

use constructor_images::{CLASS_CREATE as CREATE, CLOSING as END, Code, SLOT};
use constructor_images::{closes_a_frame, closing, constructor, opening, opens_a_frame};
use locate_images::{BASE, Pe};

/// `xor eax, eax; ret`, the body of a routine known by its name.
const NAMED: &[u8] = &[0x33, 0xc0, 0xc3];
const JE: u8 = 0x74;
const JNE: u8 = 0x75;
const JMP: u8 = 0xeb;

type Program = fn(&mut Code);

struct Indexed<'a> {
    image: PeView<'a>,
    index: CodeIndex<'a>,
    imports: ImportTable<'a>,
}

/// What a search with some limits gave, the work that it was charged and the looks that it took.
struct Searched {
    found: Result<Option<ConstructorFrame>, CfgError>,
    work: u64,
    redecode: u64,
    looks: u64,
}

impl Indexed<'_> {
    fn search_within(&self, flow: &Flow, limits: CfgLimits) -> Searched {
        let mut parent = Budget::default();
        let mut budget = CfgBudget::new(&mut parent, limits);
        crate::LOOKED.set(0);
        let found = constructor_frame(&mut budget, &self.image, &self.index, &self.imports, flow);
        assert_eq!(budget.temp_bytes(), 0);
        Searched {
            found,
            work: budget.session_work(),
            redecode: budget.redecode_work(),
            looks: crate::LOOKED.get(),
        }
    }

    fn search(&self, flow: &Flow) -> Option<ConstructorFrame> {
        self.search_within(flow, CfgLimits::default())
            .found
            .unwrap()
    }
}

/// Runs `check` on the flow that starts at `start` of `pe`.
fn with_flow<R>(pe: &Pe, start: u32, check: impl FnOnce(&Indexed<'_>, &Flow) -> R) -> R {
    let data = pe.build();
    let mut budget = Budget::default();
    let image = PeView::parse(&data, &mut budget).unwrap();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let classes = ClassIndex::discover(&image, &mut budget).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    let mut cfg = CfgBudget::new(&mut budget, CfgLimits::default());
    let mut flows = FlowCache::new();
    let start = Va(BASE + u64::from(start));
    let options = FlowOptions::LOCATE;
    let flow = flows
        .get(&image, &index, &imports, start, options, &mut cfg)
        .unwrap();
    let indexed = Indexed {
        image,
        index,
        imports,
    };
    check(&indexed, flow)
}

/// The site of the call that links the frame of the function at `start` of `pe`, whose flow has
/// one orphan and no other doubt.
fn found(pe: &Pe, start: u32) -> Option<u32> {
    with_flow(pe, start, |indexed, flow| {
        let orphan = FlowEvidence::Degraded(DegradeCause::FrameOrphans);
        assert_eq!(dataflow::flow_evidence(flow), orphan);
        assert_eq!(flow.metrics.frame_orphans, 1);
        let frame = indexed.search(flow);
        let evidence = match frame {
            Some(_) => FlowEvidence::Exact,
            None => orphan,
        };
        assert_eq!(dataflow::evidence_with(flow, frame), evidence);
        frame.map(|frame| flow.calls[frame.call_in(flow).unwrap()].site_rva)
    })
}

/// The code that `write` gives, with the routines of the RTL that a name tells.
fn assembled(write: impl FnOnce(&mut Code)) -> Code {
    let mut code = Code::default();
    write(&mut code);
    code.runtime("handler", NAMED, NAMED);
    code
}

fn compiled(code: &mut Code) {
    constructor(code, |_| {});
}

/// The bytes of `HandleAnyException` and of `RaiseAgain`.
fn unnamed() -> [&'static [u8]; 2] {
    use exception_images::Rtl::{HandleAnyException, RaiseAgain};
    [HandleAnyException, RaiseAgain].map(|one| exception_images::SIGNATURES[one as usize])
}

/// A constructor that calls the import of `name`.
fn importing(name: &str) -> (Code, Pe) {
    let mut code = Code::default();
    compiled(&mut code);
    code.imported();
    let mut pe = code.image(false);
    pe.import = Some((name.to_owned(), SLOT));
    (code, pe)
}

#[test]
fn the_frame_is_found_however_its_routines_are_known() {
    let named = assembled(compiled);
    let [any, again] = unnamed();
    let mut nameless = Code::default();
    compiled(&mut nameless);
    nameless.runtime("handler", any, again);
    let (imported, package) = importing(CREATE);
    for (what, code, pe) in [
        ("names", &named, named.image(true)),
        ("bytes", &nameless, nameless.image(false)),
        ("import", &imported, package),
    ] {
        let site = code.at("room") + ROOM;
        assert_eq!(found(&pe, code.at("start")), Some(site), "{what}");
    }
}

/// The export name says nothing here, since the bytes are at hand.
#[test]
fn another_routine_is_not_class_create() {
    let wrong = |what, handler, any, again, named| {
        let mut code = Code::default();
        compiled(&mut code);
        code.place("H").put(&[0x33, 0xf6, 0x5e, 0x5b, 0xc3]);
        code.runtime(handler, any, again);
        (what, code.at("start"), code.image(named))
    };
    let [any, again] = unnamed();
    let named = assembled(compiled);
    let mut other = named.image(true);
    // push esp in place of push edx
    other.code(named.at("create"), &[0x54]);
    let (imported, package) = importing("@System@@ClassDestroy$qqrv");
    for (what, start, pe) in [
        ("another body", named.at("start"), other),
        wrong("another handler", "H", NAMED, NAMED, true),
        wrong("another first routine", "handler", NAMED, again, false),
        wrong("another last routine", "handler", any, NAMED, false),
        wrong(
            "the routines in the other order",
            "handler",
            again,
            any,
            false,
        ),
        ("another import", imported.at("start"), package),
    ] {
        assert_eq!(found(&pe, start), None, "{what}");
    }
}

/// `push ebp; mov ebp, esp; mov ecx, 4`, a loop that clears eight locals, `push ebx; push esi`,
/// and the flag in the frame.
fn with_locals(code: &mut Code) {
    code.place("start")
        .put(&[0x55, 0x8b, 0xec, 0xb9, 4, 0, 0, 0])
        .place("clear")
        // push 0; push 0; dec ecx; jne
        .put(&[0x6a, 0, 0x6a, 0, 0x49])
        .short(JNE, "clear")
        .put(&[0x53, 0x56]);
    opening(code);
    // mov [ebp-1], dl; mov esi, eax; call other
    code.put(&[0x88, 0x55, 0xff, 0x8b, 0xf0]).call("other");
    // cmp byte [ebp-1], 0; je end; mov eax, esi; call after
    code.put(&[0x80, 0x7d, 0xff, 0]).short(JE, "end");
    code.put(&[0x8b, 0xc6]).call("after");
    // the closing; mov eax, esi; lea esp, [ebp-28h]; pop esi; pop ebx; pop ebp; ret 4
    code.put(&END).place("end");
    code.put(&[0x8b, 0xc6, 0x8d, 0x65, 0xd8, 0x5e, 0x5b, 0x5d, 0xc2, 4, 0]);
}

fn with_a_finally(code: &mut Code) {
    constructor(code, |code| {
        opens_a_frame(code, "H");
        code.call("other");
        closes_a_frame(code, ["H", "finally", "next"]);
    });
}

/// The constructor of the parent on the same object, and a way from the body into the epilogue.
fn with_a_split_end(code: &mut Code) {
    starts_with(code, &[]);
    // xor edx, edx; mov eax, esi; call other; test eax, eax; je late
    code.put(&[0x33, 0xd2, 0x8b, 0xc6]).call("other");
    code.put(&[0x85, 0xc0]).short(JE, "late");
    closing(code);
    // `mov eax, esi; late: pop esi; pop ebx; ret`
    code.put(&[0x8b, 0xc6])
        .place("late")
        .put(&[0x5e, 0x5b, 0xc3]);
}

/// Another routine right before the closing.
fn with_another_routine(code: &mut Code) {
    starts_with(code, &[]);
    code.put(&[0x84, 0xdb]).short(JE, "end").call("other");
    code.put(&END).place("end").put(&[0x5e, 0x5b, 0xc3]);
}

/// In the mode that allocates nothing a routine links the frame of H, and the body turns the flag
/// on, so the closing unlinks either frame. The search finds the one of `ClassCreate`, and what
/// the supposition says is that no program does this.
fn with_a_frame_for_each_mode(code: &mut Code) {
    constructor(code, |code| {
        // test bl, bl; jne linked; the frame of H; mov bl, 1
        code.put(&[0x84, 0xdb]).short(JNE, "linked");
        links_another(code);
        code.put(&[0xb3, 1]).place("linked");
    });
    // xor esi, esi; pop esi; pop ebx; ret
    code.place("H").put(&[0x33, 0xf6, 0x5e, 0x5b, 0xc3]);
}

/// `push 0; push 0; push H; call link; mov eax, [eax]`. The routine links a frame with the handler
/// H, which the flow does not show.
fn links_another(code: &mut Code) {
    code.put(&[0x6a, 0, 0x6a, 0]).address(&[0x68], "H");
    code.call("link").put(&[0x8b, 0]);
}

#[test]
fn the_frame_is_found_in_every_shape_of_a_constructor() {
    for (what, write) in [
        ("no locals", compiled as Program),
        ("locals", with_locals),
        ("a try", with_a_finally),
        ("an end in two blocks", with_a_split_end),
        ("another routine before the closing", with_another_routine),
        ("a frame for each mode", with_a_frame_for_each_mode),
    ] {
        let code = assembled(write);
        let site = code.at("room") + ROOM;
        let seen = found(&code.image(true), code.at("start"));
        assert_eq!(seen, Some(site), "{what}");
    }
}

/// The start of a constructor, with `before` ahead of the test, and `mov bl, dl; mov esi, eax`.
fn starts_with(code: &mut Code, before: &[u8]) {
    code.place("start").put(&[0x53, 0x56]).put(before);
    opening(code);
    code.put(&[0x8a, 0xda, 0x8b, 0xf0]);
}

/// The end of a constructor, with `before` and `last` in place of the closing and the jump over
/// them by `opcode`.
fn ends_with(code: &mut Code, opcode: u8, before: &[u8], last: &[u8]) {
    code.put(&[0x84, 0xdb]).short(opcode, "end");
    code.put(&[0x8b, 0xc6]).call("after").put(before).put(last);
    code.place("end").put(&[0x5e, 0x5b, 0xc3]);
}

/// The call gives back the object of the constructor when it starts with the EAX and the EDX that
/// the constructor received and no other place has that EAX. The frame is found without that too.
#[test]
fn self_is_known_past_the_call_when_nothing_touched_it_before() {
    let kept = |write: &dyn Fn(&mut Code)| {
        let code = assembled(write);
        with_flow(&code.image(true), code.at("start"), |indexed, flow| {
            indexed.search(flow).unwrap().keeps_self
        })
    };
    for write in [compiled as Program, with_locals, with_a_finally] {
        assert!(kept(&write));
    }
    let after = |before: &'static [u8]| {
        kept(&move |code| {
            starts_with(code, before);
            ends_with(code, JE, &[], &END);
        })
    };
    for (what, before) in [
        ("xor ecx, ecx", &[0x33, 0xc9][..]),
        ("mov esi, edx", &[0x8b, 0xf2]),
        ("mov cl, dl; jmp next", &[0x8a, 0xca, JMP, 0]),
    ] {
        assert!(after(before), "{what}");
    }
    for (what, before) in [
        ("mov esi, eax", &[0x8b, 0xf0][..]),
        ("mov esi, eax; xor ecx, ecx", &[0x8b, 0xf0, 0x33, 0xc9]),
        ("mov esi, eax; jmp next", &[0x8b, 0xf0, JMP, 0]),
        ("push eax; pop ecx", &[0x50, 0x59]),
        ("mov cl, ah", &[0x8a, 0xcc]),
        ("mov eax, 5", &[0xb8, 5, 0, 0, 0]),
        ("mov dl, 1", &[0xb2, 1]),
        ("mov dh, 1", &[0xb6, 1]),
        ("cmovne esi, eax", &[0x0f, 0x45, 0xf0]),
        ("cmovne eax, ecx", &[0x0f, 0x45, 0xc1]),
        ("cmovne edx, ecx", &[0x0f, 0x45, 0xd1]),
        ("cli, whose changes are not listed", &[0xfa]),
    ] {
        assert!(!after(before), "{what}");
    }
}

/// Another way out of the code before the test may get past the call with the class in EAX and any
/// flag in DL. The frame is still found, and nothing is said of `Self` even when that way only
/// leaves the function.
#[test]
fn self_is_not_known_when_a_way_around_the_test_leaves_from_before_it() {
    let kept = |way: Program, exported: Option<&str>| {
        let code = assembled(|code| {
            // push ebx; push esi, and mov esi, eax in join, after mov bl, dl
            code.place("start").put(&[0x53, 0x56]);
            way(code);
            opening(code);
            code.put(&[0x8a, 0xda]).place("join").put(&[0x8b, 0xf0]);
            closing(code);
            // pop esi; pop ebx; ret, and xor ebx, ebx; jmp join in alone
            code.place("out").put(&[0x5e, 0x5b, 0xc3]);
            code.place("alone").put(&[0x33, 0xdb]).short(JMP, "join");
            code.place("table")
                .address(&[], "test")
                .address(&[], "body");
        });
        let mut pe = code.image(true);
        if let Some(place) = exported {
            pe.export("@Unit1@Join$qqrv", code.at(place));
        }
        with_flow(&pe, code.at("start"), |indexed, flow| {
            let orphan = FlowEvidence::Degraded(DegradeCause::FrameOrphans);
            assert_eq!(dataflow::flow_evidence(flow), orphan);
            indexed.search(flow).unwrap().keeps_self
        })
    };
    // test ecx, ecx
    const TEST_ECX: [u8; 2] = [0x85, 0xc9];
    let ways: &[(&str, Program)] = &[
        ("to the middle of the body, with zero in BL", |code| {
            code.put(&TEST_ECX).short(JE, "alone");
        }),
        ("to the body", |code| {
            code.put(&TEST_ECX).short(JE, "body");
        }),
        ("to a return", |code| {
            code.put(&TEST_ECX).short(JE, "out");
        }),
        ("by another test of DL", |code| {
            code.put(&[0x84, 0xd2]).short(JNE, "body");
        }),
        ("by jecxz", |code| {
            code.short(0xe3, "body");
        }),
        ("by a table", |code| {
            // and ecx, 1; jmp [ecx*4+table]
            code.put(&[0x83, 0xe1, 1])
                .address(&[0xff, 0x24, 0x8d], "table");
        }),
    ];
    for &(what, way) in ways {
        assert!(!kept(way, None), "{what}");
    }
    // The flow takes a branch to an exported place for one to another function, without an edge.
    let (_, alone) = ways[0];
    assert!(!kept(alone, Some("alone")));
    assert!(kept(|_| {}, None) && kept(|_| {}, Some("alone")));
}

/// Each program lacks one condition of the search and has the others, so the search needs every
/// one of them.
#[test]
fn a_constructor_without_one_of_the_conditions_keeps_its_orphan() {
    let programs: &[(&str, Program)] = &[
        ("room for another size", |code| {
            // add esp, -0Ch
            code.place("start").put(&[0x53, 0x56, 0x84, 0xd2]);
            code.short(JE, "body").put(&[0x83, 0xc4, 0xf4]);
            code.call("create").place("body");
            code.put(&[0x8a, 0xda, 0x8b, 0xf0]);
            ends_with(code, JE, &[], &END);
        }),
        ("the test of another register", |code| {
            // test cl, cl
            code.place("start").put(&[0x53, 0x56, 0x84, 0xc9]);
            code.short(JE, "body").put(&[0x83, 0xc4, 0xf0]);
            code.call("create").place("body");
            code.put(&[0x8a, 0xda, 0x8b, 0xf0]);
            ends_with(code, JE, &[], &END);
        }),
        ("the test inside another instruction", |code| {
            // xor eax, 0D2840000h ends with the bytes of the test
            code.place("start").put(&[0x53, 0x56, 0x35, 0, 0]);
            opening(code);
            code.put(&[0x8a, 0xda, 0x8b, 0xf0]);
            ends_with(code, JE, &[], &END);
        }),
        ("a jump before the test", |code| {
            // jmp ahead; int3
            code.place("start").put(&[0x53, 0x56]).short(JMP, "ahead");
            code.put(&[0xcc]).place("ahead");
            opening(code);
            code.put(&[0x8a, 0xda, 0x8b, 0xf0]);
            ends_with(code, JE, &[], &END);
        }),
        ("a call before the test", |code| {
            code.place("start").put(&[0x53, 0x56]).call("other");
            opening(code);
            code.put(&[0x8a, 0xda, 0x8b, 0xf0]);
            ends_with(code, JE, &[], &END);
        }),
        ("the chain of frames read before the test", |code| {
            // mov eax, fs:[0]
            starts_with(code, &[0x64, 0xa1, 0, 0, 0, 0]);
            ends_with(code, JE, &[], &END);
        }),
        ("a way back to the test", |code| {
            // dec esi; jne test
            starts_with(code, &[]);
            code.put(&[0x4e]).short(JNE, "test");
            ends_with(code, JE, &[], &END);
        }),
        ("a way over a block before the test", |code| {
            // `test eax, eax; je over; dec esi; jne next; next: inc esi`
            code.place("start").put(&[0x53, 0x56, 0x85, 0xc0]);
            code.short(JE, "over").put(&[0x4e]).short(JNE, "next");
            code.place("next").put(&[0x46]).place("over");
            opening(code);
            code.put(&[0x8a, 0xda, 0x8b, 0xf0]);
            ends_with(code, JE, &[], &END);
        }),
        ("a way back to the call", |code| {
            // dec esi; jne room
            starts_with(code, &[]);
            code.put(&[0x4e]).short(JNE, "room");
            ends_with(code, JE, &[], &END);
        }),
        ("two openings", |code| {
            // The second one calls another routine
            starts_with(code, &[]);
            code.put(&[0x84, 0xd2]).short(JE, "again");
            code.put(&[0x83, 0xc4, 0xf0]).call("other").place("again");
            ends_with(code, JE, &[], &END);
        }),
        ("another call of the same routine", |code| {
            starts_with(code, &[]);
            code.call("create");
            ends_with(code, JE, &[], &END);
        }),
        ("no pop", |code| {
            // mov eax, [esp]; mov fs:[0], eax; add esp, 10h
            starts_with(code, &[]);
            let last = [0x8b, 0x04, 0x24, 0x64, 0xa3, 0, 0, 0, 0, 0x83, 0xc4, 0x10];
            ends_with(code, JE, &[], &last);
        }),
        ("the bytes of the pop in another instruction", |code| {
            // mov dword [58F64h], 0
            starts_with(code, &[]);
            code.put(&[0xc7, 0x05, 0x64, 0x8f, 0x05, 0, 0, 0, 0, 0]);
            ends_with(code, JE, &[], &END);
        }),
        ("the closing inside another frame", |code| {
            // mov fs:[0], eax is the orphan, and the pop is in the frame of a try/except
            starts_with(code, &[]);
            code.put(&[0x64, 0xa3, 0, 0, 0, 0]);
            opens_a_frame(code, "H");
            ends_with(code, JE, &[], &END);
            code.place("H").jump("any exception").put(&[0xc3]);
        }),
        ("the stack not raised over the frame", |code| {
            starts_with(code, &[]);
            let mut last = END;
            last[9] = 8;
            ends_with(code, JE, &[], &last);
        }),
        ("an instruction before the pop", |code| {
            starts_with(code, &[]);
            ends_with(code, JE, &[0x8b, 0xc6], &END);
        }),
        ("an indirect call before the pop", |code| {
            // `cs: call [esp+8]`, with the five bytes of a direct one
            starts_with(code, &[]);
            code.put(&[0x84, 0xdb]).short(JE, "end");
            code.put(&[0x2e, 0xff, 0x54, 0x24, 8]).put(&END);
            code.place("end").put(&[0x5e, 0x5b, 0xc3]);
        }),
        ("a jump to the pop", |code| {
            // the call ends a block, and dec esi; jne unlink comes from the body
            starts_with(code, &[]);
            code.put(&[0x4e]).short(JNE, "unlink");
            closing(code);
            code.put(&[0x5e, 0x5b, 0xc3]);
        }),
        ("a branch after the closing", |code| {
            // test esi, esi; je none; mov eax, esi
            starts_with(code, &[]);
            closing(code);
            code.put(&[0x85, 0xf6]).short(JE, "none").put(&[0x8b, 0xc6]);
            code.place("none").put(&[0x5e, 0x5b, 0xc3]);
        }),
        ("the chain of frames read after the closing", |code| {
            starts_with(code, &[]);
            closing(code);
            code.put(&[0x64, 0xa1, 0, 0, 0, 0, 0x5e, 0x5b, 0xc3]);
        }),
        ("a call after the closing", |code| {
            // call [eax]
            starts_with(code, &[]);
            closing(code);
            code.put(&[0xff, 0x10, 0x5e, 0x5b, 0xc3]);
        }),
        ("a jump back after the closing", |code| {
            // `dec esi; jne late; closing; jmp back` into the body; `late: pop esi; pop ebx; ret`
            starts_with(code, &[]);
            code.place("back").put(&[0x4e]).short(JNE, "late");
            closing(code);
            code.short(JMP, "back").place("late");
            code.put(&[0x5e, 0x5b, 0xc3]);
        }),
        ("a jump to another routine after the closing", |code| {
            starts_with(code, &[]);
            closing(code);
            code.put(&[0x5e, 0x5b]).jump("after");
        }),
        ("a jump past the return", |code| {
            // `jmp far; int3; far: pop esi; pop ebx; ret`
            starts_with(code, &[]);
            closing(code);
            code.short(JMP, "far").put(&[0xcc]).place("far");
            code.put(&[0x5e, 0x5b, 0xc3]);
        }),
        ("the frame of another handler unlinked", |code| {
            // The frame of ClassCreate stays linked when raise does not come back
            starts_with(code, &[]);
            links_another(code);
            closing(code);
            code.put(&[0x8b, 0xc6]).call("raise").put(&[0xc3]);
            code.place("H").put(&[0x33, 0xf6]).short(JMP, "end");
        }),
        ("the closing on the other side of the test", |code| {
            starts_with(code, &[]);
            ends_with(code, JNE, &[], &END);
        }),
        ("the test of the closing going back", |code| {
            // The closing has 132 bytes, and a short jump of as many goes 124 back. Before it,
            // dec esi; jne back; jmp end
            starts_with(code, &[]);
            code.put(&[0x4e]).short(JNE, "back").jump("end");
            code.place("back").put(&[0x90; 120]).put(&[0x84, 0xdb]);
            code.short(JE, "back").put(&[0x90; 117]).call("after");
            code.put(&END).place("end").put(&[0x5e, 0x5b, 0xc3]);
        }),
        ("the closing without a test", |code| {
            starts_with(code, &[]);
            code.put(&[0x8b, 0xc6]).call("after").put(&END);
            code.put(&[0x5e, 0x5b, 0xc3]);
        }),
        ("a way around the test of the closing", |code| {
            // dec esi; jne inside, past the test
            starts_with(code, &[]);
            code.put(&[0x4e]).short(JNE, "inside");
            code.put(&[0x84, 0xdb]).short(JE, "end").place("inside");
            code.put(&[0x8b, 0xc6]).call("after").put(&END);
            code.place("end").put(&[0x5e, 0x5b, 0xc3]);
        }),
        ("the test of the closing going further", |code| {
            // dec esi; jne end, right after the closing, and je past, over one more instruction
            starts_with(code, &[]);
            code.put(&[0x4e]).short(JNE, "end");
            code.put(&[0x84, 0xdb]).short(JE, "past");
            code.put(&[0x8b, 0xc6]).call("after").put(&END);
            code.place("end").put(&[0x8b, 0xc6]).place("past");
            code.put(&[0x5e, 0x5b, 0xc3]);
        }),
    ];
    for (what, write) in programs {
        let code = assembled(write);
        let seen = found(&code.image(true), code.at("start"));
        assert_eq!(seen, None, "{what}");
    }
}

/// The two halves are in the file, and the function asked starts past the test.
#[test]
fn a_function_without_the_test_is_no_constructor() {
    let code = assembled(compiled);
    assert_eq!(found(&code.image(true), code.at("room")), None);
}

#[test]
fn a_flow_that_the_frame_would_not_explain_costs_nothing() {
    let programs: [(&str, Program); 3] = [
        ("no orphan", |code| {
            code.place("start").call("create").put(&[0xc3]);
        }),
        ("two orphans", |code| {
            // The frame of H closes in the body, with the same bytes
            starts_with(code, &[]);
            links_another(code);
            code.put(&END).place("V");
            closing(code);
            code.put(&[0x5e, 0x5b, 0xc3]);
            code.place("H").put(&[0x33, 0xf6]).short(JMP, "V");
        }),
        ("a trap", |code| {
            // test eax, eax; jne sound; ud2
            constructor(code, |code| {
                code.put(&[0x85, 0xc0]).short(JNE, "sound");
                code.put(&[0x0f, 0x0b]).place("sound");
            });
        }),
    ];
    for (what, write) in programs {
        let code = assembled(write);
        with_flow(&code.image(true), code.at("start"), |indexed, flow| {
            let metrics = flow.metrics;
            let seen = (metrics.frame_orphans, metrics.traps);
            assert!(
                matches!(
                    (what, seen),
                    ("no orphan", (0, 0)) | ("two orphans", (2, 0)) | ("a trap", (1, 1..))
                ),
                "{what} {seen:?}"
            );
            let search = indexed.search_within(flow, CfgLimits::default());
            assert_eq!(search.found.unwrap(), None, "{what}");
            assert_eq!((search.work, search.looks), (0, 0), "{what}");
        });
    }
}

/// A constructor whose flow has `branches` with a call each, `frames` with one each and `bytes`
/// more in one of its blocks.
fn long(code: &mut Code, branches: u32, frames: u32, bytes: usize) {
    let named = |name: &str, n: u32| -> &'static str { format!("{name} {n}").leak() };
    constructor(code, |code| {
        for n in 0..branches {
            // test eax, eax; je over; call other
            let over = named("over", n);
            code.put(&[0x85, 0xc0]).short(JE, over);
            code.call("other").place(over);
        }
        for n in 0..frames {
            let places = ["H", "finally", "next"].map(|name| named(name, n));
            opens_a_frame(code, places[0]);
            code.call("other");
            closes_a_frame(code, places);
        }
        code.put(&vec![0x90; bytes]);
    });
}

/// Every step is paid before it runs, so a quota that ends anywhere is a quota, never a function
/// without the frame.
#[test]
fn a_quota_that_ends_the_search_is_no_answer() {
    let code = assembled(|code| long(code, 40, 12, 0));
    with_flow(&code.image(true), code.at("start"), |indexed, flow| {
        let whole = indexed.search_within(flow, CfgLimits::default());
        assert!(whole.found.unwrap().is_some());
        assert!(whole.looks <= whole.work && whole.redecode > 0);
        for session_work in 0..whole.work {
            let limits = CfgLimits {
                session_work,
                ..CfgLimits::default()
            };
            let stopped = indexed.search_within(flow, limits);
            let quota = Err(CfgResource::SessionWork);
            assert_eq!(quota_of(stopped.found), quota, "{session_work}");
            assert!(stopped.looks <= stopped.work, "{session_work}");
        }
        for redecode_work in 0..whole.redecode {
            let limits = CfgLimits {
                redecode_work,
                ..CfgLimits::default()
            };
            let stopped = indexed.search_within(flow, limits);
            let quota = Err(CfgResource::Redecode);
            assert_eq!(quota_of(stopped.found), quota, "{redecode_work}");
        }
    });
}

fn quota_of(
    found: Result<Option<ConstructorFrame>, CfgError>,
) -> Result<Option<ConstructorFrame>, CfgResource> {
    found.map_err(|error| match error {
        CfgError::Exhausted(resource) => resource,
        other => panic!("{other:?}"),
    })
}

/// The search pays a few units for each block, edge, call, frame and byte of the flow, and the
/// rest are searches of tables and what telling the routine costs. It decodes the ends alone.
#[test]
fn the_work_of_the_search_grows_with_the_flow() {
    let mut decoded = Vec::new();
    for (branches, frames, bytes) in [(40, 3, 0), (120, 3, 0), (40, 12, 0), (40, 3, 900)] {
        let code = assembled(|code| long(code, branches, frames, bytes));
        with_flow(&code.image(true), code.at("start"), |indexed, flow| {
            assert_eq!(flow.exception_frames.len(), frames as usize);
            let section = search_work(indexed.image.sections().len());
            let blocks = flow.blocks.len() as u64 * (3 + section);
            let others = flow.edges.len() + flow.calls.len() + flow.exception_frames.len();
            let bytes: u64 = flow.blocks.iter().map(|block| u64::from(block.len)).sum();
            let tables = 2 * (section + search_work(flow.calls.len()));
            let once = tables + OPENING.len() as u64 + IDENTITY_WORK;
            let search = indexed.search_within(flow, CfgLimits::default());
            assert!(search.found.unwrap().is_some());
            let searched = search.work - search.redecode;
            assert_eq!(searched, blocks + others as u64 + bytes + once);
            decoded.push(search.redecode);
        });
    }
    assert!(
        decoded.iter().all(|&work| work == decoded[0]),
        "{decoded:?}"
    );
}

/// Effects of callees that keep the registers of the convention and are measured to remove nothing,
/// as `ClassCreate` would be.
struct Quiet;

impl CallEffects for Quiet {
    fn effect(&self, _: &CallRef) -> CallSummary {
        CallSummary {
            stack: StackDelta::CalleePops(0),
            stack_hypotheses: HypothesisSet::of(Hypothesis::RtlMeasured),
            flow: CallFlow::Returns,
            ..ConservativeEffects::SUMMARY
        }
    }
}

fn analyse(
    indexed: &Indexed<'_>,
    flow: &Flow,
    frame: Option<ConstructorFrame>,
    budget: &mut CfgBudget<'_>,
) -> DataflowResult {
    let options = DataflowOptions::default();
    let image = &indexed.image;
    let done =
        |_: &mut CfgBudget<'_>, _: &mut dataflow::Program, _: &Solution, _: &mut Unobserved| ();
    let mut observer = Unobserved;
    dataflow::analyse_with(
        budget,
        image,
        flow,
        frame,
        &Quiet,
        options,
        &mut observer,
        done,
    )
    .unwrap()
    .0
}

/// One of the two ways into the body has 16 bytes more in the stack, whatever `ClassCreate` is
/// measured to remove, which nothing rests on. The chain of frames has the address of those bytes,
/// so from there on a value read from the memory may be an address of the stack. The object that
/// the routine gives back is none, since the constructor wrote all the stack that it receives and
/// no address of the stack there.
#[test]
fn the_call_leaves_a_frame_in_the_stack() {
    let global = &[&[0x8b, 0x0d][..], &(BASE as u32 + SLOT).to_le_bytes()].concat();
    let code = assembled(|code| {
        // push ebp; mov ebp, esp; sub esp, 8; mov ecx, [ebp]
        code.place("start").put(&[0x55, 0x8b, 0xec, 0x83, 0xec, 8]);
        code.put(&[0x8b, 0x4d, 0]);
        for below in 1..=6u8 {
            // mov dword [ebp-4*below], 5
            code.put(&[0xc7, 0x45, (4 * below).wrapping_neg(), 5, 0, 0, 0]);
        }
        code.put(global);
        opening(code);
        // mov ecx, [ebp-8]; mov ecx, [global]
        code.put(&[0x8b, 0x4d, 0xf8]).place("local").put(global);
        code.place("global");
        closing(code);
        // mov esp, ebp; pop ebp; ret
        code.put(&[0x8b, 0xe5, 0x5d, 0xc3]);
    });
    with_flow(&code.image(true), code.at("start"), |indexed, flow| {
        let mut parent = Budget::default();
        let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
        assert!(matches!(
            analyse(indexed, flow, None, &mut budget),
            DataflowResult::Degraded {
                cause: DegradeCause::FrameOrphans,
                ..
            }
        ));
        let frame = indexed.search(flow);
        let result = analyse(indexed, flow, frame, &mut budget);
        let DataflowResult::Exact(solution) = &result else {
            panic!("{result:?}");
        };
        let supposed = ProgramSet::of(Supposition::ConstructorFrame);
        assert_eq!(solution.program(), supposed);
        let mut value = |place, reg| {
            let va = Va(BASE + u64::from(code.at(place)));
            let view = solution.state_before(&mut budget, &indexed.image, flow, va);
            view.unwrap().reg(reg)
        };
        let entry = |reg, delta| Kind::Entry { reg, delta };
        assert_eq!(value("test", ESP).kind(), entry(ESP, -12));
        assert!(!value("test", ECX).may_be_frame());
        assert_eq!(value("body", ESP).kind(), Kind::TopF);
        assert_eq!(value("body", EBP).kind(), entry(ESP, -4));
        assert_eq!(value("body", EBX).kind(), entry(EBX, 0));
        assert!(!value("body", EAX).may_be_frame());
        assert_eq!(value("local", ECX).kind(), Kind::TopF);
        let measured = Hypothesis::RtlMeasured;
        assert!(!value("local", ECX).hypotheses().contains(measured));
        assert!(value("global", ECX).may_be_frame());
    });
}

#[test]
fn a_frame_explains_the_flow_that_it_was_found_in_alone() {
    let (first, second) = (assembled(compiled), assembled(with_locals));
    let image = first.image(true);
    let frame = with_flow(&image, first.at("start"), |indexed, flow| {
        indexed.search(flow)
    });
    assert!(frame.is_some());
    with_flow(&second.image(true), second.at("start"), |indexed, flow| {
        assert!(indexed.search(flow).is_some());
        assert_eq!(
            dataflow::evidence_with(flow, frame),
            FlowEvidence::Degraded(DegradeCause::FrameOrphans)
        );
    });
}
