#![forbid(unsafe_code)]
//! Routines that return with an exception frame that they link, over assembled images. The
//! answers about a function that calls one, the body of a routine that calls one, and the forms
//! that are not seen. Names are of the standard RTL or synthetic.

use bpl_xref::abi::{BodyInfo, BodyRefusal, CallEffect, EffectCache, EffectStats, ReturnStack};
use bpl_xref::analysis::Analysis;
use bpl_xref::cfg::{CfgBudget, CfgLimits, FlowCache, FlowOptions};
use bpl_xref::dataflow::{DegradeCause, EDI, ESI, HypothesisSet, StackDelta};
use bpl_xref::values::{Evidence, Location, Point, Value, ValueAnswer, ValueQuery};
use bpl_xref::{Budget, ClassIndex, CodeIndex, ExportTable, ImportTable, Limits, PeView, Va};

#[path = "support/constructor_images.rs"]
mod constructor_images;
#[path = "support/exception_images.rs"]
mod exception_images;
#[path = "support/locate_images.rs"]
mod locate_images;

use constructor_images::{Code, closes_a_frame, constructor, opens_a_frame};
use locate_images::{BASE, DATA_RVA, Pe, TEXT_RVA};

/// The slot of the import of the programs that call one.
const SLOT: u32 = DATA_RVA + 0x20;
/// A word of the data.
const WORD: u32 = BASE as u32 + DATA_RVA + 0x40;

/// `pop dword fs:[0]`.
const UNLINK: [u8; 7] = [0x64, 0x8f, 0x05, 0, 0, 0, 0];
/// `mov fs:[0], esp`.
const LINK: [u8; 7] = [0x64, 0x89, 0x25, 0, 0, 0, 0];
/// `mov fs:[0], eax`.
const LINK_EAX: [u8; 6] = [0x64, 0xa3, 0, 0, 0, 0];
/// `mov dword fs:[0], -1`.
const CONSTANT: [u8; 11] = [0x64, 0xc7, 0x05, 0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff];

type Program = fn(&mut Code);

fn va(rva: u32) -> Va {
    Va(BASE + u64::from(rva))
}

/// `start`, which keeps 1 in EDI across the call that `call` writes and reads it at `back`.
fn caller(code: &mut Code, call: impl FnOnce(&mut Code)) {
    // push ebp; mov ebp, esp; mov edi, 1
    code.place("start")
        .put(&[0x55, 0x8b, 0xec, 0xbf, 1, 0, 0, 0]);
    call(code);
    // mov esp, ebp; pop ebp; ret
    code.place("back").put(&[0x8b, 0xe5, 0x5d, 0xc3]);
}

/// The routines of the RTL that a frame names, and `RaiseExcept`.
fn runtime(code: &mut Code) {
    code.align().place("handle finally").put(&[0xc3]);
    code.align().place("handle any").put(&[0xc3]);
    code.align().place("raise").put(&[0xc3]);
}

/// The image of `code`, with `start` and the routines of the RTL exported.
fn image_of(code: &Code) -> Pe {
    let mut pe = Pe::new();
    pe.code(TEXT_RVA, &code.bytes());
    pe.export("@Unit1@Start$qqrv", code.at("start"));
    for (name, place) in [
        ("@System@@HandleFinally$qqrv", "handle finally"),
        ("@System@@HandleAnyException$qqrv", "handle any"),
        ("@System@@RaiseExcept$qqrv", "raise"),
        ("@Unit1@Other$qqrv", "other"),
        ("@Unit1@Near$qqrv", "near"),
    ] {
        if code.has(place) {
            pe.export(name, code.at(place));
        }
    }
    pe
}

/// `start` calling the routine that `routine` writes at `callee`.
fn calling(routine: impl FnOnce(&mut Code)) -> Code {
    let mut code = Code::default();
    caller(&mut code, |code| {
        code.call("callee");
    });
    code.align().place("callee");
    routine(&mut code);
    runtime(&mut code);
    code
}

fn answers(
    data: &[u8],
    session: Option<CfgLimits>,
    function: u32,
    point: u32,
    reg: u8,
) -> ValueAnswer {
    let mut budget = Budget::new(Limits {
        file_bytes: 1 << 20,
        read_bytes: 1 << 20,
        memory_bytes: 1 << 30,
        work: 1 << 40,
    });
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = match session {
        Some(session) => Analysis::with_session_limits(&view, &mut budget, session),
        None => Analysis::new(&view, &mut budget),
    };
    let query = ValueQuery {
        function: va(function),
        point: Point::Before(va(point)),
        location: Location::Reg(reg),
    };
    analysis.values(&[query]).unwrap().answers[0]
}

/// EDI at `back` of the image of `code`.
fn edi(code: &Code) -> ValueAnswer {
    let data = image_of(code).build();
    answers(&data, None, code.at("start"), code.at("back"), EDI)
}

fn refused(answer: ValueAnswer) {
    let cause = DegradeCause::FrameLinkedByCall;
    assert_eq!(answer.evidence(), Evidence::Degraded(cause), "{answer:?}");
}

fn gives_one(answer: ValueAnswer) {
    assert!(
        matches!(answer.evidence(), Evidence::Proven { .. }),
        "{answer:?}"
    );
    assert_eq!(
        answer.hint().map(|(value, ..)| value),
        Some(&Value::Const(1))
    );
}

/// A routine that opens two frames of the form of a finally, whose stubs jump to `routine`, and
/// returns with both linked from the `ret` that comes before the first stub.
fn returns_from_nested_frames(code: &mut Code, routine: &'static str) {
    opens_a_frame(code, "one");
    opens_a_frame(code, "two");
    code.place("end").put(&[0xc3]);
    code.place("one").jump(routine).short(0xeb, "end");
    code.place("two").jump(routine).short(0xeb, "end");
}

/// Two frames linked through locals of EBP, each with the head that it found in its own slot.
const TWO_FRAMES: [u8; 43] = [
    // push ebp; mov ebp, esp; sub esp, 40h; mov eax, fs:[0]; mov [ebp-14h], eax;
    // lea eax, [ebp-14h]; mov fs:[0], eax
    0x55, 0x89, 0xe5, 0x83, 0xec, 0x40, 0x64, 0xa1, 0, 0, 0, 0, 0x89, 0x45, 0xec, 0x8d, 0x45, 0xec,
    0x64, 0xa3, 0, 0, 0, 0,
    // mov ecx, fs:[0]; mov [ebp-24h], ecx; lea eax, [ebp-24h]; mov fs:[0], eax
    0x64, 0x8b, 0x0d, 0, 0, 0, 0, 0x89, 0x4d, 0xdc, 0x8d, 0x45, 0xdc, 0x64, 0xa3, 0, 0, 0, 0,
];

/// The routines that return with a frame that they link.
const CLOSED: [(&str, Program); 53] = [
    (
        "one of two saved links or a constant, then that link again",
        |code| {
            code.put(&TWO_FRAMES);
            // `test byte ptr [ebp+8], 1; je one; mov edx, -1; jmp two; one: mov edx, [ebp-24h]`
            code.put(&[0xf6, 0x45, 0x08, 0x01]).short(0x74, "one");
            code.put(&[0xba, 0xff, 0xff, 0xff, 0xff]).short(0xeb, "two");
            code.place("one").put(&[0x8b, 0x55, 0xdc]);
            // `two: mov fs:[0], edx; mov ecx, [ebp-24h]; mov fs:[0], ecx`, then the epilogue
            code.place("two")
                .put(&[0x64, 0x89, 0x15, 0, 0, 0, 0, 0x8b, 0x4d, 0xdc]);
            code.put(&[0x64, 0x89, 0x0d, 0, 0, 0, 0, 0x89, 0xec, 0x5d, 0xc3]);
        },
    ),
    (
        "one of two saved links or a constant, the ways swapped",
        |code| {
            code.put(&TWO_FRAMES);
            // `test byte ptr [ebp+8], 1; je one; mov edx, [ebp-24h]; jmp two; one: mov edx, -1`
            code.put(&[0xf6, 0x45, 0x08, 0x01]).short(0x74, "one");
            code.put(&[0x8b, 0x55, 0xdc]).short(0xeb, "two");
            code.place("one").put(&[0xba, 0xff, 0xff, 0xff, 0xff]);
            // `two: mov fs:[0], edx; mov ecx, [ebp-24h]; mov fs:[0], ecx`, then the epilogue
            code.place("two")
                .put(&[0x64, 0x89, 0x15, 0, 0, 0, 0, 0x8b, 0x4d, 0xdc]);
            code.put(&[0x64, 0x89, 0x0d, 0, 0, 0, 0, 0x89, 0xec, 0x5d, 0xc3]);
        },
    ),
    (
        "frames in the form of a finally whose stubs jump to a routine of its own",
        |code| {
            returns_from_nested_frames(code, "own");
            code.align().place("own").put(&[0xc3]);
        },
    ),
    (
        "frames in the form of a finally whose continuation the flow does not find",
        |code| {
            returns_from_nested_frames(code, "handle finally");
        },
    ),
    (
        "the same, with a table whose bound is past the limit of the search",
        |code| {
            // cmp ecx, 1; ja more; 31 nop; jmp [ecx*4+table]
            code.put(&[0x83, 0xf9, 1]).short(0x77, "more");
            code.put(&[0x90; 31]);
            code.put(&[0xff, 0x24, 0x8d, 0, 0, 0, 0]).place("more");
            returns_from_nested_frames(code, "handle finally");
        },
    ),
    (
        "the RTL of Delphi, with fs:[edx] on the frame of the caller",
        |code| {
            // xor edx, edx; lea eax, [ebp-12]; mov ecx, fs:[edx]; mov fs:[edx], eax; mov [eax], ecx
            code.put(&[0x31, 0xd2, 0x8d, 0x45, 0xf4, 0x64, 0x8b, 0x0a]);
            code.put(&[0x64, 0x89, 0x02, 0x89, 0x08, 0xc3]);
        },
    ),
    ("the prolog of __try of the Microsoft compiler", |code| {
        // push imm32; push dword fs:[0]; mov eax, [esp+10h]; mov [esp+10h], ebp;
        // lea ebp, [esp+10h]; sub esp, eax; lea eax, [ebp-10h]; mov fs:[0], eax
        code.put(&[0x68, 0, 0, 0, 0, 0x64, 0xff, 0x35, 0, 0, 0, 0]);
        code.put(&[
            0x8b, 0x44, 0x24, 0x10, 0x89, 0x6c, 0x24, 0x10, 0x8d, 0x6c, 0x24, 0x10,
        ]);
        code.put(&[0x2b, 0xe0, 0x8d, 0x45, 0xf0]).put(&LINK_EAX);
        code.put(&[0xc3]);
    }),
    ("the prolog of C++ of the Microsoft compiler", |code| {
        // push -1; push eax; mov eax, fs:[0]; push eax; mov eax, [esp+0Ch]; mov fs:[0], esp;
        // mov [esp+0Ch], ebp; lea ebp, [esp+0Ch]; push eax; ret
        code.put(&[
            0x6a, 0xff, 0x50, 0x64, 0xa1, 0, 0, 0, 0, 0x50, 0x8b, 0x44, 0x24, 0x0c,
        ]);
        code.put(&LINK);
        code.put(&[0x89, 0x6c, 0x24, 0x0c, 0x8d, 0x6c, 0x24, 0x0c, 0x50, 0xc3]);
    }),
    (
        "an address copied and moved down, left by a jump through a register",
        |code| {
            // pop edx; mov eax, esp; sub eax, 8; mov ecx, eax; mov fs:[0], ecx; jmp edx
            code.put(&[0x5a, 0x8b, 0xc4, 0x83, 0xe8, 8, 0x8b, 0xc8]);
            code.put(&[0x64, 0x89, 0x0d, 0, 0, 0, 0, 0xff, 0xe2]);
        },
    ),
    ("an exchange with the head of the chain", |code| {
        // lea eax, [esp-8]; xchg fs:[0], eax
        code.put(&[0x8d, 0x44, 0x24, 0xf8, 0x64, 0x87, 0x05, 0, 0, 0, 0, 0xc3]);
    }),
    ("its own EBP", |code| {
        // push ebp; mov ebp, esp; mov fs:[0], ebp; pop ebp
        code.put(&[0x55, 0x8b, 0xec, 0x64, 0x89, 0x2d, 0, 0, 0, 0, 0x5d, 0xc3]);
    }),
    ("unlinked on one of its ways alone", |code| {
        // mov fs:[0], esp; test eax, eax; jz the ret; pop dword fs:[0]; ret
        code.put(&LINK).put(&[0x85, 0xc0, 0x74, 0x07]);
        code.put(&UNLINK).put(&[0xc3]);
    }),
    ("linked before a frame of its own that it closes", |code| {
        // push ebp; mov ebp, esp; mov fs:[0], esp; try/finally; mov esp, ebp; pop ebp
        code.put(&[0x55, 0x8b, 0xec]).put(&LINK);
        opens_a_frame(code, "finally");
        closes_a_frame(code, ["finally", "body", "next"]);
        code.put(&[0x8b, 0xe5, 0x5d, 0xc3]);
    }),
    ("linked after a frame of its own that it closes", |code| {
        code.put(&[0x55, 0x8b, 0xec]);
        opens_a_frame(code, "finally");
        closes_a_frame(code, ["finally", "body", "next"]);
        code.put(&LINK).put(&[0x8b, 0xe5, 0x5d, 0xc3]);
    }),
    ("a base that a mov zeroes", |code| {
        // mov edx, 0; mov fs:[edx], esp
        code.put(&[0xba, 0, 0, 0, 0, 0x64, 0x89, 0x22, 0xc3]);
    }),
    ("reads the head of the chain after linking", |code| {
        // mov fs:[0], esp; mov ecx, fs:[0]
        code.put(&LINK).put(&[0x64, 0x8b, 0x0d, 0, 0, 0, 0, 0xc3]);
    }),
    ("unlinked and linked again", |code| {
        code.put(&UNLINK).put(&LINK).put(&[0xc3]);
    }),
    ("left by a register jump with the frame linked", |code| {
        // mov fs:[0], esp; test eax, eax; jz 2; jmp eax; pop dword fs:[0]; ret
        code.put(&LINK).put(&[0x85, 0xc0, 0x74, 0x02, 0xff, 0xe0]);
        code.put(&UNLINK).put(&[0xc3]);
    }),
    (
        "the EBP of the Borland C++ compiler, moved by a word of the data",
        |code| {
            // mov ebx, ebp; add ebx, [word]; mov fs:[0], ebx
            code.put(&[0x8b, 0xdd, 0x03, 0x1d]).put(&WORD.to_le_bytes());
            code.put(&[0x64, 0x89, 0x1d, 0, 0, 0, 0, 0xc3]);
        },
    ),
    ("an address that the caller gave", |code| {
        code.put(&LINK_EAX).put(&[0xc3]);
    }),
    ("a copy of ESP that an and aligns", |code| {
        // mov eax, esp; and eax, -8
        code.put(&[0x8b, 0xc4, 0x83, 0xe0, 0xf8])
            .put(&LINK_EAX)
            .put(&[0xc3]);
    }),
    ("an address of the stack from another block", |code| {
        // mov eax, esp; jmp to the next instruction; mov fs:[0], eax
        code.put(&[0x8b, 0xc4, 0xeb, 0]);
        code.put(&LINK_EAX).put(&[0xc3]);
    }),
    ("a zero of the base from another block", |code| {
        // xor edx, edx; jmp to the next instruction; mov fs:[edx], esp
        code.put(&[0x31, 0xd2, 0xeb, 0, 0x64, 0x89, 0x22, 0xc3]);
    }),
    ("what a call leaves in EAX", |code| {
        // call next; mov fs:[0], eax
        code.call("handle any");
        code.put(&LINK_EAX).put(&[0xc3]);
    }),
    ("a register loaded on one way alone", |code| {
        // test ecx, ecx; je over `pop eax`; mov fs:[0], eax
        code.put(&[0x85, 0xc9, 0x74, 1, 0x58])
            .put(&LINK_EAX)
            .put(&[0xc3]);
    }),
    ("half of a register loaded", |code| {
        // pop eax; mov ax, [esp]
        code.put(&[0x58, 0x66, 0x8b, 0x04, 0x24])
            .put(&LINK_EAX)
            .put(&[0xc3]);
    }),
    (
        "the head read under its own link and written back",
        |code| {
            // mov fs:[0], esp; mov eax, fs:[0]; mov fs:[0], eax
            code.put(&LINK).put(&[0x64, 0xa1, 0, 0, 0, 0]);
            code.put(&LINK_EAX).put(&[0xc3]);
        },
    ),
    ("linked twice and unlinked once", |code| {
        code.put(&LINK).put(&LINK).put(&UNLINK).put(&[0xc3]);
    }),
    ("linked in a loop", |code| {
        // mov fs:[0], esp; dec ecx; jne to the link; pop dword fs:[0]
        code.put(&LINK).put(&[0x49, 0x75, 0xf6]);
        code.put(&UNLINK).put(&[0xc3]);
    }),
    ("more frames at a time than are counted", |code| {
        for _ in 0..4 {
            code.put(&LINK);
        }
        for _ in 0..4 {
            code.put(&UNLINK);
        }
        code.put(&[0xc3]);
    }),
    ("a base that a sub zeroes", |code| {
        // sub ecx, ecx; mov fs:[ecx], esp
        code.put(&[0x2b, 0xc9, 0x64, 0x89, 0x21, 0xc3]);
    }),
    ("a base that an and zeroes", |code| {
        // and ecx, 0; mov fs:[ecx], esp
        code.put(&[0x83, 0xe1, 0x00, 0x64, 0x89, 0x21, 0xc3]);
    }),
    ("a base that the caller gave", |code| {
        // mov fs:[ecx], esp
        code.put(&[0x64, 0x89, 0x21, 0xc3]);
    }),
    ("a base that is not zero", |code| {
        // mov edx, 4; mov fs:[edx], esp
        code.put(&[0xba, 4, 0, 0, 0, 0x64, 0x89, 0x22, 0xc3]);
    }),
    ("an index past the zeroed base", |code| {
        // xor edx, edx; mov fs:[edx+ecx*4], esp
        code.put(&[0x31, 0xd2, 0x64, 0x89, 0x24, 0x8a, 0xc3]);
    }),
    ("a base that is zeroed by half", |code| {
        // xor dx, dx; mov fs:[edx], esp
        code.put(&[0x66, 0x31, 0xd2, 0x64, 0x89, 0x22, 0xc3]);
    }),
    ("a zero of the base that a call loses", |code| {
        // xor edx, edx; call next; mov fs:[edx], esp
        code.put(&[0x31, 0xd2]).call("handle any");
        code.put(&[0x64, 0x89, 0x22, 0xc3]);
    }),
    ("a link that a constant hides and a pop puts back", |code| {
        // mov fs:[0], esp; push dword fs:[0]; mov fs:[0], esp; mov dword fs:[0], -1
        code.put(&LINK)
            .put(&[0x64, 0xff, 0x35, 0, 0, 0, 0])
            .put(&LINK);
        code.put(&[0x64, 0xc7, 0x05, 0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff]);
        code.put(&UNLINK).put(&[0xc3]);
    }),
    (
        "a constant inside a frame of its own, over a link",
        |code| {
            // push ebp; mov ebp, esp; mov fs:[0], esp; try; mov dword fs:[0], 0; finally
            code.put(&[0x55, 0x8b, 0xec]).put(&LINK);
            opens_a_frame(code, "finally");
            code.put(&[0x64, 0xc7, 0x05, 0, 0, 0, 0, 0, 0, 0, 0]);
            closes_a_frame(code, ["finally", "body", "next"]);
            code.put(&[0x8b, 0xe5, 0x5d, 0xc3]);
        },
    ),
    ("a link by an index", |code| {
        // mov fs:[ecx*1+4], esp; ret
        code.put(&[0x64, 0x89, 0x24, 0x0d, 4, 0, 0, 0, 0xc3]);
    }),
    ("half of the saved link put back", |code| {
        // push dword fs:[0]; mov fs:[0], esp; pop eax; mov fs:[0], ax; ret
        code.put(&[0x64, 0xff, 0x35, 0, 0, 0, 0]).put(&LINK);
        code.put(&[0x58, 0x66, 0x64, 0xa3, 0, 0, 0, 0, 0xc3]);
    }),
    ("what a call may have changed written to the head", |code| {
        // push dword fs:[0]; mov fs:[0], esp; mov eax, [esp]; call; mov fs:[0], eax; ret
        code.put(&[0x64, 0xff, 0x35, 0, 0, 0, 0]).put(&LINK);
        code.put(&[0x8b, 0x04, 0x24]).call("handle any");
        code.put(&LINK_EAX).put(&[0xc3]);
    }),
    ("a constant in a register that hides a link", |code| {
        // push dword fs:[0]; mov fs:[0], esp, twice; mov eax, -1; mov fs:[0], eax
        for _ in 0..2 {
            code.put(&[0x64, 0xff, 0x35, 0, 0, 0, 0]).put(&LINK);
        }
        code.put(&[0xb8, 0xff, 0xff, 0xff, 0xff]).put(&LINK_EAX);
        code.put(&UNLINK).put(&[0x83, 0xc4, 0x04, 0xc3]);
    }),
    ("a frame at an address that the caller passes", |code| {
        // mov eax, [esp+4]; mov ecx, fs:[0]; mov [eax], ecx; mov fs:[0], eax; ret 4
        code.put(&[0x8b, 0x44, 0x24, 0x04, 0x64, 0x8b, 0x0d, 0, 0, 0, 0]);
        code.put(&[0x89, 0x08])
            .put(&LINK_EAX)
            .put(&[0xc2, 0x04, 0x00]);
    }),
    (
        "a constant copied to another register that hides a link",
        |code| {
            // push dword fs:[0]; mov fs:[0], esp, twice; mov eax, -1; mov edx, eax; mov fs:[0], edx
            for _ in 0..2 {
                code.put(&[0x64, 0xff, 0x35, 0, 0, 0, 0]).put(&LINK);
            }
            code.put(&[0xb8, 0xff, 0xff, 0xff, 0xff, 0x8b, 0xd0]);
            code.put(&[0x64, 0x89, 0x15, 0, 0, 0, 0]);
            code.put(&UNLINK).put(&[0x83, 0xc4, 0x04, 0xc3]);
        },
    ),
    ("a copy of ESP that a xor changes", |code| {
        // mov eax, esp; xor eax, ecx
        code.put(&[0x8b, 0xc4, 0x33, 0xc1])
            .put(&LINK_EAX)
            .put(&[0xc3]);
    }),
    (
        "the head read inside a frame of an except and linked after it",
        |code| {
            opens_a_frame(code, "except");
            // mov ebx, fs:[0]; xor eax, eax; pop edx; pop ecx; pop ecx; mov fs:[eax], edx;
            // jmp after
            code.put(&[0x64, 0x8b, 0x1d, 0, 0, 0, 0]);
            code.put(&[0x33, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10])
                .short(0xeb, "after");
            code.place("except").jump("handle any");
            code.put(&[0xc3]);
            // mov fs:[0], ebx; pop ebp; ret
            code.place("after")
                .put(&[0x64, 0x89, 0x1d, 0, 0, 0, 0, 0x5d, 0xc3]);
        },
    ),
    ("a constant over a link on the way that goes on", |code| {
        // `test eax, eax; jz x; mov fs:[0], esp; mov dword fs:[0], -1; jmp m; x: nop`
        code.put(&[0x85, 0xc0]).short(0x74, "x").put(&LINK);
        code.put(&CONSTANT).short(0xeb, "m").place("x").put(&[0x90]);
        code.place("m").put(&LINK).put(&UNLINK).put(&[0xc3]);
    }),
    ("a constant over a link on the way that jumps", |code| {
        // `test eax, eax; jz x; jmp m; x: mov fs:[0], esp; mov dword fs:[0], -1`
        code.put(&[0x85, 0xc0]).short(0x74, "x").short(0xeb, "m");
        code.place("x").put(&LINK).put(&CONSTANT);
        code.place("m").put(&LINK).put(&UNLINK).put(&[0xc3]);
    }),
    ("a constant on one way alone over a link", |code| {
        // `mov fs:[0], esp; test eax, eax; jz x; mov ecx, [esp]; jmp m; x: mov ecx, -1;`
        // `m: mov fs:[0], ecx; pop dword fs:[0]; ret`
        code.put(&LINK).put(&[0x85, 0xc0]).short(0x74, "x");
        code.put(&[0x8b, 0x0c, 0x24]).short(0xeb, "m");
        code.place("x").put(&[0xb9, 0xff, 0xff, 0xff, 0xff]);
        code.place("m").put(&[0x64, 0x89, 0x0d, 0, 0, 0, 0]);
        code.put(&UNLINK).put(&[0xc3]);
    }),
    (
        "four frames linked in a block before the first is unlinked",
        |code| {
            for _ in 0..4 {
                code.put(&[0x64, 0xff, 0x35, 0, 0, 0, 0]).put(&LINK);
            }
            code.short(0xeb, "unlinks").place("unlinks");
            for _ in 0..4 {
                code.put(&UNLINK).put(&[0x83, 0xc4, 0x04]);
            }
            code.put(&[0xc3]);
        },
    ),
    ("linked in the block of an except of its own", |code| {
        opens_a_frame(code, "except");
        // xor eax, eax; pop edx; pop ecx; pop ecx; mov fs:[eax], edx; jmp after
        code.put(&[0x33, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10])
            .short(0xeb, "after");
        code.place("except").jump("handle any");
        code.put(&LINK).put(&[0xc3]);
        code.place("after").put(&[0xc3]);
    }),
    ("left by a jump to another function", |code| {
        // mov fs:[0], esp; test eax, eax; jz other; pop dword fs:[0]; ret
        code.put(&LINK).put(&[0x85, 0xc0]).short(0x74, "other");
        code.put(&UNLINK).put(&[0xc3]);
        code.align().place("other").put(&[0xc3]);
    }),
];

#[test]
fn a_call_of_a_routine_that_returns_with_a_frame_linked_refuses_the_function() {
    for (name, routine) in CLOSED {
        let code = calling(routine);
        println!("{name}");
        refused(edi(&code));
    }
}

/// The routines that do not return with a frame that they link, or that link none.
const KEPT: [(&str, Program); 22] = [
    ("opens a finally frame inside another one", |code| {
        opens_a_frame(code, "one");
        opens_a_frame(code, "two");
        closes_a_frame(code, ["two", "second body", "after two"]);
        closes_a_frame(code, ["one", "first body", "after one"]);
        code.put(&[0xc3]);
    }),
    ("unlinks what it loads", |code| {
        // mov ecx, [ebp-10h]; mov fs:[0], ecx
        code.put(&[0x8b, 0x4d, 0xf0, 0x64, 0x89, 0x0d, 0, 0, 0, 0, 0xc3]);
    }),
    ("unlinks by a pop", |code| {
        code.put(&UNLINK).put(&[0xc3]);
    }),
    ("links and unlinks on its only way", |code| {
        // mov fs:[0], esp; mov ecx, [esp]; mov fs:[0], ecx
        code.put(&LINK);
        code.put(&[0x8b, 0x0c, 0x24, 0x64, 0x89, 0x0d, 0, 0, 0, 0, 0xc3]);
    }),
    ("links and unlinks on every way", |code| {
        // mov fs:[0], esp; test eax, eax; jz 9; pop dword fs:[0]; ret; pop dword fs:[0]; ret
        code.put(&LINK).put(&[0x85, 0xc0, 0x74, 0x08]);
        code.put(&UNLINK).put(&[0xc3]).put(&UNLINK).put(&[0xc3]);
    }),
    ("writes another word of the block of the thread", |code| {
        // mov fs:[4], esp
        code.put(&[0x64, 0x89, 0x25, 4, 0, 0, 0, 0xc3]);
    }),
    ("writes a value loaded from the stack address", |code| {
        // mov eax, esp; mov eax, [ecx]; mov fs:[0], eax
        code.put(&[0x8b, 0xc4, 0x8b, 0x01])
            .put(&LINK_EAX)
            .put(&[0xc3]);
    }),
    (
        "unlinks by a register that it loaded in another block",
        |code| {
            // mov fs:[0], esp; pop ecx; jmp to the next instruction; mov fs:[0], ecx
            code.put(&LINK).put(&[0x59, 0xeb, 0]);
            code.put(&[0x64, 0x89, 0x0d, 0, 0, 0, 0, 0xc3]);
        },
    ),
    (
        "writes back the head that it read before it linked",
        |code| {
            // mov eax, fs:[0]; mov fs:[0], esp; mov fs:[0], eax
            code.put(&[0x64, 0xa1, 0, 0, 0, 0]).put(&LINK);
            code.put(&LINK_EAX).put(&[0xc3]);
        },
    ),
    ("writes a constant", |code| {
        // mov dword fs:[0], -1
        code.put(&[0x64, 0xc7, 0x05, 0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff, 0xc3]);
    }),
    ("unlinks before a frame of its own", |code| {
        // push ebp; mov ebp, esp; mov ecx, [ebp+8]; mov fs:[0], ecx; try/finally
        code.put(&[
            0x55, 0x8b, 0xec, 0x8b, 0x4d, 8, 0x64, 0x89, 0x0d, 0, 0, 0, 0,
        ]);
        opens_a_frame(code, "finally");
        closes_a_frame(code, ["finally", "body", "next"]);
        code.put(&[0x8b, 0xe5, 0x5d, 0xc3]);
    }),
    ("compares the head of the chain with its stack", |code| {
        // pop dword fs:[0]; cmp fs:[0], esp
        code.put(&UNLINK).put(&[0x64, 0x39, 0x25, 0, 0, 0, 0, 0xc3]);
    }),
    ("writes the address 0 of the data", |code| {
        // pop dword fs:[0]; xor edx, edx; mov [edx], esp
        code.put(&UNLINK).put(&[0x31, 0xd2, 0x89, 0x22, 0xc3]);
    }),
    ("has a frame of its own alone", |code| {
        code.put(&[0x55, 0x8b, 0xec]);
        opens_a_frame(code, "finally");
        closes_a_frame(code, ["finally", "body", "next"]);
        code.put(&[0x8b, 0xe5, 0x5d, 0xc3]);
    }),
    ("links and never returns", |code| {
        // mov fs:[0], esp; call RaiseExcept
        code.put(&LINK).call("raise");
    }),
    ("reads the head of the chain", |code| {
        // mov eax, fs:[0]
        code.put(&[0x64, 0xa1, 0, 0, 0, 0, 0xc3]);
    }),
    ("a write at a base of zero and past the head", |code| {
        // xor eax, eax; mov fs:[eax+4], esp; ret
        code.put(&[0x33, 0xc0, 0x64, 0x89, 0x60, 0x04, 0xc3]);
    }),
    (
        "a link loaded over a register that held a constant",
        |code| {
            // mov eax, 1; push dword fs:[0]; mov fs:[0], esp, twice; pop eax; mov fs:[0], eax;
            // add esp, 4; pop dword fs:[0]; add esp, 4; ret
            code.put(&[0xb8, 1, 0, 0, 0]);
            for _ in 0..2 {
                code.put(&[0x64, 0xff, 0x35, 0, 0, 0, 0]).put(&LINK);
            }
            code.put(&[0x58]).put(&LINK_EAX).put(&[0x83, 0xc4, 0x04]);
            code.put(&UNLINK).put(&[0x83, 0xc4, 0x04, 0xc3]);
        },
    ),
    ("a base that a mov zeroes, in a copy of it", |code| {
        // mov ecx, 0; mov edx, ecx; push dword fs:[0]; mov fs:[0], esp; pop eax;
        // mov fs:[edx], eax; ret
        code.put(&[0xb9, 0, 0, 0, 0, 0x8b, 0xd1]);
        code.put(&[0x64, 0xff, 0x35, 0, 0, 0, 0]).put(&LINK);
        code.put(&[0x58, 0x64, 0x89, 0x02, 0xc3]);
    }),
    ("links and unlinks around a finally frame", |code| {
        code.put(&[0x64, 0xff, 0x35, 0, 0, 0, 0]).put(&LINK);
        opens_a_frame(code, "one");
        closes_a_frame(code, ["one", "body", "after"]);
        code.put(&UNLINK).put(&[0x83, 0xc4, 0x04, 0xc3]);
    }),
    ("the two saved links put back in turn", |code| {
        code.put(&TWO_FRAMES);
        // mov edx, [ebp-24h]; mov fs:[0], edx; mov ecx, [ebp-14h]; mov fs:[0], ecx;
        // mov esp, ebp; pop ebp; ret
        code.put(&[0x8b, 0x55, 0xdc, 0x64, 0x89, 0x15, 0, 0, 0, 0]);
        code.put(&[0x8b, 0x4d, 0xec, 0x64, 0x89, 0x0d, 0, 0, 0, 0]);
        code.put(&[0x89, 0xec, 0x5d, 0xc3]);
    }),
    (
        "an unlink before a jump by a table that the flow cannot read",
        |code| {
            // pop dword fs:[0]; jmp dword [eax * 4 + word]
            code.put(&UNLINK)
                .put(&[0xff, 0x24, 0x85])
                .put(&WORD.to_le_bytes());
        },
    ),
];

#[test]
fn a_call_of_a_routine_that_returns_with_no_frame_linked_keeps_the_answer() {
    for (name, routine) in KEPT {
        let code = calling(routine);
        println!("{name}");
        gives_one(edi(&code));
    }
}

/// A link through `fs:[edx]` by itself, which the programs below place in other ways.
fn linker(code: &mut Code) {
    code.put(&LINK).put(&[0xc3]);
}

/// The forms that the rule does not see, each with the answer that it still gives.
const OPEN: [(&str, Program); 11] = [
    ("the address goes by the memory", |code| {
        caller(code, |code| {
            code.call("callee");
        });
        // mov [word], esp; mov eax, [word]; mov fs:[0], eax
        code.align().place("callee").put(&[0x89, 0x25]);
        code.put(&WORD.to_le_bytes())
            .put(&[0xa1])
            .put(&WORD.to_le_bytes());
        code.put(&LINK_EAX).put(&[0xc3]);
    }),
    (
        "the address goes by the stack to a register and to the head",
        |code| {
            caller(code, |code| {
                code.call("callee");
            });
            // push esp; pop eax; mov fs:[0], eax; push esp; pop dword fs:[0]
            code.align()
                .place("callee")
                .put(&[0x54, 0x58])
                .put(&LINK_EAX);
            code.put(&[0x54]).put(&UNLINK).put(&[0xc3]);
        },
    ),
    ("the head stored under the link and loaded again", |code| {
        caller(code, |code| {
            code.call("callee");
        });
        // mov fs:[0], esp; mov eax, fs:[0]; mov [word], eax; mov eax, [word]; mov fs:[0], eax
        code.align().place("callee").put(&LINK);
        code.put(&[0x64, 0xa1, 0, 0, 0, 0, 0xa3]);
        code.put(&WORD.to_le_bytes()).put(&[0xa1]);
        code.put(&WORD.to_le_bytes()).put(&LINK_EAX).put(&[0xc3]);
    }),
    ("the chain is written through the TEB", |code| {
        caller(code, |code| {
            code.call("callee");
        });
        // mov eax, fs:[18h]; mov [eax], esp
        code.align().place("callee");
        code.put(&[0x64, 0xa1, 0x18, 0, 0, 0, 0x89, 0x20, 0xc3]);
    }),
    ("the same link is put back twice", |code| {
        caller(code, |code| {
            code.call("callee");
        });
        // push dword fs:[0]; mov fs:[0], esp, twice; mov eax, [esp]; mov fs:[0], eax, twice
        code.align().place("callee");
        for _ in 0..2 {
            code.put(&[0x64, 0xff, 0x35, 0, 0, 0, 0]).put(&LINK);
        }
        code.put(&[0x8b, 0x04, 0x24]).put(&LINK_EAX).put(&LINK_EAX);
        code.put(&[0x83, 0xc4, 0x08, 0xc3]);
    }),
    ("the routine is called through a register", |code| {
        caller(code, |code| {
            // mov eax, callee; call eax
            code.address(&[0xb8], "callee").put(&[0xff, 0xd0]);
        });
        linker(code.align().place("callee"));
    }),
    ("the link is two calls below", |code| {
        caller(code, |code| {
            code.call("middle");
        });
        code.align().place("middle").call("callee").put(&[0xc3]);
        linker(code.align().place("callee"));
    }),
    ("the routine jumps to the one that links", |code| {
        caller(code, |code| {
            code.call("middle");
        });
        // `other` is exported, so the jump leaves `middle`
        code.align().place("middle").jump("other");
        linker(code.align().place("other"));
    }),
    ("the frame linked has a form that the flow holds", |code| {
        caller(code, |code| {
            code.call("callee");
        });
        // an opening of the form of Delphi; mov eax, [esp+12]; push eax; ret
        code.align().place("callee");
        opens_a_frame(code, "stub");
        code.put(&[0x8b, 0x44, 0x24, 0x0c, 0x50, 0xc3]);
        code.place("stub").jump("handle any").put(&[0xc3]);
    }),
    ("the routine returns from inside a finally frame", |code| {
        caller(code, |code| {
            code.call("callee");
        });
        // push ebp; mov ebp, esp; try; mov esp, ebp; pop ebp; ret, before the closing
        code.align().place("callee").put(&[0x55, 0x8b, 0xec]);
        opens_a_frame(code, "finally");
        code.put(&[0x8b, 0xe5, 0x5d, 0xc3]);
        closes_a_frame(code, ["finally", "body", "next"]);
        code.put(&[0xc3]);
    }),
    (
        "a link inside a finally frame written as its unlinking",
        |code| {
            caller(code, |code| {
                code.call("callee");
            });
            // push dword fs:[eax]; mov ecx, esp; mov fs:[eax], ecx inside the frame, which the
            // closing takes for its own link
            code.align().place("callee");
            opens_a_frame(code, "finally");
            code.put(&[0x64, 0xff, 0x30, 0x8b, 0xcc, 0x64, 0x89, 0x08]);
            closes_a_frame(code, ["finally", "body", "next"]);
            code.put(&[0x5d, 0xc3]);
        },
    ),
];

#[test]
fn the_forms_that_are_not_seen_keep_their_answer() {
    for (name, program) in OPEN {
        let mut code = Code::default();
        program(&mut code);
        runtime(&mut code);
        println!("{name}");
        gives_one(edi(&code));
    }
}

/// The function writes another handler in a frame of its own, so what runs then is not in its flow.
#[test]
fn a_frame_of_its_own_with_another_handler_refuses_the_function() {
    let mut code = Code::default();
    code.place("start")
        .put(&[0x55, 0x8b, 0xec, 0xbf, 1, 0, 0, 0]);
    opens_a_frame(&mut code, "finally");
    // mov dword [esp+4], 0
    code.put(&[0xc7, 0x44, 0x24, 4, 0, 0, 0, 0]);
    // asked inside the frame, before the way through its handler joins
    code.place("back");
    closes_a_frame(&mut code, ["finally", "body", "next"]);
    code.put(&[0x8b, 0xe5, 0x5d, 0xc3]);
    runtime(&mut code);
    let cause = DegradeCause::HandlerReplaced(HypothesisSet::EMPTY);
    assert_eq!(edi(&code).evidence(), Evidence::Degraded(cause));
}

/// A way that the flow lacks may leave the frame linked, so a routine whose flow is partial and
/// links is taken to.
#[test]
fn a_flow_that_lacks_ways_cannot_show_that_each_one_unlinks() {
    // `mov fs:[0], esp; test eax, eax; jz bad; pop dword fs:[0]; ret; bad: an invalid opcode`
    refused(edi(&calling(|code| {
        code.put(&LINK).put(&[0x85, 0xc0]).short(0x74, "bad");
        code.put(&UNLINK).put(&[0xc3]);
        code.place("bad").put(&[0xff, 0xff]);
    })));
}

/// Limits of a session whose ceiling of one flow refuses a routine of 8 000 instructions.
fn one_flow_alone_is_short() -> CfgLimits {
    CfgLimits {
        flow_work: 4_000,
        ..CfgLimits::for_budget(&Budget::default(), 0x1000)
    }
}

/// A routine of 8 000 instructions.
fn large(code: &mut Code) {
    code.align().place("large").put(&[0x90; 8000]).put(&[0xc3]);
}

/// The way that the flow lacks is before the links, and each way that it has unlinks them.
#[test]
fn a_flow_that_lacks_a_way_before_the_links_refuses_too() {
    // `test eax, eax; jz bad; mov fs:[0], esp twice; pop dword fs:[0] twice; ret; bad: ff ff`
    refused(edi(&calling(|code| {
        code.put(&[0x85, 0xc0]).short(0x74, "bad");
        code.put(&LINK).put(&LINK).put(&UNLINK).put(&UNLINK);
        code.put(&[0xc3]).place("bad").put(&[0xff, 0xff]);
    })));
}

/// The link of a callee is told even after a call whose effect a quota refused.
#[test]
fn a_link_is_told_before_a_quota_of_another_call() {
    let mut code = Code::default();
    caller(&mut code, |code| {
        code.call("large").call("callee");
    });
    large(&mut code);
    linker(code.align().place("callee"));
    runtime(&mut code);
    let data = image_of(&code).build();
    let session = Some(one_flow_alone_is_short());
    refused(answers(
        &data,
        session,
        code.at("start"),
        code.at("back"),
        EDI,
    ));
}

/// The flow of a target that a quota cut is not kept as one that links nothing for the bodies
/// that call the target.
#[test]
fn a_target_that_a_quota_cut_is_not_kept_as_linking_nothing() {
    let mut code = Code::default();
    caller(&mut code, |code| {
        code.call("large").call("middle");
    });
    code.align().place("middle").call("large").put(&[0xc3]);
    large(&mut code);
    runtime(&mut code);
    let middle = effects_within(&code, one_flow_alone_is_short())[1];
    assert!(
        matches!(middle.body, BodyInfo::Refused(BodyRefusal::Exhausted(_))),
        "{:?}",
        middle.body
    );
}

/// A body whose callee a quota leaves unknown proves nothing.
#[test]
fn a_body_whose_callee_a_quota_refused_proves_nothing() {
    let mut code = Code::default();
    caller(&mut code, |code| {
        code.call("middle");
    });
    code.align().place("middle").call("large").put(&[0xc3]);
    large(&mut code);
    runtime(&mut code);
    let full = effects(&code)[0];
    assert!(matches!(full.body, BodyInfo::Facts(_)), "{:?}", full.body);
    let short = effects_within(&code, one_flow_alone_is_short())[0];
    assert!(
        matches!(short.body, BodyInfo::Refused(BodyRefusal::Exhausted(_))),
        "{:?}",
        short.body
    );
}

/// Each way of the routine unlinks, and its flow, which lacks a way, cannot show it. Who calls the
/// routine takes the answer of the flow, and a body that calls it takes both answers, whichever
/// of the questions comes first. The body of a middle shows that it removes 4 bytes, so that its
/// caller pops the value that it pushed before the argument.
#[test]
fn what_a_body_takes_of_a_routine_does_not_depend_on_the_order_of_the_questions() {
    let mut code = Code::default();
    // push ebp; mov ebp, esp; mov edi, 1; push edi; push eax; call a middle; pop esi
    let through = |code: &mut Code, name, middle, back| {
        code.align()
            .place(name)
            .put(&[0x55, 0x8b, 0xec, 0xbf, 1, 0, 0, 0, 0x57, 0x50]);
        code.call(middle)
            .put(&[0x5e])
            .place(back)
            .put(&[0x8b, 0xe5, 0x5d, 0xc3]);
    };
    through(&mut code, "start", "middle", "back");
    for middle in ["middle", "second middle"] {
        code.align().place(middle).call("callee").put(&[0xc2, 4, 0]);
    }
    // `test eax, eax; jz bad; mov fs:[0], esp; pop dword fs:[0]; ret; bad: ff ff`
    code.align().place("callee").put(&[0x85, 0xc0]);
    code.short(0x74, "bad").put(&LINK).put(&UNLINK).put(&[0xc3]);
    code.place("bad").put(&[0xff, 0xff]);
    code.align().place("other");
    code.put(&[0x55, 0x8b, 0xec, 0xbf, 1, 0, 0, 0]);
    code.call("callee")
        .place("other back")
        .put(&[0x8b, 0xe5, 0x5d, 0xc3]);
    through(&mut code, "third", "second middle", "third back");
    runtime(&mut code);
    let data = image_of(&code).build();
    let query = |function, point, register| ValueQuery {
        function: va(code.at(function)),
        point: Point::Before(va(code.at(point))),
        location: Location::Reg(register),
    };
    let of_the_body = query("start", "back", ESI);
    let of_the_call = query("other", "other back", EDI);
    let of_another_body = query("third", "third back", ESI);
    let all = |order: [ValueQuery; 3]| {
        let mut budget = Budget::new(Limits::default());
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        order.map(|query| analysis.values(&[query]).unwrap().answers[0])
    };
    // the last question finds both answers kept
    let [body, call, another] = all([of_the_body, of_the_call, of_another_body]);
    gives_one(body);
    refused(call);
    gives_one(another);
    assert_eq!(
        all([of_the_call, of_the_body, of_another_body]),
        [call, body, another]
    );
}

#[test]
fn an_imported_routine_keeps_the_answer() {
    let mut code = Code::default();
    caller(&mut code, |code| {
        // call [SLOT]
        code.put(&[0xff, 0x15])
            .put(&(BASE as u32 + SLOT).to_le_bytes());
    });
    runtime(&mut code);
    let mut pe = image_of(&code);
    pe.import = Some(("@System@@Linker$qqrv".to_owned(), SLOT));
    let data = pe.build();
    gives_one(answers(&data, None, code.at("start"), code.at("back"), EDI));
}

/// The effects of the calls of the function at `start` of `code`.
fn effects(code: &Code) -> Vec<CallEffect> {
    let limits = CfgLimits::for_budget(&Budget::default(), 0x1000);
    effects_within(code, limits)
}

fn effects_within(code: &Code, limits: CfgLimits) -> Vec<CallEffect> {
    prepared(code, limits).0
}

/// [`effects_within`] with the counters of the preparation.
fn prepared(code: &Code, limits: CfgLimits) -> (Vec<CallEffect>, EffectStats) {
    prepared_if_paid(code, limits).unwrap()
}

/// [`prepared`], or nothing when `limits` do not pay the flow of `start` or the preparation.
fn prepared_if_paid(code: &Code, limits: CfgLimits) -> Option<(Vec<CallEffect>, EffectStats)> {
    prepared_image(&image_of(code).build(), code.at("start"), limits)
}

/// [`prepared_if_paid`] over the image of `data`, for the calls of the function at `start`.
fn prepared_image(
    data: &[u8],
    start: u32,
    limits: CfgLimits,
) -> Option<(Vec<CallEffect>, EffectStats)> {
    let mut budget = Budget::default();
    let image = PeView::parse(data, &mut budget).unwrap();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let classes = ClassIndex::discover(&image, &mut budget).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    let mut cfg = CfgBudget::new(&mut budget, limits);
    let mut flows = FlowCache::new();
    let start = va(start);
    let flow = flows
        .get(
            &image,
            &index,
            &imports,
            start,
            FlowOptions::LOCATE,
            &mut cfg,
        )
        .ok()?;
    let calls = flow.calls.clone();
    let mut cache = EffectCache::new();
    cache
        .prepare(
            &image, &index, &exports, &imports, &mut flows, &mut cfg, &calls,
        )
        .ok()?;
    let flow = flows
        .get(
            &image,
            &index,
            &imports,
            start,
            FlowOptions::LOCATE,
            &mut cfg,
        )
        .ok()?;
    let effects = calls
        .iter()
        .map(|call| cache.effect_of(flow, call).ok())
        .collect::<Option<_>>()?;
    Some((effects, cache.stats()))
}

/// `start` calling `middle`, which calls `callee` and removes 4 bytes of its caller.
fn through(routine: impl FnOnce(&mut Code)) -> Code {
    let mut code = Code::default();
    caller(&mut code, |code| {
        code.put(&[0x50]).call("middle");
    });
    code.align()
        .place("middle")
        .call("callee")
        .put(&[0xc2, 4, 0]);
    code.align().place("callee");
    routine(&mut code);
    runtime(&mut code);
    code
}

#[test]
fn a_body_that_calls_a_routine_that_returns_linked_proves_nothing() {
    let cause = BodyRefusal::NotExact(DegradeCause::FrameLinkedByCall);
    for (name, routine) in CLOSED {
        println!("{name}");
        let middle = effects(&through(routine))[0];
        assert_eq!(middle.body, BodyInfo::Refused(cause));
        assert!(!middle.links_frame);
        let callee = effects(&calling(routine))[0];
        assert!(callee.links_frame);
    }
    for (name, routine) in KEPT {
        println!("{name}");
        let middle = effects(&through(routine))[0];
        assert!(
            matches!(middle.body, BodyInfo::Facts(_)),
            "{:?}",
            middle.body
        );
        assert!(!effects(&calling(routine))[0].links_frame);
    }
}

/// The flow of a routine that a body calls is built only when the routine may link a frame.
#[test]
fn a_routine_that_writes_nothing_through_fs_is_not_built() {
    let limits = CfgLimits::for_budget(&Budget::default(), 0x1000);
    let flow_work = |routine: Program| prepared(&through(routine), limits).1.flow_work;
    let plain = flow_work(|code| {
        code.put(&[0xc3]);
    });
    let reads = flow_work(|code| {
        // mov eax, fs:[0]; ret
        code.put(&[0x64, 0xa1, 0, 0, 0, 0, 0xc3]);
    });
    assert_eq!(plain, reads);
    let linked = flow_work(|code| {
        linker(code);
    });
    assert!(plain < linked, "{plain} {linked}");
}

/// Ways in which the link lies where a look at the first bytes of the routine would not see it.
const FAR: [(&str, Program); 4] = [
    ("past the next function start", |code| {
        // jmp over an exported routine, to a link
        code.put(&[0xeb, 1]).place("near").put(&[0xc3]);
        linker(code);
    }),
    (
        "by a conditional branch past the next function start",
        |code| {
            // test eax, eax; jne over an exported routine; ret
            code.put(&[0x85, 0xc0, 0x75, 2, 0xc3]);
            code.place("near").put(&[0xc3]);
            linker(code);
        },
    ),
    ("after other prefixes", |code| {
        // `ds:` before the `fs:` that counts, on push dword fs:[eax] and on mov fs:[eax], esp
        code.put(&[0x55, 0x8b, 0xec, 0x33, 0xc0, 0x55])
            .address(&[0x68], "handler_of_it")
            .put(&[0x3e, 0x64, 0xff, 0x30, 0x3e, 0x64, 0x89, 0x20, 0x5d, 0xc3]);
        code.place("handler_of_it").put(&[0x31, 0xc0, 0xc3]);
    }),
    ("past what the reading covers", |code| {
        code.put(&[0x90; 1_100]);
        linker(code);
    }),
];

#[test]
fn a_link_far_from_the_start_of_the_routine_is_found() {
    for (name, routine) in FAR {
        println!("{name}");
        assert!(effects(&calling(routine))[0].links_frame);
        let cause = BodyRefusal::NotExact(DegradeCause::FrameLinkedByCall);
        assert_eq!(effects(&through(routine))[0].body, BodyInfo::Refused(cause));
    }
}

#[test]
fn a_body_whose_callees_are_prepared_already_proves_nothing() {
    let mut code = Code::default();
    caller(&mut code, |code| {
        code.call("callee").call("middle");
    });
    code.align().place("middle").call("callee").put(&[0xc3]);
    linker(code.align().place("callee"));
    runtime(&mut code);
    let cause = BodyRefusal::NotExact(DegradeCause::FrameLinkedByCall);
    let found = effects(&code);
    assert!(found[0].links_frame);
    assert_eq!(found[1].body, BodyInfo::Refused(cause));
}

/// A quota never leaves a value across such a call. It leaves the answer incomplete until the
/// link is found.
#[test]
fn no_quota_gives_a_value_across_a_call_that_returns_linked() {
    let code = calling(CLOSED[0].1);
    let data = image_of(&code).build();
    let defaults = CfgLimits::for_budget(&Budget::default(), 0x1000);
    let mut refusals = 0;
    let mut incomplete = 0;
    for work in 0..20_000 {
        let session = CfgLimits {
            session_work: work,
            ..defaults
        };
        let answer = answers(&data, Some(session), code.at("start"), code.at("back"), EDI);
        match answer.evidence() {
            Evidence::Incomplete(_) => incomplete += 1,
            Evidence::Degraded(DegradeCause::FrameLinkedByCall) => {
                refusals += 1;
                break;
            }
            _ => panic!("{work}: {answer:?}"),
        }
    }
    assert!(incomplete > 0 && refusals > 0, "{incomplete} {refusals}");
}

/// The constructor of `constructor_images` with `body` between its halves and the routines of
/// the RTL that a name tells.
fn constructing(body: impl FnOnce(&mut Code)) -> Code {
    let mut code = Code::default();
    constructor(&mut code, body);
    code.runtime("handler", &[0x33, 0xc0, 0xc3], &[0x33, 0xc0, 0xc3]);
    code
}

/// ESI before the `mov eax, esi` that ends the constructor.
fn of_the_constructor(code: &Code) -> ValueAnswer {
    let data = code.image(true).build();
    let end = code.at("end");
    answers(&data, None, code.at("start"), end, ESI)
}

#[test]
fn the_frame_of_class_create_in_a_constructor_is_explained() {
    let plain = of_the_constructor(&constructing(|_| {}));
    assert!(
        matches!(plain.evidence(), Evidence::Proven { .. }),
        "{plain:?}"
    );
}

#[test]
fn another_link_inside_a_constructor_refuses_it() {
    refused(of_the_constructor(&constructing(|code| {
        code.call("link");
    })));
}

#[test]
fn class_create_outside_a_constructor_refuses_the_function() {
    let mut code = Code::default();
    caller(&mut code, |code| {
        code.call("create");
    });
    code.runtime("handler", &[0x33, 0xc0, 0xc3], &[0x33, 0xc0, 0xc3]);
    let mut pe = Pe::new();
    pe.code(TEXT_RVA, &code.bytes());
    pe.export("@Unit1@Start$qqrv", code.at("start"));
    pe.export(constructor_images::CLASS_CREATE, code.at("create"));
    let data = pe.build();
    refused(answers(&data, None, code.at("start"), code.at("back"), EDI));
}

/// The closing of the frame takes the link out as well, and the rule does not see that, since it
/// reads no unlink inside a frame that the flow holds. The function is refused.
#[test]
fn a_link_inside_a_frame_of_the_routine_is_taken_to_stay() {
    refused(edi(&calling(|code| {
        // try; xor eax, eax; mov fs:[eax], esp; finally
        code.put(&[0x55, 0x8b, 0xec]);
        opens_a_frame(code, "finally");
        code.put(&[0x33, 0xc0, 0x64, 0x89, 0x20]);
        closes_a_frame(code, ["finally", "body", "next"]);
        code.put(&[0x8b, 0xe5, 0x5d, 0xc3]);
    })));
}

/// [`closes_a_frame`] with the closing by a pop.
fn closes_a_frame_by_pop(code: &mut Code, [handler, body, next]: [&'static str; 3]) {
    // pop dword fs:[0]; add esp, 8; push next
    code.put(&UNLINK).put(&[0x83, 0xc4, 0x08]);
    code.address(&[0x68], next).place(body).put(&[0x90, 0xc3]);
    code.place(handler).jump("handle finally").short(0xeb, body);
    code.place(next);
}

/// A routine with a finally frame that `close` closes, and `after` where its finally body goes on.
fn going_on_after(
    close: fn(&mut Code, [&'static str; 3]),
    after: &'static [u8],
) -> impl Fn(&mut Code) {
    move |code| {
        code.put(&[0x55, 0x8b, 0xec]);
        opens_a_frame(code, "finally");
        close(code, ["finally", "body", "next"]);
        code.put(after).put(&[0x8b, 0xe5, 0x5d, 0xc3]);
    }
}

/// What the code after the frame links is seen by both the reading and the flow, whichever way
/// the frame is closed.
#[test]
fn a_link_after_a_finally_body_is_seen_in_each_closing() {
    let cause = BodyRefusal::NotExact(DegradeCause::FrameLinkedByCall);
    for close in [closes_a_frame, closes_a_frame_by_pop] {
        for (after, links) in [(&LINK[..], true), (&[], false)] {
            let middle = effects(&through(going_on_after(close, after)))[0];
            let callee = effects(&calling(going_on_after(close, after)))[0];
            assert_eq!(callee.links_frame, links);
            match middle.body {
                BodyInfo::Facts(_) => assert!(!links),
                body => assert_eq!((body, links), (BodyInfo::Refused(cause), true)),
            }
        }
    }
}

/// A routine that links and unlinks on both its ways, which the reading leaves to the flow since
/// it loads the saved link before the ways part.
fn loaded_before_the_ways(code: &mut Code) {
    // mov fs:[0], esp; nop...; pop ecx; test eax, eax; jz; mov fs:[0], ecx; ret; the same
    code.put(&LINK)
        .put(&[0x90; 100])
        .put(&[0x59, 0x85, 0xc0, 0x74, 0x08]);
    for _ in 0..2 {
        code.put(&[0x64, 0x89, 0x0d, 0, 0, 0, 0, 0xc3]);
    }
}

/// A limit of a session, how to set it, where the values tried end and the step between them.
type Quota = (&'static str, fn(&mut CfgLimits, u64), u64, usize);

const QUOTAS: [Quota; 6] = [
    (
        "session_work",
        |limits, v| limits.session_work = v,
        60_000,
        127,
    ),
    ("flow_work", |limits, v| limits.flow_work = v, 30_000, 67),
    (
        "temp_live_bytes",
        |limits, v| limits.temp_live_bytes = v,
        200_000,
        409,
    ),
    (
        "total_live_bytes",
        |limits, v| limits.total_live_bytes = v,
        200_000,
        409,
    ),
    (
        "single_flow_bytes",
        |limits, v| limits.single_flow_bytes = v,
        100_000,
        211,
    ),
    (
        "redecode_work",
        |limits, v| limits.redecode_work = v,
        6_000,
        3,
    ),
];

/// A finally frame inside another, the form that most routines of Delphi with two of them have.
fn finally_inside_finally(code: &mut Code) {
    nested_finally(code, 1);
}

/// The same with more instructions than the reading takes, so that the flow tells.
fn finally_inside_finally_read_by_the_flow(code: &mut Code) {
    nested_finally(code, 1100);
}

fn nested_finally(code: &mut Code, nops: usize) {
    // push ebp; mov ebp, esp; two frames of finally, one inside the other; mov esp, ebp; pop ebp; ret
    code.put(&[0x55, 0x8b, 0xec]);
    opens_a_frame(code, "outer");
    opens_a_frame(code, "inner");
    code.put(&vec![0x90; nops]);
    closes_a_frame(code, ["inner", "inner body", "inner next"]);
    closes_a_frame(code, ["outer", "outer body", "outer next"]);
    code.put(&[0x8b, 0xe5, 0x5d, 0xc3]);
}

/// A quota that cuts the flow of a routine that unlinks what it links leaves the answer
/// incomplete, and never refused for a frame that is linked. Each quota is cut alone.
#[test]
fn what_a_quota_cut_is_not_taken_to_return_linked() {
    let routines: [(Program, usize); 3] = [
        (loaded_before_the_ways, 1),
        (finally_inside_finally, 1),
        (finally_inside_finally_read_by_the_flow, 8),
    ];
    for (at, (routine, coarse)) in routines.into_iter().enumerate() {
        let code = calling(routine);
        let data = image_of(&code).build();
        let through = through(routine);
        let defaults = CfgLimits::for_budget(&Budget::default(), 0x1000);
        let cause = BodyRefusal::NotExact(DegradeCause::FrameLinkedByCall);
        let (mut cut, mut proven, mut prepared_bodies) = (0, 0, 0);
        for (name, set, top, step) in QUOTAS {
            for value in (0..top).step_by(step * coarse) {
                let mut limits = defaults;
                set(&mut limits, value);
                let answer = answers(&data, Some(limits), code.at("start"), code.at("back"), EDI);
                match answer.evidence() {
                    Evidence::Incomplete(_) => cut += 1,
                    Evidence::Proven { .. } => proven += 1,
                    _ => panic!("{at} {name} {value}: {answer:?}"),
                }
                let Some((effects, _)) = prepared_if_paid(&through, limits) else {
                    continue;
                };
                prepared_bodies += 1;
                assert!(
                    effects.iter().all(|effect| !effect.links_frame),
                    "{at} {name} {value}"
                );
                assert!(
                    effects
                        .iter()
                        .all(|effect| effect.body != BodyInfo::Refused(cause)),
                    "{at} {name} {value}"
                );
            }
        }
        assert!(
            cut > 0 && proven > 0 && prepared_bodies > 0,
            "{at}: {cut} {proven} {prepared_bodies}"
        );
    }
}

/// The ceiling of one flow is the same in every session, so the answer about a function is the
/// same before and after a question about another.
#[test]
fn a_ceiling_of_one_flow_gives_the_same_answers_in_each_order() {
    let mut code = Code::default();
    // push ebp; mov ebp, esp; mov edi, 1; call a routine; mov esp, ebp; pop ebp; ret
    for (start, callee, back) in [("start", "long", "back"), ("second", "other", "after")] {
        code.align()
            .place(start)
            .put(&[0x55, 0x8b, 0xec, 0xbf, 1, 0, 0, 0]);
        code.call(callee).place(back).put(&[0x8b, 0xe5, 0x5d, 0xc3]);
    }
    loaded_before_the_ways(code.align().place("long"));
    code.align().place("other").call("long").put(&[0xc3]);
    runtime(&mut code);
    let data = image_of(&code).build();
    let query = |start, back| ValueQuery {
        function: va(code.at(start)),
        point: Point::Before(va(code.at(back))),
        location: Location::Reg(EDI),
    };
    let queries = [query("start", "back"), query("second", "after")];
    let defaults = CfgLimits::for_budget(&Budget::default(), 0x1000);
    for value in (0..30_000).step_by(97) {
        let limits = CfgLimits {
            flow_work: value,
            ..defaults
        };
        let asked = |order: [usize; 2]| {
            let mut budget = Budget::default();
            let view = PeView::parse(&data, &mut budget).unwrap();
            let mut analysis = Analysis::with_session_limits(&view, &mut budget, limits);
            let mut found = order.map(|at| {
                let answer = analysis.values(&[queries[at]]).unwrap().answers[0];
                (at, answer.evidence())
            });
            found.sort_by_key(|&(at, _)| at);
            found
        };
        assert_eq!(asked([0, 1]), asked([1, 0]), "{value}");
    }
}

/// A closing that the flow does not know keeps no answer across a link after it.
#[test]
fn a_closing_of_another_form_does_not_hide_a_link() {
    let routine = |code: &mut Code| {
        code.put(&[0x55, 0x8b, 0xec]);
        opens_a_frame(code, "finally");
        // xor eax, eax; pop edx; pop ecx; pop ecx; mov fs:[eax], edx; nop; push next
        code.put(&[0x33, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10, 0x90]);
        code.address(&[0x68], "next")
            .place("body")
            .put(&[0x90, 0xc3]);
        code.place("finally")
            .jump("handle finally")
            .short(0xeb, "body");
        code.place("next").put(&LINK).put(&[0x8b, 0xe5, 0x5d, 0xc3]);
    };
    refused(edi(&calling(routine)));
    let middle = effects(&through(routine))[0];
    assert!(
        !matches!(middle.body, BodyInfo::Facts(_)),
        "{:?}",
        middle.body
    );
}

/// The effects of the calls that `start` makes, one to each routine of `middles`, in their order.
fn effects_of_each(middles: &[&'static str], rest: impl FnOnce(&mut Code)) -> Vec<CallEffect> {
    let mut code = Code::default();
    caller(&mut code, |code| {
        for middle in middles {
            code.call(middle);
        }
    });
    code.align();
    rest(&mut code);
    runtime(&mut code);
    effects(&code)
}

const REFUSED: BodyInfo = BodyInfo::Refused(BodyRefusal::NotExact(DegradeCause::FrameLinkedByCall));

/// Two links put back in their order, which the reading leaves to the flow at the second.
fn two_frames_put_back(code: &mut Code) {
    for _ in 0..2 {
        code.put(&[0x64, 0xff, 0x35, 0, 0, 0, 0]).put(&LINK);
    }
    for _ in 0..2 {
        code.put(&UNLINK).put(&[0x83, 0xc4, 0x04]);
    }
}

#[test]
fn each_callee_of_a_body_is_asked() {
    let effects = effects_of_each(&["middle"], |code| {
        code.place("middle")
            .call("clean")
            .call("links")
            .put(&[0xc3])
            .align();
        code.place("clean").put(&[0xc3]).align();
        code.place("links").put(&LINK).put(&[0xc3]);
    });
    assert_eq!(effects[0].body, REFUSED);
}

#[test]
fn the_walk_of_one_routine_leaves_nothing_for_the_next() {
    let effects = effects_of_each(&["middle"], |code| {
        code.place("middle")
            .call("unlinks")
            .call("links")
            .put(&[0xc3])
            .align();
        code.place("unlinks");
        two_frames_put_back(code);
        // test eax, eax; jz over a ret; ret; ret
        code.put(&[0x85, 0xc0, 0x74, 0x01, 0xc3, 0xc3]).align();
        // a link; test eax, eax; jz over a ret; nop; ret; nop; ret
        code.place("links")
            .put(&LINK)
            .put(&[0x85, 0xc0, 0x74, 0x02, 0x90, 0xc3, 0x90, 0xc3]);
    });
    assert_eq!(effects[0].body, REFUSED);
}

#[test]
fn the_reading_of_one_routine_leaves_nothing_for_the_next() {
    let effects = effects_of_each(&["one", "two"], |code| {
        code.place("one").call("jumps").put(&[0xc3]).align();
        code.place("two").call("links").put(&[0xc3]).align();
        code.place("jumps").put(&[0x90]).jump("links").align();
        code.place("links").put(&LINK).put(&[0xc3]);
    });
    assert_eq!(effects[1].body, REFUSED);
}

#[test]
fn the_callees_of_one_body_are_not_those_of_the_next() {
    let effects = effects_of_each(&["one", "two"], |code| {
        code.place("one").call("links").put(&[0xc3]).align();
        code.place("two").call("clean").put(&[0xc3]).align();
        code.place("clean").put(&[0xc3]).align();
        code.place("links").put(&LINK).put(&[0xc3]);
    });
    assert_eq!(effects[0].body, REFUSED);
    assert!(
        matches!(effects[1].body, BodyInfo::Facts(_)),
        "{:?}",
        effects[1].body
    );
}

#[test]
fn the_flow_answers_for_what_the_reading_leaves_to_it() {
    let effects = effects_of_each(&["one", "two"], |code| {
        code.place("one").call("unsure").put(&[0xc3]).align();
        code.place("two").call("unsure").put(&[0xc3]).align();
        code.place("unsure");
        two_frames_put_back(code);
        code.put(&[0xc3]);
    });
    assert!(
        matches!(effects[0].body, BodyInfo::Facts(_)),
        "{:?}",
        effects[0].body
    );
    assert_eq!(effects[0].body, effects[1].body);
}

#[test]
fn the_handler_of_a_frame_with_an_absolute_head_is_looked_for() {
    let effects = effects_of_each(&["middle"], |code| {
        code.place("middle").call("callee").put(&[0xc3]).align();
        // push ebp; push own; push dword fs:[0]; mov fs:[0], esp; the unlink; ret
        // `own: mov fs:[0], esp; ret`
        code.place("callee")
            .put(&[0x55])
            .address(&[0x68], "own")
            .put(&[0x64, 0xff, 0x35, 0, 0, 0, 0])
            .put(&LINK);
        code.put(&UNLINK).put(&[0x83, 0xc4, 8, 0xc3]);
        code.place("own").put(&LINK).put(&[0xc3]);
    });
    assert_eq!(effects[0].body, REFUSED);
}

#[test]
fn a_finally_body_ends_with_a_bare_return() {
    let effects = effects_of_each(&["middle"], |code| {
        code.place("middle").call("callee").put(&[0xc3]).align();
        // a link, then a finally frame whose body ends with `ret 4`, which leaves the routine
        code.place("callee").put(&LINK);
        opens_a_frame(code, "stub");
        code.put(&[0x33, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10]);
        code.address(&[0x68], "next")
            .place("body")
            .put(&[0x90, 0xc2, 4, 0]);
        code.place("stub")
            .jump("handle finally")
            .short(0xeb, "body");
        code.place("next").put(&UNLINK).put(&[0xc3]);
    });
    assert_eq!(effects[0].body, REFUSED);
}

#[test]
fn what_the_registers_hold_does_not_reach_a_continuation() {
    let effects = effects_of_each(&["middle"], |code| {
        code.place("middle").call("callee").put(&[0xc3]).align();
        code.place("callee").put(&LINK);
        opens_a_frame(code, "stub");
        code.put(&[0x33, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10])
            .address(&[0x68], "next");
        // the finally body changes EAX, with mov eax, [ecx]; ret
        code.place("body").put(&[0x8b, 0x01, 0xc3]);
        code.place("stub")
            .jump("handle finally")
            .short(0xeb, "body");
        // mov ecx, [esp]; mov fs:[eax], ecx; ret
        code.place("next")
            .put(&[0x8b, 0x0c, 0x24, 0x64, 0x89, 0x08, 0xc3]);
    });
    assert_eq!(effects[0].body, REFUSED);
}

/// A call whose target has no body because a quota of its flow refused it leaves the answer
/// incomplete, also when no frame is linked.
#[test]
fn a_body_that_a_quota_refused_leaves_the_answer_incomplete() {
    let code = calling(|code| {
        // test eax, eax; jz over a nop; nop; ... ret
        for _ in 0..200 {
            code.put(&[0x85, 0xc0, 0x74, 0x01, 0x90]);
        }
        code.put(&[0xc3]);
    });
    let data = image_of(&code).build();
    let defaults = CfgLimits::for_budget(&Budget::default(), 0x1000);
    let mut refused = 0;
    for single_flow_bytes in (1_000..100_000).step_by(1_000) {
        let limits = CfgLimits {
            single_flow_bytes,
            ..defaults
        };
        let Some((effects, _)) = prepared_if_paid(&code, limits) else {
            continue;
        };
        if matches!(
            effects[0].body,
            BodyInfo::Refused(BodyRefusal::Exhausted(_))
        ) {
            refused += 1;
            let answer = answers(&data, Some(limits), code.at("start"), code.at("back"), EDI);
            assert!(
                matches!(answer.evidence(), Evidence::Incomplete(_)),
                "{single_flow_bytes}: {answer:?}"
            );
        }
    }
    assert!(refused > 0);
}

/// The bytes of a direct call that does not go to the code of the image, in the order of the
/// names.
fn calls_out_of_the_code(here: u32) -> [(&'static str, Vec<u8>); 5] {
    let near = |to: u32| {
        let distance = to.wrapping_sub(here + 5);
        [&[0xe8][..], &distance.to_le_bytes()].concat()
    };
    [
        ("to the data", near(DATA_RVA + 0x80)),
        (
            "to code that the file does not have",
            near(TEXT_RVA + 0x2100),
        ),
        ("past the image", near(0x10_0000)),
        // call 1b:callee
        (
            "by a far pointer",
            [
                &[0x9a][..],
                &(BASE as u32 + TEXT_RVA).to_le_bytes(),
                &[0x1b, 0],
            ]
            .concat(),
        ),
        // call rel16, whose target loses its high half
        ("by 16 bits", vec![0x66, 0xe8, 0, 0]),
    ]
}

/// What such a call runs may link a frame, so the function that makes it has no answer, and the
/// body that makes it proves nothing.
#[test]
fn a_direct_call_that_leaves_the_code_refuses_who_makes_it() {
    let cause = BodyRefusal::NotExact(DegradeCause::FrameLinkedByCall);
    for at in 0..5 {
        let out = |code: &mut Code| {
            let (name, bytes) = &calls_out_of_the_code(code.here())[at];
            println!("{name}");
            code.put(bytes);
        };
        let data_of = |code: &Code| {
            let mut pe = image_of(code);
            pe.text_virtual = 0x2800;
            pe.build()
        };
        let mut code = Code::default();
        caller(&mut code, out);
        runtime(&mut code);
        let data = data_of(&code);
        refused(answers(&data, None, code.at("start"), code.at("back"), EDI));
        let code = calling(|code| {
            out(code);
            code.put(&[0xc3]);
        });
        let limits = CfgLimits::for_budget(&Budget::default(), 0x1000);
        let (found, _) = prepared_image(&data_of(&code), code.at("start"), limits).unwrap();
        assert_eq!(found[0].body, BodyInfo::Refused(cause));
    }
}

/// `test eax, eax; jz over; way; over:`.
fn on_one_path(code: &mut Code, way: &[u8]) {
    code.put(&[0x85, 0xc0]).short(0x74, "over").put(way);
    code.place("over");
}

/// `jmp 1b:0`, `retf`, `retf 8` and `iretd`.
const FAR_WAYS: [&[u8]; 4] = [
    &[0xea, 0, 0, 0, 0, 0x1b, 0],
    &[0xcb],
    &[0xca, 8, 0],
    &[0xcf],
];

/// What runs after a trap or in another code segment may link a frame, in a routine that the
/// function calls or in one that a body calls.
#[test]
fn a_way_that_no_flow_shows_in_the_routine_refuses_who_calls_it() {
    let cause = BodyRefusal::NotExact(DegradeCause::FrameLinkedByCall);
    // int3, int 2dh, ud2
    let traps = [&[0xcc][..], &[0xcd, 0x2d], &[0x0f, 0x0b]];
    for way in traps.into_iter().chain(FAR_WAYS) {
        println!("{way:x?}");
        let routine = |code: &mut Code| {
            on_one_path(code, way);
            code.put(&[0xc3]);
        };
        refused(edi(&calling(routine)));
        assert_eq!(effects(&through(routine))[0].body, BodyInfo::Refused(cause));
    }
}

/// The code of another segment may come back anywhere in the function that goes to it.
#[test]
fn a_function_that_goes_to_another_segment_has_no_answer() {
    for way in FAR_WAYS {
        let mut code = Code::default();
        caller(&mut code, |code| on_one_path(code, way));
        runtime(&mut code);
        let evidence = edi(&code).evidence();
        let cause = DegradeCause::FarBranch;
        assert_eq!(evidence, Evidence::Degraded(cause), "{way:x?}");
    }
}

/// Routines whose `ret` finds a known address that is not the one that the call left.
const ELSEWHERE: [(&str, Program); 8] = [
    ("past the instruction after the call", |code| {
        // add dword ptr [esp], 5; ret
        code.put(&[0x83, 0x04, 0x24, 5, 0xc3]);
    }),
    ("a constant", |code| {
        // mov dword ptr [esp], word; ret
        code.put(&[0xc7, 0x04, 0x24]);
        code.put(&WORD.to_le_bytes()).put(&[0xc3]);
    }),
    ("a constant on one path", |code| {
        code.put(&[0x85, 0xc0]).short(0x74, "same");
        code.put(&[0xc7, 0x04, 0x24]).put(&WORD.to_le_bytes());
        code.place("same").put(&[0xc3]);
    }),
    ("a constant that it pushes", |code| {
        // push word; ret
        code.put(&[0x68]).put(&WORD.to_le_bytes()).put(&[0xc3]);
    }),
    ("by the frame pointer", |code| {
        // push ebp; mov ebp, esp; mov dword ptr [ebp+4], word; pop ebp; ret
        code.put(&[0x55, 0x8b, 0xec, 0xc7, 0x45, 4]);
        code.put(&WORD.to_le_bytes()).put(&[0x5d, 0xc3]);
    }),
    ("less than the address of the call", |code| {
        // push ebx; sub dword ptr [esp+4], 5; pop ebx; ret
        code.put(&[0x53, 0x83, 0x6c, 0x24, 4, 5, 0x5b, 0xc3]);
    }),
    ("an argument", |code| {
        // mov eax, [esp+4]; mov [esp], eax; ret
        code.put(&[0x8b, 0x44, 0x24, 4, 0x89, 0x04, 0x24, 0xc3]);
    }),
    ("what a register had", |code| {
        // xchg [esp], eax; ret
        code.put(&[0x87, 0x04, 0x24, 0xc3]);
    }),
];

/// Routines whose `ret` finds the address that the call left.
const BACK: [(&str, Program); 5] = [
    ("with nothing added", |code| {
        // add dword ptr [esp], 0; ret
        code.put(&[0x83, 0x04, 0x24, 0, 0xc3]);
    }),
    ("taken out and put back", |code| {
        // pop ecx; push ecx; ret
        code.put(&[0x59, 0x51, 0xc3]);
    }),
    ("put back over the arguments that it takes out", |code| {
        // pop ecx; pop eax; push ecx; ret
        code.put(&[0x59, 0x58, 0x51, 0xc3]);
    }),
    ("copied over itself", |code| {
        // mov eax, [esp]; mov [esp], eax; ret
        code.put(&[0x8b, 0x04, 0x24, 0x89, 0x04, 0x24, 0xc3]);
    }),
    ("under what it writes", |code| {
        // mov dword ptr [esp+4], 0; ret
        code.put(&[0xc7, 0x44, 0x24, 4, 0, 0, 0, 0, 0xc3]);
    }),
];

/// Routines whose `ret` finds another word, which the dataflow does not know and takes for the
/// address that the call left. The answer about who calls them may be false.
const UNSEEN: [(&str, Program); 2] = [
    ("by an address that ESP does not tell", |code| {
        // mov eax, esp; mov dword ptr [eax], word; ret
        code.put(&[0x8b, 0xc4, 0xc7, 0x00]);
        code.put(&WORD.to_le_bytes()).put(&[0xc3]);
    }),
    ("loaded from the memory", |code| {
        // mov eax, [word]; mov [esp], eax; ret
        code.put(&[0xa1]).put(&WORD.to_le_bytes());
        code.put(&[0x89, 0x04, 0x24, 0xc3]);
    }),
];

/// A routine that returns to another place may come back anywhere in the function that calls it.
#[test]
fn a_routine_that_returns_elsewhere_refuses_who_calls_it() {
    for (name, routine) in ELSEWHERE {
        println!("{name}");
        refused(edi(&calling(routine)));
        let callee = effects(&calling(routine))[0];
        assert!(callee.links_frame);
        assert!(
            matches!(callee.body, BodyInfo::Facts(facts) if facts.stack == ReturnStack::Elsewhere)
        );
        assert_eq!(callee.fields.stack.value, StackDelta::Unknown);
    }
    for (name, routine) in BACK {
        println!("{name}");
        gives_one(edi(&calling(routine)));
        assert!(!effects(&calling(routine))[0].links_frame);
    }
}

/// This is a limit of the rule. Who calls these routines should have no value.
#[test]
fn a_return_to_a_word_that_is_not_known_goes_unseen() {
    for (name, routine) in UNSEEN {
        println!("{name}");
        gives_one(edi(&calling(routine)));
        assert!(!effects(&calling(routine))[0].links_frame);
    }
}

/// A call puts the address of its return below ESP, so a routine that receives an address there may
/// write over it and come back anywhere.
#[test]
fn a_routine_that_receives_an_address_below_the_stack_has_no_answer_after_it() {
    let asked = |given: &[u8]| {
        let mut code = Code::default();
        // mov edi, 1
        code.place("start").put(&[0xbf, 1, 0, 0, 0]).put(given);
        code.call("callee").place("back").put(&[0xc3]);
        code.align().place("callee").put(&[0xc3]);
        runtime(&mut code);
        edi(&code)
    };
    let below: [&[u8]; 7] = [
        &[0x8d, 0x44, 0x24, 0xfc],       // lea eax, [esp-4]
        &[0x8d, 0x4c, 0x24, 0xfb],       // lea ecx, [esp-5]
        &[0x8b, 0xd4, 0x83, 0xea, 1],    // mov edx, esp; sub edx, 1
        &[0x54, 0x58, 0x83, 0xe8, 0x40], // push esp; pop eax; sub eax, 40h
        &[0x8d, 0x5c, 0x24, 0xfc],       // lea ebx, [esp-4]
        &[0x8d, 0x74, 0x24, 0xfc],       // lea esi, [esp-4]
        &[0x8d, 0x7c, 0x24, 0xfc],       // lea edi, [esp-4]
    ];
    for given in below {
        let cause = DegradeCause::ReturnsElsewhere;
        assert_eq!(
            asked(given).evidence(),
            Evidence::Degraded(cause),
            "{given:02x?}"
        );
    }
    let above: [&[u8]; 3] = [
        &[0x8b, 0xc4],          // mov eax, esp
        &[0x8d, 0x44, 0x24, 4], // lea eax, [esp+4]
        &[0x8d, 0x5c, 0x24, 4], // lea ebx, [esp+4]
    ];
    for given in above {
        gives_one(asked(given));
    }
}

/// The flow of a function shows each way back into it only when it returns to its caller.
#[test]
fn a_function_that_returns_elsewhere_has_no_answer() {
    let asked = |last: &[u8]| {
        let mut code = Code::default();
        // mov edi, 1
        code.place("start").put(&[0xbf, 1, 0, 0, 0]);
        code.place("back").put(last).put(&[0xc3]);
        runtime(&mut code);
        edi(&code)
    };
    // add dword ptr [esp], 5; push word
    for last in [&[0x83, 0x04, 0x24, 5][..], &[0x68, 0x40, 0x40, 0x40, 0]] {
        let cause = DegradeCause::ReturnsElsewhere;
        assert_eq!(asked(last).evidence(), Evidence::Degraded(cause));
    }
    // pop ecx; push ecx
    gives_one(asked(&[0x59, 0x51]));
}
