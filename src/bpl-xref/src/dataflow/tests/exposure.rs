//! The classes of the registers and the exposure of the positions, in programs written for
//! them, against another way to solve them, and their work and memory.

use std::collections::HashMap;
use std::ops::RangeInclusive;

use super::super::domain::{EAX, EBP, EBX, ECX, EDI, EDX, ESI, ESP, GPRS, Gpr, Part, Sets};
use super::super::effects::{CallSummary, ConservativeEffects, Preservation, StackDelta};
use super::super::frame::classes::{self, Class, Classes, Code, Map, Values};
use super::super::frame::cleanup::{Cleanup, Managing};
use super::super::frame::events::{self, Events, Solved};
use super::super::frame::exposure::{BATCH, Exposed, Exposure, Pass};
use super::super::frame::space::{self, Given, Space};
use super::super::hypotheses::{Hypothesis, HypothesisSet};
use super::super::records;
use super::super::shown::Known;
use super::super::solve::{self, Fixpoint, Program, Unmetered, VisitOrder};
use super::super::state::SPENT;
use super::super::transfer::{Op, Segment, Src};
use super::frame::Paid;
use super::interpreter::{Random, Sample, build, notes_of};
use super::locals::Watched;
use crate::cfg::{ExceptionFrame, FrameKind, NO_PARENT, search_work, sort_work};
use crate::semantics::notes::Note;
use crate::test_alloc;
use crate::x86::GprMask;
use Class::{Astray, Foreign, Leftover, Moved, Near, Own};

/// `push ebp`, `mov ebp, esp`, three pushes and 16 bytes of locals, so that EBP is 4 below the
/// entry and ESP 32.
const FRAME: &str = "55 89e5 53 56 57 83ec10";
/// `xor eax, eax`, `push ebp`, `push` of the handler, `push fs:[eax]` and `mov fs:[eax], esp`.
const OPEN: &str = "31c0 55 6800404000 64ff30 648920";
/// `xor eax, eax`, `pop edx`, `pop ecx`, `pop ecx` and `mov fs:[eax], edx`.
const CLOSE: &str = "31c0 5a 59 59 648910";
/// `add esp, -16` and the call of `ClassCreate`, which links the record of a constructor there.
const CREATE: &str = "83c4f0 links";
/// `pop dword fs:[0]` and `add esp, 12`, with which the constructor takes it out.
const UNLINK: &str = "648f0500000000 83c40c";

/// The instructions of `text`, each in hexadecimal, and the effects of its calls. `known` is a
/// call that removes nothing, `cleans` one that removes 8 bytes, `lost` one that loses ESP and `nested` one of a routine in the
/// frame of its caller. `keeps` changes no general register, and `takes` changes the three that
/// it says that it keeps. What `guessed` removes is a hypothesis.
fn code(text: &str) -> (Vec<Vec<u8>>, Vec<CallSummary>) {
    let known = CallSummary {
        stack: StackDelta::CalleePops(0),
        ..ConservativeEffects::SUMMARY
    };
    let text = text
        .replace("FRAME", FRAME)
        .replace("OPEN", OPEN)
        .replace("CLOSE", CLOSE)
        .replace("CREATE", CREATE)
        .replace("UNLINK", UNLINK);
    let mut summaries = Vec::new();
    let mut instructions = Vec::new();
    for word in text.split_whitespace() {
        let summary = match word {
            "known" => Some(known),
            "cleans" => Some(CallSummary {
                stack: StackDelta::CalleePops(8),
                ..known
            }),
            "lost" => Some(ConservativeEffects::SUMMARY),
            "gives" => Some(CallSummary {
                gives_eax: crate::dataflow::GivesBack::Received,
                ..known
            }),
            "links" => Some(CallSummary {
                stack: StackDelta::LinksFrame,
                ..ConservativeEffects::SUMMARY
            }),
            "nested" => Some(CallSummary {
                caller_frame: true,
                ..known
            }),
            "guessed" => Some(CallSummary {
                preserved: [EAX, ECX, EDX, EBP].map(|reg| (reg, Preservation::BodyProven)),
                stack_hypotheses: HypothesisSet::of(Hypothesis::AbiAssumed),
                ..known
            }),
            "keeps" | "takes" => Some(CallSummary {
                clobbers: GprMask(match word {
                    "takes" => 1 << EAX | 1 << ECX | 1 << EDX,
                    _ => 0,
                }),
                result: GprMask(0),
                preserved: [EAX, ECX, EDX, EBX].map(|reg| (reg, Preservation::BodyProven)),
                ..known
            }),
            _ => None,
        };
        let hex = if summary.is_some() {
            "e800000000"
        } else {
            word
        };
        summaries.extend(summary);
        let byte = |at| u8::from_str_radix(&hex[at..at + 2], 16).unwrap();
        instructions.push((0..hex.len()).step_by(2).map(byte).collect());
    }
    (instructions, summaries)
}

pub(super) fn blocks(texts: &[&str], succs: &[Vec<(u32, bool)>]) -> Sample {
    let (blocks, summaries): (Vec<_>, Vec<_>) = texts.iter().map(|text| code(text)).unzip();
    build(&blocks, succs, summaries.concat())
}

/// The frames of a flow that knows every record of `program`.
fn frames_of(program: &Program) -> Vec<ExceptionFrame> {
    let push = |op: &Op| match *op {
        Op::Push { src, .. } => src,
        _ => None,
    };
    let opens = |ops: &[Op]| {
        matches!(push(&ops[0]), Some(Src::Reg(view)) if view.reg == EBP && view.part == Part::Full)
            && matches!(push(&ops[1]), Some(Src::Imm(_)))
            && matches!(push(&ops[2]), Some(Src::Load(mem)) if mem.segment == Segment::Fs)
            && matches!(ops[3], Op::Store { mem, src: Src::Reg(view) } if mem.segment == Segment::Fs && view.reg == ESP)
    };
    let sites = program.ops.windows(4).zip(&program.sites);
    sites
        .filter(|(ops, _)| opens(ops))
        .map(|(_, &open_rva)| ExceptionFrame {
            open_rva,
            handler_rva: 0,
            body_rva: 0,
            cont_rva: 0,
            terminal_rva: 0,
            region_start: 0,
            region_end: 0,
            entries_first: 0,
            parent: NO_PARENT,
            entries_len: 0,
            kind: FrameKind::Except,
            flags: 0,
        })
        .collect()
}

/// A solved program with its events, from which the rest of the pass starts.
pub(super) struct Solution<'s> {
    pub sample: &'s Sample,
    sets: Sets,
    fixpoint: Fixpoint,
    notes: Vec<Note>,
    pub frames: Vec<ExceptionFrame>,
    pub events: Events,
    pub cleanup: Cleanup,
    shown: Vec<Known>,
}

impl<'s> Solution<'s> {
    pub(super) fn of(sample: &'s Sample) -> Self {
        Self::managing(sample, Managing::NOTHING)
    }

    /// With the calls of `managing`, whose areas [`Solution::clean`] reads.
    pub(super) fn managing(sample: &'s Sample, managing: Managing<'_>) -> Self {
        let mut sets = Sets::default();
        let order = VisitOrder::ReversePostorder;
        let fixpoint = solve::solve(&sample.program, order, &mut Unmetered, &mut sets).unwrap();
        let program = &sample.program;
        let found = records::search(program, None, &fixpoint, &sets, &mut Unmetered).unwrap();
        let mut solution = Solution {
            sample,
            sets,
            fixpoint,
            notes: notes_of(sample),
            frames: frames_of(&sample.program),
            events: Events::default(),
            cleanup: Cleanup::default(),
            shown: found.registers,
        };
        let (solved, frames) = (solution.solved(), &solution.frames);
        let events = events::read(
            program,
            solved,
            &solution.notes,
            frames,
            managing.calls,
            &mut Unmetered,
        );
        solution.events = events.unwrap();
        solution
    }

    /// Reads what the function clears in the bodies of its frames.
    pub(super) fn clean(&mut self, managing: Managing<'_>) {
        let cleanup = Cleanup::of(self.code(), &self.frames, managing.types, 0, &mut Unmetered);
        self.cleanup = cleanup.unwrap();
    }

    fn solved(&self) -> Solved<'_> {
        Solved {
            summaries: &self.sample.program.summaries,
            writes: &self.sample.program.writes,
            changed: self.fixpoint.changed(),
            changes: &self.sample.program.changes,
            states: &self.fixpoint.entry,
            keys: &self.fixpoint.keys,
            sets: &self.sets,
        }
    }

    pub(super) fn code(&self) -> Code<'_> {
        Code {
            program: &self.sample.program,
            solved: self.solved(),
            notes: &self.notes,
            events: &self.events,
            shown: &self.shown,
        }
    }

    fn reached(&self) -> Vec<usize> {
        let states = self.fixpoint.entry.iter().enumerate();
        states
            .filter_map(|(at, state)| state.reached().then_some(at))
            .collect()
    }
}

/// What holds before and after an operation.
#[derive(Clone, Copy, Debug)]
struct Point {
    before: [Class; GPRS],
    after: [Class; GPRS],
    exposed: Exposed,
    /// The function may have given back what is below this offset.
    given: i64,
}

/// Every operation of the reached blocks, by its index, `None` elsewhere. The positions are
/// offsets from EBP.
fn study(sample: &Sample, locals: &[i32]) -> Vec<Option<Point>> {
    let solution = Solution::of(sample);
    let code = solution.code();
    let space = Space::of(code, &mut Unmetered).unwrap();
    let classes = classes::classes(code, &space, &mut Unmetered).unwrap();
    let pass = Pass::new(code, &space, &classes, &solution.cleanup, &mut Unmetered).unwrap();
    let positions: Vec<i32> = locals.iter().map(|local| local - 4).collect();
    let exposure = pass.expose(&positions, &mut Unmetered).unwrap();
    let mut points = vec![None; sample.program.ops.len()];
    for block in solution.reached() {
        pass.walk(&exposure, block, &positions, |step, exposed, given| {
            points[step.op as usize] = Some(Point {
                before: step.before,
                after: step.after,
                exposed: *exposed,
                given: given.below,
            });
        });
    }
    points
}

/// The end of one block after the frame, for one position.
fn last(text: &str, local: i32) -> Point {
    let sample = blocks(&[&format!("FRAME {text}")], &[vec![]]);
    study(&sample, &[local]).pop().unwrap().unwrap()
}

/// What an operation makes of the classes of the registers. Before it EAX has an address of the
/// frame, `mov [ebp-8], eax` wrote it, ECX and EDX have what the end of a record left, and EBX,
/// ESI and EDI have nothing of the function.
#[test]
fn each_operation_gives_its_class() {
    let own = |reg: Gpr| (reg, Own);
    let foreign = |reg: Gpr| (reg, Foreign);
    let leftover = |reg: Gpr| (reg, Leftover);
    let moved = |reg: Gpr| (reg, Moved);
    // The registers whose class changes.
    type Case<'a> = (&'a str, &'a str, &'a [(Gpr, Class)]);
    let cases: &[Case] = &[
        ("mov ecx, eax", "89c1", &[own(ECX)]),
        ("mov ebx, ecx", "89cb", &[own(EBX)]),
        ("mov ecx, 5", "b905000000", &[foreign(ECX)]),
        ("mov ebx, ds", "8cdb", &[]),
        ("mov eax, ds", "8cd8", &[foreign(EAX)]),
        ("mov cl, al", "88c1", &[own(ECX)]),
        ("mov al, cl", "88c8", &[]),
        ("mov dl, 1", "b201", &[]),
        ("mov ebx, esp", "89e3", &[own(EBX)]),
        ("mov esp, ebx", "89dc", &[]),
        // Memory of the frame, of a pointer of the frame and of another.
        ("mov ebx, dword ptr [ebp-8]", "8b5df8", &[own(EBX)]),
        ("mov bx, word ptr [ebp-6]", "668b5dfa", &[own(EBX)]),
        ("mov ebx, dword ptr [ebp-11]", "8b5df5", &[own(EBX)]),
        ("mov ebx, dword ptr [ebp-5]", "8b5dfb", &[own(EBX)]),
        ("mov eax, dword ptr [ebp-4]", "8b45fc", &[foreign(EAX)]),
        ("mov eax, dword ptr [ebp-12]", "8b45f4", &[foreign(EAX)]),
        ("mov ebx, dword ptr [ebp+esi*4]", "8b5cb500", &[own(EBX)]),
        ("mov ebx, dword ptr [edx]", "8b1a", &[own(EBX)]),
        ("mov eax, dword ptr [ebx]", "8b03", &[foreign(EAX)]),
        (
            "mov eax, dword ptr [0x404000]",
            "a100404000",
            &[foreign(EAX)],
        ),
        // The block of the thread, where only the variables of the thread are no way to the
        // stack, and `gs:`, which may be any memory.
        ("mov ebx, fs:[0]", "648b1d00000000", &[own(EBX)]),
        ("mov ebx, fs:[4]", "648b1d04000000", &[own(EBX)]),
        ("mov ebx, fs:[0x18]", "648b1d18000000", &[own(EBX)]),
        ("mov ebx, fs:[0x2a]", "648b1d2a000000", &[own(EBX)]),
        ("mov ebx, fs:[0x2d]", "648b1d2d000000", &[own(EBX)]),
        ("mov ebx, fs:[esi]", "648b1e", &[own(EBX)]),
        ("mov eax, fs:[0x2c]", "64a12c000000", &[foreign(EAX)]),
        ("mov bx, fs:[0x2e]", "64668b1d2e000000", &[]),
        ("mov ebx, fs:[bx]", "64678b1f", &[own(EBX)]),
        ("mov ebx, gs:[0]", "658b1d00000000", &[own(EBX)]),
        // An address that the operation does not describe may be that of a record.
        ("mov ebx, dword ptr [si]", "678b1c", &[own(EBX)]),
        ("mov ebx, gs:[esi]", "658b1e", &[own(EBX)]),
        ("add ebx, eax", "01c3", &[own(EBX)]),
        ("add eax, ebx", "01d8", &[]),
        ("add ebx, dword ptr [ebp-8]", "035df8", &[own(EBX)]),
        ("add ebx, dword ptr [ebp-12]", "035df4", &[moved(EBX)]),
        ("sub ebx, ecx", "29cb", &[own(EBX)]),
        ("add ecx, 4", "83c104", &[own(ECX)]),
        ("sub eax, eax", "29c0", &[foreign(EAX)]),
        ("xor ecx, ecx", "31c9", &[foreign(ECX)]),
        ("xor al, al", "30c0", &[]),
        ("xor cl, cl", "30c9", &[]),
        ("add ecx, ecx", "01c9", &[own(ECX)]),
        ("xor cl, ch", "30e9", &[own(ECX)]),
        ("or ecx, ecx", "09c9", &[]),
        ("and eax, eax", "21c0", &[]),
        ("cmp ebx, eax", "39c3", &[]),
        ("inc ecx", "41", &[own(ECX)]),
        ("neg ebx", "f7db", &[moved(EBX)]),
        ("shl ecx, 2", "c1e102", &[own(ECX)]),
        ("shl ebx, 2", "c1e302", &[moved(EBX)]),
        ("shl ebx, cl", "d3e3", &[own(EBX)]),
        ("lea ebx, [eax+4]", "8d5804", &[own(EBX)]),
        ("lea ebx, [esi+ecx*4]", "8d1c8e", &[own(EBX)]),
        ("lea eax, [esi+edi*4]", "8d04be", &[moved(EAX)]),
        ("lea eax, [0x404000]", "8d0500404000", &[foreign(EAX)]),
        ("movzx ebx, al", "0fb6d8", &[own(EBX)]),
        ("movsx eax, bl", "0fbec3", &[foreign(EAX)]),
        ("movsx ax, bl", "660fbec3", &[]),
        ("movzx ebx, byte ptr [ebp-5]", "0fb65dfb", &[own(EBX)]),
        ("cmove ebx, ebp", "0f44dd", &[own(EBX)]),
        ("cmove eax, ebx", "0f44c3", &[]),
        ("cmove ebx, dword ptr [ebp-8]", "0f445df8", &[own(EBX)]),
        ("sete al", "0f94c0", &[]),
        ("sete cl", "0f94c1", &[]),
        ("xchg eax, ebx", "93", &[foreign(EAX), own(EBX)]),
        ("xchg ecx, ebx", "87d9", &[foreign(ECX), own(EBX)]),
        ("xchg al, bl", "86d8", &[own(EBX)]),
        ("xchg dword ptr [ebp-4], eax", "8745fc", &[]),
        (
            "xchg dword ptr [ebp-4], ebx; mov eax, ebx",
            "875dfc 89d8",
            &[foreign(EAX)],
        ),
        ("xchg byte ptr [ebp-4], al", "8645fc", &[]),
        ("xchg dword ptr [ebp-8], ebx", "875df8", &[own(EBX)]),
        ("cdq", "99", &[own(EDX)]),
        ("push eax", "50", &[]),
        ("pop eax", "58", &[foreign(EAX)]),
        ("push ebp; pop ebx", "55 5b", &[own(EBX)]),
        ("push ecx; pop ebx", "51 5b", &[own(EBX)]),
        ("push 5; pop eax", "6a05 58", &[]),
        (
            "sub esp, 64; push 5; pop eax",
            "83ec40 6a05 58",
            &[foreign(EAX)],
        ),
        ("push eax; pop bx", "50 665b", &[own(EBX)]),
        // What `pushad` leaves in each place, in the order of the registers.
        (
            "pushad; mov ebx, dword ptr [esp+28]; mov esi, dword ptr [esp+16]; mov edi, dword ptr [esp+20]",
            "60 8b5c241c 8b742410 8b7c2414",
            &[own(EBX), own(EDI)],
        ),
        (
            "pushad; mov ebx, dword ptr [esp+12]; mov esi, dword ptr [esp+8]; mov edi, dword ptr [esp]",
            "60 8b5c240c 8b742408 8b3c24",
            &[own(EBX), own(ESI)],
        ),
        ("pushad; popad", "60 61", &[own(ECX), own(EDX)]),
        (
            "push eax; popad",
            "50 61",
            &[own(EDI), foreign(EAX), own(ECX), foreign(EDX), foreign(EBP)],
        ),
        (
            "popaw",
            "6661",
            &[own(EBX), own(ECX), own(EDX), own(ESI), own(EDI)],
        ),
        ("leave", "c9", &[foreign(EBP)]),
        // The generic ones.
        ("imul ebx, eax", "0fafd8", &[own(EBX)]),
        ("imul eax, ebx, 3", "6bc303", &[foreign(EAX)]),
        ("imul ebx, dword ptr [ebp-8], 1", "6b5df801", &[own(EBX)]),
        ("mul ebx", "f7e3", &[own(EDX)]),
        ("bswap ecx", "0fc9", &[own(ECX)]),
        ("enter 8, 0", "c8080000", &[]),
        ("movd eax, xmm0", "660f7ec0", &[foreign(EAX)]),
        ("xlatb", "d7", &[]),
        ("cmpxchg dword ptr [esi], ebx", "0fb11e", &[]),
        ("lea bx, [eax]", "668d18", &[own(EBX)]),
        (
            "bound eax, qword ptr [ebx]",
            "6203",
            &[own(EBX), own(ECX), own(EDX), own(ESI), own(EDI)],
        ),
        // Each register of a string instruction depends on itself, and on ECX when it repeats.
        ("lodsd", "ad", &[foreign(EAX)]),
        ("lodsb", "ac", &[]),
        ("stosd", "ab", &[]),
        // The write that may not happen leaves what was there.
        ("bsf eax, ebx", "0fbcc3", &[]),
        (
            "push eax; pop dword ptr [ebp-16]; mov ebx, dword ptr [ebp-16]",
            "50 8f45f0 8b5df0",
            &[own(EBX)],
        ),
        ("movsd", "a5", &[]),
        ("rep movsd", "f3a5", &[own(ESI), own(EDI), own(ECX)]),
        // It starts at the pointer of the variables of the thread and goes on.
        (
            "xor eax, eax; mov esi, 0x2c; rep lodsd eax, dword ptr fs:[esi]",
            "31c0 be2c000000 64f3ad",
            &[own(ESI), own(ECX)],
        ),
        ("xor ecx, ecx; rep movsd", "31c9 f3a5", &[foreign(ECX)]),
        ("lea esi, [ebp-8]; movsd", "8d75f8 a5", &[own(ESI)]),
        ("lea esi, [ebp-8]; lodsd", "8d75f8 ad", &[own(ESI)]),
        ("lea edi, [ebp-8]; movsd", "8d7df8 a5", &[own(EDI)]),
        // The second one is at either side of the first, for what it reads and what it writes.
        (
            "lea esi, [ebp-12]; lodsd; lodsd",
            "8d75f4 ad ad",
            &[own(ESI)],
        ),
        (
            "lea esi, [ebp-4]; lodsd; lodsd",
            "8d75fc ad ad",
            &[own(ESI)],
        ),
        (
            "lea edi, [ebp-12]; stosd; stosd; mov ebx, dword ptr [ebp-16]",
            "8d7df4 ab ab 8b5df0",
            &[own(EDI), own(EBX)],
        ),
        (
            "lea edi, [ebp-20]; stosd; stosd; mov ebx, dword ptr [ebp-16]",
            "8d7dec ab ab 8b5df0",
            &[own(EDI), own(EBX)],
        ),
        // The result of a call is in EAX. What it was not given stays with the function.
        ("call known", "known", &[foreign(EAX)]),
        ("mov edx, eax; call known", "89c2 known", &[foreign(EAX)]),
        (
            "mov ecx, eax; mov edx, eax; call keeps",
            "89c1 89c2 keeps",
            &[own(ECX), own(EDX)],
        ),
        (
            "mov ecx, eax; mov edx, eax; call takes",
            "89c1 89c2 takes",
            &[foreign(EAX)],
        ),
        (
            "mov ecx, eax; mov edx, ebx; mov ebx, eax; call known",
            "89c1 89da 89c3 known",
            &[foreign(EAX), own(EBX), foreign(EDX)],
        ),
    ];
    let start = "FRAME OPEN 8d45ec 8945f8 CLOSE 8d45ec";
    for (name, text, changes) in cases {
        let sample = blocks(&[&format!("{start} {text}")], &[vec![]]);
        let points = study(&sample, &[]);
        let at = code(start).0.len();
        let before = points[at].unwrap().before;
        let mut expected = [Foreign; GPRS];
        for (reg, class) in [own(EAX), own(ESP), own(EBP), leftover(ECX), leftover(EDX)] {
            expected[usize::from(reg)] = class;
        }
        assert_eq!(before, expected);
        for &(reg, class) in *changes {
            expected[usize::from(reg)] = class;
        }
        assert_eq!(points.last().unwrap().unwrap().after, expected, "{name}");
    }
}

/// What the memory gives through a pointer that nothing places is an address of the frame only
/// where the function keeps one in a record or reads the block of the thread.
#[test]
fn a_load_of_no_place_gives_what_the_function_keeps() {
    for (name, text, expected) in [
        ("no such address", "", Foreign),
        ("a record", "OPEN", Own),
        ("the record of a constructor", "CREATE", Own),
        ("mov eax, fs:[0x2c]", "64a12c000000", Foreign),
        ("mov eax, fs:[0x14]", "64a114000000", Own),
        ("mov eax, gs:[0x14]", "65a114000000", Own),
    ] {
        // The last two are mov esi, esp and mov ebx, [esi].
        let text = format!("lost {text} 89e6 8b1e");
        assert_eq!(last(&text, -16).after[usize::from(EBX)], expected, "{name}");
    }
}

/// What the code shows of the addresses of the frame that come back, from a variable or from a
/// callee, and what it does with them and with others. The offsets are from the entry, 4 above EBP.
#[test]
fn a_pointer_that_comes_back_has_the_offset_that_the_code_shows() {
    // lea ebx, [ebp-12]; mov [0x404000], ebx; mov esi, [0x404000]
    const PUTS: &str = "8d5df4 891d00404000";
    const TAKES: &str = "8b3500404000";
    let of = |text: &str| last(text, -16).after[usize::from(ESI)];
    for (name, text, expected) in [
        ("as it was", String::new(), Near(-16)),
        ("add esi, 4", "83c604".into(), Near(-12)),
        (
            "sub esi, 4; dec esi; inc esi; inc esi",
            "83ee04 4e 46 46".into(),
            Near(-19),
        ),
        ("lea esi, [esi-8]", "8d76f8".into(), Near(-24)),
        ("add esi, ecx", "01ce".into(), Astray),
        ("shl esi, 1", "d1e6".into(), Astray),
        ("lea esi, [esi+eax]", "8d3406".into(), Astray),
        ("push esi; pop esi", "56 5e".into(), Near(-16)),
    ] {
        assert_eq!(of(&format!("{PUTS} {TAKES} {text}")), expected, "{name}");
    }
    // The load comes first.
    assert_eq!(of(&format!("{TAKES} {PUTS}")), Foreign);
    // lea ebx, [ebp-8]; mov [0x404000], ebx
    assert_eq!(
        of(&format!("{PUTS} 8d5df8 891d00404000 {TAKES}")),
        Near(-12)
    );
    // A call and a write through another pointer may change the variable.
    assert_eq!(of(&format!("{PUTS} known {TAKES}")), Foreign);
    assert_eq!(of(&format!("{PUTS} 8903 {TAKES}")), Near(-16));
    assert_eq!(of(&format!("{PUTS} 890f {TAKES}")), Foreign);
    // mov [0x404004], ebx; mov bx, [0x404000]; mov esi, [ecx]
    assert_eq!(of(&format!("8d5df4 891d04404000 {TAKES}")), Foreign);
    assert_eq!(of(&format!("{PUTS} 668b3500404000")), Foreign);
    assert_eq!(of(&format!("{PUTS} 31c9 8b31")), Foreign);
    // mov byte ptr [0x404001], 0 and mov dword ptr [0x403ffe], 0 write over part of it.
    assert_eq!(of(&format!("{PUTS} c6050140400000 {TAKES}")), Foreign);
    assert_eq!(of(&format!("{PUTS} c705fe3f400000000000 {TAKES}")), Foreign);
    // lea eax, [ebp-12]; call; mov esi, eax
    assert_eq!(of("8d45f4 gives 89c6"), Near(-16));
    assert_eq!(of("8d45f4 known 89c6"), Foreign);
    assert_eq!(of(&format!("{PUTS} 8d45f4 known 89c6")), Foreign);
    assert_eq!(of("8d4df4 gives 89c6"), Foreign);
    // sub esi, 4 and add esi, 4, with nothing of the frame in it
    assert_eq!(of("83ee04"), Moved);
    assert_eq!(of("83c604"), Foreign);
}

/// What an operation does to a register counts in the next blocks too, also when no address of the
/// frame gets to it.
#[test]
fn what_was_done_to_a_pointer_goes_on_to_the_next_block() {
    let edges = [vec![(1, false)], vec![(2, false)], vec![]];
    let of = |first: &str, second: &str| {
        let texts = [&format!("FRAME {first}"), second, "90"];
        let point = study(&blocks(&texts, &edges), &[]).pop().unwrap();
        point.unwrap().before[usize::from(ESI)]
    };
    assert_eq!(of("90", "90"), Foreign);
    assert_eq!(of("90", "83ee04"), Moved);
    let given = "8d5df4 891d00404000 8b3500404000";
    assert_eq!(of(given, "83c604"), Near(-12));
    // One path has an address of the frame, and the other has none.
    let edges = [
        vec![(1, false), (2, false)],
        vec![(2, false)],
        vec![(3, false)],
        vec![],
    ];
    let texts = ["FRAME", given, "83c604", "90"];
    let point = study(&blocks(&texts, &edges), &[]).pop().unwrap();
    assert_eq!(point.unwrap().before[usize::from(ESI)], Near(-12));
    // The path that goes by the block between adds 4, and the other one does not.
    let edges = [vec![(1, false), (2, false)], vec![(2, false)], vec![]];
    let texts = [&format!("FRAME {given}"), "83c604", "90"];
    let point = study(&blocks(&texts, &edges), &[]).pop().unwrap();
    assert_eq!(point.unwrap().before[usize::from(ESI)], Astray);
}

/// `fs:[0]` has the record of the function only where every path links it.
#[test]
fn the_first_record_is_known_where_every_path_links_it() {
    let shows = |texts: &[&str], edges: &[Vec<(u32, bool)>]| {
        let points = study(&blocks(texts, edges), &[]);
        let mut after = points.iter().flatten().map(|point| point.after);
        after.any(|after| matches!(after[usize::from(ESI)], Near(_)))
    };
    let is_known = |ways: &[(u32, bool)]| {
        let edges = [
            ways.to_vec(),
            vec![(3, false), (4, true)],
            vec![(3, false)],
            vec![],
            vec![],
        ];
        // sub esp, 12, the room of a record, and mov esi, fs:[0]
        let texts = ["FRAME", "OPEN", "83ec0c", "648b3500000000", "90"];
        shows(&texts, &edges)
    };
    assert!(is_known(&[(1, false)]));
    assert!(!is_known(&[(1, false), (2, false)]));
    assert!(!is_known(&[(2, false)]));
    // The first block runs again with the record still linked, and with ESP as at the entry. The
    // first time that it runs, the record is one of a caller.
    let edges = [
        vec![(1, false)],
        vec![(2, false), (3, true)],
        vec![(0, false)],
        vec![],
    ];
    assert!(!shows(&["648b3500000000", "OPEN", "83c40c", "90"], &edges));
}

/// How far the addresses that left reach a position at the end of a program.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Reach {
    /// Everything is exposed.
    Whole,
    Exposed,
    /// Out of the reach of every address that left.
    Spared,
    /// No address left.
    Kept,
}

fn reach(exposed: &Exposed) -> Reach {
    assert!(!exposed.all || exposed.positions == u64::MAX);
    match (exposed.all, exposed.positions & 1, exposed.spared & 1) {
        (true, ..) => Reach::Whole,
        (_, 1, _) => Reach::Exposed,
        (_, _, 1) => Reach::Spared,
        _ => Reach::Kept,
    }
}

/// Programs whose answer depends on what is exposed.
#[test]
fn what_a_program_gives_away_decides_what_is_exposed() {
    use Reach::*;
    let cases: &[(&str, &str, i32, Reach)] = &[
        (
            "movd xmm0, esp; movd eax, xmm0",
            "660f6ec4 660f7ec0",
            -16,
            Whole,
        ),
        (
            "xor eax, eax; cmovz eax, ebp; call known",
            "31c0 0f44c5 known",
            -16,
            Whole,
        ),
        (
            "mov edx, 4; sub esp, edx; sub esp, eax; add esp, eax; mov eax, esp",
            "ba04000000 29d4 29c4 01c4 89e0",
            -16,
            Kept,
        ),
        (
            "sub esp, eax; mov eax, esp; mov dword ptr [0x404f00], eax",
            "29c4 89e0 a3004f4000",
            -16,
            Whole,
        ),
        // A record that nothing opens, and calls that get leftovers.
        (
            "push ebp; push 0; push 0; pop edx; pop ecx; pop ecx; call known",
            "55 6a00 6a00 5a 59 59 known",
            -16,
            Whole,
        ),
        (
            "OPEN; CLOSE; call known; call known",
            "OPEN CLOSE known known",
            -16,
            Kept,
        ),
        (
            "OPEN; OPEN; CLOSE; call known",
            "OPEN OPEN CLOSE known",
            -16,
            Kept,
        ),
        // The start and the end of a record leave nothing out, not even for a call in between.
        ("OPEN", "OPEN", -16, Kept),
        ("OPEN; call known", "OPEN known", -16, Kept),
        // The pushed EBP of the record is above ESP, where a callee may look for arguments.
        ("OPEN; call lost", "OPEN lost", -16, Kept),
        (
            "OPEN; mov edx, 3; call lost; CLOSE; call lost",
            "OPEN ba03000000 lost CLOSE lost",
            -16,
            Kept,
        ),
        (
            "OPEN; mov edx, 3; push 4; call known; pop ecx; CLOSE",
            "OPEN ba03000000 6a04 known 59 CLOSE",
            -16,
            Kept,
        ),
        (
            "OPEN; call lost; CLOSE; call known",
            "OPEN lost CLOSE known",
            -16,
            Kept,
        ),
        // An end of another form does, for the link may be a record of the same frame.
        (
            "OPEN; xor eax, eax; pop edx; pop ecx; pop ecx; nop; mov dword ptr fs:[eax], edx",
            "OPEN 31c0 5a 59 59 90 648910",
            -16,
            Whole,
        ),
        (
            "OPEN; mov edx, dword ptr [esp]; mov dword ptr fs:[0], edx",
            "OPEN 8b1424 64891500000000",
            -16,
            Whole,
        ),
        (
            "OPEN; call lost; xor eax, eax; pop edx; pop ecx; pop ecx; nop; mov dword ptr fs:[eax], edx",
            "OPEN lost 31c0 5a 59 59 90 648910",
            -16,
            Whole,
        ),
        (
            "OPEN; call lost; mov edx, dword ptr [esp]; mov dword ptr fs:[0], edx",
            "OPEN lost 8b1424 64891500000000",
            -16,
            Whole,
        ),
        // Other instructions that may move, read or store an address of the frame.
        (
            "lea esi, [ebp-20]; lodsd; mov eax, esi; call known",
            "8d75ec ad 89f0 known",
            -16,
            Whole,
        ),
        ("OPEN; fild qword ptr [ebp-36]", "OPEN df6ddc", -16, Whole),
        ("OPEN; fild qword ptr [ebp-28]", "OPEN df6de4", -16, Kept),
        ("OPEN; fild qword ptr [ebp-43]", "OPEN df6dd5", -16, Whole),
        ("fild qword ptr [ebp-36]", "df6ddc", -16, Kept),
        (
            "OPEN; imul eax, dword ptr [ebp-32], 1; call known",
            "OPEN 6b45e001 known",
            -16,
            Whole,
        ),
        (
            "OPEN; movq xmm0, qword ptr fs:[0x14]",
            "OPEN 64f30f7e0514000000",
            -16,
            Whole,
        ),
        ("fnstenv [0x404f00]", "d935004f4000", -16, Whole),
        // An address in `fs:[0]`, and addresses with a record in their reach and out of it.
        (
            "lea eax, [ebp-28]; mov dword ptr fs:[0], eax",
            "8d45e4 64a300000000",
            -16,
            Exposed,
        ),
        (
            "OPEN; lea eax, [esp]; call known",
            "OPEN 8d0424 known",
            -16,
            Whole,
        ),
        (
            "OPEN; lea eax, [ebp-24]; call known",
            "OPEN 8d45e8 known",
            -28,
            Spared,
        ),
        (
            "OPEN; lea eax, [ebp-29]; call known",
            "OPEN 8d45e3 known",
            -16,
            Whole,
        ),
        // Loads, copies, `bound`, unknown indexes, leftovers of a closed record and calls.
        (
            "OPEN; lea esi, [ebp-16]; rep movsd",
            "OPEN 8d75f0 f3a5",
            -16,
            Whole,
        ),
        ("lea esi, [ebp-16]; rep movsd", "8d75f0 f3a5", -16, Kept),
        ("bound eax, qword ptr [ebx]", "6203", -16, Whole),
        (
            "OPEN; CLOSE; mov dl, 1; call known",
            "OPEN CLOSE b201 known",
            -16,
            Kept,
        ),
        (
            "OPEN; CLOSE; imul ecx, ecx, 3; call known",
            "OPEN CLOSE 6bc903 known",
            -16,
            Whole,
        ),
        (
            "lea eax, [ebp-8]; mov eax, dword ptr [eax]; call known",
            "8d45f8 8b00 known",
            -4,
            Kept,
        ),
        ("OPEN; CLOSE; push ecx", "OPEN CLOSE 51", -16, Whole),
        (
            "OPEN; mov eax, dword ptr [ebp+ecx*4-0x40]; call known",
            "OPEN 8b448dc0 known",
            -16,
            Whole,
        ),
        (
            "mov eax, dword ptr [ebp+ecx*4-0x40]; call known",
            "8b448dc0 known",
            -16,
            Kept,
        ),
        (
            "OPEN; lea esi, [ebp-16]; movsd; movsd; call known",
            "OPEN 8d75f0 a5 a5 known",
            -16,
            Kept,
        ),
        (
            "OPEN; lea esi, [ebp-32]; movsd; movsd",
            "OPEN 8d75e0 a5 a5",
            -16,
            Whole,
        ),
        ("call nested", "nested", -16, Whole),
        ("call known", "known", -16, Kept),
        // What reaches a position, from the address up to the saved EBP.
        (
            "lea eax, [ebp-20]; call known",
            "8d45ec known",
            -16,
            Exposed,
        ),
        (
            "lea eax, [ebp-16]; call known",
            "8d45f0 known",
            -16,
            Exposed,
        ),
        (
            "lea eax, [ebp-13]; call known",
            "8d45f3 known",
            -16,
            Exposed,
        ),
        ("lea eax, [ebp-12]; call known", "8d45f4 known", -16, Spared),
        ("lea eax, [ebp-20]; call known", "8d45ec known", -4, Exposed),
        ("lea eax, [ebp-20]; call known", "8d45ec known", -1, Exposed),
        ("lea eax, [ebp-20]; call known", "8d45ec known", 0, Spared),
        ("lea eax, [ebp-20]; call known", "8d45ec known", 8, Spared),
        ("lea eax, [ebp+8]; call known", "8d4508 known", 12, Exposed),
        ("lea eax, [ebp+8]; call known", "8d4508 known", 4, Spared),
        ("lea eax, [ebp+8]; call known", "8d4508 known", -4, Spared),
        ("push ebp; call known", "55 known", -16, Whole),
        // A record far above the address.
        (
            "OPEN; sub esp, 100; lea eax, [ebp-120]; call known",
            "OPEN 83ec64 8d4588 known",
            -16,
            Whole,
        ),
        (
            "mov ebx, eax; push ebx; call known",
            "89c3 53 known",
            -16,
            Kept,
        ),
        // With another address in EBP, and with the saved one written over.
        (
            "lea eax, [ebp-20]; mov ebp, ebx; push eax",
            "8d45ec 89dd 50",
            8,
            Spared,
        ),
        (
            "lea eax, [ebp-20]; lea ebp, [ebp-4]; push eax",
            "8d45ec 8d6dfc 50",
            8,
            Spared,
        ),
        (
            "lea eax, [ebp-20]; push eax; mov dword ptr [ebp], ebx",
            "8d45ec 50 895d00",
            8,
            Exposed,
        ),
        (
            "lea eax, [ebp-20]; push eax; mov byte ptr [ebp+3], bl",
            "8d45ec 50 885d03",
            8,
            Exposed,
        ),
        (
            "lea eax, [ebp-20]; push eax; mov byte ptr [ebp+4], bl",
            "8d45ec 50 885d04",
            8,
            Spared,
        ),
        ("mov dword ptr [ebx], ebp", "892b", -16, Whole),
        // A callee does not get EBX, and what it gets in the memory is there.
        ("lea ebx, [ebp-20]; call known", "8d5dec known", -16, Kept),
        (
            "lea ebx, [ebp-20]; push ebx; call known",
            "8d5dec 53 known",
            -16,
            Exposed,
        ),
        (
            "lea ecx, [ebp-20]; call known",
            "8d4dec known",
            -16,
            Exposed,
        ),
        (
            "lea edx, [ebp-20]; call known",
            "8d55ec known",
            -16,
            Exposed,
        ),
    ];
    for &(name, text, local, expected) in cases {
        assert_eq!(
            reach(&last(text, local).exposed),
            expected,
            "{name}, {local}"
        );
    }
}

/// An address reaches up to the EBP that the entry block saves, and to the end of the stack when
/// the function has none that every path saves.
#[test]
fn only_the_save_of_the_prologue_ends_what_an_address_reaches() {
    // The argument at [ebp+8], after `lea eax, [ebp-16]` and a call.
    let of = |texts: &[&str], succs: &[Vec<(u32, bool)>]| {
        let points = study(&blocks(texts, succs), &[8]);
        reach(&points.last().unwrap().unwrap().exposed)
    };
    let frame = "55 89e5 83ec10 8d45f0 known";
    assert_eq!(of(&[frame], &[vec![]]), Reach::Spared);
    assert_eq!(
        of(&["90", frame], &[vec![(1, false)], vec![]]),
        Reach::Exposed
    );
    // EBP after a call is the one of the entry only under the convention.
    assert_eq!(of(&[&format!("known {frame}")], &[vec![]]), Reach::Exposed);
    // So is the place of the save after a call that removes an assumed amount.
    assert_eq!(
        of(&[&format!("guessed {frame}")], &[vec![]]),
        Reach::Exposed
    );
    // A second save, below the first, and then lea ebp, [esp+4].
    assert_eq!(
        of(&["55 55 8d6c2404 83ec10 8d45f0 known"], &[vec![]]),
        Reach::Spared
    );
    // The first save is the one that ends it, so lea eax, [ebp-16] gets to the second one.
    let sample = blocks(&["55 55 89e5 83ec10 8d45f0 known"], &[vec![]]);
    let points = study(&sample, &[-4]);
    assert_eq!(
        reach(&points.last().unwrap().unwrap().exposed),
        Reach::Exposed
    );
    // The same with mov eax, ebp and xor ebp, ebp, which gives the frame away.
    assert_eq!(
        of(&["55 55 8d6c2404 83ec10 89e8 31ed known"], &[vec![]]),
        Reach::Whole
    );
    // A record above the save, where mov ebx, ebp and xor ebp, ebp left another EBP.
    let above = format!("89eb 31ed {OPEN} 89dd {frame}");
    assert_eq!(of(&[&above], &[vec![]]), Reach::Spared);
    // The prologue is not in the first block, or saves EBP twice, and then mov ebx, ebp;
    // xor ebp, ebp; mov eax, ebx and a call.
    let twice = "55 89e5 83ec10 89eb 31ed 89d8 known";
    let edges = [vec![(1, false)], vec![]];
    assert_eq!(of(&["85c0", twice], &edges), Reach::Whole);
    assert_eq!(of(&[&format!("55 {twice}")], &[vec![]]), Reach::Whole);
    // The place of the save goes back and is taken again by sub esp, 20, with lea eax, [esp].
    // That no block goes past it is a part of what the answer rests on.
    assert_eq!(of(&["55 5d 83ec14 8d0424 known"], &[vec![]]), Reach::Spared);
    // Here the read is of the place itself, with sub esp, 16, lea eax, [ebp-16] and
    // the space given back and taken again while ESP is not known.
    let text = "55 89e5 53 8b5d00 83ec10 lost 83c418 83ec18 8d45f0 known 8b4d00";
    let points = study(&blocks(&[text], &[vec![]]), &[0]);
    let exposed = points.last().unwrap().unwrap().exposed;
    assert_eq!((reach(&exposed), exposed.lost), (Reach::Spared, true));
    // The EBP that a record keeps is the one saved, and its link is in the reach.
    let record = format!("{OPEN} 8d6c2408 83ec08 8d0424 known");
    assert_eq!(of(&[&record], &[vec![]]), Reach::Whole);
}

/// What EBP holds somewhere in the function is what a nested routine receives, whatever EBP holds
/// when the address leaves, and the place of the saved EBP is where a block ends.
#[test]
fn the_frame_of_the_function_does_not_depend_on_what_ebp_holds() {
    use Reach::*;
    let cases: &[(&str, &str, i32, Reach)] = &[
        (
            "mov ebx, ebp; mov eax, ebx; call known",
            "89eb 89d8 known",
            -16,
            Whole,
        ),
        (
            "mov ebx, ebp; xor ebp, ebp; mov eax, ebx; call known",
            "89eb 31ed 89d8 known",
            -16,
            Whole,
        ),
        (
            "mov ebx, ebp; lea ebp, [ebp-20]; mov eax, ebx; call known",
            "89eb 8d6dec 89d8 known",
            -16,
            Whole,
        ),
        // What EBP holds is taken for a frame too.
        (
            "lea ebp, [ebp-20]; mov eax, ebp; call known",
            "8d6dec 89e8 known",
            -16,
            Whole,
        ),
        (
            "lea ebx, [ebp-16]; xor ebp, ebp; mov eax, ebx; call known",
            "8d5df0 31ed 89d8 known",
            -20,
            Spared,
        ),
        (
            "lea ebx, [ebp-16]; xor ebp, ebp; mov eax, ebx; call known",
            "8d5df0 31ed 89d8 known",
            -16,
            Exposed,
        ),
        (
            "lea ebx, [ebp-16]; xor ebp, ebp; mov eax, ebx; call known",
            "8d5df0 31ed 89d8 known",
            8,
            Spared,
        ),
        (
            "lea ebx, [ebp-16]; mov ebp, dword ptr [esi]; mov eax, ebx; call known",
            "8d5df0 8b2e 89d8 known",
            8,
            Spared,
        ),
        // Five places for EBP are more than the list has, so any address may be the frame.
        (
            "lea ebp, [ebp-4], four times; lea eax, [ebp+8]; call known",
            "8d6dfc 8d6dfc 8d6dfc 8d6dfc 8d4508 known",
            -28,
            Whole,
        ),
        (
            "lea ebp, [ebp-4], three times; lea eax, [ebp-4]; call known",
            "8d6dfc 8d6dfc 8d6dfc 8d45fc known",
            -28,
            Spared,
        ),
        // The frame is what EBP held when the function writes over the saved one, which then ends
        // nothing.
        (
            "mov ebx, ebp; mov dword ptr [ebp], esi; xor ebp, ebp; mov eax, ebx; call known",
            "89eb 897500 31ed 89d8 known",
            -16,
            Whole,
        ),
        (
            "lea ebx, [ebp-16]; mov dword ptr [ebp], esi; mov eax, ebx; call known",
            "8d5df0 897500 89d8 known",
            8,
            Exposed,
        ),
    ];
    for &(name, text, local, expected) in cases {
        assert_eq!(
            reach(&last(text, local).exposed),
            expected,
            "{name}, {local}"
        );
    }
}

/// The class of the register through which a program writes, one that may have an address of the
/// frame or one that has none.
#[test]
fn the_register_that_a_program_writes_through_has_its_class() {
    let cases: &[(&str, &str, Gpr, Class)] = &[
        (
            "mov esi, 0x404000; lea edi, [ebp-20]; movsd; movsd",
            "be00404000 8d7dec a5 a5",
            EDI,
            Own,
        ),
        (
            "std; lea edi, [ebp-16]; movsd; movsd; cld; movsd",
            "fd 8d7df0 a5 a5 fc a5",
            EDI,
            Own,
        ),
        (
            "OPEN; CLOSE; call known; mov dword ptr [ecx-4], 9",
            "OPEN CLOSE known c741fc09000000",
            ECX,
            Leftover,
        ),
        (
            "OPEN; mov eax, fs:[0x18]; mov edx, dword ptr [eax]; mov dword ptr [edx+16], 9",
            "OPEN 64a118000000 8b10 c7421009000000",
            EDX,
            Own,
        ),
        (
            "OPEN; mov edx, dword ptr fs:[0]; mov dword ptr [edx+16], 9",
            "OPEN 648b1500000000 c7421009000000",
            EDX,
            Own,
        ),
        (
            "OPEN; mov edx, fs:[4]; sub edx, 4; mov eax, dword ptr [edx+4]; mov dword ptr [eax-16], 9",
            "OPEN 648b1504000000 83ea04 8b4204 c740f009000000",
            EAX,
            Own,
        ),
        // Programs that need no record, and the same through `fs:[18h]`.
        (
            "mov edx, fs:[4]; sub edx, 4; mov dword ptr [edx+4], 9",
            "648b1504000000 83ea04 c7420409000000",
            EDX,
            Own,
        ),
        (
            "mov edx, fs:[4]; sub edx, 4; mov eax, edx; call known",
            "648b1504000000 83ea04 89d0 known",
            EAX,
            Own,
        ),
        (
            "mov edx, dword ptr fs:[si]; sub edx, 4; mov dword ptr [edx], 9",
            "64678b14 83ea04 c70209000000",
            EDX,
            Own,
        ),
        (
            "mov edx, gs:[4]; sub edx, 4; mov dword ptr [edx+4], 9",
            "658b1504000000 83ea04 c7420409000000",
            EDX,
            Own,
        ),
        (
            "mov eax, fs:[0x18]; mov edx, dword ptr [eax+4]; sub edx, 4; mov dword ptr [edx], 9",
            "64a118000000 8b5004 83ea04 c70209000000",
            EDX,
            Own,
        ),
        (
            "mov eax, gs:[0x18]; mov edx, dword ptr [eax+4]; sub edx, 4; mov dword ptr [edx], 9",
            "65a118000000 8b5004 83ea04 c70209000000",
            EDX,
            Own,
        ),
        (
            "mov eax, fs:[0x2c]; mov edx, dword ptr [eax]; mov dword ptr [edx], 9",
            "64a12c000000 8b10 c70209000000",
            EDX,
            Foreign,
        ),
        (
            "mov eax, dword ptr [ebp+ecx*4-0x40]; mov dword ptr [eax], 9",
            "8b448dc0 c70009000000",
            EAX,
            Foreign,
        ),
        (
            "mov eax, dword ptr [si]; mov dword ptr [eax], 9",
            "678b04 c70009000000",
            EAX,
            Foreign,
        ),
        // An address that a call may leave in ECX, and one that left before it came back.
        (
            "lea ecx, [ebp-24]; call known; mov dword ptr [ecx+8], 9",
            "8d4de8 known c7410809000000",
            ECX,
            Leftover,
        ),
        (
            "lea eax, [ebp-4]; mov dword ptr [0x404f00], eax; mov eax, dword ptr [0x404f00]; mov dword ptr [eax], 9",
            "8d45fc a3004f4000 a1004f4000 c70009000000",
            EAX,
            Near(-8),
        ),
    ];
    for &(name, text, reg, expected) in cases {
        assert_eq!(last(text, -16).before[usize::from(reg)], expected, "{name}");
    }
}

/// A record that opens with an unknown ESP exposes nothing. What says so is that the stack is
/// below what the function still uses, and every answer after that tells it.
#[test]
fn a_record_at_an_unknown_place_is_below_what_the_function_uses() {
    use Reach::*;
    let cases: &[(&str, &str, i32, Reach)] = &[
        // Addresses that leave before the record or after it.
        (
            "push 0; mov eax, esp; call known; pop ecx; call lost; OPEN",
            "6a00 89e0 known 59 lost OPEN",
            8,
            Spared,
        ),
        (
            "push 0; call lost; lea eax, [ebp-32]; call lost; pop ecx; OPEN",
            "6a00 lost 8d45e0 lost 59 OPEN",
            -16,
            Exposed,
        ),
        (
            "push 0; call lost; lea eax, [ebp-32]; call lost; add esp, 4; OPEN",
            "6a00 lost 8d45e0 lost 83c404 OPEN",
            -36,
            Spared,
        ),
        (
            "push 0; call lost; lea eax, [ebp-32]; call lost; OPEN",
            "6a00 lost 8d45e0 lost OPEN",
            -36,
            Spared,
        ),
        (
            "call lost; OPEN; sub esp, 8; lea eax, [ebp-44]; call known",
            "lost OPEN 83ec08 8d45d4 known",
            -48,
            Spared,
        ),
        (
            "call lost; OPEN; lea esp, [ebp-40]; mov eax, dword ptr [esp+8]; call known",
            "lost OPEN 8d65d8 8b442408 known",
            -16,
            Kept,
        ),
        (
            "call lost; pop ebx; OPEN; lea eax, [ebp-24]; call known",
            "lost 5b OPEN 8d45e8 known",
            -28,
            Spared,
        ),
        (
            "call lost; OPEN; lea eax, [ebp-24]; call known",
            "lost OPEN 8d45e8 known",
            -28,
            Spared,
        ),
        ("call lost; pop ecx; OPEN", "lost 59 OPEN", -28, Kept),
        (
            "call lost; pop ebx; lea esp, [ebp-28]; call lost; OPEN; lea eax, [ebp-24]; call known",
            "lost 5b 8d65e4 lost OPEN 8d45e8 known",
            -28,
            Spared,
        ),
        (
            "call lost; pop ebx; lea esp, [ebp-24]; call lost; OPEN; lea eax, [ebp-24]; call known",
            "lost 5b 8d65e8 lost OPEN 8d45e8 known",
            -28,
            Spared,
        ),
        (
            "call lost; pop ebx; lea esp, [ebp-20]; call lost; OPEN; lea eax, [ebp-24]; call known",
            "lost 5b 8d65ec lost OPEN 8d45e8 known",
            -28,
            Spared,
        ),
        (
            "call lost; lea esp, [ebp-20]; call lost; OPEN; lea eax, [ebp-24]; call known",
            "lost 8d65ec lost OPEN 8d45e8 known",
            -28,
            Spared,
        ),
        (
            "add esp, 4; call lost; OPEN; lea eax, [ebp-28]; call known",
            "83c404 lost OPEN 8d45e4 known",
            -32,
            Spared,
        ),
        (
            "add esp, 4; call lost; OPEN; lea eax, [ebp-24]; call known",
            "83c404 lost OPEN 8d45e8 known",
            -32,
            Spared,
        ),
        (
            "call lost; lea esp, [ebp-20]; call lost; OPEN; lea eax, [ebp-24]; call known; lea eax, [ebp-16]; call known",
            "lost 8d65ec lost OPEN 8d45e8 known 8d45f0 known",
            -32,
            Spared,
        ),
        (
            "call lost; lea esp, [ebp-20]; call lost; OPEN; lea eax, [ebp-16]; call known; lea eax, [ebp-24]; call known",
            "lost 8d65ec lost OPEN 8d45f0 known 8d45e8 known",
            -32,
            Spared,
        ),
        (
            "call lost; lea esp, [ebp-20]; call lost; OPEN; lea eax, [ebp-16]; call known",
            "lost 8d65ec lost OPEN 8d45f0 known",
            -32,
            Spared,
        ),
        (
            "call lost; OPEN; CLOSE; OPEN; lea eax, [ebp-24]; call known",
            "lost OPEN CLOSE OPEN 8d45e8 known",
            -28,
            Spared,
        ),
        (
            "call lost; OPEN; pop ebx; CLOSE; OPEN; lea eax, [ebp-24]; call known",
            "lost OPEN 5b CLOSE OPEN 8d45e8 known",
            -28,
            Spared,
        ),
        (
            "call lost; OPEN; CLOSE; pop ebx; OPEN; lea eax, [ebp-24]; call known",
            "lost OPEN CLOSE 5b OPEN 8d45e8 known",
            -28,
            Spared,
        ),
        (
            // The record may be above the address.
            "call lost; add esp, 28; lea eax, [ebp-24]; call known; OPEN; sub esp, 32; call known",
            "lost 83c41c 8d45e8 known OPEN 83ec20 known",
            -32,
            Spared,
        ),
        (
            "call lost; pop ecx; OPEN; mov eax, esp; push eax",
            "lost 59 OPEN 89e0 50",
            -28,
            Whole,
        ),
        ("call lost; OPEN", "lost OPEN", -28, Kept),
    ];
    for &(name, text, local, expected) in cases {
        let exposed = last(text, local).exposed;
        assert_eq!(reach(&exposed), expected, "{name}, {local}");
        assert!(exposed.lost, "{name}");
    }
}

/// Where an answer starts to rest on the place of a stack that nobody knows.
#[test]
fn what_runs_with_an_unknown_stack_pointer_is_told() {
    let cases = [
        // A call that loses ESP is itself at a known place.
        ("known 6a00 OPEN lost", false),
        ("lost 8b5de4", false),
        ("lost known", true),
        ("lost 6a00", true),
        ("lost OPEN", true),
        ("lost CREATE", true),
        ("OPEN lost CLOSE", true),
        // mov dword ptr [ebx], 9, through ESP and with a known one again.
        ("lost c70309000000 c7042409000000", false),
        ("lost 8d65e4 6a00 known", false),
    ];
    for (text, expected) in cases {
        assert_eq!(last(text, -16).exposed.lost, expected, "{text}");
    }
    // It goes on with the paths, and a handler starts after it.
    let edges = [
        vec![(1, false), (2, true)],
        vec![(3, false)],
        vec![],
        vec![],
    ];
    let sample = blocks(&["FRAME lost", "57", "90", "90"], &edges);
    let points = study(&sample, &[]);
    let of = |block: usize| points[sample.program.blocks[block].first_op as usize].unwrap();
    let lost = [0, 1, 2, 3].map(|block| of(block).exposed.lost);
    assert_eq!(lost, [false, true, true, true]);
}

/// A read may find what a push of an unknown place left. The answer is wrong then, and tells that
/// it rests on that never being so.
#[test]
fn a_read_of_what_a_lost_push_left_is_told() {
    // mov ebx, [ebp-32] reads the EBP of a record and gives it to a call.
    let end = "OPEN c745f005000000 8b5de0 89d8 known";
    // push 9 over the local, which the function takes again and then reads, a read
    // of what a callee kept there, and one through a pointer of no known place, which gets no
    // answer.
    let local = "83ec10 c745e005000000";
    // After the call it gives back the 16 bytes, whatever the call took.
    for (text, given) in [
        ("lost 83c410 6a09 8d65d4 8b4de0", false),
        ("8d75e0 lost 83c410 known 8b1e", true),
        ("known 8d75e0 01c6 lost 83c410 6a09 8b0e", true),
    ] {
        let point = last(&format!("{local} {text}"), -32);
        assert!(point.exposed.lost, "{text}");
        assert_eq!(point.given > -36, given, "{text}");
    }
    for start in [
        "lost OPEN 8d65d8 c745e005000000 lost CLOSE",
        "6a00 6a00 lost OPEN 8d65d8 c745e005000000 lost CLOSE",
        "6a00 6a00 lost 83c408 OPEN 8d65d8 c745e005000000 lost CLOSE",
    ] {
        let point = last(&format!("{start} {end}"), -16);
        assert_eq!(point.before[usize::from(EAX)], Foreign, "{start}");
        assert_eq!(reach(&point.exposed), Reach::Kept, "{start}");
        assert!(point.exposed.lost, "{start}");
    }
}

/// What closes a record starts at the link of one, and elsewhere it may put any address in
/// `fs:[0]`. add esp, 8 leaves the four pops at the EBP of the record.
#[test]
fn a_closing_out_of_its_record_gives_the_frame_away() {
    let cases = [
        ("OPEN CLOSE known", (Reach::Kept, false)),
        ("OPEN 6a00 58 CLOSE known", (Reach::Kept, false)),
        ("OPEN OPEN CLOSE CLOSE known", (Reach::Kept, false)),
        // One that starts at the EBP of the record, one that starts below the record, and one in a
        // function that opens none.
        ("OPEN 83c408 CLOSE known", (Reach::Whole, false)),
        ("OPEN 6a00 CLOSE known", (Reach::Whole, false)),
        ("6a00 6a00 6a00 CLOSE known", (Reach::Whole, false)),
        // The first of these where another record opens later, at the place of the wrong closing.
        ("OPEN 83c408 CLOSE known OPEN", (Reach::Whole, false)),
        // The same from two bytes below that EBP and from two above it, so EDX has a half of it.
        ("OPEN 83c406 CLOSE known OPEN", (Reach::Whole, false)),
        ("OPEN 83c40a CLOSE known OPEN", (Reach::Whole, false)),
        // The EBP of the record of a constructor, by lea esp, [ebp-36].
        ("CREATE 8d65dc CLOSE known OPEN", (Reach::Whole, false)),
        // One that starts at the handler puts no address of the frame in `fs:[0]`.
        ("OPEN 83c404 CLOSE OPEN known", (Reach::Kept, false)),
        // Two records that open at the same place, one after the other.
        ("OPEN CLOSE OPEN CLOSE known", (Reach::Kept, false)),
        // One at a place that is not known, and mov eax, [ebp-48] in a record at such a place.
        ("OPEN lost 83c408 CLOSE known", (Reach::Kept, true)),
        ("lost OPEN 8b45d0 known", (Reach::Kept, true)),
    ];
    for (text, expected) in cases {
        let exposed = last(&format!("c745f005000000 {text}"), -16).exposed;
        assert_eq!((reach(&exposed), exposed.lost), expected, "{text}");
    }
}

/// The space that the function gives back when it moves ESP up to a known place, where a push of
/// an unknown ESP may land.
#[test]
fn a_position_whose_space_was_given_back_is_told() {
    let cases: &[(&str, &str, i32, bool)] = &[
        // After a call that loses ESP, and by a known amount.
        ("push 5; call lost; push 9", "6a05 lost 6a09", -32, false),
        (
            "call lost; lea esp, [ebp-12]; call lost; push 1; push 9",
            "lost 8d65f4 lost 6a01 6a09",
            -28,
            true,
        ),
        (
            "call lost; lea esp, [ebp-28]; call lost; push 1; push 9",
            "lost 8d65e4 lost 6a01 6a09",
            -28,
            false,
        ),
        (
            "call lost; lea esp, [ebp-40]; OPEN; call lost; CLOSE; push 9",
            "lost 8d65d8 OPEN lost CLOSE 6a09",
            -40,
            false,
        ),
        ("call lost; push 9", "lost 6a09", -28, false),
        ("add esp, 4", "83c404", -28, true),
        ("add esp, 4", "83c404", -31, true),
        ("add esp, 4", "83c404", -25, true),
        ("add esp, 4", "83c404", -24, false),
        ("add esp, 4", "83c404", -32, true),
        ("add esp, 1", "83c401", -31, true),
        ("add esp, 1", "83c401", -27, false),
        ("add esp, 4; sub esp, 4", "83c404 83ec04", -28, false),
        ("add esp, 8; sub esp, 4", "83c408 83ec04", -28, true),
        ("add esp, 8; sub esp, 4", "83c408 83ec04", -24, false),
        (
            "add esp, 8; push 1; push 2; call lost",
            "83c408 6a01 6a02 lost",
            -28,
            false,
        ),
        (
            "add esp, eax; lea esp, [ebp-20]; call lost",
            "01c4 8d65ec lost",
            -20,
            false,
        ),
        (
            "add esp, eax; lea esp, [ebp-20]; call lost",
            "01c4 8d65ec lost",
            -24,
            true,
        ),
        ("call lost; lea esp, [ebp-20]", "lost 8d65ec", -24, true),
        ("call lost; lea esp, [ebp-20]", "lost 8d65ec", -23, true),
        ("call lost; lea esp, [ebp-20]", "lost 8d65ec", -20, false),
        ("call lost; sub esp, 8", "lost 83ec08", -28, false),
        (
            "call lost; lea esp, [ebp-20]; push 1; call lost",
            "lost 8d65ec 6a01 lost",
            -24,
            false,
        ),
        ("OPEN; CLOSE", "OPEN CLOSE", -32, true),
        ("OPEN; CLOSE", "OPEN CLOSE", -28, false),
        // The pops after a call that may take none of what was there.
        ("call lost; pop ecx", "lost 59", -28, true),
        ("call lost; pop ecx", "lost 59", -24, false),
        ("call lost; pop ecx; pop ecx", "lost 59 59", -24, true),
        ("call lost; call cleans", "lost cleans", -24, true),
        ("call lost; call cleans", "lost cleans", -20, false),
        ("call lost; push 1; pop ecx", "lost 6a01 59", -28, false),
        ("call lost; push 1; pop ecx", "lost 6a01 59", -32, true),
        ("push 1; call lost; pop ecx", "6a01 lost 59", -28, false),
        (
            "call lost; mov esp, ecx; pop ecx",
            "lost 89cc 59",
            -28,
            false,
        ),
        // What a callee removes is not given back.
        (
            "push 1; push 2; call cleans",
            "6a01 6a02 cleans",
            -32,
            false,
        ),
        (
            "push 1; push 2; call known; add esp, 8",
            "6a01 6a02 known 83c408",
            -32,
            true,
        ),
    ];
    for &(name, text, local, expected) in cases {
        let given = last(text, local).given > i64::from(local) - 4;
        assert_eq!(given, expected, "{name}, {local}");
    }
}

/// Where ESP goes up to an unknown place nothing tells what the function gave back. That no push
/// lands there is what the answers rest on from the first one on.
#[test]
fn space_that_goes_back_to_an_unknown_place_is_not_told() {
    let cases: &[(&str, &str, i32)] = &[
        (
            "OPEN; push 1; OPEN; call lost; CLOSE; push 9",
            "OPEN 6a01 OPEN lost CLOSE 6a09",
            -32,
        ),
        (
            "push 5; push 0; push dword ptr fs:[0]; call lost; CLOSE; push 9",
            "6a05 6a00 64ff3500000000 lost CLOSE 6a09",
            -4,
        ),
        (
            "OPEN; call lost; OPEN; CLOSE; push 9",
            "OPEN lost OPEN CLOSE 6a09",
            -32,
        ),
        (
            "call lost; lea esp, [ebp-40]; OPEN; call lost; OPEN; CLOSE; push 9",
            "lost 8d65d8 OPEN lost OPEN CLOSE 6a09",
            -32,
        ),
        ("add esp, eax", "01c4", -100),
        ("and esp, -16", "83e4f0", -16),
        ("mov esp, ebx", "89dc", 8),
        (
            "call lost; mov ebp, ebx; mov esp, ebp",
            "lost 89dd 89ec",
            -28,
        ),
    ];
    for &(name, text, local) in cases {
        let point = last(&format!("{text} 6a09"), local);
        assert!(point.given <= i64::from(local) - 4, "{name}, {local}");
        assert!(point.exposed.lost, "{name}");
    }
}

/// A callee that loses ESP may take nothing, and what the function removes after it is then where it
/// was before.
#[test]
fn space_that_goes_back_after_a_call_that_may_take_nothing_is_told() {
    let cases: &[(&str, &str, i32)] = &[
        (
            "push 0; push 0; call lost; OPEN; lea esp, [ebp-40]; call lost; CLOSE; push 9",
            "6a00 6a00 lost OPEN 8d65d8 lost CLOSE 6a09",
            -32,
        ),
        (
            "push 5; push 0; push dword ptr fs:[0]; OPEN; CLOSE; call lost; CLOSE; push 9",
            "6a05 6a00 64ff3500000000 OPEN CLOSE lost CLOSE 6a09",
            -32,
        ),
        (
            "push 5; call lost; pop ecx; push 9",
            "6a05 lost 59 6a09",
            -32,
        ),
        (
            "OPEN; call lost; CLOSE; push 9",
            "OPEN lost CLOSE 6a09",
            -32,
        ),
        (
            "OPEN; call lost; CLOSE; push 9",
            "OPEN lost CLOSE 6a09",
            -40,
        ),
        (
            "OPEN; call lost; CLOSE; push 9",
            "OPEN lost CLOSE 6a09",
            -29,
        ),
        (
            "OPEN; push 5; push 0; push dword ptr fs:[0]; call lost; CLOSE; push 9",
            "OPEN 6a05 6a00 64ff3500000000 lost CLOSE 6a09",
            -44,
        ),
        (
            "push 5; push 0; push dword ptr fs:[0]; call lost; CLOSE; push 9; OPEN; CLOSE",
            "6a05 6a00 64ff3500000000 lost CLOSE 6a09 OPEN CLOSE",
            -32,
        ),
        (
            "push 5; push 0; push dword ptr gs:[0]; OPEN; CLOSE; call lost; CLOSE; push 9",
            "6a05 6a00 65ff3500000000 OPEN CLOSE lost CLOSE 6a09",
            -32,
        ),
        (
            "push 5; push 0; push dword ptr fs:[0]; call lost; CLOSE; push 9",
            "6a05 6a00 64ff3500000000 lost CLOSE 6a09",
            -32,
        ),
        (
            "push 5; call lost; CLOSE; push 9",
            "6a05 lost CLOSE 6a09",
            -32,
        ),
        (
            "call lost; OPEN; lea esp, [ebp-40]; call lost; mov dword ptr [ebp-32], 5; CLOSE; push 9",
            "lost OPEN 8d65d8 lost c745e005000000 CLOSE 6a09",
            -32,
        ),
        (
            "sub esp, 16; lea esp, [ebp-16]; call lost; OPEN; lea esp, [ebp-28]; mov dword ptr [ebp-20], 5; call lost; CLOSE; push 9",
            "83ec10 8d65f0 lost OPEN 8d65e4 c745ec05000000 lost CLOSE 6a09",
            -20,
        ),
        (
            "sub esp, 16; lea esp, [ebp-16]; call lost; OPEN; lea esp, [ebp-28]; call lost; mov dword ptr [ebp-20], 5; CLOSE; push 9",
            "83ec10 8d65f0 lost OPEN 8d65e4 lost c745ec05000000 CLOSE 6a09",
            -20,
        ),
        (
            "call lost; OPEN; CLOSE; push 9",
            "lost OPEN CLOSE 6a09",
            -32,
        ),
        (
            "call lost; OPEN; CLOSE; add esp, 4",
            "lost OPEN CLOSE 83c404",
            -28,
        ),
        (
            "push 0; push 0; call lost; add esp, 8; OPEN; lea esp, [ebp-40]; call lost; CLOSE; push 9",
            "6a00 6a00 lost 83c408 OPEN 8d65d8 lost CLOSE 6a09",
            -32,
        ),
        (
            "push 0; push 0; call lost; lea esp, [esp+8]; OPEN; lea esp, [ebp-40]; call lost; CLOSE; push 9",
            "6a00 6a00 lost 8d642408 OPEN 8d65d8 lost CLOSE 6a09",
            -32,
        ),
    ];
    for &(name, text, local) in cases {
        let point = last(&format!("{text} 6a09"), local);
        assert!(
            point.given > i64::from(local) - 4,
            "{name}, {local}, {}",
            point.given
        );
        assert!(point.exposed.lost, "{name}");
    }
}

/// Whether the space of the local is given back at the end of the program.
fn given_back(texts: &[&str], succs: &[Vec<(u32, bool)>], local: i32) -> bool {
    let sample = blocks(texts, succs);
    study(&sample, &[]).pop().unwrap().unwrap().given > i64::from(local) - 4
}

/// What joins from two paths. ESP is known on both and not after them.
#[test]
fn a_join_has_what_each_path_gave_back() {
    // `mov dword [ebp-28], 5` and `push 9`.
    let end = "c745e405000000 6a09";
    let edges = [vec![(1, false), (2, false)], vec![(2, false)], vec![]];
    let of = |second: &str| given_back(&["FRAME", second, end], &edges, -28);
    assert!(of("83c404")); // add esp, 4
    assert!(!of("83ec04")); // sub esp, 4
    // One path loses ESP in a call, and the other may raise it.
    let edges = [
        vec![(1, false), (2, false)],
        vec![(3, false)],
        vec![(3, false)],
        vec![],
    ];
    let of = |second: &str| given_back(&["FRAME", "lost", second, end], &edges, -28);
    assert!(of("83c404"));
    assert!(!of("90"));
    // A loop that only pushes gives nothing back, whatever it pushes over.
    let edges = [vec![(1, false)], vec![(1, false), (2, false)], vec![]];
    let sample = blocks(&["FRAME", "6a00 6a00", "57 known"], &edges);
    let points = study(&sample, &[]);
    assert!(points.iter().flatten().all(|point| point.given == i64::MIN));
    // So does one that pops as much as it pushes, once ESP is not known.
    assert!(!given_back(&["FRAME lost", "6a00 59", "57"], &edges, -28));
    // One that pops more gives back all of it.
    assert!(given_back(&["FRAME lost", "59", "57"], &edges, 1_000));
    assert!(!given_back(&["FRAME lost", "90", "57"], &edges, -28));
    // With a known one, what the pop gives back is what the push takes again.
    assert!(given_back(&["FRAME", "6a00 59", "90"], &edges, -32));
    assert!(!given_back(&["FRAME", "6a00 59", "90"], &edges, -28));
}

/// A constructor with a `try` in its body, where nothing tells how much the call removes. The
/// record of the constructor is out of the reach of the local that the body gives away. What takes
/// the record out exposes everything, but after that the constructor only returns.
#[test]
fn the_record_of_a_constructor_takes_nothing_from_its_body() {
    let edges = [
        vec![(1, false), (2, false)],
        vec![(2, false)],
        vec![(3, false), (4, false)],
        vec![(4, false)],
        vec![],
    ];
    // lea eax, [ebp-20], a call, a record around another, push 9 and mov ebx, [ebp-28].
    let body = "8d45ec known OPEN known CLOSE 6a09 8b5de4";
    let texts = ["FRAME 84d2", "CREATE", body, "known UNLINK", "90"];
    let sample = blocks(&texts, &edges);
    let points = study(&sample, &[-28, -20]);
    let end = |block: usize| {
        let block = &sample.program.blocks[block];
        points[(block.first_op + block.ops) as usize - 1].unwrap()
    };
    let body = end(2);
    assert_eq!(reach(&body.exposed), Reach::Spared);
    assert_eq!(body.exposed.positions & 0b11, 0b10);
    // The closing pops from where ESP was before the call at the highest.
    assert_eq!(body.given, -32);
    assert!(body.exposed.lost);
    assert_eq!(body.after[usize::from(EBX)], Foreign);
    for block in [3, 4] {
        assert_eq!(reach(&end(block).exposed), Reach::Whole);
    }
}

/// What the record of a constructor keeps, and where. It is in the 16 bytes from [ebp-44] on, with
/// EBP at [ebp-36].
#[test]
fn the_record_of_a_constructor_is_one_of_the_function() {
    use Reach::*;
    let cases = [
        // lea eax, [ebp-36] or [ebp-32] and a call.
        ("8d45dc known CREATE", Whole),
        ("8d45e0 known CREATE", Exposed),
        // At an unknown place, and lea eax, [ebp-24].
        ("lost CREATE 8d45e8 known", Spared),
        // The two instructions that take it out give a link to nobody knows whom.
        ("CREATE", Kept),
        ("CREATE UNLINK", Whole),
    ];
    for (text, expected) in cases {
        assert_eq!(reach(&last(text, -28).exposed), expected, "{text}");
    }
    let ebx = |text: &str| last(text, -28).after[usize::from(EBX)];
    // mov ebx, [ebp-36], mov ebx, [ebp-48] and mov ebx, [esp+8].
    assert_eq!(ebx("CREATE 8b5ddc"), Own);
    assert_eq!(ebx("CREATE 8b5dd0"), Foreign);
    assert_eq!(ebx("CREATE 8b5c2408"), Own);
    assert_eq!(ebx("83c4f0 lost 8b5c2408"), Foreign);
}

/// An address is exposed on the paths that go past the place where it leaves, and its class
/// goes with them too.
#[test]
fn what_leaves_is_exposed_only_after_it() {
    // lea eax, [ebp-20]; the block 2 gives it to a call, and 3 is on a path of its own.
    let edges = [
        vec![(1, false), (3, false)],
        vec![(2, false), (4, false)],
        vec![(1, false)],
        vec![],
        vec![],
    ];
    let sample = blocks(&["FRAME 8d45ec", "90", "8d45ec known", "90", "90"], &edges);
    let points = study(&sample, &[-20, -16, 8]);
    let first = |block: usize| points[sample.program.blocks[block].first_op as usize].unwrap();
    let seen = [0, 1, 3, 4].map(|block| {
        let exposed = first(block).exposed;
        (exposed.positions & 0b111, exposed.spared & 0b111)
    });
    assert_eq!(seen, [(0, 0), (0b011, 0b100), (0, 0), (0b011, 0b100)]);
    let eax = usize::from(EAX);
    assert_eq!([1, 2, 3].map(|block| first(block).before[eax]), [Own; 3]);
    // The code that no path reaches says nothing, and a handler has everything exposed.
    let edges = [
        vec![(2, false)],
        vec![(2, false)],
        vec![(3, true)],
        vec![(4, false)],
        vec![],
    ];
    let sample = blocks(&["FRAME", "89e8 50", "90", "90", "90"], &edges);
    let points = study(&sample, &[-16]);
    let first = |block: usize| points[sample.program.blocks[block].first_op as usize];
    assert!(first(1).is_none());
    assert_eq!(first(2).unwrap().before[eax], Foreign);
    assert_eq!(reach(&first(2).unwrap().exposed), Reach::Kept);
    for block in [3, 4] {
        let point = first(block).unwrap();
        assert_eq!(reach(&point.exposed), Reach::Whole);
        assert_eq!(point.before, handler());
    }
}

fn handler() -> [Class; GPRS] {
    let mut classes = [Leftover; GPRS];
    for reg in [ESP, EBP] {
        classes[usize::from(reg)] = Own;
    }
    classes
}

/// A position holds one class for the whole function, a store after the load included.
#[test]
fn a_position_has_one_class() {
    let edges = [vec![(1, false)], vec![(1, false), (2, false)], vec![]];
    // mov ecx, [ebp-8]; mov [ebp-8], ebx or ebp.
    let of = |store: &str| {
        let texts = ["55 89e5 83ec10 90", &format!("8b4df8 {store}"), "90"];
        let point = study(&blocks(&texts, &edges), &[]).pop().unwrap().unwrap();
        point.after[usize::from(ECX)]
    };
    assert_eq!(of("895df8"), Foreign);
    assert_eq!(of("896df8"), Own);
    // Through another position and back, against the order of the code.
    let chain = "8b45f4 8945f8 8b45f0 8945f4 8d45fc 8945f0 8b4df8";
    let point = last(chain, -16);
    assert_eq!(point.after[usize::from(ECX)], Own);
}

/// The hypotheses of what says where an address is, and of what says that a value is none.
#[test]
fn the_exposure_lists_what_it_rests_on() {
    let abi = HypothesisSet::of(Hypothesis::AbiAssumed);
    let of = |text: &str| last(text, -16).exposed.hypotheses;
    let clear = "31c0 31c9 31d2 known 31c0 31c9 31d2";
    assert_eq!(of("8d45ec known"), HypothesisSet::EMPTY);
    // EBP, which the call kept, places the address and the reads.
    assert_eq!(of(&format!("{clear} 8d45ec 50")), abi);
    assert_eq!(of(&format!("{clear} 8b45ec")), HypothesisSet::EMPTY);
    assert_eq!(of(&format!("{clear} OPEN 8b45ec")), abi);
    assert_eq!(of("OPEN 8b45ec"), HypothesisSet::EMPTY);
    // `mov [esi], ebx`, which the call kept.
    assert_eq!(of(&format!("{clear} 891e")), abi);
    // `lea esp, [ebp-36]` moves ESP to a place that EBP gives.
    assert_eq!(of(&format!("{clear} 8d65dc")), abi);
}

/// No path of [`random_program`] without a loop that only raises ESP gets here.
const FAR: i64 = 1_000;

/// What is given back at the entry of each block, from walks in any order until nothing rises.
fn space_slowly(solution: &Solution<'_>, random: &mut Random) -> Vec<Given> {
    let code = solution.code();
    let program = code.program;
    let nothing = Given {
        below: i64::MIN,
        esp: i64::MIN,
    };
    let mut entry = vec![nothing; program.blocks.len()];
    entry[program.entry as usize].esp = 0;
    let mut left = solution.reached();
    while !left.is_empty() {
        let block = left.swap_remove(random.below(left.len() as u64) as usize);
        let events = code.events.of(block);
        let mut given = entry[block];
        for event in events {
            given = space::after(given, event);
        }
        for succ in program.succs(&program.blocks[block]) {
            let old = entry[succ.target as usize];
            let esp = match given.esp {
                _ if succ.exceptional => i64::MIN,
                esp if esp > FAR => i64::MAX,
                esp => esp,
            };
            let new = Given {
                below: old.below.max(given.below),
                esp: old.esp.max(esp),
            };
            if new != old {
                entry[succ.target as usize] = new;
                left = solution.reached();
            }
        }
    }
    entry
}

/// The values of a walk that the reference solves, one class for each dword that a write names.
struct Cells {
    held: HashMap<i32, Class>,
    rose: bool,
}

impl Values for Cells {
    type Of = Class;

    fn pay(&mut self, _units: u64) -> bool {
        true
    }

    fn class(&self, class: Class) -> Class {
        class
    }

    fn map(&mut self, value: Class, map: Map) -> Class {
        match (map, value) {
            (Map::Same, _) => value,
            (Map::Left, Own) => Leftover,
            (Map::Left, _) => value,
            (_, Leftover) => Own,
            (Map::Add(more), Near(offset)) => Near(offset + more),
            (Map::Add(..0) | Map::Move, Foreign) => Moved,
            (Map::Move, Near(_)) => Astray,
            _ => value,
        }
    }

    fn join(&mut self, one: Class, other: Class) -> Class {
        match (one, other) {
            (Near(one), Near(other)) if one != other => Astray,
            _ => one.max(other),
        }
    }

    fn read(&mut self, cells: RangeInclusive<i32>) -> Class {
        cells.fold(Foreign, |all, cell| {
            let held = self.held.get(&cell).copied();
            self.join(all, held.unwrap_or_default())
        })
    }

    fn write(&mut self, cells: RangeInclusive<i32>, value: Class) {
        for cell in cells {
            let old = self.held.get(&cell).copied().unwrap_or_default();
            let new = self.join(old, value);
            self.rose |= new != old;
            self.held.insert(cell, new);
        }
    }
}

/// The classes at the entry of each block, from walks in any order until nothing rises.
fn classes_slowly(
    solution: &Solution<'_>,
    space: &Space,
    random: &mut Random,
) -> Vec<[Class; GPRS]> {
    let code = solution.code();
    let program = code.program;
    let mut cells = Cells {
        held: HashMap::new(),
        rose: false,
    };
    let mut entry = vec![[Foreign; GPRS]; program.blocks.len()];
    for entry in &mut entry {
        entry[usize::from(ESP)] = Own;
    }
    let mut left = solution.reached();
    while !left.is_empty() {
        let block = left.swap_remove(random.below(left.len() as u64) as usize);
        cells.rose = false;
        let exit = classes::walk(
            code,
            space.shared(),
            block,
            entry[block],
            &mut cells,
            |_| {},
        );
        let mut rose = cells.rose;
        for succ in program.succs(&program.blocks[block]) {
            let exit = if succ.exceptional { handler() } else { exit };
            for (held, class) in entry[succ.target as usize].iter_mut().zip(exit) {
                let new = cells.join(*held, class);
                rose |= new != *held;
                *held = new;
            }
        }
        if rose {
            left = solution.reached();
        }
    }
    entry
}

/// What is exposed at the entry of each block, from walks in any order until nothing changes.
fn expose_slowly(
    solution: &Solution<'_>,
    pass: &Pass<'_>,
    positions: &[i32],
    random: &mut Random,
) -> Vec<Exposed> {
    let program = solution.code().program;
    let mut exposure = Exposure {
        entry: vec![Exposed::default(); program.blocks.len()],
    };
    let mut left = solution.reached();
    while !left.is_empty() {
        let block = left.swap_remove(random.below(left.len() as u64) as usize);
        let mut exit = exposure.entry[block];
        pass.walk(&exposure, block, positions, |_, exposed, _| exit = *exposed);
        for succ in program.succs(&program.blocks[block]) {
            let mut exit = exit;
            if succ.exceptional {
                exit.whole();
                exit.lost = true;
            }
            let entry = &mut exposure.entry[succ.target as usize];
            let joined = entry.join(&exit);
            if joined != *entry {
                *entry = joined;
                left = solution.reached();
            }
        }
    }
    exposure.entry
}

/// A program of the forms that the pass tells apart.
pub(super) fn random_program(random: &mut Random) -> Sample {
    const PIECES: [&str; 88] = [
        // lea ebx, [ebp-12]; mov [0x404000], ebx; mov esi, [0x404000]; mov esi, fs:[0]; sub esi, 4.
        "8d5df4 891d00404000 8b3500404000",
        "8d5df4 891d00404000",
        "8b3500404000",
        "648b3500000000",
        "83ee04",
        // A record at an unknown place and mov ebx, [ebp-32], one of a constructor that is taken
        // out, and lea eax, [ebp-16], a call that may give it back and mov ecx, [ebx-16].
        "lost OPEN 8b5de0",
        "CREATE known UNLINK",
        "8d45f0 gives 89c3 OPEN 8b4bf0",
        "8d45f0 gives 89c3 OPEN 8b4bf0",
        "CREATE",
        "CREATE",
        "UNLINK",
        "OPEN",
        "OPEN",
        "CLOSE",
        "CLOSE",
        "known",
        "known",
        "lost",
        "lost",
        "nested",
        "cleans",
        // lea r, [ebp-n] and mov between registers.
        "8d45ec",
        "8d4de8",
        "8d5de4",
        "8d75f0",
        "8d7dd8",
        "89c1",
        "89cb",
        "89de",
        "89f8",
        "89ea",
        // mov [ebp-n], r and mov r, [ebp-n].
        "8945f8",
        "895df4",
        "894dec",
        "896df0",
        "8b45f8",
        "8b4df4",
        "8b5dec",
        "8b75d8",
        "8b7de0",
        // mov [ebx], eax; mov eax, [ebx]; mov edx, fs:[4]; mov ebx, fs:[2Ch].
        "8903",
        "8b03",
        "648b1504000000",
        "648b1d2c000000",
        // add esp, 4; sub esp, 8; lea esp, [ebp-24]; mov esp, ebp; sub esp, eax.
        "83c404",
        "83ec08",
        "8d65e8",
        "89ec",
        "29c4",
        "50",
        "51",
        "53",
        "58",
        "59",
        "5b",
        "a5",
        "f3a5",
        "31c0",
        "0f44c5",
        "660f6ec0",
        // lea esp, [ebp-n], from above the records to below them.
        "8d65f0",
        "8d65d8",
        "8d65d8",
        "8d65c8",
        "8d65b4",
        "83ec28",
        // EBP in EBX, back from it, and with something else.
        "89eb",
        "89dd",
        "31ed",
        "8d6dec",
        // mov cl, al; mov cl, 0xec; xchg cl, bl; bswap edi; xadd esi, edi.
        "88c1",
        "b1ec",
        "86d9",
        "0fcf",
        "0fc1fe",
        // mov [ebp-22], bx; mov cx, [ebp-34]; xchg [ebp-48], eax.
        "66895dea",
        "668b4dde",
        "8745d0",
        // mov dword [ebp-32], 5; mov ebx, [ebp-48]; mov eax, [ebp-36]; mov ebx, [ebp-32].
        "c745e005000000",
        "8b5dd0",
        "8b45dc",
        "8b5de0",
        "8b5de0",
        // lea r, [ebp-n]; push r.
        "8d45ec 50",
        "8d4df4 51",
        "8d5de0 53",
        "8d45d4 50",
    ];
    // Few of them in each program, so that one that exposes everything is not in all.
    let some: [&str; 10] =
        std::array::from_fn(|_| PIECES[random.below(PIECES.len() as u64) as usize]);
    let count = 1 + random.below(8) as usize;
    let mut texts = Vec::new();
    let mut succs = Vec::new();
    for _ in 0..count {
        let mut text = String::new();
        for _ in 0..1 + random.below(8) {
            text.push_str(some[random.below(10) as usize]);
            text.push(' ');
        }
        if random.coin(6) {
            text.push_str("6800404000 c3"); // push of an address, ret
        }
        texts.push(text);
        let targets = 0..random.below(3);
        let target = |_| (random.below(count as u64) as u32, random.coin(10));
        succs.push(targets.map(target).collect());
    }
    texts[0].insert_str(0, "FRAME ");
    let texts: Vec<&str> = texts.iter().map(String::as_str).collect();
    blocks(&texts, &succs)
}

/// Up to four areas, sorted and apart, some of them side by side.
pub(super) fn random_areas(random: &mut Random) -> Vec<(i32, i32)> {
    let step = [1, 4][random.below(2) as usize];
    let place = |_| step * random.below(76 / step as u64) as i32 - 64;
    let mut places: Vec<i32> = (0..8).map(place).collect();
    places.sort_unstable();
    places.dedup();
    places
        .windows(2)
        .step_by(1 + random.below(2) as usize)
        .map(|pair| (pair[0], pair[1]))
        .collect()
}

pub(super) fn random_positions(random: &mut Random, count: usize) -> Vec<i32> {
    let mut positions: Vec<i32> = (0..count).map(|_| random.below(72) as i32 - 60).collect();
    positions.sort_unstable();
    positions
}

/// The classes and the exposure are the least ones, which visits in any order give.
#[test]
fn the_classes_and_the_exposure_do_not_depend_on_the_order() {
    let mut random = Random(0x6b1f_03d7_9a52_c4e1);
    let mut seen = HashMap::<&str, u32>::new();
    for _ in 0..6_000 {
        let sample = random_program(&mut random);
        let mut solution = Solution::of(&sample);
        if random.coin(3) {
            let areas = random_areas(&mut random);
            solution.cleanup = Cleanup::chosen(&areas, HypothesisSet::EMPTY);
        }
        let code = solution.code();
        let space = Space::of(code, &mut Unmetered).unwrap();
        let slow = space_slowly(&solution, &mut random);
        for block in solution.reached() {
            assert_eq!(space.entry(block), slow[block], "{block}");
        }
        let classes = classes::classes(code, &space, &mut Unmetered).unwrap();
        let slow = classes_slowly(&solution, &space, &mut random);
        for block in solution.reached() {
            assert_eq!(classes.entry(block), &slow[block], "{block}");
        }
        let pass = Pass::new(code, &space, &classes, &solution.cleanup, &mut Unmetered).unwrap();
        let positions = random_positions(&mut random, 12);
        let exposure = pass.expose(&positions, &mut Unmetered).unwrap();
        let slow = expose_slowly(&solution, &pass, &positions, &mut random);
        assert_eq!(exposure.entry, slow);
        let mut count = |name, some: bool| *seen.entry(name).or_default() += u32::from(some);
        for exposed in &slow {
            count("all", exposed.all);
            count("some", exposed.positions != 0 && !exposed.all);
            count("lost", exposed.lost && !exposed.all);
        }
        for block in solution.reached() {
            let given = space.entry(block);
            count("something given back", i32::try_from(given.below).is_ok());
            count("raised without end", given.esp == i64::MAX);
            let near = |class: &Class| matches!(class, Near(_));
            count("near", classes.entry(block).iter().any(near));
        }
        count("shared", space.shared());
    }
    eprintln!("{seen:?}");
    assert_eq!(seen.len(), 7);
    assert!(seen.values().all(|&count| count > 150), "{seen:?}");
}

/// The work paid by the space, by the classes and by the exposure of `batches` lists of
/// positions, each no less than what was done, and with the bytes that they held.
fn work_of(sample: &Sample, batches: usize) -> [u64; 3] {
    let solution = Solution::of(sample);
    let code = solution.code();
    let events = solution.events.heap_bytes();
    SPENT.with(|spent| spent.set(0));
    let mut first = Paid::default();
    let space = Space::of(code, &mut first).unwrap();
    assert!(SPENT.with(|spent| spent.get()) <= first.units);
    let before = events + space.heap_bytes();
    assert!(before <= first.held);
    SPENT.with(|spent| spent.set(0));
    let mut paid = Paid::default();
    let classes: Classes = classes::classes(code, &space, &mut paid).unwrap();
    assert!(SPENT.with(|spent| spent.get()) <= paid.units);
    let before = before + classes.heap_bytes();
    assert!(before <= paid.held);
    SPENT.with(|spent| spent.set(0));
    let mut exposed = Paid::default();
    let pass = Pass::new(code, &space, &classes, &solution.cleanup, &mut exposed).unwrap();
    let positions: Vec<i32> = (0..BATCH as i32).map(|at| 4 * at - 256).collect();
    for _ in 0..batches {
        pass.expose(&positions, &mut exposed).unwrap();
        assert!(SPENT.with(|spent| spent.get()) <= exposed.units);
    }
    let entries = sample.program.blocks.len() * size_of::<Exposed>();
    assert!(before + entries as u64 <= exposed.held);
    [first.units, paid.units, exposed.units]
}

/// Twice the program costs at most twice as much, and what was paid covers what was done.
#[test]
fn the_work_of_the_exposure_is_linear_and_bounded() {
    let mut random = Random(0x31e8_5c06_d2b9_47fa);
    for _ in 0..2_000 {
        work_of(&random_program(&mut random), 2);
    }
    // Rounds of an address that leaves, a record and a load, each in a block of a loop.
    let round = "8d45ec 8945f8 OPEN 8b5dec known lost CLOSE 83c404 8d65e8";
    let of = |rounds: usize| {
        let texts: Vec<String> = (0..rounds)
            .map(|at| {
                if at == 0 {
                    format!("FRAME {round}")
                } else {
                    round.into()
                }
            })
            .collect();
        let texts: Vec<&str> = texts.iter().map(String::as_str).collect();
        let last = rounds as u32 - 1;
        let succs: Vec<_> = (0..rounds as u32)
            .map(|at| vec![((at + 1).min(last), false), (at / 2, false)])
            .collect();
        blocks(&texts, &succs)
    };
    let sizes = [64, 128, 256].map(|rounds| (rounds, work_of(&of(rounds), 1)));
    for (rounds, work) in &sizes {
        let ops = of(*rounds).program.ops.len();
        eprintln!("{rounds} rounds, {ops} operations, {work:?}");
    }
    for part in 0..3 {
        let [once, twice, four] = sizes.map(|(_, work)| work[part]);
        // A search costs one more unit when the list doubles.
        assert!(
            (four - twice) * 10 <= (twice - once) * 23,
            "{once} {twice} {four}"
        );
    }
}

/// The positions leave one at a time along a chain of 4,096 blocks, so its last blocks are visited
/// again for each of them. [`work_of`] checks that every visit was paid.
#[test]
fn the_visits_of_the_exposure_are_paid() {
    let mut texts = vec!["FRAME 90".to_string()];
    for at in 1..=BATCH as i32 {
        // lea eax, [ebp-4*at]; push eax; pop eax; mov ecx, [ebp-4*at]
        let place: String = (-4 * at)
            .to_le_bytes()
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        texts.push(format!("8d85{place} 50 58 8b8d{place}"));
    }
    texts.resize(4_096, "90".into());
    let texts: Vec<&str> = texts.iter().map(String::as_str).collect();
    let next = |at| match at {
        4_096 => vec![],
        at => vec![(at, false)],
    };
    let succs: Vec<_> = (1..=4_096).map(next).collect();
    let [.., exposed] = work_of(&blocks(&texts, &succs), 1);
    // Far more than one visit of each block.
    assert!(exposed > 100 * 4_096, "{exposed}");
}

/// What a closing and an address that leaves look for among many records is searched, and does not
/// go over them, so twice the records and twice the searches do about twice the work.
#[test]
fn many_records_and_many_closings_are_linear() {
    // mov [ebx], eax, with the address of [ebp-8] in EAX.
    for (what, one) in [("closings", CLOSE), ("addresses", "8d45f8 8903")] {
        let [once, twice] = [400, 800].map(|count| {
            let of = |text: &str| format!("{text} ").repeat(count);
            let sample = blocks(&[&format!("FRAME {}{}", of(OPEN), of(one))], &[vec![]]);
            work_of(&sample, 1);
            let solution = Solution::of(&sample);
            let code = solution.code();
            let space = Space::of(code, &mut Unmetered).unwrap();
            let classes = classes::classes(code, &space, &mut Unmetered).unwrap();
            let pass =
                Pass::new(code, &space, &classes, &solution.cleanup, &mut Unmetered).unwrap();
            SPENT.with(|spent| spent.set(0));
            pass.expose(&[], &mut Unmetered).unwrap();
            SPENT.with(|spent| spent.get())
        });
        assert!(twice * 10 <= once * 23, "{what}, {once} {twice}");
    }
}

/// The sorts do not count what they do, so their price is checked here, and the peak of the bytes
/// with it, one reservation at a time.
#[test]
fn the_records_and_the_space_pay_for_their_sorts_and_bytes() {
    for count in [1, 100, 1_000] {
        let sample = blocks(
            &[&format!("FRAME {}", format!("{OPEN} ").repeat(count))],
            &[vec![]],
        );
        let solution = Solution::of(&sample);
        let code = solution.code();
        let space = Space::of(code, &mut Unmetered).unwrap();
        let classes = classes::classes(code, &space, &mut Unmetered).unwrap();
        let before = solution.events.heap_bytes() + space.heap_bytes() + classes.heap_bytes();
        SPENT.with(|spent| spent.set(0));
        let mut meter = Watched::over(before);
        test_alloc::start();
        let pass = Pass::new(code, &space, &classes, &solution.cleanup, &mut meter);
        let report = test_alloc::stop();
        assert!(pass.is_ok() && report.worst_excess <= 0, "{report:?}");
        let events = solution.events.of(0).len() as u64;
        let sorts = sort_work(count) + sort_work(2 * count);
        assert_eq!(meter.units, 2 * events + 3 * count as u64 + sorts);
    }
    for count in [1, 100, 1_000] {
        // Every block goes to the next one and to itself.
        let last = count as u32 - 1;
        let succs = (0..=last).map(|at| vec![((at + 1).min(last), false), (at, false)]);
        let succs: Vec<_> = succs.collect();
        let sample = blocks(&vec!["90"; count], &succs);
        let solution = Solution::of(&sample);
        let code = solution.code();
        SPENT.with(|spent| spent.set(0));
        let mut meter = Watched::over(solution.events.heap_bytes());
        test_alloc::start();
        let space = Space::of(code, &mut meter);
        let report = test_alloc::stop();
        assert!(space.is_ok() && report.worst_excess <= 0, "{report:?}");
        let events: usize = (0..count).map(|at| solution.events.of(at).len()).sum();
        let ways = 2 * sample.program.succs.len();
        let units = (2 * count + ways + events) as u64 + sort_work(ways);
        // The lowest offset of ESP reads the events and then takes each block once here.
        let lowest = (2 * count + events + sample.program.succs.len()) as u64;
        assert_eq!(meter.units, units + lowest);
    }
}

/// What closes a record is searched among the places where they open, and pays as an exit does.
#[test]
fn a_closing_pays_for_its_search() {
    for (text, records) in [("OPEN", 1), ("OPEN CLOSE", 1), ("OPEN OPEN CLOSE CLOSE", 2)] {
        let sample = blocks(&[&format!("FRAME {text}")], &[vec![]]);
        let solution = Solution::of(&sample);
        let code = solution.code();
        let space = Space::of(code, &mut Unmetered).unwrap();
        let classes = classes::classes(code, &space, &mut Unmetered).unwrap();
        let pass = Pass::new(code, &space, &classes, &solution.cleanup, &mut Unmetered).unwrap();
        let [none, all] = [vec![], vec![-16; BATCH]].map(|positions: Vec<i32>| {
            SPENT.with(|spent| spent.set(0));
            let mut paid = Paid::default();
            pass.expose(&positions, &mut paid).unwrap();
            paid.units
        });
        let size = classes.size();
        assert_eq!(size.exits, text.matches("CLOSE").count() as u64, "{text}");
        // The visit of the only block is the last one.
        let walk = |positions| {
            let search = 2 * search_work(2 * records) + 2 * search_work(positions);
            size.work + size.exits * search + 1
        };
        assert_eq!([none, all], [walk(0), walk(BATCH)], "{text}");
    }
}

/// A quota stops each part before it does any work past it.
#[test]
fn a_quota_stops_the_classes_and_the_exposure_whole() {
    let mut random = Random(0x5d20_b8f4_16c7_9e3b);
    let mut stopped = 0;
    for _ in 0..40 {
        let sample = random_program(&mut random);
        let solution = Solution::of(&sample);
        let code = solution.code();
        let run = |ceiling| {
            SPENT.with(|spent| spent.set(0));
            let mut meter = Paid {
                ceiling,
                ..Paid::default()
            };
            let mut all = || {
                let space = Space::of(code, &mut meter)?;
                let classes = classes::classes(code, &space, &mut meter)?;
                let pass = Pass::new(code, &space, &classes, &solution.cleanup, &mut meter)?;
                pass.expose(&[-32, -16], &mut meter).map(|_| ())
            };
            let result = all();
            assert!(SPENT.with(|spent| spent.get()) <= meter.units);
            (result.is_ok(), meter.units)
        };
        let (whole, units) = run(None);
        assert!(whole);
        for ceiling in (0..units).step_by(1 + units as usize / 50) {
            assert!(!run(Some(ceiling)).0, "{ceiling} of {units}");
            stopped += 1;
        }
        assert_eq!(run(Some(units)), (true, units));
    }
    assert!(stopped > 1_000);
}
