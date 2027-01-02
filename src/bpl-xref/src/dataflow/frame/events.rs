//! What each operation does to the frame, read once from the solved dataflow.
//!
//! Every reached block is replayed from its entry state with the transfer of the dataflow, and
//! each operation leaves its [`Event`]s, in the order in which they happen. The addresses that
//! leave come before the writes of the same operation, so that a write through a pointer already
//! counts them, and the move of ESP comes last.
//!
//! An event tells what the dataflow knows, and leaves to the reader what only the origin of a
//! register can tell. An access through a pointer says which registers make the address
//! ([`Spot::Through`]), and a value that may be an address of the frame says which registers and
//! loads it comes from ([`Source`]).
//!
//! # The record of a constructor
//!
//! `ClassCreate` links an exception record in the 16 bytes that a constructor makes room for right
//! before it calls it (`crate::abi::ConstructorFrame`). The call then tells one write of all of them
//! and an opening. The `pop dword fs:[0]` and the `add esp, 0Ch` that take the record out tell what
//! they do as any other instructions, a value from the stack that goes to the memory and two moves
//! of ESP. What the readers lose by that is only after them, where the constructor does nothing but
//! return.
//!
//! # String instructions
//!
//! After one `movsd` the dataflow no longer knows ESI and EDI, since the direction flag tells
//! whether they rose or fell. In one block, while nothing may change the flag nor write the
//! register otherwise, every string instruction moves it the same way. So when the last exact
//! offset is `d` and the instructions since then moved `a` bytes, the register is at `d + a` or
//! at `d - a` ([`Spot::Either`]).
//!
//! # Cost
//!
//! The last visit of each block by the dataflow started from the same state, so the replay pays
//! for the positions at most what that visit paid, the table of the ranks and one load of the
//! value of each operation. The list has room for the most events of each operation
//! ([`most`]), counted before it is allocated.

use super::cleanup::{Managed, ManagedCall};
use crate::cfg::{CfgResource, ExceptionFrame};
use crate::dataflow::domain::{
    Arena, EAX, EBP, EBX, ECX, EDI, EDX, ESI, ESP, GPRS, Gpr, Kind, OriginKind, Part, Sets, Value,
};
use crate::dataflow::effects::{CallSummary, StackDelta, UNKNOWN_CALL};
use crate::dataflow::hypotheses::HypothesisSet;
use crate::dataflow::left;
use crate::dataflow::may::{Base, MayWrite, Put};
use crate::dataflow::solve::{Meter, Program, STEP_WORK, charge};
use crate::dataflow::state::{Keys, State, list_bytes, search_work, spend};
use crate::dataflow::transfer::{
    self, BinOp, Cx, Mem, NO_REG, Op, Place, RANK_SPAN, Ranks, Segment, Src, UNKNOWN_BASE, UnOp,
    View,
};
use crate::dataflow::{Observe, Solution};
use crate::locate::Exhaustion;
use crate::semantics::notes::{Note, note};
use crate::x86::Instruction;

/// Where an access falls. The offsets are from the entry stack pointer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Spot {
    At(i32),
    /// At one of two offsets, the lower one first.
    Either(i32, i32),
    /// At any offset from the first one to before the second, by a callee.
    Between(i32, i32),
    /// Through an address that the dataflow does not place in the frame.
    Through {
        /// The registers that make the address, none for a fixed one.
        regs: u8,
        /// The dataflow proves the address out of the frame, under the hypotheses of the event.
        outside: bool,
        /// Where the access starts from the address in the registers, `None` when that or its size is
        /// not known.
        from: Option<i32>,
    },
    /// At this offset of the block of the thread, `None` when it is not known. A write through
    /// `fs:` that may be past the block is at [`Spot::Unknown`].
    Thread(Option<u32>),
    /// In `gs:`.
    OtherSegment,
    /// Through an address that the operation does not describe.
    Unknown,
}

/// What a write leaves in its bytes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Written {
    /// The four bytes of a register.
    Register(Gpr),
    Constant(u32),
    /// The four bytes that the same operation reads.
    Loaded,
    /// Anything else, a write of another size included.
    Changed,
}

/// Where a value comes from.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct Source {
    pub regs: u8,
    /// The memory that the operation reads.
    pub load: bool,
    /// The value is an address that the function used, wherever it came from.
    pub own: bool,
}

/// What the dataflow knows of a value that leaves the general registers.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Received {
    /// The address at the offset.
    Exact(i32),
    /// Any address of the frame, or none.
    Anywhere,
    /// No address of the frame, under the hypotheses of the event.
    NotFrame,
}

/// Who may have the value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Way {
    Memory,
    /// A register that is not general, the flags or other state of the processor.
    State,
    /// The callee, in this register.
    Callee(Gpr),
}

/// How an operation moves ESP.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Mover {
    /// By a push, a pop, a return or a constant, this many bytes up. The amount is known when the
    /// offsets are not.
    Step(i32),
    /// To a place given by EBP.
    Frame,
    /// By a callee, which removes at least this many bytes.
    Call(i32),
    Other,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum EventKind {
    /// A read of `size` bytes, zero when the extent is not fixed. A call that reads its target
    /// from the memory and the return address that a `ret` reads have none, since what they read
    /// stays in no register.
    Read { spot: Spot, size: u8 },
    /// A write of `size` bytes, zero when the extent is not fixed.
    Write {
        spot: Spot,
        size: u8,
        value: Written,
        /// By a push, or by the callee that links a record in the room at the top of the stack.
        pushed: bool,
        /// The value is the EBP that the function received.
        saves_frame: bool,
    },
    /// A value that may be an address of the frame goes where others may read it. An operation
    /// whose value the dataflow proves to be no address, under no hypothesis, has no such event.
    Exit {
        way: Way,
        source: Source,
        value: Received,
    },
    /// A call with ESP at `esp`, which removes `pops` bytes of arguments.
    Call {
        esp: Option<i32>,
        pops: Option<u16>,
        caller_frame: bool,
        /// The callee may leave a value in any position
        /// ([`crate::dataflow::left::Reached::anywhere`]).
        anywhere: bool,
        /// The limit that left places out of its summary, when that is a reason for it.
        cut: Option<CfgResource>,
    },
    /// Other code gets the control and may read and write anything.
    Handover,
    /// ESP goes from one offset to another, each `None` when it is not known. Only an operation
    /// that keeps a known offset has no such event, unless it is [`Mover::Other`].
    Stack {
        from: Option<i32>,
        to: Option<i32>,
        by: Mover,
    },
    /// The record of this frame of the flow, at this offset, becomes the first of `fs:[0]`. Its
    /// four instructions have no [`EventKind::Exit`]. Without a frame it is the one that
    /// `ClassCreate` links for a constructor.
    Open { frame: Option<u16>, at: Option<i32> },
    /// The four instructions with which the compiler takes a record out of `fs:[0]`, `pop edx`,
    /// `pop ecx`, `pop ecx` and `mov fs:[eax], edx`, with ESP at this offset before them. They
    /// have no [`EventKind::Exit`], and any other write there has one. This tells only their
    /// form. Whether they start at the link of a record is for the exposure to say.
    Close { at: Option<i32> },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Event {
    /// The operation, by its index in the program.
    pub op: u32,
    /// The hypotheses that what the event says rests on.
    pub hypotheses: HypothesisSet,
    pub kind: EventKind,
}

/// What the dataflow knows of a register that a [`Managed`] routine receives.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Operand {
    /// The address of the frame at this offset.
    Frame(i32),
    Number(u32),
    /// What the instruction at this address loaded.
    Loaded(u32),
    Unknown,
}

impl Operand {
    fn of(value: Value) -> Self {
        match value.kind() {
            Kind::Entry { reg: ESP, delta } => Operand::Frame(delta),
            Kind::Const(number) => Operand::Number(number),
            Kind::Origin {
                site,
                kind: OriginKind::Load,
                ..
            } => Operand::Loaded(site),
            _ => Operand::Unknown,
        }
    }
}

/// The events of a program.
#[derive(Debug, Default)]
pub(crate) struct Events {
    all: Vec<Event>,
    managed: Vec<ManagedCall>,
    /// Where the events of each block end.
    ends: Vec<u32>,
    /// A reached block writes a segment register.
    segments: bool,
    frames: Frames,
}

/// Most offsets of EBP that are listed.
const FRAMES: usize = 4;

/// The offsets that EBP holds somewhere in the reached blocks.
#[derive(Clone, Copy, Debug, Default)]
struct Frames {
    offsets: [i32; FRAMES],
    /// Above [`FRAMES`] when there are more, and then any offset may be one.
    len: usize,
}

impl Frames {
    fn have(&self, offset: i32) -> bool {
        let listed = self.offsets.get(..self.len);
        listed.is_none_or(|listed| listed.contains(&offset))
    }

    fn add(&mut self, offset: i32) {
        if !self.have(offset) {
            if let Some(free) = self.offsets.get_mut(self.len) {
                *free = offset;
            }
            self.len += 1;
        }
    }
}

impl Events {
    /// The events of the block at `block`, none when the dataflow does not reach it.
    pub(crate) fn of(&self, block: usize) -> &[Event] {
        let end = |block: usize| self.ends[block] as usize;
        let start = block.checked_sub(1).map_or(0, end);
        &self.all[start..end(block)]
    }

    /// Whether the function writes a segment register. Then an access without a prefix may be
    /// one of `fs:`, and the one of `fs:` elsewhere, so nothing holds of its frame.
    pub(crate) fn segments_change(&self) -> bool {
        self.segments
    }

    /// The events of the operation `op`.
    pub(crate) fn of_op(&self, op: u32) -> &[Event] {
        // The operations are numbered in the order of the blocks.
        let before = |at: u32| {
            self.all.partition_point(|event| {
                spend(1);
                event.op < at
            })
        };
        &self.all[before(op)..before(op + 1)]
    }

    /// Whether EBP holds the address at `offset` at some point where the dataflow knows it, or
    /// may, since it holds more of them than are listed. That address is the one that a nested
    /// routine uses the whole frame through.
    pub(crate) fn frame_at(&self, offset: i32) -> bool {
        self.frames.have(offset)
    }

    /// The calls to the routines that clear or change managed values, in the order of the program.
    pub(crate) fn managed(&self) -> &[ManagedCall] {
        &self.managed
    }

    pub(crate) fn heap_bytes(&self) -> u64 {
        let managed = self.managed.capacity() * size_of::<ManagedCall>();
        bytes(self.all.capacity(), self.ends.capacity()) + managed as u64
    }
}

fn bytes(events: usize, blocks: usize) -> u64 {
    (events * size_of::<Event>() + blocks * size_of::<u32>()) as u64
}

/// Most bytes that [`read`] holds at once without a call to a [`Managed`] routine. They are the
/// events, the table of the ranks and the positions of the state of the replay, twice while an
/// operation rewrites them.
#[cfg(test)]
pub(crate) fn most_bytes(program: &Program, solved: Solved<'_>) -> u64 {
    replay_bytes(program, solved, room(program, solved))
}

fn replay_bytes(program: &Program, solved: Solved<'_>, room: usize) -> u64 {
    bytes(room, program.blocks.len()) + (RANK_SPAN + 2 * list_bytes(solved.keys.len())) as u64
}

fn room(program: &Program, solved: Solved<'_>) -> usize {
    let reached = program.blocks.iter().zip(solved.states);
    let own: usize = reached
        .filter(|(_, state)| state.reached())
        .flat_map(|(block, _)| program.ops(block))
        .map(|op| most(op, &program.summaries))
        .sum();
    own + solved.changed as usize
}

/// Bytes of the record of a constructor, the last four for the object.
const CONSTRUCTOR_RECORD: u8 = 16;

/// Most events of `op`, but for the parts of the frame that a call may change by its list.
pub(crate) fn most(op: &Op, summaries: &[CallSummary]) -> usize {
    match *op {
        Op::Generic { .. } => 6,
        Op::Move { .. }
        | Op::Binary { .. }
        | Op::Extend { .. }
        | Op::CondMove { .. }
        | Op::Shift { .. }
        | Op::Leave => 2,
        Op::Unary { .. }
        | Op::Lea { .. }
        | Op::SetCond { .. }
        | Op::Xchg { .. }
        | Op::Cdq
        | Op::Ret { .. } => 1,
        Op::Store { .. } | Op::XchgMem { .. } | Op::Push { .. } | Op::Pop { .. } => 4,
        Op::PushAll { .. } => 17,
        Op::PopAll { .. } => 9,
        Op::Call { summary } => {
            let summary = summaries.get(summary as usize).unwrap_or(&UNKNOWN_CALL);
            let call = match summary.stack {
                StackDelta::LinksFrame => 7,
                StackDelta::CalleePops(_) | StackDelta::Unknown => 5,
            };
            call + summary.left.most_parts()
        }
    }
}

/// Takes the note of each instruction while another observer sees it, so that the program is
/// decoded once.
pub(crate) struct Noting<'o, O> {
    pub notes: Vec<Note>,
    pub other: &'o mut O,
}

impl<O: Observe> Observe for Noting<'_, O> {
    fn instruction(&mut self, block: usize, instruction: &Instruction) {
        self.notes.push(note(instruction));
        self.other.instruction(block, instruction);
    }
}

/// The fixed point of a program.
#[derive(Clone, Copy)]
pub(crate) struct Solved<'a> {
    pub summaries: &'a [CallSummary],
    pub writes: &'a [MayWrite],
    /// The parts of the frame that the calls may change by `writes`, once for each call.
    pub changed: u32,
    /// The entry state of each block.
    pub states: &'a [State],
    pub keys: &'a Keys,
    pub changes: &'a [(u32, u32)],
    pub sets: &'a Sets,
}

impl<'a> Solved<'a> {
    pub(crate) fn of(solution: &'a Solution) -> Self {
        Solved {
            summaries: &solution.summaries,
            writes: &solution.writes,
            changed: solution.changed,
            states: &solution.states,
            keys: &solution.keys,
            changes: &solution.changes,
            sets: &solution.sets,
        }
    }
}

/// The events of `program`, with the note of each of its operations, the frames of its flow and
/// its calls to the [`Managed`] routines, by their address. The steps and the table of the ranks
/// are charged to `meter` before they run.
pub(crate) fn read(
    program: &Program,
    solved: Solved<'_>,
    notes: &[Note],
    frames: &[ExceptionFrame],
    managed: &[(u32, Managed)],
    meter: &mut dyn Meter,
) -> Result<Events, Exhaustion> {
    let Solved {
        summaries,
        writes,
        changed: _,
        states,
        keys,
        changes,
        sets,
    } = solved;
    let room = room(program, solved);
    let taken = managed.len() * size_of::<ManagedCall>();
    meter.hold(replay_bytes(program, solved, room) + taken as u64)?;
    let mut events = Events {
        all: Vec::with_capacity(room),
        managed: Vec::with_capacity(managed.len()),
        ends: Vec::with_capacity(program.blocks.len()),
        segments: false,
        frames: Frames::default(),
    };
    meter.charge(search_work(keys.len()) + Ranks::table_work(keys))?;
    let mut ranks = Ranks::of(keys);
    if let Some(ranks) = &mut ranks
        && Ranks::table_work(keys) > 0
    {
        ranks.build(keys);
    }
    meter.charge(managed.len() as u64)?;
    let mut managed = managed.iter().peekable();
    for (block, entry) in program.blocks.iter().zip(states) {
        if entry.reached() {
            meter.charge(STEP_WORK * u64::from(block.ops))?;
            let mut paid = 0;
            let mut pay = |units| charge(&mut *meter, &mut paid, units);
            let mut cx = Cx {
                summaries,
                writes,
                changed: 0,
                keys,
                changes,
                arena: Arena::Reading(sets),
                pay: &mut pay,
                ranks: ranks.as_ref(),
            };
            let mut state = transfer::start(entry, &mut cx)?;
            let first = block.first_op as usize;
            let mut reader = Reader {
                events: &mut events.all,
                op: 0,
                indexes: [None; 2],
                opening: None,
                closing: false,
            };
            let ops = &program.ops[..first + block.ops as usize];
            for at in first..ops.len() {
                let (op, site, note) = (&ops[at], program.sites[at], notes[at]);
                events.segments |= note.segment();
                if let Some(offset) = exact(state.reg(EBP)) {
                    events.frames.add(offset);
                }
                while managed.next_if(|&&(other, _)| other < site).is_some() {
                    spend(1);
                }
                if let Some(&(_, routine)) = managed.next_if(|&&(other, _)| other == site) {
                    spend(1);
                    events.managed.push(ManagedCall {
                        op: at as u32,
                        routine,
                        regs: [EAX, ECX, EDX].map(|reg| {
                            let value = state.reg(reg);
                            (Operand::of(value), value.hypotheses())
                        }),
                    });
                }
                reader.op = at as u32;
                reader.open(&state, &ops[at..], site, frames, &mut cx)?;
                reader.closing = closes(&state, &ops[first..=at], sets);
                reader.operation(&state, op, note, site, &mut cx)?;
                reader.follow(&state, op, note);
                let before = state.reg(ESP);
                let by = mover(&state, op, cx.summaries);
                transfer::apply(&mut state, op, site, &mut cx)?;
                reader.stack(before, state.reg(ESP), by);
            }
        }
        events.ends.push(events.all.len() as u32);
    }
    Ok(events)
}

/// Where a string register is in one block, `at` or `moved` bytes above or below it.
#[derive(Clone, Copy)]
struct Moving {
    at: i32,
    moved: i32,
    hypotheses: HypothesisSet,
}

struct Reader<'e> {
    events: &'e mut Vec<Event>,
    op: u32,
    /// ESI and EDI.
    indexes: [Option<Moving>; 2],
    /// The frame of the four operations that open it, and the last of them.
    opening: Option<(u16, u32)>,
    /// The operation is the last of the four that close a record.
    closing: bool,
}

const INDEXES: [Gpr; 2] = [ESI, EDI];

/// The offset that `value` is known to be at.
fn exact(value: Value) -> Option<i32> {
    match value.kind() {
        Kind::Entry { reg: ESP, delta } => Some(delta),
        _ => None,
    }
}

/// The number that `reg` holds, zero without one, when no hypothesis is needed to say so.
fn proven(state: &State, reg: u8) -> Option<u32> {
    if reg == NO_REG {
        return Some(0);
    }
    let value = state.reg(reg);
    match value.kind() {
        Kind::Const(number) if value.hypotheses().is_empty() => Some(number),
        _ => None,
    }
}

/// The offset of `mem` in the block of the thread, when no hypothesis is needed to say so.
fn thread_offset(state: &State, mem: Mem, sets: &Sets) -> Option<u32> {
    match transfer::place(state, mem, sets) {
        (Place::Thread(offset), hypotheses) if hypotheses.is_empty() => offset,
        _ => None,
    }
}

fn mask(reg: u8) -> u8 {
    if usize::from(reg) < GPRS { 1 << reg } else { 0 }
}

/// How far from the registers of its address the access starts.
fn from(state: &State, mem: Mem) -> Option<i32> {
    let index = match mem.index {
        NO_REG => Some(0),
        // The hypotheses of the index are among those of the address.
        index => match state.reg(index).kind() {
            Kind::Const(number) => Some(number.wrapping_mul(u32::from(mem.scale))),
            _ => None,
        },
    };
    // A bit offset leaves the size at zero.
    let index = index.filter(|_| mem.size != 0);
    index.map(|index| index.wrapping_add(mem.disp) as i32)
}

fn full(reg: Gpr) -> View {
    View {
        reg,
        part: Part::Full,
    }
}

/// How `op` moves ESP, `None` when it does not write it.
fn mover(state: &State, op: &Op, summaries: &[CallSummary]) -> Option<Mover> {
    let esp = full(ESP);
    let handover = matches!(
        op,
        Op::Generic {
            incomplete: true,
            ..
        }
    );
    if op.written() & mask(ESP) == 0 && !handover {
        return None;
    }
    Some(match *op {
        Op::Push { delta, .. } | Op::PushAll { delta } | Op::PopAll { delta } => Mover::Step(delta),
        Op::Pop { dst, delta, .. } if dst.is_none_or(|dst| dst.reg != ESP) => Mover::Step(delta),
        Op::Ret { pop } => Mover::Step(4 + i32::from(pop)),
        Op::Unary { op: UnOp::Inc, dst } if dst == esp => Mover::Step(1),
        Op::Unary { op: UnOp::Dec, dst } if dst == esp => Mover::Step(-1),
        Op::Binary { op, dst, src } if dst == esp => {
            let number = match src {
                Src::Imm(number) => Some(number),
                Src::Reg(from) if from.part == Part::Full => proven(state, from.reg),
                _ => None,
            };
            match (op, number) {
                (BinOp::Add, Some(number)) => Mover::Step(number as i32),
                (BinOp::Sub, Some(number)) => Mover::Step(number.wrapping_neg() as i32),
                _ => Mover::Other,
            }
        }
        Op::Lea {
            base: ESP,
            index: NO_REG,
            disp,
            ..
        } => Mover::Step(disp as i32),
        Op::Lea {
            base: EBP,
            index: NO_REG,
            ..
        }
        | Op::Leave => Mover::Frame,
        Op::Move {
            src: Src::Reg(from),
            ..
        } if from == full(EBP) => Mover::Frame,
        Op::Call { summary } => match summaries.get(summary as usize) {
            Some(summary) if summary.moves_stack => Mover::Other,
            Some(summary) => Mover::Call(match summary.stack {
                StackDelta::CalleePops(bytes) if summary.stack_hypotheses.is_empty() => {
                    bytes.into()
                }
                _ => 0,
            }),
            None => Mover::Call(0),
        },
        _ => Mover::Other,
    })
}

impl Reader<'_> {
    fn emit(&mut self, hypotheses: HypothesisSet, kind: EventKind) {
        debug_assert!(self.events.len() < self.events.capacity());
        self.events.push(Event {
            op: self.op,
            hypotheses,
            kind,
        });
    }

    /// Where `mem` is in `state`, with what that rests on.
    fn spot(&self, state: &State, mem: Mem, note: Note, sets: &Sets) -> (Spot, HypothesisSet) {
        match mem.segment {
            Segment::Flat => {}
            Segment::Fs => {
                let spot = Spot::Thread(thread_offset(state, mem, sets));
                return (spot, HypothesisSet::EMPTY);
            }
            Segment::Gs => return (Spot::OtherSegment, HypothesisSet::EMPTY),
        }
        let (place, hypotheses) = transfer::place(state, mem, sets);
        let moving = INDEXES
            .iter()
            .position(|&reg| reg == mem.base)
            .and_then(|at| self.indexes[at])
            .filter(|_| note.advance != 0);
        match (place, moving) {
            (Place::Frame(offset), _) if mem.size != 0 => (Spot::At(offset), hypotheses),
            (_, Some(moving)) if moving.moved != 0 => (
                Spot::Either(
                    moving.at.wrapping_sub(moving.moved),
                    moving.at.wrapping_add(moving.moved),
                ),
                moving.hypotheses,
            ),
            _ if mem.base == UNKNOWN_BASE => (Spot::Unknown, hypotheses),
            _ => {
                let outside = place == Place::Other && !state.escaped;
                let spot = Spot::Through {
                    regs: mask(mem.base) | mask(mem.index) | mask(mem.bit),
                    outside,
                    from: from(state, mem),
                };
                let memory = if outside {
                    state.memory
                } else {
                    HypothesisSet::EMPTY
                };
                (spot, hypotheses.union(memory))
            }
        }
    }

    fn load(&mut self, state: &State, mem: Mem, note: Note, sets: &Sets) {
        let (spot, hypotheses) = self.spot(state, mem, note, sets);
        self.emit(
            hypotheses,
            EventKind::Read {
                spot,
                size: mem.size,
            },
        );
    }

    fn load_of(&mut self, state: &State, src: Src, note: Note, sets: &Sets) {
        if let Src::Load(mem) = src {
            self.load(state, mem, note, sets);
        }
    }

    fn store(&mut self, state: &State, mem: Mem, value: Written, note: Note, sets: &Sets) {
        let (mut spot, hypotheses) = self.spot(state, mem, note, sets);
        // Past the block of the thread a write may be anywhere.
        if let Spot::Thread(offset) = spot
            && !transfer::thread_block(offset, mem.size)
        {
            spot = Spot::Unknown;
        }
        self.write(spot, mem.size, value, false, state, hypotheses);
    }

    fn push(&mut self, state: &State, offset: i32, size: u8, value: Written, sets: &Sets) {
        let mem = Mem::stack(offset, size);
        let (spot, hypotheses) = self.spot(state, mem, Note::default(), sets);
        self.write(spot, size, value, true, state, hypotheses);
    }

    fn write(
        &mut self,
        spot: Spot,
        size: u8,
        value: Written,
        pushed: bool,
        state: &State,
        hypotheses: HypothesisSet,
    ) {
        let value = if size == 4 { value } else { Written::Changed };
        let saves_frame = value == Written::Register(EBP) && state.reg(EBP) == Value::entry(EBP, 0);
        self.emit(
            hypotheses,
            EventKind::Write {
                spot,
                size,
                value,
                pushed,
                saves_frame,
            },
        );
    }

    /// `value`, which comes from `source`, leaves by `way`. `copied` when it leaves as it is.
    fn exit(&mut self, way: Way, source: Source, value: Value, copied: bool) {
        if source == Source::default() || self.opening.is_some() || self.closing {
            return;
        }
        let (received, hypotheses) = match exact(value) {
            Some(offset) if copied => (Received::Exact(offset), value.hypotheses()),
            _ if value.may_be_frame() => (Received::Anywhere, HypothesisSet::EMPTY),
            _ if value.hypotheses().is_empty() => return,
            _ => (Received::NotFrame, value.hypotheses()),
        };
        self.emit(
            hypotheses,
            EventKind::Exit {
                way,
                source,
                value: received,
            },
        );
    }

    /// The exit of what `src` holds.
    fn exit_of(
        &mut self,
        state: &State,
        way: Way,
        src: Src,
        site: u32,
        cx: &mut Cx<'_>,
    ) -> Result<(), Exhaustion> {
        let source = match src {
            Src::Reg(view) => Source {
                regs: mask(view.reg),
                ..Source::default()
            },
            Src::Load(_) => Source {
                load: true,
                ..Source::default()
            },
            // The word of a segment register is no address.
            Src::Imm(_) | Src::Unknown => return Ok(()),
        };
        let value = transfer::read(state, src, site, cx)?;
        self.exit(way, source, value, true);
        Ok(())
    }

    /// Notes that the four operations of `ops`, the first at `site`, open a frame of the flow.
    fn open(
        &mut self,
        state: &State,
        ops: &[Op],
        site: u32,
        frames: &[ExceptionFrame],
        cx: &mut Cx<'_>,
    ) -> Result<(), Exhaustion> {
        if self.opening.is_some_and(|(_, last)| self.op <= last) {
            return Ok(());
        }
        self.opening = None;
        let link = self.op as usize + 3;
        let [push, stub, first, store, ..] = ops else {
            return Ok(());
        };
        let dword = |src| Op::Push {
            delta: -4,
            src: Some(src),
        };
        let Op::Store {
            mem,
            src:
                Src::Reg(View {
                    reg: ESP,
                    part: Part::Full,
                }),
        } = *store
        else {
            return Ok(());
        };
        if *push == dword(Src::Reg(full(EBP)))
            && matches!(
                stub,
                Op::Push {
                    delta: -4,
                    src: Some(Src::Imm(_))
                }
            )
            && *first == dword(Src::Load(mem))
            && is_first_record(state, mem, cx.arena.sets())
        {
            // The two pushes that need no value of the dataflow leave room for the search.
            (cx.pay)(search_work(frames.len()))?;
            let found = frames.binary_search_by_key(&site, |frame| {
                spend(1);
                frame.open_rva
            });
            self.opening = found.ok().map(|frame| (frame as u16, link as u32));
        }
        Ok(())
    }

    fn operation(
        &mut self,
        state: &State,
        op: &Op,
        note: Note,
        site: u32,
        cx: &mut Cx<'_>,
    ) -> Result<(), Exhaustion> {
        let sets = cx.arena.sets();
        match *op {
            Op::Generic {
                incomplete: true, ..
            } => self.emit(HypothesisSet::EMPTY, EventKind::Handover),
            Op::Generic { load, store, .. } => {
                if let Some(mem) = load.filter(|_| !note.moved_load()) {
                    self.load(state, mem, note, sets);
                }
                if note.more_loads() || note.moved_load() {
                    let spot = Spot::Unknown;
                    self.emit(HypothesisSet::EMPTY, EventKind::Read { spot, size: 0 });
                }
                if note.fpu_pointer() {
                    let source = Source {
                        own: true,
                        ..Source::default()
                    };
                    self.exit(
                        Way::Memory,
                        source,
                        Value::top_f(HypothesisSet::EMPTY),
                        false,
                    );
                }
                if store.is_some() || note.leaves() {
                    self.generic_exit(state, load, store, note, site, cx)?;
                }
                if let Some(mem) = store {
                    self.store(state, mem, Written::Changed, note, cx.arena.sets());
                }
            }
            Op::Move { src, .. }
            | Op::Binary { src, .. }
            | Op::Extend { src, .. }
            | Op::CondMove { src, .. }
            | Op::Shift { count: src, .. } => self.load_of(state, src, note, sets),
            Op::Store { mem, src } => {
                self.exit_of(state, Way::Memory, src, site, cx)?;
                self.store(state, mem, written(Some(src)), note, cx.arena.sets());
                let esp = state.reg(ESP);
                let at = exact(esp);
                if let Some((frame, last)) = self.opening
                    && last == self.op
                {
                    let frame = Some(frame);
                    self.emit(esp.hypotheses(), EventKind::Open { frame, at });
                }
                if self.closing {
                    let at = at.map(|esp| esp.wrapping_sub(12));
                    self.emit(esp.hypotheses(), EventKind::Close { at });
                }
            }
            Op::XchgMem { reg, mem } => {
                self.load(state, mem, note, sets);
                self.exit_of(state, Way::Memory, Src::Reg(reg), site, cx)?;
                self.store(
                    state,
                    mem,
                    written(Some(Src::Reg(reg))),
                    note,
                    cx.arena.sets(),
                );
            }
            Op::Push { delta, src } => {
                if let Some(src) = src {
                    self.load_of(state, src, note, sets);
                    self.exit_of(state, Way::Memory, src, site, cx)?;
                }
                let size = delta.unsigned_abs().min(4) as u8;
                self.push(state, delta, size, written(src), cx.arena.sets());
            }
            Op::PushAll { delta } => {
                let size = (delta.unsigned_abs() / 8).min(4) as u8;
                let part = if size == 4 { Part::Full } else { Part::Low16 };
                for (at, reg) in PUSHED.into_iter().enumerate() {
                    let src = Src::Reg(View { reg, part });
                    self.exit_of(state, Way::Memory, src, site, cx)?;
                    let offset = -(at as i32 + 1) * i32::from(size);
                    self.push(state, offset, size, written(Some(src)), cx.arena.sets());
                }
            }
            Op::Pop { dst, store, delta } => {
                let loaded = Mem::stack(0, delta.unsigned_abs().min(4) as u8);
                self.load(state, loaded, note, sets);
                match store {
                    Some(mem) => {
                        // The address of a pop into memory uses ESP after the pop.
                        let raised = if mem.base == ESP { delta as u32 } else { 0 };
                        let mem = Mem {
                            disp: mem.disp.wrapping_add(raised),
                            ..mem
                        };
                        self.exit_of(state, Way::Memory, Src::Load(loaded), site, cx)?;
                        self.store(state, mem, Written::Loaded, note, cx.arena.sets());
                    }
                    None if dst.is_none() => {
                        self.exit_of(state, Way::State, Src::Load(loaded), site, cx)?;
                    }
                    None => {}
                }
            }
            Op::PopAll { delta } => {
                let size = (delta.unsigned_abs() / 8).min(4) as u8;
                for at in 0..8 {
                    self.load(state, Mem::stack(at * i32::from(size), size), note, sets);
                }
            }
            Op::Leave => {
                let saved = Mem {
                    base: EBP,
                    ..Mem::stack(0, 4)
                };
                self.load(state, saved, note, sets);
            }
            Op::Call { summary } => {
                let summary = cx.summaries.get(summary as usize).unwrap_or(&UNKNOWN_CALL);
                for reg in [EAX, EDX, ECX] {
                    self.exit_of(state, Way::Callee(reg), Src::Reg(full(reg)), site, cx)?;
                }
                let esp = state.reg(ESP);
                let left = left::written(state, summary, cx.writes, cx.keys, cx.pay)?;
                self.emit(
                    esp.hypotheses().union(summary.stack_hypotheses),
                    EventKind::Call {
                        esp: exact(esp),
                        pops: match summary.stack {
                            StackDelta::CalleePops(bytes) => Some(bytes),
                            StackDelta::Unknown | StackDelta::LinksFrame => None,
                        },
                        caller_frame: summary.caller_frame,
                        anywhere: left.anywhere,
                        cut: left.cut,
                    },
                );
                for one in left.writes.into_iter().flatten() {
                    let (at, rests) = (Spot::At(one.at), left.hypotheses);
                    self.write(at, one.size, Written::Changed, false, state, rests);
                }
                for one in left.may {
                    let value = match one.value {
                        Some((_, Put::Received(Base::Register(reg), 0))) => Written::Register(reg),
                        _ => Written::Changed,
                    };
                    let (spot, size) = match u8::try_from(i64::from(one.end) - i64::from(one.at)) {
                        Ok(size) => (Spot::At(one.at), size),
                        Err(_) => (Spot::Between(one.at, one.end), 0),
                    };
                    self.write(spot, size, value, false, state, one.rests);
                }
                if summary.stack == StackDelta::LinksFrame {
                    let sets = cx.arena.sets();
                    self.push(state, 0, CONSTRUCTOR_RECORD, Written::Changed, sets);
                    let at = exact(esp);
                    self.emit(esp.hypotheses(), EventKind::Open { frame: None, at });
                }
            }
            Op::Unary { .. }
            | Op::Lea { .. }
            | Op::SetCond { .. }
            | Op::Xchg { .. }
            | Op::Cdq
            | Op::Ret { .. } => {}
        }
        Ok(())
    }

    /// The exit of what a generic operation reads to calculate. A string instruction gives away
    /// only what it copies, and anything else may give away a result.
    fn generic_exit(
        &mut self,
        state: &State,
        load: Option<Mem>,
        store: Option<Mem>,
        note: Note,
        site: u32,
        cx: &mut Cx<'_>,
    ) -> Result<(), Exhaustion> {
        let mut regs = note.values;
        if note.string() {
            regs &= !(mask(ESI) | mask(EDI) | mask(ECX));
        }
        let mut values = (0..GPRS as Gpr)
            .filter(|&reg| regs & mask(reg) != 0)
            .map(|reg| state.reg(reg));
        let first = values.next();
        let loaded = match load {
            Some(mem) => Some(transfer::load(state, mem, site, cx)?),
            None => None,
        };
        // Of what the operation does not describe nothing is known.
        let rest = note
            .more_loads()
            .then(|| Value::top_f(HypothesisSet::EMPTY));
        let value = values.chain(loaded).chain(rest).fold(first, |all, value| {
            Some(all.map_or(value, |all| {
                let frame = all.may_be_frame() || value.may_be_frame();
                Value::any(frame, all.hypotheses().union(value.hypotheses()))
            }))
        });
        let source = Source {
            regs,
            load: load.is_some() || note.more_loads(),
            own: false,
        };
        let way = match store {
            Some(_) => Way::Memory,
            None => Way::State,
        };
        let copied = note.string() && store.is_some_and(|mem| mem.size == 4);
        if let Some(value) = value {
            self.exit(way, source, value, copied);
        }
        Ok(())
    }

    /// Moves the string registers past `op`, or forgets where they are.
    fn follow(&mut self, state: &State, op: &Op, note: Note) {
        let anything = matches!(
            op,
            Op::Call { .. }
                | Op::Generic {
                    incomplete: true,
                    ..
                }
        );
        if anything || note.direction() {
            self.indexes = [None; 2];
            return;
        }
        for (index, reg) in self.indexes.iter_mut().zip(INDEXES) {
            if op.written() & mask(reg) == 0 {
                continue;
            }
            if note.advance == 0 {
                *index = None;
                continue;
            }
            let value = state.reg(reg);
            if let Some(at) = exact(value) {
                *index = Some(Moving {
                    at,
                    moved: 0,
                    hypotheses: value.hypotheses(),
                });
            }
            if let Some(moving) = index {
                moving.moved = moving.moved.wrapping_add(i32::from(note.advance));
            }
        }
    }

    fn stack(&mut self, before: Value, after: Value, by: Option<Mover>) {
        let (from, to) = (exact(before), exact(after));
        if let Some(by) = by
            && (from != to || from.is_none() || by == Mover::Other)
        {
            let hypotheses = before.hypotheses().union(after.hypotheses());
            self.emit(hypotheses, EventKind::Stack { from, to, by });
        }
    }
}

/// The registers in the order in which `pushad` pushes them.
pub(crate) const PUSHED: [Gpr; GPRS] = [EAX, ECX, EDX, EBX, ESP, EBP, ESI, EDI];

/// Whether `ops`, those of the block up to this one, end with the four that close a record.
fn closes(state: &State, ops: &[Op], sets: &Sets) -> bool {
    let pop = |reg| Op::Pop {
        dst: Some(full(reg)),
        store: None,
        delta: 4,
    };
    matches!(*ops, [.., first, second, third, Op::Store { mem, src }]
        if (first, second, third) == (pop(EDX), pop(ECX), pop(ECX))
            && src == Src::Reg(full(EDX))
            && mem.base == EAX
            && is_first_record(state, mem, sets))
}

/// Whether `mem` is `fs:[0]`, the address of the first exception record.
fn is_first_record(state: &State, mem: Mem, sets: &Sets) -> bool {
    thread_offset(state, mem, sets) == Some(0)
}

fn written(src: Option<Src>) -> Written {
    match src {
        Some(Src::Reg(view)) if view.part == Part::Full => Written::Register(view.reg),
        Some(Src::Imm(number)) => Written::Constant(number),
        Some(Src::Load(_)) => Written::Loaded,
        Some(Src::Reg(_) | Src::Unknown) | None => Written::Changed,
    }
}
