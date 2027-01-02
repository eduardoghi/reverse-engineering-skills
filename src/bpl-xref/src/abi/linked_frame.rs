//! Whether a routine returns with an exception frame that it links.
//!
//! The handler of such a frame may come back into a function that calls the routine, by a path that
//! the flow of the function does not have, so the dataflow states nothing of that function
//! ([`crate::dataflow::DegradeCause::FrameLinkedByCall`]). The Microsoft compiler links its frames
//! so, by a routine of its runtime.
//!
//! A write through `fs` may link a frame, unless it stays away from the head of the chain, the four
//! bytes at 0, at a fixed address, or it puts back there, as a whole dword, a link that a frame
//! saved. A frame saves the link of the one before it in memory, so it is put back by a `pop` or by
//! a `mov` of a constant or of a register with what every way to the write has read from memory, or
//! made a constant (`xor` or `sub` of itself, `and` with 0, `or` with -1), and neither computed nor
//! used to address a write since. ESP and EBP hold addresses of the stack. What is read at the head
//! of the chain while a frame of the routine may be linked is that frame. The address is 0 as it is
//! written or by a base register that holds zero, as the RTL of Delphi writes `fs:[edx]`, and with
//! any other register it is not known.
//!
//! Each link put back takes out the frame linked last. A constant takes one out too, and after one
//! that is written while a frame is linked, what is put back may link a frame again. An address of
//! the stack that is read from memory, as after `push esp; pop eax` or the head stored while a
//! frame is linked and loaded again, or a frame that the caller builds and whose address it passes
//! on the stack, is taken for a saved link unless the routine first writes the old link through the
//! register that it then links. The same link put back twice is taken for two saved links, and
//! writes and reads of the chain through the TEB (`fs:[18h]`) are not seen.
//!
//! The routine returns with a frame linked when some way of its flow leaves it with more links
//! than it unlinks, or links more than [`MAX_LINKED`] at a time. The writes of the frames that the
//! flow holds, their links and the unlinks inside them, are neither. So a link between the opening
//! and the stub of such a frame counts, although the closing of that frame takes it out. Only a
//! flow with frame orphans is read. The flow takes a write of the form of a closing inside a frame
//! for that closing, so a link written that way, as `mov fs:[eax], ecx` with a copy of ESP, is
//! seen only in a flow that has another orphan. A flow that does not know where a finally body
//! goes on lacks code that may link, and its routine is taken to.
//!
//! The flow of a routine that a body calls is built only when the routine may return with a frame
//! linked ([`may_link`]), since most routines do not and a flow costs the quota of the session.

use crate::cfg::{
    BLOCK_NORETURN_CALL, BasicBlock, CfgBudget, CfgError, CfgResource, CfgStop, Edge, FLOW_LIMIT,
    Flow, FlowStatus, PartialReason, RedecodeKind, UnresolvedEdge, UnresolvedReason, Visit,
    WorkKind, finally_body, goes_on, is_finally_stub, is_trap, opening_handler, search_work,
    starts_a_function, table_form,
};
use crate::claim::{budget_cause, left_by_a_limit, opens};
use crate::code_index::CodeIndex;
use crate::locate::Exhaustion;
use crate::symbols::ImportTable;
use crate::x86::{
    FlowControl, GprMask, Instruction, MemoryOperand, Mnemonic, OpAccess, OperandKind, Register,
};
use crate::{CodeClass, PeView, Rva, Va};

/// The flow leaves the routine from the block.
const LEAVES: u8 = 1;
/// An edge enters the block.
const ENTERED: u8 = 2;
/// A way has arrived at the block.
const REACHED: u8 = 4;
/// The block waits to be walked.
const QUEUED: u8 = 8;
/// A way there has written a constant with a frame linked, so that a link put back may link one.
const LOST: u8 = 16;
/// The prefix of `fs`, which every access through it has.
const FS_PREFIX: u8 = 0x64;
/// The readings of instructions that [`may_link`] makes before it leaves the answer to the flow.
/// It also bounds the arrivals, so the insert of one among them, which is not charged, moves at
/// most this many, and a reading, which is charged, makes at most two inserts.
const READ_LIMIT: usize = 1024;
/// The frames of a flow that an instruction is looked for in, for one unit of work. An instruction
/// may be looked for twice.
const FRAMES_PER_UNIT: u64 = 4;
/// The work of a look for the routine of a handler.
const LOOK_WORK: u64 = 32;

/// What the reading knows of an instruction.
#[derive(Clone, Copy, Debug)]
pub(super) struct Arrival {
    rva: u32,
    state: State,
    /// Whether it waits to be read.
    queued: bool,
}

/// What a way has when it arrives at an instruction.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct State {
    /// The most frames that a way there has linked and not unlinked.
    linked: u8,
    /// The most of those that an opening of Delphi holds, which only its closing takes out.
    opened: u8,
    /// Whether a way there has written a constant with a frame linked.
    lost: bool,
    pushed: Pushed,
    registers: Registers,
}

impl State {
    /// What holds on a way that has `self` or `other`.
    fn join(self, other: Self) -> Self {
        Self {
            linked: self.linked.max(other.linked),
            opened: self.opened.max(other.opened),
            lost: self.lost || other.lost,
            pushed: self.pushed.join(other.pushed),
            registers: self.registers.join(other.registers),
        }
    }
}

/// Where the `ret` that ends a finally body goes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Pushed {
    /// Back to the RTL, which ran the body as a handler.
    Handler,
    /// To the continuation pushed after an unlink that left this many frames linked.
    Continuation(u8),
    /// To who called the routine, on some way.
    Nothing,
}

impl Pushed {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Handler, held) | (held, Self::Handler) => held,
            (one, two) if one == two => one,
            _ => Self::Nothing,
        }
    }
}

/// The most frames that a reading or a walk counts.
const MAX_LINKED: u8 = 3;

/// What a write through `fs` at the head of the chain does.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ChainWrite {
    MayLink,
    /// Puts back the link that a frame saved.
    Restore,
    /// Writes a constant, on some way.
    Constant,
}

/// What the ways into a block have, and what the walk knows of the block.
#[derive(Clone, Copy, Debug, Default)]
struct Entry {
    /// The most frames that a way there has linked and not unlinked.
    linked: u8,
    flags: u8,
    registers: Registers,
}

/// The buffers of the walk, kept by who asks and grown with a charge to the parent budget.
#[derive(Debug, Default)]
pub(crate) struct Walk {
    blocks: Vec<Entry>,
    open: Vec<u32>,
    /// The instructions that [`may_link`] has reached, ascending by address.
    pub(super) seen: Vec<Arrival>,
    /// Where the code of the routine that [`may_link`] read last is, when it starts with a jump to
    /// code that no flow of it reaches and that starts no function.
    pub(super) elsewhere: Option<u32>,
    /// What the returns of the routine that [`may_link`] read last remove.
    removed: Removed,
    /// The memory that the walks charged for the buffers since who asks last took it.
    pub(crate) charged: u64,
}

/// The bytes that the returns of a routine remove from the stack besides its return address.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
enum Removed {
    /// No return was read.
    #[default]
    Nothing,
    Bytes(u16),
    /// Two returns differ, a way leaves by a jump that the reading does not follow, or the routine
    /// moves ESP by more than its instructions tell.
    Unknown,
}

impl Walk {
    /// The bytes that every return of the routine that [`may_link`] read last, to its end, removes
    /// besides the return address.
    pub(super) fn removed(&self) -> Option<u16> {
        match self.removed {
            Removed::Bytes(bytes) => Some(bytes),
            Removed::Nothing | Removed::Unknown => None,
        }
    }

    fn remove(&mut self, bytes: Option<u16>) {
        self.removed = match (self.removed, bytes) {
            (Removed::Nothing, Some(bytes)) => Removed::Bytes(bytes),
            (Removed::Bytes(one), Some(other)) if one == other => self.removed,
            _ => Removed::Unknown,
        };
    }
}

/// Whether `instruction` may put in ESP something else than the ESP before it moved by an amount
/// that it tells, or the frame of the routine.
fn switches_stack(instruction: &Instruction) -> bool {
    use Mnemonic as M;
    let mut operands = instruction.operands().iter();
    let Some(first) = operands.next() else {
        return false;
    };
    let is_esp =
        |kind| matches!(kind, OperandKind::Register(one) if one.full_register32() == Register::ESP);
    let source = operands.next().map(|operand| operand.kind);
    if !is_esp(first.kind) || !writes(first.access) {
        return instruction.mnemonic == M::Xchg && source.is_some_and(is_esp);
    }
    match (instruction.mnemonic, source) {
        (M::Add | M::Sub | M::And, Some(OperandKind::Immediate { .. })) => false,
        (M::Mov, Some(OperandKind::Register(from))) => from != Register::EBP,
        (M::Lea, Some(OperandKind::Memory(from))) => {
            !matches!(from.base, Register::EBP | Register::ESP) || from.index != Register::None
        }
        (M::Inc | M::Dec, None) => false,
        _ => true,
    }
}

/// What the registers hold on every way to a point.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct Registers {
    /// Those with a value that was read from memory or is a constant, and neither computed nor
    /// used to address a write since.
    saved: GprMask,
    /// Those of `saved` that are a constant on some way.
    constant: GprMask,
    /// Those with zero.
    zero: GprMask,
}

impl Registers {
    /// What holds on a way that has `self` or `other`.
    fn join(self, other: Self) -> Self {
        Self {
            saved: GprMask(self.saved.0 & other.saved.0),
            constant: GprMask(self.constant.0 | other.constant.0),
            zero: GprMask(self.zero.0 & other.zero.0),
        }
    }

    /// Whether the address of `memory` is its displacement.
    fn is_fixed(self, memory: MemoryOperand) -> bool {
        memory.index == Register::None
            && (memory.base == Register::None || self.zero.contains(memory.base))
    }

    /// Whether an access through `fs` of `memory` may touch the head of the chain, its first four
    /// bytes. One of an unknown size may.
    fn may_be_the_head(self, memory: MemoryOperand) -> bool {
        let size = memory.size.size() as u64;
        !self.is_fixed(memory)
            || size == 0
            || memory.displacement < 4
            || u64::from(memory.displacement) + size > 1 << 32
    }

    /// What `instruction` does to the chain of frames. `None` when it writes nothing that may be
    /// its head.
    fn chain_write(self, instruction: &Instruction) -> Option<ChainWrite> {
        let memory = instruction
            .operands()
            .iter()
            .find_map(|operand| match operand.kind {
                OperandKind::Memory(memory)
                    if memory.segment == Register::FS && writes(operand.access) =>
                {
                    Some(memory)
                }
                _ => None,
            })?;
        if !self.may_be_the_head(memory) {
            return None;
        }
        // a link is put back whole, at the address of the head
        let whole = self.is_fixed(memory) && memory.displacement == 0 && memory.size.size() == 4;
        Some(match self.puts_back(instruction) {
            Some(put) if whole => put,
            _ => ChainWrite::MayLink,
        })
    }

    /// Whether what `instruction` writes is a saved link or a constant, and which.
    fn puts_back(self, instruction: &Instruction) -> Option<ChainWrite> {
        match instruction.mnemonic {
            Mnemonic::Pop => Some(ChainWrite::Restore),
            Mnemonic::Mov => match instruction.operands().get(1).map(|operand| operand.kind) {
                Some(OperandKind::Immediate { .. }) => Some(ChainWrite::Constant),
                Some(OperandKind::Register(from))
                    if from.full_register32() == from && self.saved.contains(from) =>
                {
                    Some(if self.constant.contains(from) {
                        ChainWrite::Constant
                    } else {
                        ChainWrite::Restore
                    })
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// Follows `instruction`. `linked` says that a frame of the routine may be linked here, so
    /// that what it reads at the head of the chain is that frame.
    fn step(&mut self, instruction: &Instruction, linked: bool) {
        let before = *self;
        let written = instruction.access.write_gpr.0 | instruction.access.conditional_write_gpr.0;
        self.saved.0 &= !written;
        self.constant.0 &= !written;
        self.zero.0 &= !written;
        // a saved link is no address to write at, so a register that is one holds an address that
        // may be that of a frame
        for operand in instruction.operands() {
            if let OperandKind::Memory(memory) = operand.kind
                && writes(operand.access)
            {
                for register in [memory.base, memory.index] {
                    self.saved.remove(register.full_register32());
                    self.constant.remove(register.full_register32());
                }
            }
        }
        if matches!(
            instruction.flow,
            FlowControl::Call | FlowControl::IndirectCall
        ) {
            for register in [Register::EAX, Register::ECX, Register::EDX] {
                self.saved.remove(register);
                self.constant.remove(register);
                self.zero.remove(register);
            }
        }
        let operands = instruction.operands();
        let Some(OperandKind::Register(to)) = operands.first().map(|operand| operand.kind) else {
            return;
        };
        if to.full_register32() != to {
            return;
        }
        let from = operands.get(1).map(|operand| operand.kind);
        let (saved, constant, zero) = match (instruction.mnemonic, from) {
            (Mnemonic::Pop, _) => (true, false, false),
            (Mnemonic::Mov, Some(OperandKind::Memory(memory))) => {
                let head = memory.segment == Register::FS && before.may_be_the_head(memory);
                (!(head && linked), false, false)
            }
            (Mnemonic::Mov, Some(OperandKind::Immediate { value, .. })) => (true, true, value == 0),
            (Mnemonic::Mov, Some(OperandKind::Register(from))) => (
                before.saved.contains(from),
                before.constant.contains(from),
                before.zero.contains(from),
            ),
            (Mnemonic::Xor | Mnemonic::Sub, Some(OperandKind::Register(from))) if from == to => {
                (true, true, true)
            }
            (Mnemonic::And, Some(OperandKind::Immediate { value: 0, .. })) => (true, true, true),
            (
                Mnemonic::Or,
                Some(OperandKind::Immediate {
                    value: u32::MAX, ..
                }),
            ) => (true, true, false),
            _ => return,
        };
        if saved && !matches!(to, Register::ESP | Register::EBP) {
            self.saved.insert(to);
        }
        if constant {
            self.constant.insert(to);
        }
        if zero {
            self.zero.insert(to);
        }
    }
}

fn writes(access: OpAccess) -> bool {
    matches!(
        access,
        OpAccess::Write | OpAccess::ReadWrite | OpAccess::CondWrite | OpAccess::ReadCondWrite
    )
}

/// Whether the routine at `start` may return with a frame that it links. `false` says that each
/// way out of it that the reading finds has unlinked its frames, `true` that the flow has to tell
/// ([`returns_linked`]).
///
/// The reading goes over every instruction that a flow from `start` can hold, the handlers of
/// frames apart, and keeps at each one the frames that a way there has linked and which registers
/// hold a saved link or zero on every way. An instruction reached again with more is read again. It
/// answers `true` for a way that leaves the routine with a frame linked, for a frame whose handler
/// is code of its own, for a link inside a frame that is not of a finally, for what takes out the
/// frame of an opening without the push of its closing, for a link put back after a constant, for a
/// finally body whose `ret` goes where it did not see, for a trap, for a way to another code segment,
/// for a jump through a table and past [`READ_LIMIT`] readings. It also answers `true`
/// for a routine that is only a jump to code out of its flow and says where ([`Walk::elsewhere`]),
/// unless it `follows` such a jump, and then the routine is the code there.
/// Each reading is charged to the parent budget before it is decoded, and each look for the routine
/// of a handler before it is made. A reading that ends with `false` has passed by every return, so it
/// also says what they remove ([`Walk::removed`]).
pub(crate) fn may_link<'a>(
    budget: &mut CfgBudget<'_>,
    image: &'a PeView<'a>,
    index: &CodeIndex<'a>,
    imports: &ImportTable<'a>,
    start: Va,
    follows: bool,
    walk: &mut Walk,
) -> Result<bool, CfgError> {
    let Some(entry) = image.va_to_rva(start) else {
        return Ok(true);
    };
    let parent = budget.parent_mut();
    let held = parent.used().memory_bytes;
    let grown = parent
        .allocate(&mut walk.seen, READ_LIMIT)
        .and_then(|()| parent.allocate(&mut walk.open, READ_LIMIT));
    walk.charged += parent.used().memory_bytes - held;
    grown.map_err(|error| CfgError::Exhausted(CfgStop::Budget(error).resource()))?;
    walk.seen.clear();
    walk.open.clear();
    walk.elsewhere = None;
    walk.removed = Removed::Nothing;
    let mut reading = Reading {
        image,
        index,
        imports,
        entry: entry.0,
        follows,
        walk,
    };
    let at_the_entry = State {
        linked: 0,
        opened: 0,
        lost: false,
        pushed: Pushed::Nothing,
        registers: Registers::default(),
    };
    reading.arrive(entry.0, at_the_entry);
    let mut reads = 0;
    while let Some(rva) = reading.walk.open.pop() {
        if reads == READ_LIMIT {
            return Ok(true);
        }
        reads += 1;
        let Some(state) = reading.take(rva) else {
            return Ok(true);
        };
        let va = Va(image.image_base().0 + u64::from(rva));
        let Some(instruction) = budget.decode_for_parent(image, va)? else {
            if state.linked > 0 {
                return Ok(true);
            }
            reading.walk.remove(None);
            continue;
        };
        if !reading.follow(budget, &instruction, rva, state)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The state of one reading, over the buffers of its walk.
struct Reading<'r, 'a> {
    image: &'r PeView<'a>,
    index: &'r CodeIndex<'a>,
    imports: &'r ImportTable<'a>,
    entry: u32,
    /// Whether a routine that is only a jump to code out of its flow is read there.
    follows: bool,
    walk: &'r mut Walk,
}

impl Reading<'_, '_> {
    /// Records that a way arrives at `rva` with `state`, to be read when it adds to what is known.
    /// `false` past the addresses that a reading holds.
    fn arrive(&mut self, rva: u32, state: State) -> bool {
        let seen = &mut self.walk.seen;
        match seen.binary_search_by_key(&rva, |arrival| arrival.rva) {
            Ok(at) => {
                let arrival = &mut seen[at];
                let joined = arrival.state.join(state);
                let more = joined != arrival.state;
                arrival.state = joined;
                if more && !arrival.queued {
                    arrival.queued = true;
                    self.walk.open.push(rva);
                }
            }
            Err(at) => {
                if seen.len() == READ_LIMIT {
                    return false;
                }
                seen.insert(
                    at,
                    Arrival {
                        rva,
                        state,
                        queued: true,
                    },
                );
                self.walk.open.push(rva);
            }
        }
        true
    }

    fn take(&mut self, rva: u32) -> Option<State> {
        let at = self
            .walk
            .seen
            .binary_search_by_key(&rva, |arrival| arrival.rva)
            .ok()?;
        self.walk.seen[at].queued = false;
        Some(self.walk.seen[at].state)
    }

    /// The position of `va` when a flow of the routine may go there.
    fn inside(&self, va: u32) -> Option<u32> {
        let to = self.image.va_to_rva(Va(u64::from(va)))?.0;
        let from = to.checked_sub(self.entry)?;
        (from < FLOW_LIMIT).then_some(to)
    }

    /// The position of the code at `va`, where no flow of the routine goes and no function starts. A
    /// flow stays in its section.
    fn elsewhere(&self, va: u32) -> Option<u32> {
        let to = self.image.va_to_rva(Va(u64::from(va)))?.0;
        let is_far = self.inside(va).is_none()
            || section_of(self.image, to) != section_of(self.image, self.entry);
        let is_out = is_far && is_code(self.image, to);
        (is_out && !starts_a_function(self.index, Va(u64::from(va)))).then_some(to)
    }

    /// Arrives where `instruction`, at `rva`, goes on. `false` when the flow has to tell.
    fn follow(
        &mut self,
        budget: &mut CfgBudget<'_>,
        instruction: &Instruction,
        rva: u32,
        mut state: State,
    ) -> Result<bool, CfgError> {
        let far = instruction.flow == FlowControl::Return && instruction.mnemonic != Mnemonic::Ret;
        if table_form(instruction).is_some() || is_trap(instruction.flow) || far {
            return Ok(false);
        }
        // a routine that first takes its return address may take its arguments by `pop` too
        let takes_return = rva == self.entry && instruction.mnemonic == Mnemonic::Pop;
        if takes_return || switches_stack(instruction) {
            self.walk.remove(None);
        }
        let next = rva.checked_add(u32::from(instruction.len));
        match state.registers.chain_write(instruction) {
            None => {}
            Some(ChainWrite::MayLink) => {
                if state.linked == MAX_LINKED || !self.frame_is_read(budget, rva, state.linked)? {
                    return Ok(false);
                }
                state.linked += 1;
                state.opened += u8::from(opening_handler(self.image, rva).is_some());
            }
            Some(write) => {
                if state.lost {
                    return Ok(false);
                }
                state.lost = write == ChainWrite::Constant && state.linked > 0;
                let closes = state.opened > 0;
                state.linked = state.linked.saturating_sub(1);
                state.opened = state.opened.saturating_sub(1);
                if let Some(next) = next {
                    let popped = instruction.mnemonic == Mnemonic::Pop;
                    let Some(held) = self.arrive_at_a_continuation(next, popped, state) else {
                        return Ok(false);
                    };
                    // the frame of an opening saves the link that its own closing puts back
                    let closed = write == ChainWrite::Restore && held != Pushed::Nothing;
                    if closes && !closed {
                        return Ok(false);
                    }
                    state.pushed = held;
                }
            }
        }
        state.registers.step(instruction, state.linked > 0);
        let call = matches!(
            instruction.flow,
            FlowControl::Call | FlowControl::IndirectCall
        );
        let branch = matches!(
            instruction.flow,
            FlowControl::ConditionalBranch | FlowControl::UnconditionalBranch
        );
        if call || branch {
            state.registers = Registers::default();
        }
        if branch {
            let target = instruction
                .operands()
                .iter()
                .find_map(|operand| match operand.kind {
                    OperandKind::NearBranch { target, .. } => Some(target),
                    _ => None,
                });
            // to another code segment
            if target.is_none() {
                return Ok(false);
            }
            if rva == self.entry && instruction.flow == FlowControl::UnconditionalBranch {
                charge_a_look(budget)?;
                match target.and_then(|target| self.elsewhere(target)) {
                    Some(to) if self.follows => self.entry = to,
                    None => {}
                    to => {
                        self.walk.elsewhere = to;
                        return Ok(false);
                    }
                }
            }
            match target.and_then(|target| self.inside(target)) {
                // a flow leaves where a function starts, and a frame linked here stays so
                Some(to)
                    if state.linked > 0
                        && to != self.entry
                        && starts_a_function(
                            self.index,
                            Va(self.image.image_base().0 + u64::from(to)),
                        ) =>
                {
                    return Ok(false);
                }
                Some(to) => {
                    if !self.arrive(to, state) {
                        return Ok(false);
                    }
                }
                None if state.linked > 0 => return Ok(false),
                None => self.walk.remove(None),
            }
        }
        // the end of a finally body goes on in the routine
        if state.pushed == Pushed::Nothing {
            match instruction.flow {
                FlowControl::Return => {
                    let bytes = instruction.operands().first().map(|operand| operand.kind);
                    self.walk.remove(match bytes {
                        None => Some(0),
                        Some(OperandKind::Immediate { value, .. }) => u16::try_from(value).ok(),
                        Some(_) => None,
                    });
                }
                FlowControl::IndirectBranch => self.walk.remove(None),
                _ => {}
            }
        }
        Ok(match next {
            Some(next) if goes_on(instruction.flow) => self.arrive(next, state),
            _ => branch || self.knows_where_it_goes(budget, instruction, rva, state)?,
        })
    }

    /// Whether the way that does not go on after `instruction`, at `rva`, is one that the reading
    /// knows. It leaves the routine with no frame linked, or it ends a finally body that goes back
    /// to the RTL or on at a continuation pushed with the frames that are linked now, which is read
    /// from the push.
    fn knows_where_it_goes(
        &self,
        budget: &mut CfgBudget<'_>,
        instruction: &Instruction,
        rva: u32,
        state: State,
    ) -> Result<bool, CfgError> {
        let ret = instruction.flow == FlowControl::Return && instruction.len == 1;
        if state.linked > 0 {
            return Ok(ret
                && state.pushed == Pushed::Continuation(state.linked)
                && self.ends_a_finally_body(budget, instruction, rva)?);
        }
        // a finally body ends with `ret`, or with `pop reg; jmp reg`
        let ending = ret || instruction.flow == FlowControl::IndirectBranch;
        Ok(state.pushed != Pushed::Nothing
            || !ending
            || !self.ends_a_finally_body(budget, instruction, rva)?)
    }

    /// Whether the stub of a finally frame follows `instruction`, at `rva`.
    fn ends_a_finally_body(
        &self,
        budget: &mut CfgBudget<'_>,
        instruction: &Instruction,
        rva: u32,
    ) -> Result<bool, CfgError> {
        let Some(stub) = rva.checked_add(u32::from(instruction.len)) else {
            return Ok(false);
        };
        // a stub is a `jmp`, so no other byte is looked at
        let code = self.image.tail(Rva(stub)).unwrap_or_default();
        if !matches!(code.first(), Some(0xe9 | 0xeb)) {
            return Ok(false);
        }
        charge_a_look(budget)?;
        Ok(is_finally_stub(self.image, self.index, self.imports, stub))
    }

    /// Whether the reading covers the code of the frame that the link at `rva` opens, with `linked`
    /// frames linked before it. A link that no Delphi opening holds gets no handler from a flow,
    /// and only the outermost one is counted. The handler of a finally frame runs the body that the
    /// routine runs too, which is read from here as the handler enters it, and that of every other
    /// frame is code that the reading does not follow.
    fn frame_is_read(
        &mut self,
        budget: &mut CfgBudget<'_>,
        rva: u32,
        linked: u8,
    ) -> Result<bool, CfgError> {
        let Some(handler) = opening_handler(self.image, rva) else {
            return Ok(linked == 0);
        };
        charge_a_look(budget)?;
        let Some(body) = finally_body(self.image, self.index, self.imports, handler) else {
            return Ok(false);
        };
        let as_the_handler_enters = State {
            linked: 0,
            opened: 0,
            lost: false,
            pushed: Pushed::Handler,
            registers: Registers::default(),
        };
        Ok(body
            .checked_sub(self.entry)
            .is_some_and(|from| from < FLOW_LIMIT)
            && self.arrive(body, as_the_handler_enters))
    }

    /// Arrives where a `push` of an address right after an unlink, which ends before `rva`, has
    /// the finally body return to, with `state`, and says what the way through the push has from
    /// then on. The closing by a pop, `popped`, takes the rest of the frame with `add esp, 8`
    /// before its push. Without a push the reading does not know where a finally body returns to.
    /// `None` past the addresses that a reading holds.
    fn arrive_at_a_continuation(&mut self, rva: u32, popped: bool, state: State) -> Option<Pushed> {
        let mut code = self.image.tail(Rva(rva)).unwrap_or_default();
        if popped {
            code = code.strip_prefix(&[0x83, 0xc4, 0x08]).unwrap_or(code);
        }
        let [0x68, a, b, c, d, ..] = *code else {
            return Some(Pushed::Nothing);
        };
        let Some(to) = self.inside(u32::from_le_bytes([a, b, c, d])) else {
            return Some(Pushed::Nothing);
        };
        let mut there = state;
        there.registers = Registers::default();
        self.arrive(to, there)
            .then_some(Pushed::Continuation(state.linked))
    }
}

/// The start of the section that holds `rva`, or zero.
pub(super) fn section_of(image: &PeView<'_>, rva: u32) -> u32 {
    image
        .section_at(Rva(rva))
        .map_or(0, |section| section.rva.0)
}

/// Whether `rva` is code of the image.
pub(super) fn is_code(image: &PeView<'_>, rva: u32) -> bool {
    image.code_class(Va(image.image_base().0 + u64::from(rva))) == CodeClass::Code
}

/// Charges to the parent budget a look for the routine that a handler stub jumps to.
fn charge_a_look(budget: &mut CfgBudget<'_>) -> Result<(), CfgError> {
    budget
        .parent_mut()
        .work(LOOK_WORK)
        .map_err(|error| CfgError::Exhausted(CfgStop::Budget(error).resource()))
}

/// Whether the routine of `flow` returns with a frame that it links, as one that has a trap or goes
/// to another code segment is taken to, since what runs there may link. The bytes of each block and,
/// of the ones that have the prefix of `fs`, the looks among the frames of the flow, the decoding and
/// the buffers are charged before they run. So is each walk of a block, with its looks, when some
/// write may link. Nothing for a flow without frame orphans, unless it does not know where a finally
/// body goes on, whose code may link. A flow that a quota or a fixed limit cut and that may return
/// linked is refused with it.
pub(crate) fn returns_linked<'a>(
    budget: &mut CfgBudget<'_>,
    image: &'a PeView<'a>,
    flow: &Flow,
    walk: &mut Walk,
) -> Result<bool, CfgError> {
    if flow.metrics.traps > 0 || flow.leaves_the_segment() {
        return Ok(true);
    }
    let lacks_a_continuation = lacks_a_continuation(budget, flow)?;
    if flow.metrics.frame_orphans == 0 && !lacks_a_continuation {
        return Ok(false);
    }
    let blocks = flow.blocks.len();
    let work = blocks as u64 * (1 + search_work(image.sections().len()))
        + flow
            .blocks
            .iter()
            .map(|block| u64::from(block.len))
            .sum::<u64>();
    budget.charge_work(work, WorkKind::Query)?;
    let parent = budget.parent_mut();
    let held = parent.used().memory_bytes;
    let grown = parent
        .allocate(&mut walk.blocks, blocks)
        .and_then(|()| parent.allocate(&mut walk.open, blocks));
    walk.charged += parent.used().memory_bytes - held;
    grown.map_err(|error| CfgError::Exhausted(CfgStop::Budget(error).resource()))?;
    if !lacks_a_continuation && !may_link_somewhere(budget, image, flow)? {
        return Ok(false);
    }
    if let Some(resource) = cut_by_quota(budget, flow)? {
        return Err(CfgError::Exhausted(resource));
    }
    // the ways of a flow that lacks some cannot show that each one unlinks
    if lacks_a_continuation || flow.status != FlowStatus::Complete {
        return Ok(true);
    }
    let edges = flow.edges.len() as u64;
    let unresolved = flow.unresolved.len() as u64;
    budget.charge_work(
        blocks as u64 + (edges + unresolved) * search_work(blocks),
        WorkKind::Query,
    )?;
    leaves_linked(budget, image, flow, walk)
}

/// Whether `flow` does not know where a finally body of it goes on. Such a flow is partial, and
/// only the references of a partial flow are looked at, charged first.
fn lacks_a_continuation(budget: &mut CfgBudget<'_>, flow: &Flow) -> Result<bool, CfgError> {
    if flow.status == FlowStatus::Complete {
        return Ok(false);
    }
    budget.charge_work(flow.unresolved.len() as u64, WorkKind::Query)?;
    Ok(flow
        .unresolved
        .iter()
        .any(|edge| edge.reason == UnresolvedReason::FinallyContinuation))
}

/// The quota or the limit that cut `flow`, for a flow that lacks what it did not pay for. A
/// limit that ended only one reference, as a table above the entries, counts when it left all the
/// paths that are open. The references of a partial flow are charged first.
pub(super) fn cut_by_quota(
    budget: &mut CfgBudget<'_>,
    flow: &Flow,
) -> Result<Option<CfgResource>, CfgError> {
    if let FlowStatus::Partial(PartialReason::Resource(resource)) = flow.status {
        return Ok(Some(resource));
    }
    if let Some(Exhaustion::Cfg(resource)) = budget_cause(flow.status, flow.overlap_resolution) {
        return Ok(Some(resource));
    }
    if flow.status == FlowStatus::Complete {
        return Ok(None);
    }
    budget.charge_work(2 * flow.unresolved.len() as u64, WorkKind::Query)?;
    let besides = |edge: &UnresolvedEdge| opens(edge.reason) && !left_by_a_limit(edge);
    Ok(match flow.unresolved.iter().any(besides) {
        true => None,
        false => flow.first_limit(),
    })
}

/// [`cut_by_quota`] for what `flow` leaves before its jumps to other code, which its other limits
/// keep from being read and those jumps do not.
pub(super) fn cut_before_jumps(
    budget: &mut CfgBudget<'_>,
    flow: &Flow,
) -> Result<Option<CfgResource>, CfgError> {
    if let Some(cut) = cut_by_quota(budget, flow)? {
        return Ok(Some(cut));
    }
    budget.charge_work(2 * flow.unresolved.len() as u64, WorkKind::Query)?;
    let besides =
        |edge: &UnresolvedEdge| opens(edge.reason) && !left_by_a_limit(edge) && !edge.is_jump_out();
    Ok(match flow.unresolved.iter().any(besides) {
        true => None,
        false => flow.first_limit(),
    })
}

/// Whether some write of `flow` may link, with nothing known of the ways into its block.
fn may_link_somewhere<'a>(
    budget: &mut CfgBudget<'_>,
    image: &'a PeView<'a>,
    flow: &Flow,
) -> Result<bool, CfgError> {
    let mut links = false;
    for block in &flow.blocks {
        let looks = names_of_fs(image, block);
        if looks == 0 {
            continue;
        }
        charge_the_frames(budget, flow, looks)?;
        let mut registers = Registers::default();
        budget.visit_block(image, flow, block, RedecodeKind::Semantic, |instruction| {
            links |= registers.chain_write(instruction) == Some(ChainWrite::MayLink)
                && !links_a_frame_of(image, flow, instruction);
            registers.step(instruction, true);
            Visit::Continue
        })?;
        if links {
            break;
        }
    }
    Ok(links)
}

/// Whether some way of `flow` leaves it with a frame linked. Each block is walked with the most
/// frames that a way to it has linked and with what the registers hold on every way, again while
/// either changes. The walk starts at the entry, then at the blocks that no edge enters, the
/// handlers among them, and at those that only a loop enters.
fn leaves_linked<'a>(
    budget: &mut CfgBudget<'_>,
    image: &'a PeView<'a>,
    flow: &Flow,
    walk: &mut Walk,
) -> Result<bool, CfgError> {
    walk.blocks.clear();
    walk.blocks.resize(flow.blocks.len(), Entry::default());
    walk.open.clear();
    for edge in &flow.unresolved {
        let site = edge.site_rva;
        let call = flow
            .calls
            .binary_search_by_key(&site, |call| call.site_rva)
            .is_ok();
        if !call && let Some(at) = block_of(flow, site) {
            walk.blocks[at].flags |= LEAVES;
        }
    }
    for (at, block) in flow.blocks.iter().enumerate() {
        if edges_of(flow, block).is_empty() && block.flags & BLOCK_NORETURN_CALL == 0 {
            walk.blocks[at].flags |= LEAVES;
        }
        for edge in edges_of(flow, block) {
            if let Some(to) = block_of(flow, edge.target_rva) {
                walk.blocks[to].flags |= ENTERED;
            }
        }
    }
    let entry = image
        .va_to_rva(flow.key.start)
        .and_then(|start| block_of(flow, start.0));
    if let Some(entry) = entry {
        arrive_at_a_block(walk, entry, 0, false, Registers::default());
    }
    if walk_the_blocks(budget, image, flow, walk)? {
        return Ok(true);
    }
    for entered in [0, ENTERED] {
        for at in 0..flow.blocks.len() {
            if walk.blocks[at].flags & (REACHED | ENTERED) == entered {
                arrive_at_a_block(walk, at, 0, false, Registers::default());
                if walk_the_blocks(budget, image, flow, walk)? {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

/// Records that a way arrives at the block `at`, to be walked when it adds to what is known.
fn arrive_at_a_block(walk: &mut Walk, at: usize, linked: u8, lost: bool, registers: Registers) {
    let entry = &mut walk.blocks[at];
    let lost = if lost { LOST } else { 0 };
    let known = (entry.linked, entry.flags & LOST, entry.registers);
    let joined = if entry.flags & REACHED == 0 {
        (linked, lost, registers)
    } else {
        let joined = (
            entry.linked.max(linked),
            known.1 | lost,
            entry.registers.join(registers),
        );
        if joined == known {
            return;
        }
        joined
    };
    entry.linked = joined.0;
    entry.registers = joined.2;
    entry.flags |= joined.1 | REACHED;
    if entry.flags & QUEUED == 0 {
        entry.flags |= QUEUED;
        walk.open.push(at as u32);
    }
}

/// Walks the blocks that wait. `true` when a way leaves the routine with a frame linked, or links
/// more than [`MAX_LINKED`].
fn walk_the_blocks<'a>(
    budget: &mut CfgBudget<'_>,
    image: &'a PeView<'a>,
    flow: &Flow,
    walk: &mut Walk,
) -> Result<bool, CfgError> {
    while let Some(at) = walk.open.pop() {
        let at = at as usize;
        walk.blocks[at].flags &= !QUEUED;
        let Entry {
            mut linked,
            flags,
            mut registers,
        } = walk.blocks[at];
        let mut lost = flags & LOST != 0;
        let block = &flow.blocks[at];
        let edges = edges_of(flow, block);
        budget.charge_work(
            1 + edges.len() as u64 * search_work(flow.blocks.len()) + u64::from(block.len),
            WorkKind::Query,
        )?;
        charge_the_frames(budget, flow, names_of_fs(image, block))?;
        budget.visit_block(image, flow, block, RedecodeKind::Semantic, |instruction| {
            match registers.chain_write(instruction) {
                Some(ChainWrite::MayLink) if !links_a_frame_of(image, flow, instruction) => {
                    linked = linked.saturating_add(1).min(MAX_LINKED + 1);
                }
                Some(write @ (ChainWrite::Restore | ChainWrite::Constant))
                    if !in_a_frame(image, flow, instruction) =>
                {
                    let lost_here = write == ChainWrite::Constant && linked > 0;
                    linked = if lost {
                        linked.saturating_add(1).min(MAX_LINKED + 1)
                    } else {
                        linked.saturating_sub(1)
                    };
                    lost |= lost_here;
                }
                _ => {}
            }
            // the link of a frame that the flow holds is not counted, and it is linked there
            let held = reads_through_fs(instruction) && in_a_frame(image, flow, instruction);
            registers.step(instruction, linked > 0 || held);
            if linked > MAX_LINKED {
                Visit::Stop
            } else {
                Visit::Continue
            }
        })?;
        if linked > MAX_LINKED || flags & LEAVES != 0 && linked > 0 {
            return Ok(true);
        }
        for edge in edges {
            if let Some(to) = block_of(flow, edge.target_rva) {
                arrive_at_a_block(walk, to, linked, lost, registers);
            }
        }
    }
    Ok(false)
}

/// Whether `instruction` reads through `fs` into a register.
fn reads_through_fs(instruction: &Instruction) -> bool {
    matches!(
        instruction.operands().get(1).map(|operand| operand.kind),
        Some(OperandKind::Memory(memory)) if memory.segment == Register::FS
    )
}

fn edges_of<'f>(flow: &'f Flow, block: &BasicBlock) -> &'f [Edge] {
    let first = block.edge_first as usize;
    &flow.edges[first..first + usize::from(block.edge_count)]
}

/// The position of the block that holds `rva`.
fn block_of(flow: &Flow, rva: u32) -> Option<usize> {
    let starts = flow.block_starts();
    let at = starts
        .partition_point(|&start| start <= rva)
        .checked_sub(1)?;
    let block = &flow.blocks[at];
    (rva < block.start_rva + u32::from(block.len)).then_some(at)
}

/// The most instructions of `block` that may go through `fs`. Who asks pays for its bytes.
fn names_of_fs(image: &PeView<'_>, block: &BasicBlock) -> usize {
    let code = image.tail(Rva(block.start_rva)).unwrap_or_default();
    memchr::memchr_iter(FS_PREFIX, &code[..code.len().min(usize::from(block.len))]).count()
}

/// Charges the looks of `count` instructions among the frames of `flow` ([`links_a_frame_of`] and
/// [`in_a_frame`]).
fn charge_the_frames(
    budget: &mut CfgBudget<'_>,
    flow: &Flow,
    count: usize,
) -> Result<(), CfgError> {
    let frames = flow.exception_frames.len() as u64;
    let work = count as u64 * frames.div_ceil(FRAMES_PER_UNIT);
    Ok(budget.charge_work(work, WorkKind::Query)?)
}

/// Whether `instruction` is the link of a frame that the flow holds, the one that its region
/// starts after.
fn links_a_frame_of(image: &PeView<'_>, flow: &Flow, instruction: &Instruction) -> bool {
    let Some(rva) = image.va_to_rva(instruction.address) else {
        return false;
    };
    let end = rva.0 + u32::from(instruction.len);
    flow.exception_frames.iter().any(|frame| {
        crate::look();
        frame.region_start == end
    })
}

/// Whether `instruction` lies between the opening and the stub of a frame that the flow holds,
/// where an unlink is the one of that frame.
fn in_a_frame(image: &PeView<'_>, flow: &Flow, instruction: &Instruction) -> bool {
    let Some(rva) = image.va_to_rva(instruction.address) else {
        return false;
    };
    flow.exception_frames.iter().any(|frame| {
        crate::look();
        (frame.open_rva..frame.handler_rva).contains(&rva.0)
    })
}

#[cfg(test)]
#[path = "linked_frame_tests.rs"]
mod tests;
