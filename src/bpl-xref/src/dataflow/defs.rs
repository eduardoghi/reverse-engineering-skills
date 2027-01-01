//! Which instruction left the value that a register holds at a point.
//!
//! A pass of its own over the program that the dataflow solved, run only for the functions
//! that a query names. It follows the registers through the same operations, the same edges and
//! the same call effects, and says only which register each operation writes or copies. It
//! calculates no value, no address and no stack position, and nothing it finds goes back to the
//! states of the dataflow, to the proof of a body or to the effect of a call.
//!
//! # What a definition is
//!
//! A definition is a [`DefSite`], the instruction and the register that it wrote, or an entry,
//! of the function or of a handler, which defines every register.
//!
//! - A copy of 32 bits (`mov`, `xchg`) moves the definition with the value, so a register may
//!   hold the definition of another one.
//! - Any other write defines the whole register, one of 8 or 16 bits, one that may not happen
//!   (`cmovcc`) and one that gives back the same value included. The definition says that the
//!   instruction was the last one that could change the register, not that the value is new.
//! - A call defines every register that its effect does not keep, for the same reason, EAX
//!   included. The definition says only that the call was the last one that could change the
//!   register, which may still hold the value from before it. That the routine gives a result
//!   there is for the reader of the answer to prove, from its signature or its body.
//! - A register that the effect of a call keeps also keeps its definition, which then depends
//!   on the hypothesis of that evidence ([`Preservation::hypotheses`]).
//! - An instruction that gives the control to other code defines every register.
//!
//! # What one definition proves
//!
//! When a single definition reaches a point through every path, the register holds what the last
//! execution of that instruction left in the register it wrote. On the first arrival at the
//! instruction no register has its definition yet, so where a loop comes back to it every
//! register also has another one, and only copies of the last execution have it alone. So two
//! registers with the same single definition at one point hold the same value there. With more
//! than one definition the value is what some execution of one of them left, not always the
//! last.
//!
//! The last execution is the one of this activation of the function. Another one may run the
//! instruction later, in a recursive call or in the body of a `finally` that the RTL calls as a
//! subroutine, and the register that the call gives back is still the one of this activation.
//!
//! The same holds between two points. Let one register have the single definition `p` at `q`,
//! another one the single definition `d` right before `p`, and a third one the same `d` at `q`.
//! Then what the second held at the last execution of `p` is what the third holds at `q`. It is
//! so because `d` does not run between that execution and `q`. Every path to `p` goes past `d`
//! first, so a first arrival at `d` has not run `p`, and if from `d` some path went on to `q`
//! without `p`, the first register would have another definition there. This is how the table
//! that a call reads and the object that it gets in EAX are known to go together.
//!
//! An answer is about the executions that start at the entry of the function. One that enters the
//! code elsewhere, from another function, has other values in the registers.
//!
//! # Loads
//!
//! A query may ask also, for each definition of its answers that is a load of 32 bits through one
//! register, what defines that register right before the load ([`follow_loads`]). That is the
//! answer that a second query at the load would have, without decoding the flow again.
//!
//! # Cost
//!
//! Each block is read once, into what it does to each register from its entry, and the points
//! asked are read in the same walk. The fixed point then visits blocks and not operations. Its
//! work is charged before it is done to the session and to a ceiling of the flow of its own,
//! [`definition_ceiling`], apart from the ceiling of the dataflow, and its memory is a fixed
//! number of bytes per block, per instruction and per register asked, reserved before it is
//! allocated.
//!
//! The loads read once more only the blocks that hold one of them, up to the last one. That work
//! is linear and has no fixed point, so it is charged to the session alone. A flow whose
//! definitions are within the ceiling never loses them for the loads.

mod changers;
mod close;

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use super::domain::{EBP, EDX, ESP, GPRS, Gpr, Part};
use super::effects::{CallEffects, CallFlow, CallSummary, UNKNOWN_CALL};
use super::frame::events::Noting;
use super::hypotheses::HypothesisSet;
use super::left;
use super::may::MayWrite;
use super::points::{Finder, Located, locate_work};
use super::solve::{self, Meter, Pointed, Program, VisitOrder};
use super::state::spend;
use super::transfer::{BinOp, Mem, NO_REG, Op, Segment, Src, View};
use super::{FlowMeter, Observe, Solution, Stop};
use crate::cfg::{
    CallRef, CfgBudget, CfgError, FaultSite, Flow, RelocationIndex, WorkKind, search_work,
    sort_work,
};
use crate::locate::Exhaustion;
use crate::semantics::notes::Note;
use crate::sorting::sort_held;
use crate::x86::Instruction;
use crate::{PeView, Va};

pub(crate) use close::FirstDwords;
#[cfg(test)]
pub(super) use close::agrees;
pub use close::{
    Arguments, Origin, PlaceBy, Reached, ReachedValue, Reaching, Reader, TableSource, Unfollowed,
    Written, WrittenValue,
};
pub(crate) use close::{Closing, Past, Positions, Wants};
#[cfg(test)]
pub(crate) use close::{LISTED_FRAME, LOST_AS_LOADS, REACHED_WORK};

/// Most definitions that an answer lists. With more of them the register is unknown. Every
/// register of every block keeps as many, and each one may bring another visit of the block.
pub const DEFINITIONS: usize = 4;

/// Work units of the ceiling of the pass per instruction, and once per flow. It bounds one flow
/// only, apart from the ceiling of the dataflow, so the pass takes no work from the values.
pub const DEFINITION_WORK_PER_INSTRUCTION: u64 = 72;
pub const DEFINITION_WORK_PER_FLOW: u64 = 4096;

/// Ceiling of the work of the pass over a flow with `instructions` instructions.
pub fn definition_ceiling(instructions: u64) -> u64 {
    instructions
        .saturating_mul(DEFINITION_WORK_PER_INSTRUCTION)
        .saturating_add(DEFINITION_WORK_PER_FLOW)
}

/// One definition, and the register that it wrote, which a copy may have moved to another one.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum DefSite {
    /// The value of the register at the entry of the function.
    Entry(Gpr),
    /// The value that the register has when the handler at the address starts, which the
    /// analysis does not follow from the protected code.
    HandlerEntry(Va, Gpr),
    /// What the instruction at the address left in the register. An instruction may define
    /// several registers, so the address alone does not name the definition.
    Operation(Va, Gpr),
}

/// Two to [`DEFINITIONS`] definitions, distinct and sorted.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DefSites {
    sites: [DefSite; DEFINITIONS],
    len: u8,
}

impl DefSites {
    pub fn as_slice(&self) -> &[DefSite] {
        &self.sites[..usize::from(self.len)]
    }
}

/// The definitions of a register that reach a point.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Definitions {
    /// The same one through every path. The register holds what its last execution in this
    /// activation of the function left.
    One(DefSite),
    /// Any of a few. The register holds what some execution of one of them left.
    Few(DefSites),
    /// More than [`DEFINITIONS`]. Two unknown answers say nothing about each other.
    Unknown,
}

impl Definitions {
    /// The definitions `sites`, distinct and sorted, or unknown past the limit.
    pub(crate) fn of(sites: &[DefSite]) -> Self {
        match sites {
            &[site] => Definitions::One(site),
            _ if sites.is_empty() || sites.len() > DEFINITIONS => Definitions::Unknown,
            _ => {
                let mut all = [sites[0]; DEFINITIONS];
                all[..sites.len()].copy_from_slice(sites);
                let len = sites.len() as u8;
                Definitions::Few(DefSites { sites: all, len })
            }
        }
    }

    /// The definition that reaches the point through every path.
    pub fn single(&self) -> Option<DefSite> {
        match *self {
            Definitions::One(site) => Some(site),
            Definitions::Few(_) | Definitions::Unknown => None,
        }
    }

    /// The definitions listed, none of an unknown one.
    pub fn sites(&self) -> &[DefSite] {
        match self {
            Definitions::One(site) => std::slice::from_ref(site),
            Definitions::Few(sites) => sites.as_slice(),
            Definitions::Unknown => &[],
        }
    }
}

/// A definition as a number, the register plus eight times its place. Place 0 is the entry of
/// the block being read, 1 the entry of the function, then the entry of each block as a handler,
/// then each operation of the program. The limits of a flow keep it far below `u32`.
pub(super) type Id = u32;

const PLACES: u32 = GPRS as u32;
pub(super) const FUNCTION: Id = PLACES;

fn handler(block: usize) -> Id {
    (2 + block as u32) * PLACES
}

fn operation(blocks: usize, op: usize) -> Id {
    (2 + blocks as u32 + op as u32) * PLACES
}

/// What a register holds after some operations of a block, a definition made in it or what a
/// register held at its entry, and the hypotheses of the calls that kept it since.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Held {
    pub(super) id: Id,
    pub(super) hypotheses: HypothesisSet,
}

/// What the operations of a block up to some point do to the registers.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Effect {
    pub(super) regs: [Held; GPRS],
    /// Whether a call that may not return is among them.
    pub(super) needs_return: bool,
}

impl Effect {
    pub(super) const NONE: Effect = {
        let mut regs = [Held {
            id: 0,
            hypotheses: HypothesisSet::EMPTY,
        }; GPRS];
        let mut reg = 0;
        while reg < GPRS {
            regs[reg].id = reg as Id;
            reg += 1;
        }
        Effect {
            regs,
            needs_return: false,
        }
    };

    fn define(&mut self, reg: Gpr, first: Id) {
        spend(1);
        self.regs[usize::from(reg)] = Held {
            id: first + Id::from(reg),
            hypotheses: HypothesisSet::EMPTY,
        };
    }

    fn define_all(&mut self, regs: u8, first: Id) {
        for reg in 0..GPRS as Gpr {
            if regs & (1 << reg) != 0 {
                self.define(reg, first);
            }
        }
    }

    /// Applies `op`, whose definitions are numbered from `first`. At most [`step_work`].
    pub(super) fn step(&mut self, op: &Op, first: Id, summaries: &[CallSummary]) {
        match *op {
            Op::Generic {
                reads: _,
                writes,
                partial,
                conditional: _,
                untracked: _,
                also: _,
                incomplete,
                adds: _,
                load: _,
                store: _,
            } => {
                // The conditional writes are among the full and the partial ones.
                let written = if incomplete { 0xff } else { writes | partial };
                self.define_all(written, first);
            }
            Op::Move { dst, src } => match src {
                Src::Reg(from) if whole(dst) && whole(from) => {
                    spend(1);
                    self.regs[usize::from(dst.reg)] = self.regs[usize::from(from.reg)];
                }
                Src::Reg(_) | Src::Imm(_) | Src::Load(_) | Src::Unknown => {
                    self.define(dst.reg, first);
                }
            },
            Op::Store { mem: _, src: _ } => {}
            Op::Binary { op, dst, src } => match op {
                // `and r, r` and `or r, r` test `r` and keep it.
                BinOp::And | BinOp::Or if src == Src::Reg(dst) => {}
                BinOp::Add | BinOp::Sub | BinOp::And | BinOp::Or | BinOp::Xor => {
                    self.define(dst.reg, first);
                }
            },
            Op::Unary { op: _, dst }
            | Op::Shift {
                op: _,
                dst,
                count: _,
            }
            | Op::Extend {
                signed: _,
                width: _,
                dst,
                src: _,
            }
            | Op::CondMove { dst, src: _ }
            | Op::SetCond { dst } => self.define(dst.reg, first),
            Op::Lea {
                dst,
                base: _,
                index: _,
                scale: _,
                disp: _,
            } => self.define(dst, first),
            Op::Xchg { a, b } if whole(a) && whole(b) => {
                spend(2);
                self.regs.swap(usize::from(a.reg), usize::from(b.reg));
            }
            Op::Xchg { a, b } => {
                self.define(a.reg, first);
                self.define(b.reg, first);
            }
            Op::XchgMem { reg, mem: _ } => self.define(reg.reg, first),
            Op::Cdq => self.define(EDX, first),
            Op::Push { delta: _, src: _ } | Op::PushAll { delta: _ } | Op::Ret { pop: _ } => {
                self.define(ESP, first);
            }
            Op::Pop {
                dst,
                store: _,
                delta: _,
            } => {
                self.define(ESP, first);
                if let Some(dst) = dst {
                    self.define(dst.reg, first);
                }
            }
            Op::PopAll { delta: _ } => self.define_all(0xff, first),
            Op::Leave => {
                self.define(ESP, first);
                self.define(EBP, first);
            }
            Op::Call { summary } => {
                let summary = summaries.get(summary as usize).unwrap_or(&UNKNOWN_CALL);
                self.call(summary, first);
            }
        }
    }

    /// A call keeps the registers that its effect keeps, under the hypothesis of each evidence,
    /// and defines the others. ESP, whose change the effect gives apart, is always defined.
    fn call(&mut self, summary: &CallSummary, first: Id) {
        let mut kept = [None::<HypothesisSet>; GPRS];
        for (reg, preservation) in summary.preserved {
            spend(1);
            let kept = &mut kept[usize::from(reg)];
            *kept = Some(
                kept.unwrap_or_default()
                    .union(summary.keeping(preservation)),
            );
        }
        let destroyed = (summary.clobbers.0 | summary.result.0) as u8 | 1 << ESP;
        for (reg, kept) in (0..GPRS as Gpr).zip(kept) {
            match kept {
                Some(hypotheses) if destroyed & (1 << reg) == 0 => {
                    spend(1);
                    let held = &mut self.regs[usize::from(reg)].hypotheses;
                    *held = held.union(hypotheses);
                }
                _ => self.define(reg, first),
            }
        }
        self.needs_return |= summary.flow != CallFlow::Returns;
    }
}

fn whole(view: View) -> bool {
    view.part == Part::Full
}

/// Work of one step, one unit for the operation and one per register that it may write or, for
/// a call, whose evidence it reads.
pub(super) fn step_work(op: &Op) -> u64 {
    match op {
        Op::Store { .. } => 1,
        Op::Move { .. }
        | Op::Binary { .. }
        | Op::Unary { .. }
        | Op::Shift { .. }
        | Op::Lea { .. }
        | Op::Extend { .. }
        | Op::CondMove { .. }
        | Op::SetCond { .. }
        | Op::XchgMem { .. }
        | Op::Cdq
        | Op::Push { .. }
        | Op::PushAll { .. }
        | Op::Ret { .. } => 2,
        Op::Xchg { .. } | Op::Pop { .. } | Op::Leave => 3,
        Op::Generic { .. } | Op::PopAll { .. } => 1 + GPRS as u64,
        Op::Call { .. } => 1 + GPRS as u64 + 4,
    }
}

/// The definitions of one register at the entry of a block, sorted, with the hypotheses of the
/// calls that kept them on some path. `len` is above [`DEFINITIONS`] when there are more, and
/// then nothing else is kept, so the order in which the paths came does not matter.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Cell {
    ids: [Id; DEFINITIONS],
    len: u8,
    hypotheses: HypothesisSet,
}

impl Cell {
    const UNKNOWN: Cell = Cell {
        ids: [0; DEFINITIONS],
        len: DEFINITIONS as u8 + 1,
        hypotheses: HypothesisSet::EMPTY,
    };

    fn one(id: Id, hypotheses: HypothesisSet) -> Cell {
        let mut ids = [0; DEFINITIONS];
        ids[0] = id;
        Cell {
            ids,
            len: 1,
            hypotheses,
        }
    }

    /// The definitions, none when there are more than it lists.
    fn ids(&self) -> &[Id] {
        self.ids.get(..usize::from(self.len)).unwrap_or(&[])
    }

    fn is_unknown(&self) -> bool {
        usize::from(self.len) > DEFINITIONS
    }

    fn assuming(self, hypotheses: HypothesisSet) -> Cell {
        if self.is_unknown() {
            return self;
        }
        Cell {
            hypotheses: self.hypotheses.union(hypotheses),
            ..self
        }
    }

    /// Work of [`Cell::join`] with `other`, one unit and one per definition of either.
    fn join_work(&self, other: &Cell) -> u64 {
        1 + self.ids().len() as u64 + other.ids().len() as u64
    }

    /// The definitions of both.
    fn join(&self, other: &Cell) -> Cell {
        spend(1);
        if self.is_unknown() || other.is_unknown() {
            return Cell::UNKNOWN;
        }
        let mut out = Cell::one(0, self.hypotheses.union(other.hypotheses));
        out.len = 0;
        let (mut left, mut right) = (self.ids(), other.ids());
        loop {
            let next = match (left.first(), right.first()) {
                (None, None) => return out,
                (Some(&id), None) | (None, Some(&id)) => id,
                (Some(&a), Some(&b)) => a.min(b),
            };
            for side in [&mut left, &mut right] {
                if side.first() == Some(&next) {
                    spend(1);
                    *side = &side[1..];
                }
            }
            let Some(slot) = out.ids.get_mut(usize::from(out.len)) else {
                return Cell::UNKNOWN;
            };
            *slot = next;
            out.len += 1;
        }
    }
}

/// The definitions at the entry of a block.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Entry {
    regs: [Cell; GPRS],
    reached: bool,
    /// Whether every path to it goes past a call that may not return.
    needs_return: bool,
}

impl Entry {
    const UNREACHED: Entry = Entry {
        regs: [Cell::UNKNOWN; GPRS],
        reached: false,
        needs_return: true,
    };

    /// Every register defined there, by the entry whose definitions are numbered from `first`.
    fn at(first: Id, needs_return: bool) -> Entry {
        Entry {
            regs: std::array::from_fn(|reg| Cell::one(first + reg as Id, HypothesisSet::EMPTY)),
            reached: true,
            needs_return,
        }
    }

    /// What `held` holds in a block with this entry. One unit.
    fn resolve(&self, held: Held) -> Cell {
        spend(1);
        match self.regs.get(held.id as usize) {
            Some(cell) => cell.assuming(held.hypotheses),
            None => Cell::one(held.id, held.hypotheses),
        }
    }

    /// What a register that holds `held` in a block with this entry has, past a call that may
    /// not return in the block when `needs_return`.
    fn defined(&self, program: &Program, base: u64, held: Held, needs_return: bool) -> Defined {
        let cell = self.resolve(held);
        Defined {
            definitions: name(program, base, &cell),
            values: cell.hypotheses,
            needs_return: self.needs_return || needs_return,
        }
    }

    /// Unites `other` into this one and says whether it changed.
    fn join(&mut self, other: &Entry, meter: &mut dyn Meter) -> Result<bool, Exhaustion> {
        if !self.reached {
            meter.charge(GPRS as u64)?;
            spend(GPRS as u64);
            *self = *other;
            return Ok(true);
        }
        let mut changed = self.needs_return && !other.needs_return;
        self.needs_return &= other.needs_return;
        for (cell, other) in self.regs.iter_mut().zip(&other.regs) {
            meter.charge(cell.join_work(other))?;
            let joined = cell.join(other);
            changed |= joined != *cell;
            *cell = joined;
        }
        Ok(changed)
    }
}

/// What the queries of definitions of a session did.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct DefinitionStats {
    /// Functions asked, and those whose pass a quota stopped.
    pub functions: u64,
    pub refused: u64,
    /// Functions whose solution the flow cache could not keep, analysed again.
    pub analysed_again: u64,
    /// Instructions and blocks of the flows of the passes, and the visits of blocks.
    pub instructions: u64,
    pub blocks: u64,
    pub block_visits: u64,
    /// Loads among the definitions of the answers, each followed once per function.
    pub loads: u64,
    /// Work charged to the ceilings of the passes, the setup of the programs included, and apart
    /// the work of following the loads.
    pub work: u64,
    pub load_work: u64,
    /// Definitions in the lists, and the work of closing them, with that of saying which calls
    /// they follow.
    pub origins: u64,
    pub close_work: u64,
    /// Most temporary bytes that a pass reserved.
    pub bytes: u64,
}

/// A register asked at the point at `point` of the addresses, before its instruction or after
/// it. In the order of the points.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Asked {
    pub(crate) point: u32,
    pub(crate) after: bool,
    pub(crate) reg: Gpr,
}

/// The definitions of a register at a point that some execution reaches.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Defined {
    pub(crate) definitions: Definitions,
    /// Hypotheses of the calls that kept the register since one of the definitions, none for an
    /// unknown one.
    pub(crate) values: HypothesisSet,
    /// Whether the point is reached only if a call that may not return returns.
    pub(crate) needs_return: bool,
}

/// Work of one asked register besides its place, reading it in the walk and forming its answer
/// from at most every definition.
pub(crate) const ASKED_WORK: u64 = 2 + DEFINITIONS as u64;

/// A load that defines a register of an answer, with the definitions of the register that it
/// reads through, right before it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Loaded {
    pub(crate) site: Va,
    pub(crate) base: Gpr,
    pub(crate) offset: i32,
    pub(crate) found: Defined,
}

/// Most loads that the answers of `asked` registers have.
pub(crate) fn most_loads(asked: usize) -> usize {
    asked.saturating_mul(DEFINITIONS)
}

/// What the fixed point of a program found.
pub(super) struct Solved {
    entry: Vec<Entry>,
    /// The blocks visited.
    pub(super) visits: u64,
}

/// Temporary bytes of each register asked, for what the pass reads there and then for its loads,
/// whose sort takes the memory of half of their list more.
const ASKED_BYTES: u64 = {
    let read = size_of::<Option<(u32, Held, bool)>>();
    let loads = (DEFINITIONS + DEFINITIONS / 2) * size_of::<u32>();
    if read > loads {
        read as u64
    } else {
        loads as u64
    }
};

/// Temporary bytes of [`solve_definitions`] for `blocks` blocks and `asked` registers.
pub(super) fn solver_bytes(blocks: u64, asked: u64) -> u64 {
    // The order of the visits and its search, the queue and its marks.
    let order = size_of::<u64>() + 4 * size_of::<bool>() + size_of::<u32>();
    let stacks = size_of::<(u32, u32)>() + size_of::<Reverse<(u64, u32)>>();
    let per_block = size_of::<Effect>() + size_of::<Entry>() + order + stacks;
    blocks
        .saturating_mul(per_block as u64)
        .saturating_add(asked.saturating_mul(ASKED_BYTES))
}

/// The definitions at every asked register of `program`, `None` where nothing starts or no
/// execution arrives. `located` has the place of each point.
#[allow(clippy::too_many_arguments)]
pub(super) fn solve_definitions(
    program: &Program,
    summaries: &[CallSummary],
    base: u64,
    order: VisitOrder,
    located: &[Located],
    asked: &[Asked],
    out: &mut [Option<Defined>],
    meter: &mut dyn Meter,
) -> Result<Solved, Exhaustion> {
    let blocks = program.blocks.len();
    let mut effects = Vec::with_capacity(blocks);
    let mut read: Vec<Option<(u32, Held, bool)>> = Vec::with_capacity(asked.len());
    for (at, block) in program.blocks.iter().enumerate() {
        let mut effect = Effect::NONE;
        for (index, op) in program.ops(block).iter().enumerate() {
            read_asked(at, index, false, &effect, located, asked, &mut read);
            meter.charge(step_work(op))?;
            spend(1);
            let first = operation(blocks, block.first_op as usize + index);
            effect.step(op, first, summaries);
            read_asked(at, index, true, &effect, located, asked, &mut read);
        }
        effects.push(effect);
    }
    // The registers asked where no instruction starts.
    read.resize(asked.len(), None);

    let (entry, visits) = visit(program, &effects, order, meter)?;
    for (out, read) in out.iter_mut().zip(read) {
        let Some((block, held, needs_return)) = read else {
            continue;
        };
        let entry = &entry[block as usize];
        if entry.reached {
            *out = Some(entry.defined(program, base, held, needs_return));
        }
    }
    Ok(Solved { entry, visits })
}

/// The register and the offset of the address that `op` loads 32 bits from. None for
/// an address of another form, and for ESP and EBP, which address the frame.
fn load_of(op: &Op) -> Option<(Gpr, i32)> {
    match *op {
        Op::Move {
            dst: _,
            src:
                Src::Load(Mem {
                    base,
                    index: NO_REG,
                    scale: _,
                    size: 4,
                    bit: NO_REG,
                    segment: Segment::Flat,
                    prefixed: _,
                    disp,
                }),
        } if usize::from(base) < GPRS && base != ESP && base != EBP => Some((base, disp as i32)),
        _ => None,
    }
}

/// Appends to `out` each distinct load among the definitions of `found`, in address order.
pub(super) fn follow_loads(
    program: &Program,
    summaries: &[CallSummary],
    base: u64,
    solved: &Solved,
    found: &[Option<Defined>],
    out: &mut Vec<Loaded>,
    meter: &mut dyn Meter,
) -> Result<(), Exhaustion> {
    // In the bytes that the pass reserved for each register asked, those of what it read there
    // being free again.
    let mut loads: Vec<u32> = Vec::with_capacity(most_loads(found.len()));
    for found in found {
        meter.charge(1)?;
        let definitions = found.as_ref().map(|found| &found.definitions);
        for site in definitions.map_or(&[][..], Definitions::sites) {
            let DefSite::Operation(va, _) = *site else {
                continue;
            };
            meter.charge(search_work(program.sites.len()))?;
            let rva = (va.0 - base) as u32;
            // The blocks of a flow are in address order and do not overlap.
            let op = program.sites.partition_point(|&site| {
                spend(1);
                site < rva
            });
            if load_of(&program.ops[op]).is_some() {
                loads.push(op as u32);
            }
        }
    }
    meter.charge(sort_work(loads.len()))?;
    sort_held(&mut loads);
    loads.dedup();

    let mut loads = loads.into_iter().peekable();
    while let Some(&next) = loads.peek() {
        meter.charge(search_work(program.blocks.len()))?;
        let at = program.blocks.partition_point(|block| {
            spend(1);
            block.first_op <= next
        }) - 1;
        let block = &program.blocks[at];
        let mut effect = Effect::NONE;
        for (op, id) in program.ops(block).iter().zip(block.first_op..) {
            if loads.next_if_eq(&id).is_some() {
                let Some((reg, offset)) = load_of(op) else {
                    unreachable!("only loads are listed")
                };
                meter.charge(ASKED_WORK)?;
                out.push(Loaded {
                    site: Va(base + u64::from(program.sites[id as usize])),
                    base: reg,
                    offset,
                    found: solved.entry[at].defined(
                        program,
                        base,
                        effect.regs[usize::from(reg)],
                        effect.needs_return,
                    ),
                });
            }
            // The rest of the block has no load to follow.
            if loads
                .peek()
                .is_none_or(|&next| next >= block.first_op + block.ops)
            {
                break;
            }
            meter.charge(step_work(op))?;
            spend(1);
            effect.step(op, operation(program.blocks.len(), id as usize), summaries);
        }
    }
    Ok(())
}

/// Appends to `read` what `effect` holds in the registers asked before or after the operation at
/// `index` of the block at `block`, and nothing for those asked where no instruction starts.
fn read_asked(
    block: usize,
    index: usize,
    after: bool,
    effect: &Effect,
    located: &[Located],
    asked: &[Asked],
    read: &mut Vec<Option<(u32, Held, bool)>>,
) {
    while let Some(next) = asked.get(read.len()) {
        match located[next.point as usize] {
            Located::Start {
                block: at, op: on, ..
            } => {
                if (at as usize, on as usize, next.after) != (block, index, after) {
                    return;
                }
                let held = effect.regs[usize::from(next.reg)];
                read.push(Some((at, held, effect.needs_return)));
            }
            Located::Inside | Located::Absent => read.push(None),
        }
    }
}

/// The least fixed point of the definitions at the entry of each block, the union over every
/// path. A block is visited again only when its entry grew, at most once per definition, per
/// hypothesis and for the reach mark.
fn visit(
    program: &Program,
    effects: &[Effect],
    order: VisitOrder,
    meter: &mut dyn Meter,
) -> Result<(Vec<Entry>, u64), Exhaustion> {
    let blocks = program.blocks.len();
    let (priority, _) = solve::priorities(program, order, meter)?;
    let mut entry = vec![Entry::UNREACHED; blocks];
    let mut queued = vec![false; blocks];
    let mut queue = BinaryHeap::with_capacity(blocks);
    let mut visits = 0;
    let start = program.entry as usize;
    entry[start] = Entry::at(FUNCTION, false);
    queued[start] = true;
    queue.push(Reverse((priority[start], program.entry)));
    while let Some(Reverse((_, at))) = queue.pop() {
        let at = at as usize;
        queued[at] = false;
        visits += 1;
        meter.charge(GPRS as u64)?;
        let from = entry[at];
        let exit = Entry {
            regs: effects[at].regs.map(|held| from.resolve(held)),
            reached: true,
            needs_return: from.needs_return || effects[at].needs_return,
        };
        for succ in program.succs(&program.blocks[at]) {
            let target = succ.target as usize;
            // The block ends with the instruction that opens the frame, so a handler runs only
            // after the whole block.
            let handled;
            let incoming = if succ.exceptional {
                handled = Entry::at(handler(target), exit.needs_return);
                &handled
            } else {
                &exit
            };
            if entry[target].join(incoming, meter)? && !queued[target] {
                queued[target] = true;
                queue.push(Reverse((priority[target], succ.target)));
            }
        }
    }
    Ok((entry, visits))
}

/// The definitions of `cell` by the addresses of `program`.
fn name(program: &Program, base: u64, cell: &Cell) -> Definitions {
    let blocks = program.blocks.len();
    let va = |op: usize| Va(base + u64::from(program.sites[op]));
    let site = |id: Id| {
        let reg = (id % PLACES) as Gpr;
        match (id / PLACES) as usize {
            0 | 1 => DefSite::Entry(reg),
            place if place < 2 + blocks => {
                DefSite::HandlerEntry(va(program.blocks[place - 2].first_op as usize), reg)
            }
            place => DefSite::Operation(va(place - 2 - blocks), reg),
        }
    };
    match cell.ids() {
        [] => Definitions::Unknown,
        &[id] => Definitions::One(site(id)),
        ids => {
            let mut sites = [site(ids[0]); DEFINITIONS];
            for (slot, &id) in sites.iter_mut().zip(ids) {
                *slot = site(id);
            }
            Definitions::Few(DefSites {
                sites,
                len: ids.len() as u8,
            })
        }
    }
}

/// The effects that a solution applied to the calls of its flow.
pub(super) struct Applied<'s> {
    pub(super) flow: &'s Flow,
    pub(super) solution: &'s Solution,
}

impl CallEffects for Applied<'_> {
    fn effect(&self, site: &CallRef) -> CallSummary {
        self.flow
            .calls
            .binary_search_by_key(&site.site_rva, |call| call.site_rva)
            .ok()
            .and_then(|index| self.solution.summary(index))
            .copied()
            .unwrap_or(UNKNOWN_CALL)
    }

    fn writes(&self) -> &[MayWrite] {
        &self.solution.writes
    }
}

/// The points of one query of definitions, the addresses sorted and distinct, with the place of
/// each and what the pass found for each register asked.
#[derive(Default)]
pub(crate) struct DefinitionBuffers {
    pub(crate) vas: Vec<Va>,
    pub(crate) located: Vec<Located>,
    pub(crate) asked: Vec<Asked>,
    pub(crate) found: Vec<Option<Defined>>,
    /// For a list, what [`Solution::given_at`] says of the point of each query.
    pub(crate) given: Vec<Pointed>,
    /// [`crate::dataflow::Solution::whole`] of the function asked.
    pub(crate) whole: super::Whole,
    /// Whether the loads among the definitions are followed, and those of the pass.
    pub(crate) follow: bool,
    pub(crate) loads: Vec<Loaded>,
}

/// What makes the list of a query.
pub(crate) struct Listing<'l, 'w> {
    pub(crate) closing: &'l mut Closing,
    pub(crate) relocations: &'l RelocationIndex,
    pub(crate) wants: &'l mut Wants<'w>,
    /// `None` for a list that ends at the places of the frame that the dataflow lost.
    pub(crate) past: Option<Past<'l>>,
}

impl Observe for Finder<'_> {
    fn instruction(&mut self, block: usize, instruction: &Instruction) {
        Finder::instruction(self, block, instruction);
    }
}

impl Solution {
    /// Locates the addresses of `points` in `flow` and finds the definitions of the registers
    /// asked there. The flow is decoded again into the program that the dataflow solved, with
    /// the effects that the solution applied, charged as a semantic re-decode.
    pub(crate) fn definitions_at(
        &self,
        budget: &mut CfgBudget<'_>,
        image: &PeView<'_>,
        flow: &Flow,
        points: &mut DefinitionBuffers,
        closing: Option<Listing<'_, '_>>,
        stats: &mut DefinitionStats,
    ) -> Result<Result<(), Exhaustion>, CfgError> {
        if flow.key != self.key || flow.blocks.len() != self.states.len() {
            return Err(CfgError::Internal("a solution of another flow"));
        }
        let quota = |stop: crate::cfg::CfgStop| Exhaustion::Cfg(stop.resource());
        let instructions: u64 = flow
            .blocks
            .iter()
            .map(|block| u64::from(block.instruction_count))
            .sum();
        let asked = points.asked.len() as u64;
        // The notes that the pass over the frame needs.
        let noted = closing
            .as_ref()
            .is_some_and(|closing| closing.past.is_some());
        let noted = if noted { instructions } else { 0 };
        let work = locate_work(instructions, points.vas.len())
            .saturating_add(asked.saturating_mul(ASKED_WORK))
            .saturating_add(noted);
        if let Err(stop) = budget.charge_work(work, WorkKind::Query) {
            return Ok(Err(quota(stop)));
        }
        let mut bytes = super::program_bytes(flow, instructions)
            .saturating_add(solver_bytes(flow.blocks.len() as u64, asked))
            .saturating_add(noted.saturating_mul(size_of::<Note>() as u64));
        if let Err(stop) = budget.reserve_temp(bytes) {
            return Ok(Err(quota(stop)));
        }
        let mut meter = FlowMeter {
            budget,
            ceiling: definition_ceiling(instructions),
            spent: 0,
            memory: u64::MAX,
        };
        let applied = Applied {
            flow,
            solution: self,
        };
        let mut finder = Finder::new(&points.vas, &mut points.located);
        let mut noting = Noting {
            notes: Vec::with_capacity(noted as usize),
            other: &mut finder,
        };
        let decoded = match noted {
            0 => super::program(
                &mut meter,
                image,
                flow,
                &applied,
                instructions,
                noting.other,
                &mut bytes,
            ),
            _ => super::program(
                &mut meter,
                image,
                flow,
                &applied,
                instructions,
                &mut noting,
                &mut bytes,
            ),
        };
        let notes = noting.notes;
        let run = decoded.and_then(|mut program| {
            program.changes.clone_from(&self.changes);
            let solved = solve_definitions(
                &program,
                &program.summaries,
                image.image_base().0,
                VisitOrder::ReversePostorder,
                finder.located(),
                &points.asked,
                &mut points.found,
                &mut meter,
            )
            .map_err(Stop::Exhausted)?;
            if points.follow {
                let mut apart = FlowMeter {
                    budget: &mut *meter.budget,
                    ceiling: u64::MAX,
                    spent: 0,
                    memory: u64::MAX,
                };
                let run = follow_loads(
                    &program,
                    &program.summaries,
                    image.image_base().0,
                    &solved,
                    &points.found,
                    &mut points.loads,
                    &mut apart,
                );
                stats.load_work += apart.spent;
                stats.loads += points.loads.len() as u64;
                run.map_err(Stop::Exhausted)?;
            }
            if let Some(listing) = closing {
                let Listing {
                    closing,
                    relocations,
                    wants,
                    mut past,
                } = listing;
                let mut apart = FlowMeter {
                    budget: &mut *meter.budget,
                    ceiling: u64::MAX,
                    spent: 0,
                    memory: u64::MAX,
                };
                let before = apart.budget.parent_mut().used().work;
                let end = |at: usize| {
                    let block = &flow.blocks[at];
                    block.start_rva + u32::from(block.len)
                };
                let read = close::Read {
                    flow,
                    program: &program,
                    notes: &notes,
                    calls: &flow.calls,
                    relocations,
                    base: image.image_base().0,
                    image,
                    solved: &solved,
                    solution: self,
                    ends: &end,
                };
                let asked = |at: usize| {
                    let one = &points.asked[at];
                    let va = points.vas[one.point as usize];
                    let reg = (!one.after).then_some(one.reg);
                    ((va.0 - image.image_base().0) as u32, reg)
                };
                let run = close::close(
                    &read,
                    &points.found,
                    asked,
                    closing,
                    wants,
                    past.as_mut(),
                    &mut apart,
                );
                stats.close_work += apart.budget.parent_mut().used().work - before;
                stats.origins += closing.origins.len() as u64;
                run?;
                left::hide_loads(
                    &program,
                    image.image_base().0,
                    &mut closing.origins,
                    &mut |units| apart.charge(units),
                )?;
            }
            Ok(solved.visits)
        });
        stats.work += meter.spent;
        meter.budget.release_temp(bytes, FaultSite::DataflowTemp);
        stats.instructions += instructions;
        stats.blocks += flow.blocks.len() as u64;
        stats.bytes = stats.bytes.max(bytes);
        match run {
            Ok(visits) => {
                stats.block_visits += visits;
                Ok(Ok(()))
            }
            Err(Stop::Exhausted(exhaustion)) => Ok(Err(exhaustion)),
            Err(Stop::Error(error)) => Err(error),
        }
    }
}
