//! Worklist fixed point over the blocks of one flow, in two phases.
//!
//! Phase 1 runs with no stack position and gives ESP and EBP before every
//! instruction. The positions of the flow, `K(f)`, are the offsets of every
//! memory operand whose base is ESP or EBP, without an index, that phase 1
//! resolves to a frame address, and the positions that pushes write. Beyond
//! [`MAX_KEYS`], the ones of smallest absolute offset stay, ties to the lower
//! offset. Phase 2 runs with those positions. The positions affect only the
//! precision, since an access outside them follows the rules of an unknown
//! position.
//!
//! In each phase the state of each block is kept at its entry. A visit
//! applies the micro-operations of the block to a copy of that state and
//! joins the result into every successor, `havoc` for an exception handler
//! edge. At a loop head, a target of a back edge of the depth-first search
//! from the entry (exception edges included), the join is followed by
//! [`domain::alpha`], an upper closure, so the fixed point is still the least
//! one and the same for every visit order. That holds because every transfer
//! is monotone and depends on the values of the positions only, never on which
//! of them the state lists or on what its base says of a side with every
//! position listed. A successor whose entry changed is queued again. Every
//! change raises an entry strictly in a lattice of height [`state_height`], so
//! a block is visited at most that many times plus one.
//!
//! Each visit also unites the hypotheses of the state after every
//! operation. A state of an earlier visit is below the final one at the same
//! point, so the union over all visits is the union over every point of the
//! fixed point.
//!
//! Work is charged before each visit, each join and each `α`, so a quota stops the
//! iteration before any state is computed past it and no partial state is
//! ever a result. The bytes of the entry states and of the sets are checked
//! against the ceiling of the flow after every change.

use std::cell::RefCell;
use std::cmp::Reverse;
use std::collections::BinaryHeap;

use super::DegradeCause;
use super::defs::FirstDwords;
use super::domain::{
    Arena, EAX, EBP, EBX, ECX, EDI, EDX, ESI, ESP, GPRS, Gpr, HYPOTHESES, Kind, Part, Sets,
    VALUE_HEIGHT, Value,
};
use super::effects::{CallSummary, ClassTables, UNKNOWN_CALL};
use super::hypotheses::{Hypothesis, HypothesisSet};
use super::left::Received;
use super::may::MayWrite;
use super::places;
use super::records;
use super::shown::{self, offset};
use super::state::{Keys, MAX_KEYS, State, search_work};
use super::strays::{self, Strays};
use super::transfer::{
    self, BinOp, Cx, MEMORY_OPERANDS, Mem, NO_REG, Op, Place, Ranks, Segment, Src, apply,
    known_esp, load,
};
use crate::cfg::{CfgBudget, WorkKind, sort_work};
use crate::locate::Exhaustion;
use crate::sorting::sort_held;

/// Work of one transfer step.
pub(crate) const STEP_WORK: u64 = 8;
/// Work of visiting one value in a join or in `α`.
pub(crate) const JOIN_WORK: u64 = 1;
/// Work of ordering one block and one successor.
pub(crate) const ORDER_WORK: u64 = 1;
/// Work of checking one block and one successor for a stack conflict.
pub(crate) const CHECK_WORK: u64 = 1;

/// Strict rises of a block entry state with `keys` positions, which bound
/// its visits. The locations, the escape bit with its hypotheses and the
/// reach mark.
pub fn state_height(keys: usize) -> u32 {
    (GPRS + keys) as u32 * VALUE_HEIGHT + 1 + HYPOTHESES + 1
}

/// The height without positions, the bound of phase 1.
pub const STATE_HEIGHT: u32 = GPRS as u32 * VALUE_HEIGHT + 1 + HYPOTHESES + 1;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Block {
    pub first_op: u32,
    pub ops: u32,
    pub first_succ: u32,
    pub succs: u32,
    /// Bytes that the `ret` ending the block removes beyond the return
    /// address, when the block returns from the function. A finally terminal
    /// returns into its continuation and has none.
    pub return_pop: Option<u16>,
    /// A direct jump at its end goes to other code, which returns to the caller of the function
    /// when ESP is where the call left it.
    pub jumps_out: bool,
    /// It ends with the terminal of a finally body, which returns into the RTL when that runs it.
    pub is_finally_end: bool,
    /// The operation that pushes the frame pointer of the exception frame
    /// that the block opens, when the RTL gives it back to the handlers
    /// under the evidence of `EbpHandler`.
    pub saves_ebp: Option<u32>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Succ {
    pub target: u32,
    /// An exception handler edge, which delivers `havoc`.
    pub exceptional: bool,
}

/// The incoming arguments that the function writes over through an address that it received, when a
/// call of its own gives it the address of one, against [`Hypothesis::NoAlias`]. Each has the RVA of
/// the instruction that writes, in order, and the arguments as [`argument_bit`] has them.
pub(crate) type Changes = Vec<(u32, u32)>;

/// The arguments that `changes` has for the instruction at `site`.
pub(crate) fn changed_at(changes: &[(u32, u32)], site: u32) -> u32 {
    let at = changes.binary_search_by_key(&site, |&(at, _)| at);
    at.map_or(0, |at| changes[at].1)
}

/// The micro-operations and successors of one flow. `sites` holds the RVA of
/// the instruction of each operation, and `first_dwords` says which ones can
/// write the table of an object.
#[derive(Debug, Default)]
pub(crate) struct Program {
    pub blocks: Vec<Block>,
    pub ops: Vec<Op>,
    pub sites: Vec<u32>,
    pub succs: Vec<Succ>,
    pub entry: u32,
    pub summaries: Vec<CallSummary>,
    /// What the routines called may write, by [`CallSummary::may`].
    pub writes: Vec<MayWrite>,
    pub first_dwords: FirstDwords,
    pub changes: Changes,
    /// The register that each call goes by, `NO_REG` for one that goes by no register.
    pub by: Vec<Gpr>,
    /// [`super::CallEffects::tables`].
    pub tables: ClassTables,
}

impl Program {
    pub fn ops(&self, block: &Block) -> &[Op] {
        &self.ops[block.first_op as usize..(block.first_op + block.ops) as usize]
    }

    pub fn sites(&self, block: &Block) -> &[u32] {
        &self.sites[block.first_op as usize..(block.first_op + block.ops) as usize]
    }

    pub fn succs(&self, block: &Block) -> &[Succ] {
        &self.succs[block.first_succ as usize..(block.first_succ + block.succs) as usize]
    }

    /// The state after the operations of `block` from `entry`, uniting into
    /// `seen` the hypotheses of the state at every point, the frame pointer
    /// that its handlers receive, under its hypothesis, and into `noted` what it
    /// does with known addresses and into `given` what its calls receive of them
    /// ([`Fixpoint::given`]). The copy of the entry is paid to `cx` before it runs.
    pub(crate) fn exit_seen(
        &self,
        block: &Block,
        entry: &State,
        cx: &mut Cx<'_>,
        seen: &mut HypothesisSet,
        noted: &mut Noted,
        given: &mut [Pointed],
    ) -> Result<(State, Option<Value>), Exhaustion> {
        let mut state = transfer::start(entry, cx)?;
        *seen = seen.union(state.hypotheses());
        let mut saved = None;
        *noted = Noted::default();
        let changed = cx.changed;
        let mut pushed = Vec::new();
        let mut esp = i32::MIN;
        for (at, (op, &site)) in self.ops(block).iter().zip(self.sites(block)).enumerate() {
            if block.saves_ebp == Some(at as u32) {
                let handler = HypothesisSet::of(Hypothesis::EbpHandler);
                saved = Some(state.reg(EBP).assuming(handler));
                noted.ebp = Some(state.reg(EBP));
            }
            if matches!(op, Op::Ret { .. }) && block.return_pop.is_some() {
                let address = load(&state, Mem::stack(0, 4), site, cx)?;
                noted.elsewhere |= is_elsewhere(address, cx.arena.sets());
                noted.strays.returns(&state, address);
            }
            if let Op::Call { summary } = *op {
                noted.elsewhere |= may_change_the_return(&state);
                let by = self.by.get(summary as usize).copied();
                noted
                    .strays
                    .calls(&state, by.unwrap_or(NO_REG), cx.arena.sets());
            }
            noted.esp_is(state.reg(ESP), &mut esp);
            noted.note(&state, op, at, cx.summaries, cx.arena.sets());
            noted.strays.note(&state, op, cx.arena.sets());
            if noted.over_table.is_none() && self.writes_table(&state, op, cx)? {
                noted.over_table = Some(site);
            }
            if !pushed.is_empty() {
                (cx.pay)(pushed.len() as u64)?;
                overwrite(&state, op, &mut pushed);
            }
            if let Op::Call { summary } = *op {
                if let Some(given) = given.get_mut(summary as usize) {
                    *given = Pointed::of(&state, &pushed);
                }
                pushed.clear();
            }
            pushed.extend(pushed_address(&state, op));
            apply(&mut state, op, site, cx)?;
            *seen = seen.union(if touches_memory(op) {
                state.hypotheses()
            } else {
                regs_hypotheses(&state)
            });
        }
        noted.esp_is(state.reg(ESP), &mut esp);
        noted.changed = cx.changed - changed;
        Ok((state, saved))
    }

    /// Whether `op` writes at a known address inside one of `tables`. The search is paid for before
    /// it runs, and an address out of all of them needs none.
    fn writes_table(&self, state: &State, op: &Op, cx: &mut Cx<'_>) -> Result<bool, Exhaustion> {
        let (Some(&(first, _)), Some(&(_, last))) = (self.tables.first(), self.tables.last())
        else {
            return Ok(false);
        };
        let mut written = None;
        shown::writes(op, |mem, _| {
            let at = strays::fixed(state, mem, cx.arena.sets());
            written = at.map(|at| (at, at.saturating_add(u32::from(mem.size.max(1)))));
        });
        let Some((from, to)) = written.filter(|&(from, to)| from < last && to > first) else {
            return Ok(false);
        };
        (cx.pay)(search_work(self.tables.len()))?;
        let before = self.tables.partition_point(|&(start, _)| start < to);
        Ok(self.tables[..before]
            .last()
            .is_some_and(|&(_, end)| end > from))
    }
}

/// What a block may do that [`super::records`] or [`super::places`] has to look at, one bit each.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct Marks(u8);

impl Marks {
    /// It writes at ESP while ESP is not known.
    pub(super) const BLIND: u8 = 1;
    /// It may write, or a callee may for it, by an address of the frame with more than one place, or
    /// it takes ESP to one. The pushes and the calls by an ESP that is not known do not count.
    pub(super) const ASTRAY: u8 = 2;
    /// It takes ESP up by a known number of bytes while ESP is not known.
    pub(super) const RAISES: u8 = 4;
    /// It reads the address of the block of the thread, which `fs:[18h]` gives.
    pub(super) const THREAD: u8 = 8;

    fn add(&mut self, mark: u8, does: bool) {
        if does {
            self.0 |= mark;
        }
    }
}

/// What a block does with addresses of the frame that rest on no hypothesis, and which blocks the
/// searches of [`super::records`] and [`super::shown`] have to read again.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Noted {
    /// The return that ends it goes elsewhere ([`is_elsewhere`]), or a routine that it calls may
    /// change where that one returns ([`may_change_the_return`]).
    pub elsewhere: bool,
    pub through: Through,
    /// It may leave an address in a variable or get one back from a callee.
    pub source: bool,
    /// It reads `fs:[0]`, but for the push that opens a record.
    pub first: bool,
    /// The operation, from 1, that last pushed what `fs:[0]` has, 0 for none.
    chain: u32,
    marks: Marks,
    /// The operation of the block, from 1, that first writes `fs:[0]` or calls a routine that works
    /// in this frame, 0 for none.
    pub links: u32,
    /// The lowest offset that it writes at, but for the pushes.
    pub low: i32,
    /// The end of the highest position that it pushes in, or that the return address of a call is in.
    pub high: i32,
    /// The highest ESP that is known right before an operation that loses it, `i32::MIN` for none.
    pub lost: i32,
    /// EBP where [`Block::saves_ebp`] says.
    pub ebp: Option<Value>,
    /// The parts of the frame that its calls may change ([`Cx::changed`]).
    pub changed: u32,
    pub strays: Strays,
    /// The RVA of the first instruction that writes in one of [`Program::tables`].
    pub over_table: Option<u32>,
}

impl Default for Noted {
    fn default() -> Self {
        Self {
            elsewhere: false,
            through: Through::default(),
            source: false,
            first: false,
            chain: 0,
            marks: Marks::default(),
            links: 0,
            low: i32::MAX,
            high: i32::MIN,
            lost: i32::MIN,
            ebp: None,
            changed: 0,
            strays: Strays::default(),
            over_table: None,
        }
    }
}

impl Noted {
    /// Notes that ESP is `esp` now. `last` is what it was before, `i32::MIN` where it is not known.
    fn esp_is(&mut self, esp: Value, last: &mut i32) {
        let now = match esp.kind() {
            Kind::Entry { reg: ESP, delta } => delta,
            _ => i32::MIN,
        };
        if now == i32::MIN && !esp.is_bot() {
            self.lost = self.lost.max(*last);
        }
        *last = now;
    }

    /// Notes `op`, the one at `index` of its block, which runs in `state`.
    pub(super) fn note(
        &mut self,
        state: &State,
        op: &Op,
        index: usize,
        summaries: &[CallSummary],
        sets: &Sets,
    ) {
        let mut links = false;
        shown::writes(op, |mem, _| {
            let pushed = matches!(op, Op::Push { .. } | Op::PushAll { .. });
            let base = state.regs.get(usize::from(mem.base)).copied();
            let at = match base.map(Value::kind) {
                Some(Kind::Entry { reg: ESP, delta }) if mem.index == NO_REG => Some(delta),
                _ => None,
            };
            let is_sized = mem.size != 0 || records::repeats(state, op).is_some();
            // A bit that a register names has no size, as its dword may be another one.
            if !pushed && (at.is_none() || !is_sized) {
                let mut regs = [mem.base, mem.index].into_iter();
                let is_loose = regs.any(|reg| {
                    let value = state.regs.get(usize::from(reg));
                    value.is_some_and(|value| value.may_be_frame())
                });
                self.marks.add(Marks::ASTRAY, is_loose);
            }
            if mem.base == ESP && at.is_none() {
                self.marks.add(Marks::BLIND, true);
            } else if let Some(at) = at {
                let at = at.wrapping_add(mem.disp as i32);
                if pushed {
                    self.high = self.high.max(at.wrapping_add(mem.size.into()));
                } else {
                    self.low = self.low.min(at);
                }
            } else {
                // Whatever the address rests on, every argument rests on it too after the write.
                let received = |reg: Gpr| {
                    let value = *state.regs.get(usize::from(reg))?;
                    match value.kind() {
                        Kind::Entry { reg, delta } if reg != ESP => Some((reg, delta)),
                        Kind::Arg { delta, .. } => Some((ESP, delta)),
                        _ => None,
                    }
                };
                let size = if records::repeats(state, op).is_some() {
                    1
                } else {
                    mem.size
                };
                if let Some(((reg, delta), more)) = shown::based(state, mem, received) {
                    self.through.add(reg, delta.wrapping_add(more), size);
                }
                match transfer::place(state, mem, sets).0 {
                    Place::Thread(Some(0)) => links = true,
                    Place::Frame(at) => self.low = self.low.min(at),
                    _ => {}
                }
            }
        });
        match *op {
            Op::Call { summary } => {
                let summary = summaries.get(summary as usize).unwrap_or(&UNKNOWN_CALL);
                links |= summary.caller_frame;
                if let Kind::Entry { reg: ESP, delta } = state.reg(ESP).kind() {
                    self.high = self.high.max(delta);
                }
                let is_loose = !summary.left.is_empty()
                    && match summary.left.base() {
                        Received::Record => false,
                        Received::Register(reg) => is_astray(state.reg(reg)),
                        Received::Argument(_) => true,
                    };
                self.marks.add(Marks::ASTRAY, is_loose);
            }
            Op::Move {
                src: Src::Load(mem),
                ..
            } if mem.segment == Segment::Fs => {
                self.first |= transfer::place(state, mem, sets).0 == Place::Thread(Some(0));
            }
            Op::Push {
                src: Some(Src::Load(mem)),
                ..
            } if mem.segment == Segment::Fs => {
                self.first |= self.chain != 0;
                self.chain = index as u32 + 1;
            }
            _ => {}
        }
        if let Op::Move {
            src: Src::Load(mem),
            ..
        }
        | Op::Binary {
            src: Src::Load(mem),
            ..
        }
        | Op::CondMove {
            src: Src::Load(mem),
            ..
        }
        | Op::Push {
            src: Some(Src::Load(mem)),
            ..
        }
        | Op::XchgMem { mem, .. } = *op
            && mem.segment == Segment::Fs
        {
            let is_block = transfer::place(state, mem, sets).0 == Place::Thread(Some(places::SELF));
            self.marks.add(Marks::THREAD, is_block);
        }
        if links && self.chain == index as u32 {
            self.chain = 0;
        }
        self.source |= shown::is_source(state, op, summaries);
        if op.written() >> ESP & 1 != 0 {
            let by = |value: Value| if is_astray(value) { Marks::ASTRAY } else { 0 };
            let up = if is_astray(state.reg(ESP)) {
                Marks::RAISES
            } else {
                0
            };
            let mark = match *op {
                Op::Push { .. } | Op::PushAll { .. } | Op::Call { .. } => 0,
                // The code takes room for its locals by a number that it computes.
                Op::Binary {
                    op: BinOp::Sub,
                    dst,
                    ..
                }
                | Op::Binary {
                    op: BinOp::Add,
                    dst,
                    src: Src::Imm(_),
                } if dst.part == Part::Full => up,
                Op::Ret { .. } | Op::PopAll { .. } => up,
                Op::Pop { dst, .. } if dst.is_none_or(|dst| dst.reg != ESP) => up,
                Op::Lea {
                    base: ESP,
                    index: NO_REG,
                    ..
                } => up,
                Op::Lea {
                    base,
                    index: NO_REG,
                    ..
                } if usize::from(base) < GPRS => by(state.reg(base)),
                Op::Move {
                    src: Src::Reg(view),
                    ..
                } if view.part == Part::Full => by(state.reg(view.reg)),
                Op::Leave => by(state.reg(EBP)),
                _ => Marks::ASTRAY,
            };
            self.marks.add(mark, true);
        }
        if links && self.links == 0 {
            self.links = index as u32 + 1;
        }
    }

    pub(super) fn has(&self, mark: u8) -> bool {
        self.marks.0 & mark != 0
    }

    /// Whether it reads `fs:[0]` for something other than a record that it opens at once.
    pub(crate) fn takes_first(&self) -> bool {
        self.first || self.chain != 0
    }
}

/// Whether `value` may be an address of the frame, and nothing says which one.
pub(super) fn is_astray(value: Value) -> bool {
    value.may_be_frame() && !matches!(value.kind(), Kind::Entry { reg: ESP, .. })
}

/// Bytes from an address that a word is at, counted from [`WORDS_BEFORE`] words before it.
const WORDS_BEFORE: i64 = 8;

/// The bit of the word at `bytes` from an address, 0 for a word too far from it.
fn word_bit(bytes: i64) -> u32 {
    let word = bytes.div_euclid(4) + WORDS_BEFORE;
    u32::try_from(word).map_or(0, |word| 1u32.checked_shl(word).unwrap_or(0))
}

/// The words that a function writes from each address that it received, by the register that brought
/// it, with ESP for the ones that came in the stack.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct Through([u32; GPRS]);

impl Through {
    fn add(&mut self, reg: Gpr, bytes: i32, size: u8) {
        let from = i64::from(bytes);
        for at in (from.div_euclid(4)..).take_while(|at| 4 * at < from + i64::from(size)) {
            self.0[usize::from(reg)] |= word_bit(4 * at);
        }
    }

    pub(crate) fn union(self, other: Self) -> Self {
        Self(std::array::from_fn(|reg| self.0[reg] | other.0[reg]))
    }
}

/// How far the addresses that a routine receives are from its first argument, in words, one bit each
/// ([`word_bit`]), by the register that brings them, with ESP for the ones in the stack. One that is
/// too far is in none.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub(crate) struct Pointed([u32; GPRS]);

impl Pointed {
    /// What the callee has, by the registers and by the `pushed` positions, each with the address
    /// that is there.
    fn of(state: &State, pushed: &[(i32, i32)]) -> Self {
        let mut given = Self::default();
        let Some(esp) = offset(state.reg(ESP)) else {
            return given;
        };
        for reg in (0..GPRS as Gpr).filter(|&reg| reg != ESP && reg != EBP) {
            given.add(reg, offset(state.reg(reg)), esp);
        }
        for &(_, value) in pushed.iter().filter(|&&(at, _)| at >= esp) {
            given.add(ESP, Some(value), esp);
        }
        given
    }

    fn add(&mut self, reg: Gpr, at: Option<i32>, esp: i32) {
        let bytes = at.map(|at| i64::from(at) - i64::from(esp));
        let bytes = bytes.filter(|bytes| bytes % 4 == 0);
        self.0[usize::from(reg)] |= bytes.map_or(0, word_bit);
    }

    /// The addresses that a routine which writes `through` them would change one of its `arguments`
    /// with, one bit each as [`argument_bit`] has them.
    pub(crate) fn changing(arguments: u32, through: Through) -> Self {
        let bits = |bits: u32| (0..u32::BITS).filter(move |bit| bits & 1 << bit != 0);
        Self(through.0.map(|words| {
            let mut from = 0;
            for word in bits(words) {
                for argument in bits(arguments) {
                    let word = i64::from(word) - WORDS_BEFORE;
                    from |= word_bit(4 * (i64::from(argument) - word));
                }
            }
            from
        }))
    }

    pub(crate) const NONE: Self = Self([0; GPRS]);

    pub(crate) const fn union(self, other: Self) -> Self {
        let mut all = self;
        let mut reg = 0;
        while reg < GPRS {
            all.0[reg] |= other.0[reg];
            reg += 1;
        }
        all
    }

    /// The arguments that a routine which receives these addresses changes when it writes `through`
    /// them, one bit each as [`argument_bit`] has them.
    fn changed(self, through: Through) -> u32 {
        let mut changed = 0;
        for (given, written) in self.0.into_iter().zip(through.0) {
            for word in (0..u32::BITS).filter(|bit| given & 1 << bit != 0) {
                // Both are counted from `WORDS_BEFORE` words before.
                let first = i64::from(word) - 2 * WORDS_BEFORE;
                changed |= if first < 0 {
                    written.checked_shr(-first as u32).unwrap_or(0)
                } else {
                    written.checked_shl(first as u32).unwrap_or(0)
                };
            }
        }
        changed
    }

    /// Whether one of the addresses is one of `changing`.
    pub(crate) fn reaches(self, changing: Self) -> bool {
        let mut both = self.0.iter().zip(changing.0);
        both.any(|(one, other)| one & other != 0)
    }
}

/// The bit of the argument at `at` for a callee whose first one is at `esp`.
pub(crate) fn argument_bit(at: i32, esp: i32) -> u32 {
    let from = i64::from(at) - i64::from(esp);
    if from % 4 == 0 && (0..4 * i64::from(u32::BITS)).contains(&from) {
        1 << (from / 4)
    } else {
        0
    }
}

/// The position of the frame that `op` puts an address of the frame in, by ESP, and that address,
/// when it may be the one of an argument of a call to come.
fn pushed_address(state: &State, op: &Op) -> Option<(i32, i32)> {
    let (mem, src) = match *op {
        Op::Push {
            delta: -4,
            src: Some(Src::Reg(src)),
        } => (Mem::stack(-4, 4), src),
        Op::Store {
            mem,
            src: Src::Reg(src),
        } if mem.size == 4 && mem.base == ESP && mem.index == NO_REG => (mem, src),
        _ => return None,
    };
    let value = offset(state.reg(src.reg))?;
    let at = offset(state.reg(ESP))?.wrapping_add(mem.disp as i32);
    // The first argument is here or below, so one too far from here is too far from it.
    let far = 4 * (i64::from(u32::BITS) - WORDS_BEFORE);
    (i64::from(value) - i64::from(at) < far).then_some((at, value))
}

/// Takes out of `pushed` what `op` may write over.
fn overwrite(state: &State, op: &Op, pushed: &mut Vec<(i32, i32)>) {
    shown::writes(op, |mem, _| {
        let base = state.regs.get(usize::from(mem.base));
        match base.copied().and_then(offset) {
            Some(base) if mem.index == NO_REG && mem.size != 0 => {
                let from = i64::from(base) + i64::from(mem.disp as i32);
                let end = from + i64::from(mem.size);
                pushed.retain(|&(at, _)| end <= at.into() || i64::from(at) + 4 <= from);
            }
            _ => pushed.clear(),
        }
    });
}

/// The [`Changes`] of `program`, whose calls at `own` of its list are to itself. It reads again only
/// the blocks that write one of the arguments whose address those calls give.
pub(super) fn changes(
    code: shown::Code<'_>,
    own: impl Iterator<Item = usize>,
    meter: &mut dyn Meter,
) -> Result<Changes, Exhaustion> {
    let shown::Code {
        program,
        fixpoint,
        sets,
    } = code;
    let given = own.fold(Pointed::default(), |all, call| {
        all.union(fixpoint.given[call])
    });
    if given == Pointed::default() {
        return Ok(Changes::new());
    }
    meter.charge(2 * program.blocks.len() as u64)?;
    let writes = |&at: &usize| given.changed(fixpoint.notes[at].through) != 0;
    let blocks = (0..program.blocks.len()).filter(writes);
    let most = blocks
        .clone()
        .map(|at| program.blocks[at].ops as usize)
        .sum();
    let states = fixpoint.entry.iter().map(State::heap_bytes).sum::<u64>() + sets.bytes();
    meter.hold(states + (most * size_of::<(u32, u32)>()) as u64)?;
    let mut changes = Changes::with_capacity(most);
    for at in blocks {
        let first = program.blocks[at].first_op;
        shown::walk(code, at, meter, |op, site, state, _| {
            let mut one = Noted::default();
            let (index, op) = ((op - first) as usize, &program.ops[op as usize]);
            one.note(state, op, index, &program.summaries, sets);
            let arguments = given.changed(one.through);
            match changes.last_mut() {
                _ if arguments == 0 => {}
                Some(last) if last.0 == site => last.1 |= arguments,
                _ => changes.push((site, arguments)),
            }
            Ok(())
        })?;
    }
    changes.sort_unstable();
    Ok(changes)
}

/// Whether a return that finds `address` may go to a known place that is not
/// the one that the caller gave. What is not known may be that one.
fn is_elsewhere(address: Value, sets: &Sets) -> bool {
    let of_the_caller = Kind::Arg {
        offset: 0,
        delta: 0,
    };
    match address.kind() {
        Kind::Set(set) => sets.atoms(set).iter().any(|&one| is_elsewhere(one, sets)),
        known @ (Kind::Const(_) | Kind::Entry { .. } | Kind::Arg { .. }) => known != of_the_caller,
        _ => false,
    }
}

/// Whether a routine called at `state` receives an address below ESP in a register other than EBP,
/// which is taken for the frame of the caller. That is where
/// the call puts the address of its return, and nothing that the caller gives is there. The register
/// may be one that the routine does not read, which is not looked at.
fn may_change_the_return(state: &State) -> bool {
    let Kind::Entry {
        reg: ESP,
        delta: top,
    } = state.reg(ESP).kind()
    else {
        return false;
    };
    [EAX, ECX, EDX, EBX, ESI, EDI]
        .into_iter()
        .any(|reg| matches!(state.reg(reg).kind(), Kind::Entry { reg: ESP, delta } if delta < top))
}

fn regs_hypotheses(state: &State) -> HypothesisSet {
    state
        .regs
        .iter()
        .fold(state.memory, |set, value| set.union(value.hypotheses()))
}

/// Whether `op` may change a stack position or the escape bit.
fn touches_memory(op: &Op) -> bool {
    !matches!(
        op,
        Op::Move {
            src: transfer::Src::Reg(_) | transfer::Src::Imm(_),
            ..
        } | Op::Unary { .. }
            | Op::Lea { .. }
            | Op::SetCond { .. }
            | Op::Xchg { .. }
            | Op::Cdq
    )
}

/// Order in which the worklist takes the queued blocks. The fixed point does
/// not depend on it.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum VisitOrder {
    /// Reverse postorder of a depth-first search from the entry.
    #[default]
    ReversePostorder,
    /// Postorder, the reverse of the default.
    Postorder,
    /// A pseudorandom priority per block from the seed.
    Shuffled(u64),
}

/// Charges the work of the dataflow before it is done, and checks the bytes
/// of its states.
pub(crate) trait Meter {
    fn charge(&mut self, units: u64) -> Result<(), Exhaustion>;
    /// The most bytes that the states of the iteration may hold.
    fn memory(&self) -> u64 {
        u64::MAX
    }
    /// The bytes that the states of the iteration hold now.
    fn hold(&mut self, _bytes: u64) -> Result<(), Exhaustion> {
        Ok(())
    }
}

/// Charges `units` of the work of a transfer to `meter` and counts them in `work`. Work that
/// costs nothing is not charged.
pub(crate) fn charge(meter: &mut dyn Meter, work: &mut u64, units: u64) -> Result<(), Exhaustion> {
    if units == 0 {
        return Ok(());
    }
    meter.charge(units)?;
    *work += units;
    Ok(())
}

/// Charges `units` of the work of a transfer to `budget` as dataflow work. Work that costs
/// nothing is not charged.
pub(crate) fn charge_budget(budget: &mut CfgBudget<'_>, units: u64) -> Result<(), Exhaustion> {
    if units == 0 {
        return Ok(());
    }
    budget
        .charge_work(units, WorkKind::Dataflow)
        .map_err(|stop| Exhaustion::Cfg(stop.resource()))
}

// Work that the replays for the points charged for the positions, apart from their steps, so
// that the tests add it to the weight of the steps.
#[cfg(test)]
thread_local! {
    pub(crate) static REPLAYED: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// [`charge_budget`] for a replay up to the points that a reader asks for.
pub(crate) fn charge_replay(budget: &mut CfgBudget<'_>, units: u64) -> Result<(), Exhaustion> {
    charge_budget(budget, units)?;
    #[cfg(test)]
    REPLAYED.with(|replayed| replayed.set(replayed.get() + units));
    Ok(())
}

/// A meter that never refuses, for the tests.
#[cfg(test)]
pub(crate) struct Unmetered;

#[cfg(test)]
impl Meter for Unmetered {
    fn charge(&mut self, _units: u64) -> Result<(), Exhaustion> {
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Counts {
    /// Transfer steps, one per operation applied.
    pub steps: u64,
    pub block_visits: u64,
    /// Joins into a successor entry.
    pub joins: u64,
    /// Most visits of one block.
    pub max_block_visits: u32,
    /// Work charged for the visits and the joins.
    pub work: u64,
    /// Part of `work` that the transfers charged for the positions, beyond the weight of
    /// each operation.
    pub positions: u64,
}

/// Measures of the two phases of one fixed point.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct PhaseCounts {
    /// Counts of phase 1, which fixes the positions.
    pub first: Counts,
    /// Distinct positions that phase 1 found, before the ceiling.
    pub found_keys: u32,
    /// Work charged to find them, one replay of each reached block.
    pub key_work: u64,
    pub keys: u32,
    /// Loop heads, where `alpha` applies.
    pub loop_heads: u32,
    /// Sets of phase 2.
    pub sets: u64,
    /// Most bytes that the states and sets of phase 2 held.
    pub peak_bytes: u64,
}

#[derive(Debug)]
pub(crate) struct Fixpoint {
    pub entry: Vec<State>,
    /// ESP after the operations of each block, from its last visit, and no
    /// value (`Value::BOT`) where a return of the block, or one of a routine that
    /// it calls, goes elsewhere ([`StackCheck::returns_elsewhere`]).
    pub exit_esp: Vec<Value>,
    /// What each block does with known addresses.
    pub notes: Vec<Noted>,
    /// For each call, the arguments whose address the callee receives.
    pub given: Vec<Pointed>,
    /// Counts of phase 2.
    pub counts: Counts,
    pub phases: PhaseCounts,
    /// Union of the hypotheses of every point of every reached block.
    pub hypotheses: HypothesisSet,
    pub keys: Vec<i32>,
}

#[cfg(test)]
impl Fixpoint {
    /// The parts of the frame that all the calls may change, once for each call.
    pub(crate) fn changed(&self) -> u32 {
        self.notes.iter().map(|noted| noted.changed).sum()
    }
}

/// Priority of each block in `order`, lower first, and whether it is a loop
/// head. Blocks that the search does not reach keep `u64::MAX`.
pub(super) fn priorities(
    program: &Program,
    order: VisitOrder,
    meter: &mut dyn Meter,
) -> Result<(Vec<u64>, Vec<bool>), Exhaustion> {
    let n = program.blocks.len();
    meter.charge(ORDER_WORK * (n as u64 + program.succs.len() as u64))?;
    let mut seen = vec![false; n];
    let mut active = vec![false; n];
    let mut heads = vec![false; n];
    let mut post = Vec::with_capacity(n);
    let mut stack: Vec<(u32, u32)> = Vec::with_capacity(n);
    let entry = program.entry;
    seen[entry as usize] = true;
    active[entry as usize] = true;
    stack.push((entry, 0));
    while let Some(&(at, next)) = stack.last() {
        let block = &program.blocks[at as usize];
        if next < block.succs {
            let target = program.succs[(block.first_succ + next) as usize].target;
            if let Some(top) = stack.last_mut() {
                top.1 += 1;
            }
            if active[target as usize] {
                heads[target as usize] = true;
            }
            if !seen[target as usize] {
                seen[target as usize] = true;
                active[target as usize] = true;
                stack.push((target, 0));
            }
        } else {
            post.push(at);
            active[at as usize] = false;
            stack.pop();
        }
    }
    let mut priority = vec![u64::MAX; n];
    let mut seed = match order {
        VisitOrder::Shuffled(seed) => seed | 1,
        _ => 1,
    };
    let count = post.len() as u64;
    for (position, &block) in post.iter().enumerate() {
        let position = position as u64;
        priority[block as usize] = match order {
            VisitOrder::ReversePostorder => count - 1 - position,
            VisitOrder::Postorder => position,
            VisitOrder::Shuffled(_) => xorshift(&mut seed) >> 1,
        };
    }
    Ok((priority, heads))
}

pub(crate) fn xorshift(seed: &mut u64) -> u64 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed
}

/// The entry states of one phase.
pub(crate) struct Phase {
    pub entry: Vec<State>,
    pub exit_esp: Vec<Value>,
    /// What each block does with known addresses.
    pub notes: Vec<Noted>,
    /// [`Fixpoint::given`].
    pub given: Vec<Pointed>,
    pub counts: Counts,
    pub hypotheses: HypothesisSet,
    pub peak_bytes: u64,
    /// The bytes that the phase still holds.
    pub bytes: u64,
}

/// Bytes of the states of a phase that `solve` checks, besides the vectors
/// that `solver_bytes` reserves.
fn held(entry_heap: u64, sets: &Sets) -> u64 {
    entry_heap.saturating_add(sets.bytes())
}

/// The least fixed point of `program` with the positions `keys`. `heads`
/// marks the loop heads.
pub(crate) fn iterate(
    program: &Program,
    keys: &Keys,
    priority: &[u64],
    heads: &[bool],
    sets: &mut Sets,
    meter: &mut dyn Meter,
) -> Result<Phase, Exhaustion> {
    let n = program.blocks.len();
    let mut entry = vec![State::UNREACHED; n];
    let mut exit_esp = vec![Value::BOT; n];
    let mut notes = vec![Noted::default(); n];
    let mut given = vec![Pointed::default(); program.summaries.len()];
    let mut visits = vec![0u32; n];
    let mut queued = vec![false; n];
    let mut queue = BinaryHeap::with_capacity(n);
    let mut counts = Counts::default();
    let start = program.entry as usize;
    entry[start] = State::entry();
    queued[start] = true;
    queue.push(Reverse((priority[start], program.entry)));
    let mut hypotheses = HypothesisSet::EMPTY;
    // The ranks of the offsets, charged before they are built and their table held with the
    // states.
    let rank_work = search_work(keys.len());
    charge(meter, &mut counts.work, rank_work)?;
    counts.positions += rank_work;
    let mut ranks = Ranks::of(keys);
    let mut heap = 0u64;
    if let Some(ranks) = &mut ranks
        && ranks.wants_table(keys, meter.memory() / 2)
    {
        let work = Ranks::table_work(keys);
        charge(meter, &mut counts.work, work)?;
        counts.positions += work;
        ranks.build(keys);
        heap += ranks.bytes();
    }
    let mut peak = 0u64;
    while let Some(Reverse((_, at))) = queue.pop() {
        let at = at as usize;
        queued[at] = false;
        let block = &program.blocks[at];
        meter.charge(STEP_WORK * u64::from(block.ops))?;
        counts.work += STEP_WORK * u64::from(block.ops);
        visits[at] += 1;
        counts.block_visits += 1;
        counts.max_block_visits = counts.max_block_visits.max(visits[at]);
        counts.steps += u64::from(block.ops);
        let mut noted = Noted::default();
        let (exit, saved) = {
            let mut pay = |units| {
                charge(&mut *meter, &mut counts.work, units)?;
                counts.positions += units;
                Ok(())
            };
            let mut cx = Cx {
                summaries: &program.summaries,
                writes: &program.writes,
                changed: 0,
                keys,
                changes: &program.changes,
                arena: Arena::Building(sets),
                pay: &mut pay,
                ranks: ranks.as_ref(),
            };
            program.exit_seen(
                block,
                &entry[at],
                &mut cx,
                &mut hypotheses,
                &mut noted,
                &mut given,
            )?
        };
        notes[at] = noted;
        exit_esp[at] = if noted.elsewhere {
            Value::BOT
        } else {
            exit.reg(ESP)
        };
        // The sets that the visit made count even if no successor changes.
        let now = held(heap, sets);
        peak = peak.max(now);
        meter.hold(now)?;
        if let Some(ranks) = &mut ranks {
            let room = meter.memory().saturating_sub(held(heap, sets)) / 2;
            if ranks.wants_table(keys, room) {
                let work = Ranks::table_work(keys);
                charge(meter, &mut counts.work, work)?;
                counts.positions += work;
                ranks.build(keys);
                heap += ranks.bytes();
            }
        }
        for succ in program.succs(block) {
            // The block ends with the instruction that opens the frame, so a
            // handler runs only after the whole block.
            let havoc;
            let incoming = if succ.exceptional {
                havoc = State::havoc(exit.needs_return, saved, keys);
                &havoc
            } else {
                &exit
            };
            let target = succ.target as usize;
            counts.joins += 1;
            let before = entry[target].heap_bytes();
            let changed = {
                let mut arena = Arena::Building(sets);
                let work = &mut counts.work;
                let changed =
                    entry[target].join_paid(incoming, keys, &mut arena, &mut |units| {
                        meter.charge(JOIN_WORK * units)?;
                        *work += JOIN_WORK * units;
                        Ok::<(), Exhaustion>(())
                    })?;
                if changed && heads[target] {
                    let alpha_work = JOIN_WORK * entry[target].alpha_work();
                    meter.charge(alpha_work)?;
                    counts.work += alpha_work;
                    entry[target].abstract_loop(keys);
                }
                changed
            };
            if changed {
                heap = heap - before + entry[target].heap_bytes();
                let now = held(heap, sets);
                peak = peak.max(now);
                meter.hold(now)?;
                if !queued[target] {
                    queued[target] = true;
                    queue.push(Reverse((priority[target], succ.target)));
                }
            }
        }
    }
    Ok(Phase {
        entry,
        exit_esp,
        notes,
        given,
        counts,
        hypotheses,
        peak_bytes: peak,
        bytes: held(heap, sets),
    })
}

/// The positions of a flow from the fixed point of phase 1, at most
/// [`MAX_KEYS`]. Returns them and how many distinct ones it found.
///
/// An access whose address rests on `EbpHandler` names none. A local that
/// only such code uses holds any value before it, so as a position it would
/// make a call that may read the whole frame receive a possible frame
/// address, and the code that opens the exception frame would lose values
/// that do not depend on the hypothesis.
///
/// The list and what its sort needs are held with the states of phase 1, and
/// each read of it is charged before.
fn find_keys(
    program: &Program,
    phase: &Phase,
    sets: &Sets,
    meter: &mut dyn Meter,
) -> Result<(Vec<i32>, u32, u64), Exhaustion> {
    let mut found: Vec<i32> = Vec::new();
    let mut work = 0;
    // The transfers charge it while the list holds its memory.
    let meter = RefCell::new(meter);
    for (at, block) in program.blocks.iter().enumerate() {
        let entry = &phase.entry[at];
        if !entry.reached() {
            continue;
        }
        meter
            .borrow_mut()
            .charge(STEP_WORK * u64::from(block.ops))?;
        work += STEP_WORK * u64::from(block.ops);
        let mut pay = |units| charge(&mut **meter.borrow_mut(), &mut work, units);
        let mut cx = Cx {
            summaries: &program.summaries,
            writes: &program.writes,
            changed: 0,
            keys: &[],
            changes: &program.changes,
            arena: Arena::Reading(sets),
            pay: &mut pay,
            ranks: None,
        };
        let mut state = transfer::start(entry, &mut cx)?;
        for (op, &site) in program.ops(block).iter().zip(program.sites(block)) {
            if found.capacity() - found.len() < MEMORY_OPERANDS {
                // The list before stays while the next one takes its items.
                let next = (2 * found.capacity()).max(64);
                let bytes = (found.capacity() + next) * size_of::<i32>();
                meter
                    .borrow_mut()
                    .hold(phase.bytes.saturating_add(bytes as u64))?;
                found.reserve_exact(next - found.len());
            }
            transfer::memory_operands(op, |mem| {
                if matches!(mem.base, ESP | EBP)
                    && mem.index == NO_REG
                    && mem.segment == Segment::Flat
                    && let (Place::Frame(offset), hypotheses) =
                        transfer::place(&state, mem, cx.arena.sets())
                    && !hypotheses.contains(Hypothesis::EbpHandler)
                {
                    found.push(offset);
                }
            });
            apply(&mut state, op, site, &mut cx)?;
        }
    }
    let meter = meter.into_inner();
    // One comparison for each one drops the repeated ones.
    let sort = found.len() as u64 + sort_work(found.len());
    charge(meter, &mut work, sort)?;
    let bytes = (found.capacity() + found.len() / 2) * size_of::<i32>();
    meter.hold(phase.bytes.saturating_add(bytes as u64))?;
    sort_held(&mut found);
    found.dedup();
    let distinct = found.len() as u32;
    if found.len() > MAX_KEYS {
        charge(meter, &mut work, search_work(found.len()) + MAX_KEYS as u64)?;
        // Those next to 0 are together in the list, and the lower one of two
        // that are as near goes first.
        let mut kept = {
            let zero = found.partition_point(|&key| key < 0);
            zero..zero
        };
        while kept.len() < MAX_KEYS {
            let below = kept.start.checked_sub(1).map(|at| found[at]);
            let above = found.get(kept.end);
            if below.is_some_and(|below| {
                above.is_none_or(|above| below.unsigned_abs() <= above.unsigned_abs())
            }) {
                kept.start -= 1;
            } else {
                kept.end += 1;
            }
        }
        found.truncate(kept.end);
        found.drain(..kept.start);
    }
    found.shrink_to_fit();
    Ok((found, distinct, work))
}

/// The least fixed point of `program` from the entry state, in two phases,
/// with the call effects of the program.
pub(crate) fn solve(
    program: &Program,
    order: VisitOrder,
    meter: &mut dyn Meter,
    sets: &mut Sets,
) -> Result<Fixpoint, Exhaustion> {
    let (priority, heads) = priorities(program, order, meter)?;
    let mut first_sets = Sets::default();
    let first = iterate(program, &[], &priority, &heads, &mut first_sets, meter)?;
    let (keys, found_keys, key_work) = find_keys(program, &first, &first_sets, meter)?;
    let first_counts = first.counts;
    // Without positions the second phase would repeat the first, so its
    // fixed point is the first one.
    let second = if keys.is_empty() && sets.is_empty() {
        *sets = first_sets;
        first
    } else {
        drop(first);
        drop(first_sets);
        iterate(program, &keys, &priority, &heads, sets, meter)?
    };
    let phases = PhaseCounts {
        first: first_counts,
        found_keys,
        key_work,
        keys: keys.len() as u32,
        loop_heads: heads.iter().filter(|&&head| head).count() as u32,
        sets: sets.len() as u64,
        peak_bytes: second.peak_bytes,
    };
    Ok(Fixpoint {
        entry: second.entry,
        exit_esp: second.exit_esp,
        notes: second.notes,
        given: second.given,
        counts: second.counts,
        phases,
        hypotheses: second.hypotheses,
        keys,
    })
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct StackCheck {
    /// Returns whose ESP is known and is not the entry ESP.
    pub unbalanced_returns: u32,
    /// Blocks with a return that finds a known address other than the one that
    /// the function received, or with a call that gives an address below ESP,
    /// and one more when [`super::shown`] follows such an address to a call.
    pub returns_elsewhere: u32,
    /// The function replaces the handler of one of its records, by an address that rests on these
    /// hypotheses.
    pub handler_replaced: Option<HypothesisSet>,
    /// Blocks with two normal predecessors whose final ESP are known and
    /// differ.
    pub conflicting_joins: u32,
    /// Returns whose ESP is not known.
    pub unknown_returns: u32,
    /// Reached blocks whose entry ESP is not known.
    pub unknown_entries: u32,
    pub(crate) strays: Strays,
    /// The lowest RVA of an instruction that writes at a known address inside the table of a class,
    /// when the tables were given ([`super::CallEffects::tables`]).
    pub(crate) over_table: Option<u32>,
}

impl StackCheck {
    pub fn conflict(&self) -> Option<DegradeCause> {
        if self.returns_elsewhere > 0 || self.strays.changes_return() {
            Some(DegradeCause::ReturnsElsewhere)
        } else if self.strays.keeps_return() {
            Some(DegradeCause::ReturnKept)
        } else if self.strays.loses_frame() {
            Some(DegradeCause::FrameLost)
        } else if let Some(hypotheses) = self.handler_replaced {
            Some(DegradeCause::HandlerReplaced(hypotheses))
        } else if self.unbalanced_returns > 0 || self.conflicting_joins > 0 {
            Some(DegradeCause::StackConflict)
        } else {
            None
        }
    }
}

/// Stack conflicts of the final states. They are computed once the fixed
/// point is reached, so no visit order decides them.
pub(crate) fn check_stack(
    program: &Program,
    fixpoint: &Fixpoint,
    meter: &mut dyn Meter,
) -> Result<StackCheck, Exhaustion> {
    let n = program.blocks.len();
    meter.charge(CHECK_WORK * (n as u64 + program.succs.len() as u64))?;
    let mut check = StackCheck::default();
    let mut first: Vec<Option<Kind>> = vec![None; n];
    let mut conflicted = vec![false; n];
    for (at, block) in program.blocks.iter().enumerate() {
        if !fixpoint.entry[at].reached() {
            continue;
        }
        if known_esp(fixpoint.entry[at].reg(ESP)).is_none() {
            check.unknown_entries += 1;
        }
        let noted = &fixpoint.notes[at];
        check.strays = check.strays.union(noted.strays);
        check.over_table = match (check.over_table, noted.over_table) {
            (Some(one), Some(other)) => Some(one.min(other)),
            (one, other) => one.or(other),
        };
        let exit = fixpoint.exit_esp[at];
        if exit == Value::BOT {
            check.returns_elsewhere += 1;
            continue;
        }
        if let Some(pop) = block.return_pop {
            let at_return = Value::new(
                super::domain::add(exit.kind(), Kind::Const((-4 - i32::from(pop)) as u32)),
                exit.hypotheses(),
            );
            match known_esp(at_return) {
                Some(Kind::Entry { reg: ESP, delta: 0 }) => {}
                Some(_) => check.unbalanced_returns += 1,
                None => check.unknown_returns += 1,
            }
        }
        let Some(known) = known_esp(exit) else {
            continue;
        };
        for succ in program.succs(block).iter().filter(|succ| !succ.exceptional) {
            let target = succ.target as usize;
            match first[target] {
                None => first[target] = Some(known),
                Some(other) if other != known && !conflicted[target] => {
                    conflicted[target] = true;
                    check.conflicting_joins += 1;
                }
                Some(_) => {}
            }
        }
    }
    Ok(check)
}

/// Bytes that `solve` and `check_stack` allocate for `blocks` blocks besides
/// the positions and the sets, an upper bound charged before they run. The
/// two phases do not overlap but for the keys.
pub(crate) fn solver_bytes(blocks: u64) -> u64 {
    let per_block = size_of::<State>()
        + size_of::<Value>()
        + size_of::<u32>()
        + size_of::<bool>()
        + size_of::<Reverse<(u64, u32)>>()
        + 2 * size_of::<u64>()
        + 3 * size_of::<bool>()
        + size_of::<Noted>()
        + size_of::<u32>()
        + size_of::<(u32, u32)>()
        + size_of::<Option<Kind>>()
        + size_of::<bool>();
    blocks
        .saturating_mul(per_block as u64)
        .saturating_add((MAX_KEYS * (size_of::<i32>() + size_of::<(u8, Value)>())) as u64)
}

/// Bytes of the state of the fixed point proper, the entry state and the
/// final ESP of each block, which the ceiling of the flow bounds with the
/// positions and the sets.
pub(crate) fn state_bytes(blocks: u64) -> u64 {
    blocks.saturating_mul((size_of::<State>() + size_of::<Value>()) as u64)
}

/// Whether each block is a loop head, as the iteration fixes them.
pub(crate) fn loop_heads(program: &Program) -> Vec<bool> {
    struct Free;
    impl Meter for Free {
        fn charge(&mut self, _units: u64) -> Result<(), Exhaustion> {
            Ok(())
        }
    }
    priorities(program, VisitOrder::ReversePostorder, &mut Free)
        .map(|(_, heads)| heads)
        .unwrap_or_default()
}
