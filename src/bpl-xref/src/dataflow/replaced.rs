//! The registers of the caller that a body gives back with another value.
//!
//! A register that the returns of a body do not give back for certain is not known, and what a
//! caller supposes of it may still hold. It is replaced only when nothing that goes into what each
//! reached return has in it can bring the value of the entry:
//!
//! - a number, a stack argument, the entry value of another register or its own plus a constant
//!   do not;
//! - what the body loads from memory out of its frame does not when no instruction may have put
//!   the entry value of the register there. The arguments are out of it too, since a pointer of
//!   the caller reaches them. The load itself does not count when it runs once, since an `xchg`
//!   with memory reads before it writes. The caller may have left the value there before the call,
//!   and that is not seen;
//! - a value that the domain does not follow does not when the block that returns calculates it
//!   from values that do not and from no flag;
//! - none of them does when the body may choose it by the old value, as in `cmp ebx, 5` before a
//!   `cmovne` or a `jne`, or in `mov [ebx*4+table], 1` before a load. The flags that count are the
//!   ones of the whole body, since another branch may lead to the one that chooses. A `jne`
//!   between loads from places that the body does not write chooses the place and not what is
//!   there, so it does not count, as in the search of the RTL for a dynamic method.
//!
//! The last two need a body that calls nothing, since a routine called may have saved the register
//! or give it back.
//!
//! The rest may bring it, such as the result of a call, a value of the frame that is not known,
//! one that an instruction may have left as it was and one that another block calculates. So may
//! a value that holds only under a hypothesis, since a supposition denies no other. And so may a
//! body that gives the register back on some of its paths, since nobody tells which one a call
//! takes, a handler of an exception, which is one of those paths, and a body with an instruction
//! that the decoder does not describe whole, of which nothing is told.

use super::domain::{
    Arena, EAX, EBP, EBX, EDI, ESI, ESP, Gpr, Kind, OriginKind, Part, SET_ATOMS, Sets, Value,
};
use super::hypotheses::HypothesisSet;
use super::solve::{Block, JOIN_WORK, STEP_WORK, charge_budget};
use super::state::State;
use super::transfer::{self, Also, BinOp, Cx, Mem, Op, Place, Src, View};
use super::{CallSummary, CfgBudget, Exhaustion, FaultSite, Program};
use crate::cfg::search_work;

/// The registers that a routine gives back by the convention.
pub(super) const KEPT: [Gpr; 4] = [EBX, ESI, EDI, EBP];

/// Every register of [`KEPT`].
const ALL: u8 = 0b1111;

/// Work of looking at the values that one instruction reads or writes, up to a set of each of the
/// eight registers.
const LOOK_WORK: u64 = JOIN_WORK * 8 * SET_ATOMS as u64;

/// The loads out of the frame that the returns have in a register.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
enum Loads {
    #[default]
    None,
    /// Only the one of this instruction.
    One(u32),
    Many,
}

/// What the returns seen so far have in the registers of [`KEPT`], by bit `n` for `KEPT[n]`.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Replaced {
    /// Some return may have the value of the entry.
    open: u8,
    /// Some return has a value that the domain does not follow whole.
    unfollowed: u8,
    /// Some return has a value that is not a load.
    others: u8,
    loads: [Loads; 4],
}

impl Replaced {
    /// Reads `value`, which a return has in `KEPT[at]`.
    pub(super) fn see(
        &mut self,
        budget: &mut CfgBudget<'_>,
        at: usize,
        value: Value,
        sets: &Sets,
    ) -> Result<(), Exhaustion> {
        if self.open >> at & 1 != 0 {
            return Ok(());
        }
        match value.kind() {
            _ if !value.hypotheses().is_empty() => self.open |= 1 << at,
            _ if is_unfollowed(value) => {
                self.unfollowed |= 1 << at;
                self.others |= 1 << at;
            }
            Kind::Set(id) => {
                charge_budget(budget, JOIN_WORK * SET_ATOMS as u64)?;
                for atom in sets.atoms(id) {
                    self.see_atom(at, atom.kind());
                }
            }
            kind => self.see_atom(at, kind),
        }
        Ok(())
    }

    fn see_atom(&mut self, at: usize, kind: Kind) {
        match kind {
            Kind::Entry { reg, delta: 0 } if reg == KEPT[at] => self.open |= 1 << at,
            Kind::Const(_) | Kind::Entry { .. } | Kind::Arg { .. } => self.others |= 1 << at,
            Kind::Origin {
                site,
                kind: OriginKind::Load,
                frame: false,
            } => {
                self.loads[at] = match self.loads[at] {
                    Loads::None => Loads::One(site),
                    Loads::One(other) if other == site => Loads::One(site),
                    _ => Loads::Many,
                };
            }
            _ => self.open |= 1 << at,
        }
    }

    /// The registers replaced, all of them for a body without a reached return. `states` are the
    /// ones at the start of the blocks of `program`. Every block is read again when some register
    /// has not the value of the entry at any return, and each one is paid for before.
    pub(super) fn finish(
        mut self,
        budget: &mut CfgBudget<'_>,
        program: &Program,
        states: &[State],
        keys: &[i32],
        sets: &Sets,
        summaries: &[CallSummary],
    ) -> Result<u8, Exhaustion> {
        if !summaries.is_empty() {
            // a routine called may have saved the register, or have what the domain does not follow
            self.open |= self.unfollowed;
            for (at, loads) in self.loads.iter().enumerate() {
                self.open |= u8::from(*loads != Loads::None) << at;
            }
        }
        if self.open == ALL {
            return Ok(0);
        }
        // The loads that write too, where that does not come back to them.
        let mut once = [None; 4];
        for (at, (once, loads)) in once.iter_mut().zip(self.loads).enumerate() {
            if let Loads::One(site) = loads
                && self.open >> at & 1 == 0
                && !writes_again(budget, program, site)?
            {
                *once = Some(site);
            }
        }
        let mut choice = Choice::default();
        // What is saved out of the frame, in all and by the loads of `once`.
        let (mut saved, mut swapped) = (0, [0; 4]);
        for (at, block) in program.blocks.iter().enumerate() {
            if !states[at].reached() {
                continue;
            }
            charge_budget(budget, (STEP_WORK + LOOK_WORK) * u64::from(block.ops))?;
            let mut pay = |units| charge_budget(budget, units);
            let mut cx = Cx {
                summaries,
                writes: &[],
                changed: 0,
                keys,
                changes: &program.changes,
                arena: Arena::Reading(sets),
                pay: &mut pay,
                ranks: None,
            };
            let succs = program.succs(block);
            let last = program.ops(block).len().wrapping_sub(1);
            let mut state = transfer::start(&states[at], &mut cx)?;
            let mut brought: [u8; 8] =
                std::array::from_fn(|reg| brings(state.reg(reg as Gpr), UNTOLD, sets));
            // an instruction of this block has to tell
            choice.told = false;
            for (n, (op, &site)) in program
                .ops(block)
                .iter()
                .zip(program.sites(block))
                .enumerate()
            {
                if stored(op).is_some_and(|mem| !is_own(&state, mem, sets)) {
                    let saves = saves(&state, op, sets);
                    choice.stores = true;
                    saved |= saves;
                    for (swapped, once) in swapped.iter_mut().zip(once) {
                        *swapped |= if once == Some(site) { 0 } else { saves };
                    }
                }
                choice.read(&state, op, &brought, sets, n == last && succs.len() > 1);
                let from = inputs(&state, op, &brought, sets);
                transfer::apply(&mut state, op, site, &mut cx)?;
                let written = match op {
                    Op::Call { .. } => u8::MAX,
                    _ => op.written(),
                };
                for reg in (0..8).filter(|reg| written >> reg & 1 != 0) {
                    let old = brought[usize::from(reg)];
                    let from = if keeps_some(op, reg) {
                        from | old
                    } else {
                        from
                    };
                    brought[usize::from(reg)] = if reads_flag(op) {
                        ANY
                    } else {
                        brings(state.reg(reg), from, sets)
                    };
                }
            }
            (cx.pay)(LOOK_WORK * succs.len() as u64)?;
            for succ in succs {
                let entry = &states[succ.target as usize];
                for (reg, brought) in brought.iter().enumerate() {
                    if is_unfollowed(entry.reg(reg as Gpr)) {
                        choice.lost |= brought;
                    }
                }
            }
            if block.return_pop.is_none() {
                continue;
            }
            for (which, reg) in KEPT.into_iter().enumerate() {
                if is_unfollowed(state.reg(reg)) {
                    let from = resolve(brought[usize::from(reg)], ANY);
                    self.open |= (from >> which & 1) << which;
                    if from & LOADED != 0 {
                        self.loads[which] = Loads::Many;
                    }
                }
            }
        }
        let tested = choice.tested(!summaries.is_empty(), saved);
        for (at, loads) in self.loads.iter().enumerate() {
            let waits = match loads {
                Loads::None => 0,
                Loads::One(_) => swapped[at],
                Loads::Many => saved,
            };
            let counts = choice.moves
                || choice.branches && self.others >> at & 1 != 0
                || choice.stores && *loads != Loads::None;
            self.open |= (waits | if counts { tested } else { 0 }) & 1 << at;
        }
        Ok(!self.open & ALL)
    }
}

/// What the body may choose by, from the registers of [`KEPT`] at the entry.
#[derive(Clone, Copy, Debug, Default)]
struct Choice {
    /// What the values that some flag may tell of bring, and the ones in an address, since the
    /// place of a store may tell of the register to a load that follows.
    flags: u8,
    /// What the values that the domain stops following between two blocks bring.
    lost: u8,
    /// Some instruction that writes a value reads a flag.
    moves: bool,
    /// Some block has two ways out.
    branches: bool,
    /// Some instruction may write memory out of the frame.
    stores: bool,
    /// An instruction of the block wrote the flags since the last call.
    told: bool,
    /// Some flag read may come from a call or from another block.
    inherits: bool,
}

impl Choice {
    /// Reads `op` before it runs, with `brought` for each register. `branches` when it ends a block
    /// with two ways out.
    fn read(&mut self, state: &State, op: &Op, brought: &[u8; 8], sets: &Sets, branches: bool) {
        self.branches |= branches;
        if branches || reads_flag(op) {
            self.moves |= !branches;
            self.inherits |= !self.told;
        }
        self.flags |= address(op, brought);
        self.told = match *op {
            Op::Call { .. } => false,
            // The same register twice gives a zero.
            Op::Binary {
                op: BinOp::Xor | BinOp::Sub,
                dst,
                src: Src::Reg(src),
            } if dst == src => true,
            // The result is only the place of the stack.
            Op::Binary { dst, .. } if dst.reg == ESP => true,
            Op::Binary { .. }
            | Op::Unary { .. }
            | Op::Shift { .. }
            | Op::Generic { .. }
            | Op::Pop {
                dst: None,
                store: None,
                ..
            } => {
                self.flags |= inputs(state, op, brought, sets);
                true
            }
            _ => self.told,
        };
    }

    /// The registers whose entry value a flag may tell of. `saved` are the ones that the body may
    /// have put in memory, and `calls` when it calls a routine, which may
    /// leave any flag and put any register in memory.
    fn tested(&self, calls: bool, saved: u8) -> u8 {
        let flags = resolve(self.flags, self.lost);
        if calls && (self.inherits || flags & LOADED != 0) {
            return ANY;
        }
        if flags & LOADED != 0 {
            flags | saved
        } else {
            flags
        }
    }
}

/// `from` with `untold` in the place of what it does not tell.
fn resolve(from: u8, untold: u8) -> u8 {
    if from & UNTOLD != 0 {
        from | untold
    } else {
        from
    }
}

/// Whether the domain does not follow `value`.
fn is_unfollowed(value: Value) -> bool {
    matches!(value.kind(), Kind::Bits { .. } | Kind::Top | Kind::TopF)
}

/// What the registers in the addresses where `op` loads and stores bring.
fn address(op: &Op, brought: &[u8; 8]) -> u8 {
    let of = |reg: u8| brought.get(usize::from(reg)).copied().unwrap_or(0);
    let by = |mem: Mem| of(mem.base) | of(mem.index);
    stored(op).map_or(0, by) | loaded(op).map_or(0, by)
}

/// Where `op` loads from.
fn loaded(op: &Op) -> Option<Mem> {
    match *op {
        Op::Move { src, .. }
        | Op::Extend { src, .. }
        | Op::Binary { src, .. }
        | Op::CondMove { src, .. }
        | Op::Shift { count: src, .. }
        | Op::Push { src: Some(src), .. } => match src {
            Src::Load(mem) => Some(mem),
            _ => None,
        },
        Op::XchgMem { mem, .. } => Some(mem),
        Op::Generic { load, .. } => load,
        _ => None,
    }
}

/// The bit of what is loaded from memory out of the frame, after the ones of [`KEPT`].
const LOADED: u8 = 1 << 4;
/// The bit of what another block gives, when the domain does not follow it.
const UNTOLD: u8 = 1 << 5;
/// What may bring any of them.
const ANY: u8 = ALL | LOADED;

/// The registers of [`KEPT`] whose entry value `value` may bring, and [`LOADED`]. `from` is what
/// went into it, for a value that the domain does not follow.
fn brings(value: Value, from: u8, sets: &Sets) -> u8 {
    let one = |kind: Kind| match kind {
        Kind::Const(_) | Kind::Arg { .. } => 0,
        Kind::Entry { reg, .. } => KEPT
            .iter()
            .position(|&kept| kept == reg)
            .map_or(0, |at| 1 << at),
        Kind::Origin {
            kind: OriginKind::Load,
            frame: false,
            ..
        } => LOADED,
        Kind::Bits { .. } | Kind::Top | Kind::TopF => from,
        _ => ANY,
    };
    match value.kind() {
        _ if !value.hypotheses().is_empty() => ANY,
        Kind::Set(id) => sets
            .atoms(id)
            .iter()
            .fold(0, |all, atom| all | one(atom.kind())),
        kind => one(kind),
    }
}

/// What the values that `op` reads bring, with `brought` for each register before it.
fn inputs(state: &State, op: &Op, brought: &[u8; 8], sets: &Sets) -> u8 {
    let of = |reg: u8| brought.get(usize::from(reg)).copied().unwrap_or(0);
    let memory = |mem| match transfer::place(state, mem, sets) {
        (Place::Other, HypothesisSet::EMPTY) => LOADED,
        _ => ANY,
    };
    let source = |src| match src {
        Src::Reg(view) => of(view.reg),
        Src::Imm(_) => 0,
        Src::Load(mem) => memory(mem),
        Src::Unknown => ANY,
    };
    match *op {
        Op::Move { src, .. } | Op::Extend { src, .. } => source(src),
        Op::Binary { dst, src, .. } => of(dst.reg) | source(src),
        Op::Shift { dst, count, .. } => of(dst.reg) | source(count),
        Op::Unary { dst, .. } => of(dst.reg),
        Op::Lea { base, index, .. } => of(base) | of(index),
        Op::Cdq => of(EAX),
        Op::Xchg { a, b } => of(a.reg) | of(b.reg),
        Op::XchgMem { mem, .. } => memory(mem),
        Op::Generic {
            untracked: false,
            incomplete: false,
            reads,
            load,
            ..
        } => (0..8)
            .filter(|reg| reads >> reg & 1 != 0)
            .fold(load.map_or(0, memory), |all, reg| all | of(reg)),
        _ => ANY,
    }
}

/// Whether what `op` writes depends on a flag, which may have a bit of any of the registers.
fn reads_flag(op: &Op) -> bool {
    matches!(
        op,
        Op::CondMove { .. }
            | Op::SetCond { .. }
            | Op::Generic {
                also: Also::ReadsFlag,
                ..
            }
    )
}

/// Whether `op` may leave in `reg`, which it writes, a part of what was there or all of it.
fn keeps_some(op: &Op, reg: Gpr) -> bool {
    let part = |view: View| view.part != Part::Full;
    match *op {
        Op::Move { dst, .. } | Op::Extend { dst, .. } => part(dst),
        Op::XchgMem { reg, .. } => part(reg),
        Op::Generic {
            partial,
            conditional,
            ..
        } => (partial | conditional) >> reg & 1 != 0,
        _ => false,
    }
}

/// Where `op` writes in memory, by the registers before it. A call has no part here, since no load
/// waits in a body with one.
fn stored(op: &Op) -> Option<Mem> {
    match *op {
        Op::Store { mem, .. } | Op::XchgMem { mem, .. } => Some(mem),
        Op::Generic { store, .. } => store,
        // The processor adds to ESP before it computes the address.
        Op::Pop { store, delta, .. } => store.map(|mem| {
            let moved = if mem.base == ESP { delta as u32 } else { 0 };
            let disp = mem.disp.wrapping_add(moved);
            Mem { disp, ..mem }
        }),
        Op::Push { delta, .. } | Op::PushAll { delta } => {
            Some(Mem::stack(delta, delta.unsigned_abs() as u8))
        }
        _ => None,
    }
}

/// Whether `mem` is a known place of the frame of the body, which gives back what it has by itself
/// and that no other address reaches unless the analysis says so. The return address and the
/// arguments are of the caller.
fn is_own(state: &State, mem: Mem, sets: &Sets) -> bool {
    let end = i32::from(mem.size);
    matches!(transfer::place(state, mem, sets), (Place::Frame(at), HypothesisSet::EMPTY)
        if end != 0 && at.saturating_add(end) <= 0)
}

/// The registers of [`KEPT`] whose entry value `op` may put in memory. The accesses of the body are
/// all described, or it proves nothing (`abi::body`).
fn saves(state: &State, op: &Op, sets: &Sets) -> u8 {
    let of = |reg: Gpr| brings(state.reg(reg), ANY, sets) & ALL;
    match *op {
        Op::Store { src, .. } | Op::Push { src: Some(src), .. } => match src {
            Src::Reg(view) => of(view.reg),
            Src::Imm(_) => 0,
            _ => ALL,
        },
        Op::XchgMem { reg, .. } => of(reg.reg),
        Op::Generic {
            store: Some(mem),
            reads,
            untracked: false,
            also: Also::Nothing | Also::Fills | Also::Steps(_) | Also::MayStore,
            load,
            ..
        } if load.is_none_or(|load| load == mem) => (0..8)
            .filter(|reg| reads >> reg & 1 != 0)
            .fold(0, |saved, reg| saved | of(reg)),
        _ => ALL,
    }
}

/// Whether the instruction at `site` writes in memory and some path comes back to it. The marks and
/// each block are paid for before.
fn writes_again(
    budget: &mut CfgBudget<'_>,
    program: &Program,
    site: u32,
) -> Result<bool, Exhaustion> {
    charge_budget(budget, 2 * search_work(program.sites.len()))?;
    let op = program.sites.partition_point(|&other| other < site);
    if program.ops.get(op).and_then(stored).is_none() {
        return Ok(false);
    }
    let after = |block: &Block| block.first_op as usize <= op;
    let at = program.blocks.partition_point(after) - 1;
    let count = program.blocks.len();
    let bytes = (count * (size_of::<bool>() + size_of::<u32>())) as u64;
    charge_budget(budget, count as u64)?;
    budget
        .reserve_temp(bytes)
        .map_err(|stop| Exhaustion::Cfg(stop.resource()))?;
    let mut seen = vec![false; count];
    let mut pending: Vec<u32> = Vec::with_capacity(count);
    pending.push(at as u32);
    let mut run = || {
        while let Some(from) = pending.pop() {
            let succs = program.succs(&program.blocks[from as usize]);
            charge_budget(budget, JOIN_WORK * (1 + succs.len() as u64))?;
            for succ in succs {
                if !std::mem::replace(&mut seen[succ.target as usize], true) {
                    pending.push(succ.target);
                }
            }
        }
        Ok(())
    };
    let run = run();
    let again = seen[at];
    drop((seen, pending));
    budget.release_temp(bytes, FaultSite::DataflowTemp);
    run.map(|()| again)
}
