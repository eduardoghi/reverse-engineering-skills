//! What a caller has to give so that a write through it changes what a load of the frame finds.
//!
//! The dataflow keeps an incoming argument past a write through a pointer that the function
//! received, under [`Hypothesis::NoAlias`]. The code of a caller denies that for one answer when the
//! pointer is the address of the argument that the answer comes from. So each load that rests on
//! the hypothesis is followed backwards, by the copies that lead to it, and the writes on the way
//! say which addresses change it. A value that was in an argument before it was in another place of
//! the frame is followed there too.
//!
//! It says what the shown code does to the place, and nothing of a way through a handler or of a
//! callee that gives back what it received.
//!
//! # Cost
//!
//! Nothing for a function that writes through no address that it received near an argument, nor for a
//! list without such a load. Any other one has its blocks replayed once, and each load visits each
//! block once for each place and register that its value was in.

use super::close::{Closing, Origin, Read, of_frame};
use super::{Definitions, Effect, Id, PLACES, whole};
use crate::cfg::search_work;
use crate::dataflow::domain::{Arena, ESP, GPRS, Gpr};
use crate::dataflow::hypotheses::{Hypothesis, HypothesisSet};
use crate::dataflow::solve::{Meter, Noted, Pointed, STEP_WORK, Through, argument_bit};
use crate::dataflow::transfer::{self, Cx, Op, Place, Src};
use crate::dataflow::{FlowMeter, Stop, shown};

/// Where a dword of the function is.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Cell {
    Register(Gpr),
    Frame(i32),
}

/// What one operation does to the dwords.
#[derive(Clone, Copy, Debug)]
struct Done {
    /// Where what it leaves in each register was before it, `None` for a value that it makes.
    from: [Option<Cell>; GPRS],
    /// The offset and the size of what it writes in the frame, with the register that it writes
    /// whole.
    write: Option<(i32, u8, Option<Gpr>)>,
    through: Through,
}

/// The buffers, kept from one function to the next.
#[derive(Debug, Default)]
pub(super) struct Followed {
    /// What the operations do, of the reached blocks in order.
    done: Vec<Done>,
    /// The part of each block there.
    parts: Vec<(u32, u32)>,
    /// The blocks that go on to each one, with the first of them for each block.
    before: Vec<u32>,
    first: Vec<u32>,
    /// The places at the end of a block that a load came to, in order, and those still to follow.
    seen: Vec<(u32, Cell)>,
    pending: Vec<(u32, Cell)>,
}

impl Read<'_> {
    /// Notes in `closing` what changes each load of its list that supposes that nothing does.
    pub(super) fn find_changers(
        &self,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        closing.changers.clear();
        if Pointed::changing(u32::MAX, self.solution.through) == Pointed::default() {
            return Ok(());
        }
        meter.charge(closing.origins.len() as u64)?;
        let mut followed = std::mem::take(&mut closing.followed);
        let mut is_read = false;
        let mut run = Ok(());
        for at in 0..closing.origins.len() {
            let (site, origin) = closing.origins[at];
            let rests = |values: HypothesisSet| values.contains(Hypothesis::NoAlias);
            let supposes = match origin {
                Origin::Held { entry, .. } => rests(entry.values),
                Origin::Stored { value, .. } => {
                    rests(value.values) && value.from != Definitions::Unknown
                }
                _ => false,
            };
            if !supposes {
                continue;
            }
            let found = self.changes_of(closing.id(at), &mut is_read, &mut followed, meter);
            run = found.and_then(|changers| {
                if changers == Pointed::default() {
                    return Ok(());
                }
                let budget = meter.budget.parent_mut();
                Ok(budget.push(&mut closing.changers, (site, changers))?)
            });
            if run.is_err() {
                break;
            }
        }
        closing.followed = followed;
        run
    }

    /// The addresses for the load that the definition `id` is.
    fn changes_of(
        &self,
        id: Id,
        is_read: &mut bool,
        followed: &mut Followed,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Pointed, Stop> {
        if !*is_read {
            self.read_steps(followed, meter)?;
            *is_read = true;
        }
        let op = (id / PLACES) as usize - 2 - self.program.blocks.len();
        let block = self.block_of(op, meter)?;
        let mut changers = Pointed::default();
        followed.seen.clear();
        followed.pending.clear();
        let place = op as u32 + 1 - self.program.blocks[block].first_op;
        let mut next = Some((block as u32, place, Cell::Register((id % PLACES) as Gpr)));
        while let Some((block, end, cell)) = next {
            let (first, last) = followed.parts[block as usize];
            let end = last.min(first.saturating_add(end));
            let done = &followed.done[first as usize..end as usize];
            meter.charge(done.len() as u64)?;
            let start = done.iter().rev().try_fold(cell, |cell, done| {
                let (cell, changed) = done.before(cell);
                changers = changers.union(changed);
                cell
            });
            if let Some(cell) = start {
                let from = followed.first[block as usize] as usize;
                let to = followed.first[block as usize + 1] as usize;
                for at in from..to {
                    let one = (followed.before[at], cell);
                    let budget = meter.budget.parent_mut();
                    budget.work(search_work(followed.seen.len()) + 1)?;
                    if let Err(place) = followed.seen.binary_search(&one) {
                        budget.work((followed.seen.len() - place) as u64)?;
                        budget.push(&mut followed.seen, one)?;
                        followed.seen[place..].rotate_right(1);
                        budget.push(&mut followed.pending, one)?;
                    }
                }
            }
            let pending = followed.pending.pop();
            next = pending.map(|(block, cell)| (block, u32::MAX, cell));
        }
        Ok(changers)
    }

    /// Reads what the operations do and which blocks go on to each one.
    fn read_steps(&self, out: &mut Followed, meter: &mut FlowMeter<'_, '_>) -> Result<(), Stop> {
        let program = self.program;
        let (blocks, edges) = (program.blocks.len(), program.succs.len());
        out.done.clear();
        out.parts.clear();
        out.before.clear();
        out.first.clear();
        let budget = meter.budget.parent_mut();
        budget.work((2 * (blocks + edges)) as u64)?;
        budget.allocate(&mut out.done, program.ops.len())?;
        budget.allocate(&mut out.parts, blocks)?;
        budget.allocate(&mut out.first, blocks + 2)?;
        budget.allocate(&mut out.before, edges)?;
        out.first.resize(blocks + 2, 0);
        out.before.resize(edges, 0);
        // A handler starts with the registers and the places that it does not know.
        let goes_on = |at: usize| {
            let succs = program.succs(&program.blocks[at]).iter();
            succs.filter(|succ| !succ.exceptional)
        };
        for at in 0..blocks {
            for succ in goes_on(at) {
                out.first[succ.target as usize + 2] += 1;
            }
        }
        for at in 2..out.first.len() {
            out.first[at] += out.first[at - 1];
        }
        for at in 0..blocks {
            for succ in goes_on(at) {
                let place = &mut out.first[succ.target as usize + 1];
                out.before[*place as usize] = at as u32;
                *place += 1;
            }
        }
        for (at, block) in program.blocks.iter().enumerate() {
            let first = out.done.len() as u32;
            let entry = &self.solution.states[at];
            if entry.reached() {
                meter.charge(STEP_WORK * u64::from(block.ops))?;
                self.done(at, &mut out.done, meter)?;
            }
            out.parts.push((first, out.done.len() as u32));
        }
        Ok(())
    }

    fn done(
        &self,
        at: usize,
        out: &mut Vec<Done>,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        let (program, solution) = (self.program, self.solution);
        let mut pay = |units| meter.charge(units);
        let mut cx = Cx {
            summaries: &program.summaries,
            writes: &program.writes,
            changed: 0,
            keys: &solution.keys,
            changes: &solution.changes,
            arena: Arena::Reading(&solution.sets),
            pay: &mut pay,
            ranks: None,
        };
        let block = &program.blocks[at];
        let mut state = transfer::start(&solution.states[at], &mut cx)?;
        let ops = program.ops(block).iter().zip(program.sites(block));
        for (index, (op, &site)) in ops.enumerate() {
            let place = |mem| match transfer::place(&state, mem, &solution.sets).0 {
                Place::Frame(at) => Some(at),
                _ => None,
            };
            let mut effect = Effect::NONE;
            effect.step(op, PLACES, &program.summaries);
            let mut from = effect.regs.map(|held| {
                let copied = held.id < PLACES;
                copied.then_some(Cell::Register(held.id as Gpr))
            });
            let loaded = match *op {
                Op::Move { dst, .. } if whole(dst) => of_frame(op).map(|mem| (dst.reg, mem)),
                Op::Pop {
                    dst: Some(dst),
                    delta: 4,
                    ..
                } if whole(dst) => Some((dst.reg, transfer::Mem::stack(0, 4))),
                _ => None,
            };
            if let Some((reg, mem)) = loaded {
                from[usize::from(reg)] = place(mem).map(Cell::Frame);
            }
            let mut write = None;
            shown::writes(op, |mem, src| {
                let reg = match src {
                    Some(Src::Reg(view)) if whole(view) => Some(view.reg),
                    _ => None,
                };
                write = place(mem).map(|at| (at, mem.size, reg));
            });
            let mut noted = Noted::default();
            noted.note(&state, op, index, &program.summaries, &solution.sets);
            out.push(Done {
                from,
                write,
                through: noted.through,
            });
            transfer::apply(&mut state, op, site, &mut cx)?;
        }
        Ok(())
    }
}

impl Done {
    /// Where what is in `cell` after the operation was before it, and the addresses that change it
    /// here.
    fn before(&self, cell: Cell) -> (Option<Cell>, Pointed) {
        let at = match cell {
            Cell::Register(ESP) => return (None, Pointed::default()),
            Cell::Register(reg) => return (self.from[usize::from(reg)], Pointed::default()),
            Cell::Frame(at) => at,
        };
        match self.write {
            Some((to, 4, from)) if to == at => (from.map(Cell::Register), Pointed::default()),
            Some((to, size, _)) if overlaps(to, size, at) => (None, Pointed::default()),
            _ => {
                let argument = argument_bit(at, 4);
                (Some(cell), Pointed::changing(argument, self.through))
            }
        }
    }
}

/// Whether `size` bytes at `to`, or an unknown number of them, may write the dword at `at`.
fn overlaps(to: i32, size: u8, at: i32) -> bool {
    let from = i64::from(to) - i64::from(at);
    size == 0 || (from < 4 && from + i64::from(size) > 0)
}
