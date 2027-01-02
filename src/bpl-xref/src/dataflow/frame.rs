//! Which operation could last change a stack position before a load reads it.
//!
//! A pass of its own over the program that the dataflow solved. The dataflow forgets a position
//! once an address of the frame may have reached other code. This pass keeps what it can still
//! say of the position, and names what that rests on. It gives no value and no address, and
//! nothing that it finds goes back to the dataflow.
//!
//! [`events`] reads the program once and leaves the list of what each operation does to the
//! frame. The rest of the pass works on that list and on the operations, and asks nothing more
//! of the values. [`space`] says what the function gave back of its stack, [`classes`] which
//! registers may hold an address of the frame that did not leave, [`cleanup`] which variables the
//! function clears before it returns, and [`exposure`] which positions the addresses that left may
//! reach.
//!
//! # What every answer supposes
//!
//! Three things may hold an address of the frame that the function did not put there: a register
//! or an argument that it receives, EBP too, memory out of the frame, and a position of the
//! frame that it has not written since it took the space, or whose space it does not have. Such
//! an address reaches the frame only when it comes from one that the function gave away in this
//! activation. The other case is an old address, which another activation or a callee left behind
//! and which happens to fall in the same place. The address of a record of the function, which it
//! reads back from `fs:[0]` for the link of the next record, is followed only by the RTL, and only
//! whole. No answer lists this.

#[cfg(test)]
mod alone;
pub(super) mod classes;
pub(crate) mod cleanup;
pub(super) mod events;
pub(super) mod exposure;
pub(super) mod solve;
pub(super) mod space;

use classes::Code;
use cleanup::{Cleanup, Managing};
use exposure::Pass;
use solve::Frame;
use space::Space;

use super::solve::Meter;
use super::{FlowMeter, Solution};
use crate::cfg::{CfgBudget, CfgError, FaultSite, Flow};
use crate::locate::Exhaustion;
use crate::semantics::notes::Note;

#[cfg(test)]
pub(crate) use alone::LocalBuffers;
pub(crate) use solve::{Few, Leaf, Local, LocalSite, StoredFrom};

/// Work units of the ceiling of the pass per instruction, and once per flow. It bounds one flow
/// only, apart from the ceiling of the dataflow and from that of the definitions.
pub(crate) const LOCAL_WORK_PER_INSTRUCTION: u64 = 4096;
pub(crate) const LOCAL_WORK_PER_FLOW: u64 = 1 << 16;

/// Ceiling of the work of the pass over a flow with `instructions` instructions.
pub(crate) fn local_ceiling(instructions: u64) -> u64 {
    instructions
        .saturating_mul(LOCAL_WORK_PER_INSTRUCTION)
        .saturating_add(LOCAL_WORK_PER_FLOW)
}

#[cfg(test)]
thread_local! {
    /// A lower ceiling that tests give every flow.
    pub(crate) static PRETENDED_LOCAL_CEILING: std::cell::Cell<u64> =
        const { std::cell::Cell::new(u64::MAX) };
    /// Times that a quota stopped the pass after it had some of the answers.
    pub(crate) static PARTS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// What the queries of positions of a session did.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct LocalStats {
    /// Functions asked, and those that a quota stopped in some part.
    pub functions: u64,
    pub refused: u64,
    /// Functions whose solution the flow cache could not keep, analysed again.
    pub analysed_again: u64,
    pub instructions: u64,
    pub blocks: u64,
    /// Batches of positions solved, the positions and their loads.
    pub batches: u64,
    pub positions: u64,
    pub loads: u64,
    /// Work charged to the ceilings of the pass.
    pub work: u64,
    /// Most temporary bytes that a pass reserved.
    pub bytes: u64,
    /// Times that it ran for a list.
    pub runs: u64,
    /// Loads of a list whose value the dataflow says what instruction gave, and those where the
    /// pass says that another one did. The latter would be a defect of one of the two.
    pub named: u64,
    pub disagree: u64,
}

/// What a load of a query finds.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum LocalRead {
    /// The dataflow reaches the instruction, which reads no four bytes at a known position.
    Unplaced,
    /// The dataflow does not reach the instruction.
    Unreached,
    /// The function writes a segment register, so nothing is known of its frame.
    Segments,
    Found(Local),
    Stopped(Exhaustion),
}

/// Charges a flow and reserves what the pass holds at once.
struct Reserving<'m, 'b, 'p> {
    meter: FlowMeter<'m, 'p>,
    reserved: &'b mut u64,
}

impl Meter for Reserving<'_, '_, '_> {
    fn charge(&mut self, units: u64) -> Result<(), Exhaustion> {
        self.meter.charge(units)
    }

    fn hold(&mut self, bytes: u64) -> Result<(), Exhaustion> {
        let more = bytes.saturating_sub(*self.reserved);
        if more != 0 {
            let reserved = self.meter.budget.reserve_temp(more);
            reserved.map_err(|stop| Exhaustion::Cfg(stop.resource()))?;
            *self.reserved += more;
        }
        Ok(())
    }
}

/// The program of a flow that who asks decoded again, as [`Solution::locals_in`] takes it.
pub(super) struct Decoded<'a> {
    pub flow: &'a Flow,
    pub program: &'a super::Program,
    /// The note of each operation of the program, which [`events::Noting`] takes in the same decoding.
    pub notes: &'a [Note],
    /// The calls of the flow that clear or change managed values.
    pub managing: Managing<'a>,
    /// Address of the image.
    pub base: u64,
}

impl Solution {
    /// Finds what last changed the position that each of the sorted operations `asked` reads,
    /// and leaves it at the same place of `found`.
    ///
    /// The caller has decoded the flow with the effects that this solution applied, and has
    /// already paid for all that it passes (the decoding, the notes, one unit for each and its
    /// bytes, the calls of `managing`, `asked` and `found`). This charges the session for the pass
    /// alone, as dataflow work, and reserves what the pass holds until it returns. It decodes
    /// nothing.
    ///
    /// `spent` is the work of the pass over this flow so far, zero at the first question. All the
    /// questions about a flow share the ceiling of [`local_ceiling`]. When a quota stops the pass
    /// before it has any answer, that is the error and `found` says nothing. When it stops part of
    /// the answers, it is what this gives, and each of those has it, as [`LocalRead::Stopped`] or
    /// as its leaves. Nothing given means that every answer is whole.
    pub(super) fn locals_in(
        &self,
        budget: &mut CfgBudget<'_>,
        decoded: &Decoded<'_>,
        asked: &[u32],
        found: &mut [LocalRead],
        spent: &mut u64,
        stats: &mut LocalStats,
    ) -> Result<Result<Option<Exhaustion>, Exhaustion>, CfgError> {
        let ops = decoded.program.ops.len();
        if decoded.flow.key != self.key
            || decoded.program.blocks.len() != self.states.len()
            || decoded.notes.len() != ops
            || asked.len() != found.len()
        {
            return Err(CfgError::Internal("a program of another solution"));
        }
        let ceiling = local_ceiling(ops as u64);
        #[cfg(test)]
        let ceiling = ceiling.min(PRETENDED_LOCAL_CEILING.get());
        let mut reserved = 0;
        let mut meter = Reserving {
            meter: FlowMeter {
                budget: &mut *budget,
                ceiling,
                spent: *spent,
                memory: u64::MAX,
            },
            reserved: &mut reserved,
        };
        let run = self.locals_of(decoded, asked, found, stats, &mut meter);
        #[cfg(test)]
        PARTS.set(PARTS.get() + u64::from(matches!(run, Ok(Some(_)))));
        stats.work += meter.meter.spent - *spent;
        *spent = meter.meter.spent;
        stats.bytes = stats.bytes.max(reserved);
        budget.release_temp(reserved, FaultSite::DataflowTemp);
        Ok(run)
    }

    fn locals_of(
        &self,
        decoded: &Decoded<'_>,
        asked: &[u32],
        found: &mut [LocalRead],
        stats: &mut LocalStats,
        meter: &mut dyn Meter,
    ) -> Result<Option<Exhaustion>, Exhaustion> {
        let &Decoded {
            flow,
            program,
            notes,
            managing,
            base,
        } = decoded;
        meter.charge((program.blocks.len() + asked.len()) as u64)?;
        let mut block = 0;
        for (&op, found) in asked.iter().zip(&mut *found) {
            while program.blocks[block].first_op + program.blocks[block].ops <= op {
                block += 1;
            }
            *found = match self.states[block].reached() {
                true => LocalRead::Unplaced,
                false => LocalRead::Unreached,
            };
        }
        let solved = events::Solved::of(self);
        let (frames, calls) = (&flow.exception_frames, managing.calls);
        let events = events::read(program, solved, notes, frames, calls, meter)?;
        if events.segments_change() {
            for found in found.iter_mut().filter(|one| **one == LocalRead::Unplaced) {
                *found = LocalRead::Segments;
            }
            return Ok(None);
        }
        let code = Code {
            program,
            solved,
            notes,
            events: &events,
            shown: &self.shown,
        };
        let space = Space::of(code, meter)?;
        let classes = classes::classes(code, &space, meter)?;
        let held = events.heap_bytes() + space.heap_bytes() + classes.heap_bytes();
        let cleanup = Cleanup::of(code, frames, managing.types, held, meter)?;
        let pass = Pass::new(code, &space, &classes, &cleanup, meter)?;
        let frame = Frame::new(code, &space, &pass, base, meter)?;
        let (locals, stopped, counts) = solve::locals(&frame, asked, meter)?;
        stats.batches += counts.batches;
        stats.positions += counts.positions;
        stats.loads += counts.loads;
        for (found, local) in found.iter_mut().zip(locals) {
            match local {
                Some(Ok(local)) => *found = LocalRead::Found(local),
                Some(Err(exhaustion)) => *found = LocalRead::Stopped(exhaustion),
                None => {}
            }
        }
        Ok(stopped)
    }
}
