//! A question about the frame of a function that nothing else is asked of, for the tests.

use super::cleanup::Managing;
use super::events::Noting;
use super::{Decoded, LocalRead, LocalStats};
use crate::cfg::{CfgBudget, CfgError, FaultSite, Flow, WorkKind};
use crate::dataflow::defs::Applied;
use crate::dataflow::points::{Finder, Located, locate_work};
use crate::dataflow::{FlowMeter, Solution, Stop};
use crate::locate::Exhaustion;
use crate::semantics::notes::Note;
use crate::{PeView, Va};

/// The loads of one query, their addresses sorted and distinct, with the place of each and what
/// the pass found.
#[derive(Default)]
pub(crate) struct LocalBuffers {
    pub(crate) vas: Vec<Va>,
    pub(crate) located: Vec<Located>,
    /// Nothing where no instruction starts.
    pub(crate) found: Vec<Option<LocalRead>>,
}

impl Solution {
    /// Locates the loads of `points` in `flow` and finds what last changed the position of each.
    /// The flow is decoded again into the program that the dataflow solved, with the effects that
    /// the solution applied, charged as a semantic re-decode. The caller has paid for `managing`.
    pub(crate) fn locals_at(
        &self,
        budget: &mut CfgBudget<'_>,
        image: &PeView<'_>,
        flow: &Flow,
        managing: Managing<'_>,
        points: &mut LocalBuffers,
        stats: &mut LocalStats,
    ) -> Result<Result<Option<Exhaustion>, Exhaustion>, CfgError> {
        if flow.key != self.key || flow.blocks.len() != self.states.len() {
            return Err(CfgError::Internal("a solution of another flow"));
        }
        let quota = |stop: crate::cfg::CfgStop| Exhaustion::Cfg(stop.resource());
        let counts = flow.blocks.iter().map(|block| block.instruction_count);
        let instructions: u64 = counts.map(u64::from).sum();
        let count = points.vas.len();
        let work = locate_work(instructions, count)
            .saturating_add(instructions)
            .saturating_add(2 * count as u64);
        if let Err(stop) = budget.charge_work(work, WorkKind::Query) {
            return Ok(Err(quota(stop)));
        }
        let mut own = instructions
            .saturating_mul(size_of::<Note>() as u64)
            .saturating_add((count * size_of::<(u32, LocalRead)>()) as u64)
            .saturating_add(crate::dataflow::program_bytes(flow, instructions));
        if let Err(stop) = budget.reserve_temp(own) {
            return Ok(Err(quota(stop)));
        }
        let mut meter = FlowMeter {
            budget,
            ceiling: u64::MAX,
            spent: 0,
            memory: u64::MAX,
        };
        let applied = Applied {
            flow,
            solution: self,
        };
        let mut finder = Finder::new(&points.vas, &mut points.located);
        let mut noting = Noting {
            notes: Vec::with_capacity(instructions as usize),
            other: &mut finder,
        };
        let decoded = crate::dataflow::program(
            &mut meter,
            image,
            flow,
            &applied,
            instructions,
            &mut noting,
            &mut own,
        );
        let notes = noting.notes;
        let run = decoded.and_then(|program| {
            let mut asked = Vec::with_capacity(count);
            asked.extend(points.located.iter().filter_map(|located| match *located {
                Located::Start { block, op, .. } => {
                    Some(program.blocks[block as usize].first_op + op)
                }
                _ => None,
            }));
            let mut found = vec![LocalRead::Unreached; asked.len()];
            let decoded = Decoded {
                flow,
                program: &program,
                notes: &notes,
                managing,
                base: image.image_base().0,
            };
            let part = self
                .locals_in(meter.budget, &decoded, &asked, &mut found, &mut 0, stats)
                .map_err(Stop::Error)?
                .map_err(Stop::Exhausted)?;
            let starts = points.located.iter().zip(&mut points.found);
            let starts = starts.filter(|(located, _)| matches!(located, Located::Start { .. }));
            for ((_, out), found) in starts.zip(found) {
                *out = Some(found);
            }
            Ok(part)
        });
        drop(notes);
        budget.release_temp(own, FaultSite::DataflowTemp);
        stats.instructions += instructions;
        stats.blocks += flow.blocks.len() as u64;
        match run {
            Ok(part) => Ok(Ok(part)),
            Err(Stop::Exhausted(exhaustion)) => Ok(Err(exhaustion)),
            Err(Stop::Error(error)) => Err(error),
        }
    }
}
