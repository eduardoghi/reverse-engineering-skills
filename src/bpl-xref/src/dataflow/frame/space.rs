//! The space of the stack that the function gave back.
//!
//! When the function moves ESP up to a known place, what is below it is no longer the function's.
//! While ESP is not known a push may then fall there. At each point, everything that the function
//! gave back in that way is below one offset ([`Space::entry`]), which comes down when ESP is
//! known to be lower.
//!
//! Where ESP goes up to an unknown place, and where a callee takes it, nothing here tells what is
//! below it. What an answer says of the stack while ESP is not known rests on this, and
//! [`super::exposure::Exposed::lost`] tells where:
//!
//! 1. What the function pushes, and what a callee or the RTL keeps in the stack, is below every
//!    position that the function still reads, by an address that the dataflow places, before
//!    something is written there again. The one exception is the push that takes the space of a
//!    position before the function uses it.
//! 2. An exception record is below every position that the function reads, or whose address it
//!    gives away, by an address that the dataflow places, while the record is linked. The one
//!    that `ClassCreate` links for a constructor is one of the function.
//! 3. What closes a `try` takes out the newest record of the function that is still linked. The
//!    one whose handler started is not, since the RTL took it out.
//! 4. The function gives away only addresses of positions whose space it has, and who got one does
//!    not use it after the stack goes above the position.
//!
//! # The fixed point
//!
//! A move of ESP raises the offset to a place or lowers it to one, so a block leaves what comes
//! in, between a lowest and a highest offset of its own. A block then takes the greatest of what
//! may come in, and the blocks are settled from the greatest offset down, each one once.

use std::collections::BinaryHeap;

use super::classes::Code;
use super::events::{Event, EventKind, Mover, Spot};
use crate::cfg::sort_work;
use crate::dataflow::solve::Meter;
use crate::dataflow::state::spend;
use crate::dataflow::transfer::thread_variables;
use crate::locate::Exhaustion;

/// Below this offset there is nothing, and below the other there is everything.
const NOTHING: i64 = i64::MIN;
const EVERYTHING: i64 = i64::MAX;

/// What the function gave back before a point.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Given {
    /// Everything given back is below this offset.
    pub below: i64,
    /// By some path ESP is at this offset or above it.
    pub esp: i64,
}

/// What a block does to [`Given::esp`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Moves {
    To(i64),
    By(i64),
}

/// Times that a path may raise [`Given::esp`] at the entry of a block before it is taken to raise it
/// without end, as a loop of `pop` does.
const RAISES: u8 = 8;

#[derive(Debug, Default)]
pub(crate) struct Space {
    /// What is given back at the entry of each block.
    entry: Vec<Given>,
    shared: bool,
}

impl Space {
    /// Charges its work and its bytes to `meter`, with those of the events, before it uses them.
    pub(crate) fn of(code: Code<'_>, meter: &mut dyn Meter) -> Result<Space, Exhaustion> {
        let program = code.program;
        let blocks = program.blocks.len();
        // Each edge brings at most two offsets.
        let ways = 2 * program.succs.len();
        meter.charge((blocks + ways) as u64 + sort_work(ways))?;
        let bytes = blocks
            * (size_of::<[i64; 2]>() + size_of::<Option<i64>>() + size_of::<Given>())
            + blocks * (size_of::<i64>() + size_of::<Moves>() + size_of::<u8>())
            + blocks * (size_of::<u32>() + size_of::<bool>())
            + ways * size_of::<(i64, u32)>();
        meter.hold(code.events.heap_bytes() + bytes as u64)?;
        let esp = lowest(code, meter)?;
        let mut shared = false;
        let mut between = vec![[NOTHING, EVERYTHING]; blocks];
        let mut settled = vec![None; blocks];
        let mut next = BinaryHeap::with_capacity(ways);
        for block in code.reached() {
            let events = code.events.of(block);
            meter.charge(1 + events.len() as u64)?;
            spend(1 + events.len() as u64);
            let mut low = esp[block];
            for event in events {
                let mut next = low;
                for given in &mut between[block] {
                    let after = after(
                        Given {
                            below: *given,
                            esp: low,
                        },
                        event,
                    );
                    (*given, next) = (after.below, after.esp);
                }
                low = next;
                shared |= match event.kind {
                    EventKind::Read { spot, size } => match spot {
                        Spot::Thread(at) => !thread_variables(at, size),
                        Spot::OtherSegment => true,
                        _ => false,
                    },
                    EventKind::Open { .. } => true,
                    _ => false,
                };
            }
            let [low, _] = between[block];
            let succs = program.succs(&program.blocks[block]);
            next.extend(succs.iter().map(|succ| (low, succ.target)));
        }
        while let Some((given, block)) = next.pop() {
            spend(1);
            let block = block as usize;
            if settled[block].is_none() {
                settled[block] = Some(given);
                let out = given.min(between[block][1]);
                let succs = program.succs(&program.blocks[block]);
                next.extend(succs.iter().map(|succ| (out, succ.target)));
            }
        }
        let entry = settled.into_iter().zip(esp);
        Ok(Space {
            entry: entry
                .map(|(given, esp)| Given {
                    below: given.unwrap_or(NOTHING),
                    esp,
                })
                .collect(),
            shared,
        })
    }

    /// What the function gave back at the entry of `block`.
    pub(crate) fn entry(&self, block: usize) -> Given {
        self.entry[block]
    }

    /// Whether a load through an address that nothing places may give one of the frame that did
    /// not leave, one that a record keeps or one that the block of the thread does.
    pub(crate) fn shared(&self) -> bool {
        self.shared
    }

    pub(crate) fn heap_bytes(&self) -> u64 {
        (self.entry.capacity() * size_of::<Given>()) as u64
    }
}

/// The greatest over the paths to each block of the lowest offset where ESP may be there. A callee
/// whose count of arguments is not proven takes none at least.
fn lowest(code: Code<'_>, meter: &mut dyn Meter) -> Result<Vec<i64>, Exhaustion> {
    let program = code.program;
    let mut moves = vec![Moves::By(0); program.blocks.len()];
    let mut esp = vec![NOTHING; program.blocks.len()];
    let mut raises = vec![0; program.blocks.len()];
    for block in code.reached() {
        let events = code.events.of(block);
        meter.charge(1 + events.len() as u64)?;
        spend(1 + events.len() as u64);
        for event in events {
            moves[block] = match (event.kind, moves[block]) {
                (EventKind::Stack { to: Some(to), .. }, _) => Moves::To(to.into()),
                (
                    EventKind::Stack {
                        by: Mover::Step(by) | Mover::Call(by),
                        ..
                    },
                    Moves::To(at),
                ) if at != NOTHING => Moves::To(at.saturating_add(by.into())),
                (
                    EventKind::Stack {
                        by: Mover::Step(by) | Mover::Call(by),
                        ..
                    },
                    Moves::By(sum),
                ) => Moves::By(sum.saturating_add(by.into())),
                (
                    EventKind::Stack {
                        by: Mover::Frame | Mover::Other,
                        ..
                    },
                    _,
                ) => Moves::To(NOTHING),
                (_, moves) => moves,
            };
        }
    }
    let mut queue = Vec::with_capacity(program.blocks.len());
    queue.extend(code.reached().map(|block| block as u32));
    queue.reverse();
    let mut queued = vec![true; program.blocks.len()];
    esp[program.entry as usize] = 0;
    while let Some(block) = queue.pop() {
        let block = block as usize;
        queued[block] = false;
        let out = match (moves[block], esp[block]) {
            (Moves::To(at), _) => at,
            (Moves::By(_), end @ (NOTHING | EVERYTHING)) => end,
            (Moves::By(sum), at) => at.saturating_add(sum),
        };
        let succs = program.succs(&program.blocks[block]);
        meter.charge(1 + succs.len() as u64)?;
        spend(1 + succs.len() as u64);
        // ESP in a handler is where the RTL puts it.
        for succ in succs.iter().filter(|succ| !succ.exceptional) {
            let target = succ.target as usize;
            if out > esp[target] {
                raises[target] += 1;
                esp[target] = if raises[target] > RAISES {
                    EVERYTHING
                } else {
                    out
                };
                if !std::mem::replace(&mut queued[target], true) {
                    queue.push(succ.target);
                }
            }
        }
    }
    Ok(esp)
}

/// What is given back after `event`, where `given` was before it.
pub(crate) fn after(given: Given, event: &Event) -> Given {
    let EventKind::Stack { from, to, by } = event.kind else {
        return given;
    };
    let Given { below, esp } = given;
    let Some(to) = to.map(i64::from) else {
        let esp = match by {
            Mover::Step(_) | Mover::Call(_) if esp == NOTHING || esp == EVERYTHING => esp,
            Mover::Step(by) | Mover::Call(by) => esp.saturating_add(by.into()),
            Mover::Frame | Mover::Other => NOTHING,
        };
        let up = matches!(by, Mover::Step(1..) | Mover::Call(1..));
        let below = if up { below.max(esp) } else { below };
        return Given { below, esp };
    };
    let raised = !matches!(by, Mover::Call(_)) && from.is_none_or(|from| i64::from(from) < to);
    // Whatever is in the stack is not given back.
    let below = if raised { to } else { below.min(to) };
    Given { below, esp: to }
}
