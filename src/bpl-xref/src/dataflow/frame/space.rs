//! The space of the stack that the function gave back.
//!
//! Once ESP is not known, a push writes nobody knows where. It is below every local that the
//! function still has, but not below one whose space the function itself gave back when it moved
//! ESP above it. At each point, everything that the function may have given back is below one
//! offset ([`Space::entry`]), which comes down when ESP is known to be lower. What a callee
//! removes does not count, since the name of an answer that depends on it says so.
//!
//! With an unknown ESP the function gives back everything, but for two forms. The `ret` that
//! goes on after a `finally` removes only the address that the function pushed for it. The pops
//! that take a record out remove at most what is below the end of the highest record. That end
//! is known only for a record that opens with a known ESP. One that opens with an unknown ESP
//! needs none, since its own pushes already were over the position that they would uncover. The
//! same pops may take back a copy of `fs:[0]` that the function kept elsewhere, so this holds
//! only where every read of `fs:[0]` opens a record.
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
use crate::dataflow::transfer::{Op, thread_variables};
use crate::locate::Exhaustion;

/// Below this offset there is nothing, and below the other there is everything.
const NOTHING: i64 = i64::MIN;
const EVERYTHING: i64 = i64::MAX;

#[derive(Debug, Default)]
pub(crate) struct Space {
    /// What is given back at the entry of each block is below this offset.
    entry: Vec<i64>,
    /// Openings of exception records that the flow knows, without the one of a constructor.
    records: u32,
    /// A callee links the record of a constructor.
    constructor: bool,
    /// Reads of the block of the thread, one of them in each opening.
    thread: u32,
    /// The end of the highest record that opens at a known place.
    end: Option<i64>,
    /// What is given back where a record opens at an unknown place, when one does.
    lost: Option<i64>,
}

impl Space {
    /// Charges its work and its bytes to `meter`, with those of the events, before it uses them.
    pub(crate) fn of(code: Code<'_>, meter: &mut dyn Meter) -> Result<Space, Exhaustion> {
        let program = code.program;
        let blocks = program.blocks.len();
        let mut space = Space::default();
        let (mut events, mut moves) = (0, 0);
        for block in code.reached() {
            let here = code.events.of(block);
            events += here.len() as u64;
            meter.charge(1 + here.len() as u64)?;
            spend(1 + here.len() as u64);
            for event in here {
                match event.kind {
                    EventKind::Read { spot, size } => {
                        space.thread += u32::from(match spot {
                            Spot::Thread(at) => !thread_variables(at, size),
                            Spot::OtherSegment => true,
                            _ => false,
                        });
                    }
                    EventKind::Open { frame, at } => {
                        space.records += u32::from(frame.is_some());
                        space.constructor |= frame.is_none();
                        space.end = space.end.max(at.map(|at| i64::from(at) + 12));
                    }
                    EventKind::Stack { .. } => moves += 1,
                    _ => {}
                }
            }
        }
        // Each edge brings at most two offsets, and an event is seen three times, a move of ESP
        // with at most the six that follow it.
        let ways = 2 * program.succs.len();
        meter.charge(3 * (events + 6 * moves) + (blocks + ways) as u64 + sort_work(ways))?;
        let bytes = blocks * (size_of::<[i64; 2]>() + size_of::<Option<i64>>() + size_of::<i64>())
            + ways * size_of::<(i64, u32)>();
        meter.hold(code.events.heap_bytes() + bytes as u64)?;
        let mut between = vec![[NOTHING, EVERYTHING]; blocks];
        let mut settled = vec![None; blocks];
        let mut next = BinaryHeap::with_capacity(ways);
        for block in code.reached() {
            for given in &mut between[block] {
                space.walk(code, block, given, |_, _| {});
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
        drop((next, between));
        space.entry = settled
            .into_iter()
            .map(|given| given.unwrap_or(NOTHING))
            .collect();
        let mut lost = None;
        for block in code.reached() {
            let mut given = space.entry[block];
            space.walk(code, block, &mut given, |event, given| {
                if let EventKind::Open { at: None, .. } = event.kind {
                    lost = lost.max(Some(given));
                }
            });
        }
        space.lost = lost;
        Ok(space)
    }

    /// The offset below which the function may have given space back at the entry of `block`.
    pub(crate) fn entry(&self, block: usize) -> i64 {
        self.entry[block]
    }

    /// Some record opens with an unknown ESP, so what is said of the frame holds only while the
    /// stack stays below the locals. This is the offset below which there may be one.
    pub(crate) fn lost(&self) -> Option<i64> {
        self.lost
    }

    /// Whether a load through an address that nothing places may give one of the frame that did
    /// not leave, one that a record keeps or one that the block of the thread does.
    pub(crate) fn shared(&self) -> bool {
        self.thread != 0 || self.constructor
    }

    /// Whether the function has some exception record, and reads the block of the thread only to
    /// open those that the flow knows. Then no other copy of `fs:[0]` is in the stack.
    pub(crate) fn only_records(&self) -> bool {
        self.records != 0 && self.thread == self.records
    }

    pub(crate) fn heap_bytes(&self) -> u64 {
        (self.entry.capacity() * size_of::<i64>()) as u64
    }

    /// Goes over the events of `block` with what is given back before each of them.
    fn walk(
        &self,
        code: Code<'_>,
        block: usize,
        given: &mut i64,
        mut see: impl FnMut(&Event, i64),
    ) {
        let events = code.events.of(block);
        for (at, event) in events.iter().enumerate() {
            see(event, *given);
            *given = self.after(code, *given, &events[at..]);
        }
    }

    /// What is given back after the first of `events`, where `given` was before it. The others
    /// are the ones that follow it in the block. One unit, and at most six more for a move of ESP.
    pub(crate) fn after(&self, code: Code<'_>, given: i64, events: &[Event]) -> i64 {
        spend(1);
        let EventKind::Stack { from, to, by } = events[0].kind else {
            return given;
        };
        let up = match (from, to, by) {
            (_, _, Mover::Call) => NOTHING,
            (Some(from), Some(to), _) if to <= from => NOTHING,
            (_, Some(to), _) => to.into(),
            (_, None, Mover::Step(up)) if up <= 0 => NOTHING,
            // Only the `ret` of the body of a `finally` goes on in the function.
            (_, None, Mover::Step(_))
                if code.program.ops[events[0].op as usize] == (Op::Ret { pop: 0 }) =>
            {
                NOTHING
            }
            (_, None, Mover::Step(_)) if self.only_records() && closes(events) => {
                self.end.unwrap_or(NOTHING)
            }
            (_, None, _) => EVERYTHING,
        };
        // Whatever is in the stack is not given back.
        given.max(up).min(to.map_or(EVERYTHING, i64::from))
    }
}

/// Whether the first of `events`, the move of a pop, is of one of the three that take a record
/// out.
fn closes(events: &[Event]) -> bool {
    // After the move of the first pop come two events of each of the other two, and the write
    // that takes the record out. A move before the three has more in between.
    let mut next = events[1..].iter().take(6);
    next.any(|event| {
        spend(1);
        matches!(event.kind, EventKind::Close { .. })
    })
}
