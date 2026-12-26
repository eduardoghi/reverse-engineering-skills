//! Which positions the addresses that left the function may reach.
//!
//! An address leaves when the function writes it to the memory, puts it in a register that is
//! not general or gives it to a callee. From there on, whoever has it may write a position that
//! it reaches ([`Exposed`]). Forming an address or keeping it in a general register exposes
//! nothing.
//!
//! An exact address reaches from its offset up to the saved EBP. It reaches everything above it
//! when the frame has no saved EBP or the address is above that, and the whole frame when it is
//! the frame pointer itself, which nested routines receive, or when a record that the flow knows
//! keeps an address of the frame in the reach. An address that nothing places reaches the whole
//! frame.
//!
//! Nobody knows whether a record that opens with an unknown ESP is in the reach of an address
//! that left. It is below the address as long as the function did not give the space of that
//! address back ([`super::space`]), and exposes the whole frame otherwise.
//!
//! # The fixed point
//!
//! What each block adds does not depend on what comes in. So the least fixed point is one,
//! whatever the order of the visits, and a block is visited at most once more than its bits.

use super::classes::{Class, Classes, Code, Step};
use super::events::{Event, EventKind, Received, Source, Spot, Way};
use super::space::Space;
use crate::cfg::{search_work, sort_work};
use crate::dataflow::domain::GPRS;
use crate::dataflow::hypotheses::HypothesisSet;
use crate::dataflow::solve::Meter;
use crate::dataflow::state::spend;
use crate::locate::Exhaustion;

/// Most positions of one [`Pass::expose`], one bit each.
pub(crate) const BATCH: usize = u64::BITS as usize;

/// What the addresses that left before a point may reach there. The positions are bits, in the
/// order in which they were asked.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct Exposed {
    pub positions: u64,
    /// Positions out of the reach of some exact address that left, which holds only while a
    /// block of the memory grows up from its address and stops at the saved EBP.
    pub spared: u64,
    /// Hypotheses of the addresses that left, and of what says that the others are none.
    pub hypotheses: HypothesisSet,
    /// The whole frame, the positions that nobody asked too.
    pub all: bool,
}

impl Exposed {
    pub(crate) fn whole(&mut self) {
        self.all = true;
        self.positions = u64::MAX;
    }

    fn assume(&mut self, hypotheses: HypothesisSet) {
        self.hypotheses = self.hypotheses.union(hypotheses);
    }

    pub(crate) fn join(&self, other: &Exposed) -> Exposed {
        Exposed {
            positions: self.positions | other.positions,
            spared: self.spared | other.spared,
            hypotheses: self.hypotheses.union(other.hypotheses),
            all: self.all || other.all,
        }
    }
}

/// What an exit gives away, by the classes of what it comes from.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Left {
    /// This offset, with the exact one in EBP.
    At(i32, Option<i32>),
    Anywhere,
}

fn left(
    way: Way,
    source: Source,
    value: Received,
    regs: &[Class; GPRS],
    loaded: Class,
) -> Option<Left> {
    let used = regs.iter().enumerate();
    let used = used.filter(|&(reg, _)| source.regs & 1 << reg != 0);
    let mut class = used.map(|(_, &class)| class).max().unwrap_or_default();
    if source.load {
        class = class.max(loaded);
    }
    if source.own {
        class = Class::Own;
    }
    // A callee does not use what the function did not put there for it.
    let kept = class == Class::Leftover && matches!(way, Way::Callee(_));
    match value {
        Received::NotFrame => None,
        _ if kept => None,
        Received::Exact { offset, frame } => Some(Left::At(offset, frame)),
        Received::Anywhere => (class != Class::Foreign).then_some(Left::Anywhere),
    }
}

/// What the exposure needs to know of the whole function.
pub(crate) struct Pass<'a> {
    code: Code<'a>,
    space: &'a Space,
    classes: &'a Classes,
    /// Where the records with a known place keep an address of the frame, sorted.
    links: Vec<i32>,
    /// Where the entry block first saves the EBP that the function received, if the function
    /// writes nothing else over it. Every path has it there.
    saved: Option<i32>,
    /// The lowest exact address that leaves. Only for a function with a lost record. One that
    /// nothing places exposes the whole frame by itself.
    lowest: Option<i64>,
}

impl<'a> Pass<'a> {
    /// Charges its work and its bytes to `meter`, with those of the events, the space and the
    /// classes, before it uses them.
    pub(crate) fn new(
        code: Code<'a>,
        space: &'a Space,
        classes: &'a Classes,
        meter: &mut dyn Meter,
    ) -> Result<Self, Exhaustion> {
        let mut pass = Pass {
            code,
            space,
            classes,
            links: Vec::new(),
            saved: None,
            lowest: None,
        };
        let (mut known, mut events) = (0, 0);
        for block in code.reached() {
            let here = code.events.of(block);
            events += here.len() as u64;
            meter.charge(here.len() as u64)?;
            spend(here.len() as u64);
            for event in here {
                match event.kind {
                    EventKind::Open { at: Some(_), .. } => known += 1,
                    EventKind::Write {
                        spot: Spot::At(offset),
                        saves_frame: true,
                        ..
                    } if block == code.program.entry as usize
                        && pass.saved.is_none()
                        && event.hypotheses.is_empty() =>
                    {
                        pass.saved = Some(offset);
                    }
                    _ => {}
                }
            }
        }
        meter.charge(events + 2 * known as u64 + sort_work(2 * known))?;
        meter.hold(pass.held() + (2 * known * size_of::<i32>()) as u64)?;
        pass.links.reserve_exact(2 * known);
        for event in code.reached().flat_map(|block| code.events.of(block)) {
            spend(1);
            match event.kind {
                // The link, and the EBP that the record keeps above the handler.
                EventKind::Open { at: Some(at), .. } => {
                    pass.links.extend([at, at.wrapping_add(8)]);
                }
                EventKind::Write {
                    spot,
                    size,
                    saves_frame: false,
                    ..
                } if pass.saved.is_some_and(|saved| over(spot, size, saved)) => pass.saved = None,
                _ => {}
            }
        }
        pass.links.sort_unstable();
        if space.lost().is_some() {
            meter.charge(classes.size().work)?;
            let mut lowest = None::<i64>;
            for block in code.reached() {
                classes.walk(code, block, |step| {
                    for event in step.events {
                        if let Some(Left::At(offset, _)) = exit(event, step) {
                            let at = i64::from(offset);
                            lowest = Some(lowest.map_or(at, |lowest| lowest.min(at)));
                        }
                    }
                });
            }
            pass.lowest = lowest;
        }
        Ok(pass)
    }

    fn held(&self) -> u64 {
        self.code.events.heap_bytes()
            + self.space.heap_bytes()
            + self.classes.heap_bytes()
            + (self.links.capacity() * size_of::<i32>()) as u64
    }

    /// The offsets that the address at `offset` reaches, `None` for the whole frame.
    fn reach(&self, offset: i32, frame: Option<i32>) -> Option<std::ops::Range<i64>> {
        if frame == Some(offset) {
            return None;
        }
        let from = i64::from(offset);
        let end = match frame {
            Some(frame) if self.saved == Some(frame) && offset < frame => i64::from(frame),
            _ => i64::MAX,
        };
        let first = self.links.partition_point(|&link| {
            spend(1);
            i64::from(link) + 4 <= from
        });
        let link = self.links.get(first);
        if link.is_some_and(|&link| i64::from(link) < end) {
            return None;
        }
        Some(from..end)
    }

    /// Adds what the events of `step` give away to `exposed`, for the sorted `positions`, and
    /// moves `given`, the offset below which the function gave space back.
    fn follow(
        &self,
        exposed: &mut Exposed,
        given: &mut i64,
        positions: &[i32],
        step: &Step<'_, Class>,
    ) {
        for (at, event) in step.events.iter().enumerate() {
            match event.kind {
                // The class of what it reads is that of the place.
                EventKind::Read {
                    spot: Spot::At(_) | Spot::Either(..),
                    ..
                } if self.classes.shared() => exposed.assume(event.hypotheses),
                EventKind::Exit { value, .. } => {
                    if value == Received::NotFrame {
                        exposed.assume(event.hypotheses);
                    }
                    let reach = match exit(event, step) {
                        None => continue,
                        Some(Left::Anywhere) => None,
                        Some(Left::At(offset, frame)) => self.reach(offset, frame),
                    };
                    let Some(reach) = reach else {
                        exposed.whole();
                        continue;
                    };
                    let below = |bound: i64| {
                        let count = positions.partition_point(|&position| {
                            spend(1);
                            i64::from(position) < bound
                        });
                        first_bits(count)
                    };
                    // The four bytes of a position may start below the address.
                    let reached = below(reach.end) & !below(reach.start - 3);
                    exposed.positions |= reached;
                    exposed.spared |= !reached;
                    exposed.assume(event.hypotheses);
                }
                EventKind::Handover
                | EventKind::Call {
                    caller_frame: true, ..
                } => exposed.whole(),
                EventKind::Open { at: None, .. }
                    if self.lowest.is_some_and(|lowest| lowest < *given) =>
                {
                    exposed.whole();
                }
                // The place of a record rests on nothing but the pushes that open it.
                EventKind::Stack { .. } => {
                    exposed.assume(event.hypotheses);
                    *given = self.space.after(self.code, *given, &step.rest[at..]);
                }
                _ => {}
            }
        }
    }

    /// What is exposed at the entry of each block, for at most [`BATCH`] sorted `positions`.
    /// Charges its work and its bytes to `meter` before it uses them.
    pub(crate) fn expose(
        &self,
        positions: &[i32],
        meter: &mut dyn Meter,
    ) -> Result<Exposure, Exhaustion> {
        assert!(positions.len() <= BATCH);
        debug_assert!(positions.is_sorted());
        let program = self.code.program;
        let blocks = program.blocks.len();
        let size = self.classes.size();
        let search = search_work(self.links.len()) + 2 * search_work(positions.len());
        // [`Space::after`] costs at most seven units.
        meter.charge(size.work + size.exits * search + 7 * size.moves)?;
        let bytes = blocks * (2 * size_of::<Exposed>() + size_of::<bool>() + size_of::<u32>());
        meter.hold(self.held() + bytes as u64)?;
        // What each block adds.
        let mut added = vec![Exposed::default(); blocks];
        let mut queue = Vec::with_capacity(blocks);
        let mut queued = vec![false; blocks];
        for block in self.code.reached() {
            let mut given = self.space.entry(block);
            self.classes.walk(self.code, block, |step| {
                self.follow(&mut added[block], &mut given, positions, step);
            });
            queue.push(block as u32);
            queued[block] = true;
        }
        let mut entry = vec![Exposed::default(); blocks];
        while let Some(block) = queue.pop() {
            let block = block as usize;
            queued[block] = false;
            let succs = program.succs(&program.blocks[block]);
            meter.charge(1 + succs.len() as u64)?;
            spend(1 + succs.len() as u64);
            let exit = entry[block].join(&added[block]);
            for succ in succs {
                let mut exit = exit;
                if succ.exceptional {
                    // The RTL and the protected code did anything before it.
                    exit.whole();
                }
                let target = succ.target as usize;
                let joined = entry[target].join(&exit);
                if joined != entry[target] {
                    entry[target] = joined;
                    if !queued[target] {
                        queued[target] = true;
                        queue.push(target as u32);
                    }
                }
            }
        }
        Ok(Exposure { entry })
    }

    /// Goes over the operations of `block` with what is exposed after each of them, from what
    /// `exposure` has at its entry, and with the offset below which the function gave space back.
    pub(crate) fn walk(
        &self,
        exposure: &Exposure,
        block: usize,
        positions: &[i32],
        mut see: impl FnMut(&Step<'_, Class>, &Exposed, i64),
    ) {
        let mut exposed = exposure.entry[block];
        let mut given = self.space.entry(block);
        self.classes.walk(self.code, block, |step| {
            self.follow(&mut exposed, &mut given, positions, step);
            see(step, &exposed, given);
        });
    }
}

fn exit(event: &Event, step: &Step<'_, Class>) -> Option<Left> {
    match event.kind {
        EventKind::Exit { way, source, value } => {
            left(way, source, value, &step.before, step.loaded)
        }
        _ => None,
    }
}

fn first_bits(count: usize) -> u64 {
    match count {
        BATCH => u64::MAX,
        _ => (1 << count) - 1,
    }
}

/// Whether `size` bytes at `spot` are over the dword at `offset`.
fn over(spot: Spot, size: u8, offset: i32) -> bool {
    super::classes::offsets(spot).any(|at| {
        let from = i64::from(offset) - i64::from(at);
        from > -4 && from < i64::from(size)
    })
}

/// What is exposed at the entry of each block.
#[derive(Debug)]
pub(crate) struct Exposure {
    pub entry: Vec<Exposed>,
}
