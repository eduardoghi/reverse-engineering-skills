//! Which positions the addresses that left the function may reach.
//!
//! An address leaves when the function writes it to the memory, puts it in a register that is
//! not general or gives it to a callee. From there on, whoever has it may write a position that
//! it reaches ([`Exposed`]). Forming an address or keeping it in a general register exposes
//! nothing.
//!
//! An exact address reaches from its offset up to the saved EBP. It reaches everything above it
//! when the frame has no saved EBP or the address is above that. It reaches the whole frame when
//! EBP holds it at some point, since nested routines receive that, or when a record that opens
//! at a known place keeps an address of the frame in the reach. An address that nothing places
//! reaches the whole frame.
//!
//! The saved EBP is where the entry block first saves it, and ends nothing when the function
//! writes something else over it. That no block that left goes past that place, not even after
//! the function gave its space back, is a part of what the answers with a spared position rest on
//! ([`Exposed::spared`]). So is that no other address is one that a nested routine receives, and the
//! hypotheses of what EBP holds are not listed for that.
//!
//! An address below a variable that the function clears does not reach it, and one inside does not
//! reach past its end ([`super::cleanup`]). The positions that only this puts out of the reach are
//! apart ([`Exposed::cleaned`]).
//!
//! A record that opens with an unknown ESP is out of the reach of the addresses that left, and
//! what closes one with an unknown ESP pops its link. Both are a part of what every answer about
//! the stack rests on after that ([`Exposed::lost`]). With a known ESP, what has the form of a
//! closing may put any address in `fs:[0]`, and the whole frame is exposed, unless it starts
//! where a record of the function opens and none keeps its EBP.
//!
//! # The fixed point
//!
//! What each block adds does not depend on what comes in. So the least fixed point is one,
//! whatever the order of the visits, and a block is visited at most once more than its bits.

use super::classes::{Class, Classes, Code, Step};
use super::cleanup::Cleanup;
use super::events::{Event, EventKind, Received, Source, Spot, Way};
use super::space::{self, Given, Space};
use crate::cfg::{search_work, sort_work};
use crate::dataflow::domain::GPRS;
use crate::dataflow::hypotheses::HypothesisSet;
use crate::dataflow::solve::Meter;
use crate::dataflow::state::spend;
use crate::locate::Exhaustion;
use crate::sorting::sort_held;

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
    /// Those that some exact address that left would reach but for a variable that the function
    /// clears.
    pub cleaned: u64,
    /// Hypotheses of the addresses that left, and of what says that the others are none.
    pub hypotheses: HypothesisSet,
    /// The whole frame, the positions that nobody asked too.
    pub all: bool,
    /// The function pushed, called, closed a record or started a handler with an unknown ESP, so
    /// what is said of the frame, the classes included, rests on where the stack is then
    /// ([`super::space`]).
    pub lost: bool,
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
            cleaned: self.cleaned | other.cleaned,
            hypotheses: self.hypotheses.union(other.hypotheses),
            all: self.all || other.all,
            lost: self.lost || other.lost,
        }
    }
}

/// What an exit gives away, by the classes of what it comes from.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Left {
    At(i32),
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
    let mut class = used.fold(Class::Foreign, |all, (_, &class)| all.join(class));
    if source.load {
        class = class.join(loaded);
    }
    if source.own {
        class = Class::Own;
    }
    // A callee does not use what the function did not put there for it.
    let kept = class == Class::Leftover && matches!(way, Way::Callee(_));
    match value {
        Received::NotFrame => None,
        _ if kept => None,
        Received::Exact(offset) => Some(Left::At(offset)),
        Received::Anywhere => match class {
            Class::Near(offset) => Some(Left::At(offset)),
            class => (!class.foreign()).then_some(Left::Anywhere),
        },
    }
}

/// The offsets that an address reaches, `None` for the whole frame.
type Reach = Option<std::ops::Range<i64>>;

/// What the exposure needs to know of the whole function.
pub(crate) struct Pass<'a> {
    code: Code<'a>,
    space: &'a Space,
    classes: &'a Classes,
    cleanup: &'a Cleanup,
    /// The known places of the records, and where those keep an address of the frame, sorted.
    records: Vec<i32>,
    links: Vec<i32>,
    /// Where the entry block first saves the EBP that the function received, if the function
    /// writes nothing else over it.
    saved: Option<i32>,
}

impl<'a> Pass<'a> {
    /// Charges its work and its bytes to `meter`, with those of the events, the space, the
    /// classes and the areas, before it uses them.
    pub(crate) fn new(
        code: Code<'a>,
        space: &'a Space,
        classes: &'a Classes,
        cleanup: &'a Cleanup,
        meter: &mut dyn Meter,
    ) -> Result<Self, Exhaustion> {
        let mut pass = Pass {
            code,
            space,
            classes,
            cleanup,
            records: Vec::new(),
            links: Vec::new(),
            saved: None,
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
        meter.charge(events + 3 * known as u64 + sort_work(known) + sort_work(2 * known))?;
        meter.hold(pass.held() + (4 * known * size_of::<i32>()) as u64)?;
        pass.records.reserve_exact(known);
        pass.links.reserve_exact(2 * known);
        for event in code.reached().flat_map(|block| code.events.of(block)) {
            spend(1);
            match event.kind {
                // The link, and the EBP that the record keeps above the handler.
                EventKind::Open { at: Some(at), .. } => {
                    pass.records.push(at);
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
        sort_held(&mut pass.records);
        sort_held(&mut pass.links);
        Ok(pass)
    }

    pub(super) fn held(&self) -> u64 {
        self.code.events.heap_bytes()
            + self.space.heap_bytes()
            + self.classes.heap_bytes()
            + self.cleanup.heap_bytes()
            + ((self.records.capacity() + self.links.capacity()) * size_of::<i32>()) as u64
    }

    /// Whether some record of the function opens at `offset`, and none keeps its EBP over it.
    fn opens_at(&self, offset: i32) -> bool {
        let from = |bound: i64| {
            self.records.partition_point(|&record| {
                spend(1);
                i64::from(record) < bound
            })
        };
        let place = i64::from(offset);
        let keeps = |&record: &i32| i64::from(record) + 8 < place + 4;
        !self.records.get(from(place - 11)).is_some_and(keeps)
            && self.records.get(from(place)) == Some(&offset)
    }

    /// What the places and the sizes of the areas that the function clears rest on.
    pub(super) fn cleanup_hypotheses(&self) -> HypothesisSet {
        self.cleanup.hypotheses
    }

    /// What the address at `offset` reaches, and what it would reach if the function cleared
    /// nothing.
    fn reach(&self, offset: i32) -> (Reach, Reach) {
        if self.code.events.frame_at(offset) {
            return (None, None);
        }
        let from = i64::from(offset);
        let saved = self.saved.filter(|&saved| offset < saved);
        let first = self.links.partition_point(|&link| {
            spend(1);
            i64::from(link) + 4 <= from
        });
        let link = self.links.get(first).map(|&link| i64::from(link));
        let until = |end: i64| link.is_none_or(|link| link >= end).then_some(from..end);
        let most = saved.map_or(i64::MAX, i64::from);
        let end = self.cleanup.end(offset).map_or(most, |end| end.min(most));
        (until(end), until(most))
    }

    /// Adds what the events of `step` give away to `exposed`, for the sorted `positions`.
    fn follow(&self, exposed: &mut Exposed, positions: &[i32], step: &Step<'_, Class>) {
        for event in step.events {
            exposed.lost |= matches!(
                event.kind,
                EventKind::Call { esp: None, .. }
                    | EventKind::Close { at: None }
                    | EventKind::Write {
                        spot: Spot::Through { .. },
                        pushed: true,
                        ..
                    }
            );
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
                    let (reach, most) = match exit(event, step) {
                        None => continue,
                        Some(Left::Anywhere) => (None, None),
                        Some(Left::At(offset)) => self.reach(offset),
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
                    let start = below(reach.start - 3);
                    let reached = below(reach.end) & !start;
                    let most = match most {
                        Some(most) if most == reach => reached,
                        Some(most) => below(most.end) & !start,
                        None => u64::MAX,
                    };
                    exposed.cleaned |= most & !reached;
                    exposed.positions |= reached;
                    exposed.spared |= !reached;
                    exposed.assume(event.hypotheses);
                }
                EventKind::Handover
                | EventKind::Call {
                    caller_frame: true, ..
                } => exposed.whole(),
                EventKind::Close { at: Some(at) } if !self.opens_at(at) => exposed.whole(),
                // The place of a record rests on nothing but the pushes that open it.
                EventKind::Stack { .. } => exposed.assume(event.hypotheses),
                _ => {}
            }
        }
    }

    /// Work of a walk over every block with `positions` of them, the searches of what leaves
    /// included.
    pub(super) fn walk_work(&self, positions: usize) -> u64 {
        let size = self.classes.size();
        let cleaned = match self.cleanup.len() {
            0 => 0,
            areas => search_work(areas) + search_work(positions),
        };
        let search = 2 * search_work(self.links.len()) + 2 * search_work(positions) + cleaned;
        size.work + size.exits * search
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
        meter.charge(self.walk_work(positions.len()))?;
        let bytes = blocks * (2 * size_of::<Exposed>() + size_of::<bool>() + size_of::<u32>());
        meter.hold(self.held() + bytes as u64)?;
        // What each block adds.
        let mut added = vec![Exposed::default(); blocks];
        let mut queue = Vec::with_capacity(blocks);
        let mut queued = vec![false; blocks];
        for block in self.code.reached() {
            self.classes.walk(self.code, block, |step| {
                self.follow(&mut added[block], positions, step);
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
                    exit.lost = true;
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
        mut see: impl FnMut(&Step<'_, Class>, &Exposed, Given),
    ) {
        let mut exposed = exposure.entry[block];
        let mut given = self.space.entry(block);
        self.classes.walk(self.code, block, |step| {
            self.follow(&mut exposed, positions, step);
            for event in step.events {
                given = space::after(given, event);
            }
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
    if let Spot::Between(start, end) = spot {
        return i64::from(start) < i64::from(offset) + 4 && offset < end;
    }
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
