//! Whether the code changes a word of an exception record that it links.
//!
//! The flow gives a record the handler that its opening pushes, and gives EBP back to the handler
//! under [`Hypothesis::EbpHandler`]. Neither holds once the function writes over the word that says
//! so while the record is linked, and neither is supposed then. A handler over another one leaves the
//! flow without an edge ([`DegradeCause::HandlerReplaced`]), and an EBP over another one leaves the
//! handlers without it ([`Found::frames`]). The link of a record is the way to the handler of the one
//! outside it, of the function or of a caller, so a write over it is as one over that handler.
//!
//! A write goes to the record when its address is a known one of the frame, or one that
//! [`super::shown`] follows, the one that `fs:[0]` has included. One that the code makes from the
//! frame and that has more than one place goes to each record that it may reach ([`super::places`]).
//! Any other pointer may go there too, and the answer keeps the hypothesis. What the address rests on
//! takes no write away, since an answer that needs it to be another one is denied by the code too.
//!
//! A call writes there what the body of its callee leaves for certain ([`super::left`]), by an address
//! of the frame that it receives or by the record that `fs:[0]` has. A callee that may leave more than
//! its summary holds ends the search.
//!
//! `TryFinallyExit` runs the finally body of the last record with the EBP of the call, so an EBP there
//! that is not the one of the record is a change too.
//!
//! # Cost
//!
//! A block is read again only when what the fixed point noted of it ([`super::solve::Noted`]) says
//! that it may change what is linked, or write as high as a record. The records are looked at in lots,
//! and only one lot has its blocks in memory at a time.
//!
//! [`Hypothesis::EbpHandler`]: super::Hypothesis::EbpHandler
//! [`DegradeCause::HandlerReplaced`]: super::DegradeCause::HandlerReplaced

use super::domain::{EBP, ECX, EDI, ESP, Kind, OriginKind, Part, Value};
use super::effects::{CallSummary, StackDelta, UNKNOWN_CALL};
use super::hypotheses::Hypothesis;
use super::left::{self, Put, Received};
use super::places::{self, By, Places, Reach};
use super::shown::{self, Code, Known, Pay, Shown, changed, walk, writes};
use super::solve::{Fixpoint, Marks, Meter, Program, Succ};
use super::state::{State, spend};
use super::transfer::{self, BinOp, Mem, NO_REG, Op, Place, Segment, Src, View};
use crate::cfg::{search_work, sort_work};
use crate::dataflow::{HypothesisSet, Sets};
use crate::locate::Exhaustion;
use crate::sorting::sort_held;

/// Where the handler and the EBP are in a record, after the link to the one outside, and its end.
const HANDLER: i64 = 4;
const FRAME: i64 = 8;
pub(super) const END: i64 = 12;
/// Records looked at together, one bit each.
const LOT: usize = u64::BITS as usize;

/// Work units of the ceiling of the search per instruction, and once per flow. It bounds one flow
/// only, apart from the ceiling of the dataflow, so the search takes no work from the values.
const RECORD_WORK_PER_INSTRUCTION: u64 = 1024;
const RECORD_WORK_PER_FLOW: u64 = 4096;

/// Ceiling of the work of [`search`] over a flow with `instructions` instructions.
pub(crate) fn record_ceiling(instructions: u64) -> u64 {
    instructions
        .saturating_mul(RECORD_WORK_PER_INSTRUCTION)
        .saturating_add(RECORD_WORK_PER_FLOW)
}

/// What [`search`] finds.
#[derive(Debug, Default)]
pub(super) struct Found {
    pub handler: Option<HypothesisSet>,
    /// The blocks that open the records whose EBP another one replaces.
    pub frames: Vec<u32>,
    /// [`Shown::below`] and [`Shown::registers`].
    pub below: bool,
    pub registers: Vec<Known>,
}

/// A record, linked by the last operation of its block or, for the one of a constructor, by a call
/// inside.
#[derive(Clone, Copy, Debug)]
pub(super) struct Record {
    block: u32,
    /// The operation that links it.
    op: u32,
    /// `None` until a path gives it, for one that the dataflow does not place, as the ones inside a
    /// constructor.
    pub at: Option<i64>,
    /// What its place rests on.
    hypotheses: HypothesisSet,
    /// The EBP that it keeps, `None` when nothing gives it back to a handler.
    ebp: Option<Value>,
}

/// The records looked at together, and what was found of them.
struct Lot<'a> {
    records: &'a mut [Record],
    /// What is linked at the entry of each block, and the blocks where that is told.
    entry: Vec<Linked>,
    seen: Vec<bool>,
    /// The records that are linked on some of the paths to a block and not on others, by their bits,
    /// once [`Lot::mix`] looked for them.
    mixed: u64,
    handler: Option<HypothesisSet>,
    /// The records whose EBP another one replaces, by their bits.
    frames: u64,
    /// The last ESP that is known, `None` when every record has a place.
    lost: Option<i32>,
    /// Where EDI is after the string instructions of the block, which the dataflow does not follow,
    /// and what that rests on. The convention leaves the direction flag clear, so they go up.
    edi: Option<(i64, HypothesisSet)>,
}

/// Whether some callee leaves values in what it receives, and whether one of those is the record of
/// `fs:[0]`.
#[derive(Clone, Copy)]
struct Leaves {
    any: bool,
    first: bool,
}

/// A write in the frame.
#[derive(Clone, Copy)]
struct Write {
    at: i64,
    size: i64,
    value: Option<Value>,
}

/// Where [`Look::First`] puts the record of a load that is not always the same one. No record is there.
pub(super) const UNTOLD: i32 = i32::MIN;

/// The writes that the dataflow does not place.
#[derive(Clone, Copy)]
struct Written<'a> {
    /// The ones with one place, and it, by the operation.
    shown: &'a [(u32, i32)],
    /// The ones with more than one place, by the operation.
    reaches: &'a [Reach],
    /// The loads of `fs:[0]` that do not always give the same record, by their address.
    untold: &'a [u32],
}

/// What a walk looks at besides what is linked.
enum Look<'a> {
    Nothing,
    /// The loads of `fs:[0]`, by their address, and the record that it has there.
    First(&'a mut Vec<(u32, i32)>),
    Writes(Written<'a>),
}

/// What a point of a path has.
#[derive(Clone, Copy, Debug, Default)]
struct Linked {
    records: u64,
    /// ESP where the dataflow does not know it, on the path that links the record of a constructor,
    /// which its other paths do not have in the stack.
    low: Option<i64>,
}

/// The records of `program` that its code changes while they are linked, and the addresses that it
/// shows. `constructor` is the call that links the record of a constructor.
pub(super) fn search(
    program: &Program,
    constructor: Option<u32>,
    fixpoint: &Fixpoint,
    sets: &Sets,
    meter: &mut dyn Meter,
) -> Result<Found, Exhaustion> {
    let code = Code {
        program,
        fixpoint,
        sets,
    };
    let blocks = program.blocks.len();
    meter.charge((2 * blocks + program.succs.len()) as u64)?;
    let opens = |at: usize| {
        let mut succs = program.succs(&program.blocks[at]).iter();
        fixpoint.entry[at].reached() && succs.any(|succ| succ.exceptional)
    };
    let count = (0..blocks).filter(|&at| opens(at)).count() + usize::from(constructor.is_some());
    let states = fixpoint.entry.iter().map(State::heap_bytes).sum::<u64>() + sets.bytes();
    let lots = count.div_ceil(LOT);
    let list = count * (size_of::<Record>() + size_of::<u32>());
    // One lot is looked at at a time.
    let visit = size_of::<Linked>() + 2 * size_of::<bool>() + size_of::<u32>();
    let visits = blocks * lots.min(1) * visit;
    let held = states + (list + visits) as u64;
    meter.hold(held)?;
    let mut records = Vec::with_capacity(count);
    let mut is_placed = true;
    for at in (0..blocks).filter(|&at| opens(at)) {
        let block = &program.blocks[at];
        let esp = fixpoint.exit_esp[at];
        let known = match esp.kind() {
            Kind::Entry { reg: ESP, delta } => Some(delta.into()),
            // One path may still say how far it is from the record outside it.
            _ => None,
        };
        is_placed &= known.is_some();
        records.push(Record {
            block: at as u32,
            op: block.first_op + block.ops - 1,
            at: known,
            hypotheses: esp.hypotheses(),
            ebp: fixpoint.notes[at].ebp,
        });
    }
    if let Some(op) = constructor {
        let next = program.blocks.partition_point(|block| block.first_op <= op);
        let at = next - 1;
        walk(code, at, meter, |here, _, state, _| {
            if here == op
                && let Kind::Entry { reg: ESP, delta } = state.reg(ESP).kind()
            {
                records.push(Record {
                    block: at as u32,
                    op,
                    at: Some(delta.into()),
                    hypotheses: state.reg(ESP).hypotheses(),
                    ebp: Some(state.reg(EBP)),
                });
            }
            Ok(())
        })?;
    }
    meter.charge(program.summaries.len() as u64)?;
    let mut left = program.summaries.iter().map(|one| &one.left);
    let any = left.clone().any(|left| !left.is_empty());
    let first = left.any(|left| !left.is_empty() && left.base() == Received::Record);
    let leaves = Leaves { any, first };
    let mut first = Vec::new();
    let mut untold = Vec::new();
    // What the only lot has linked, which the writes ask for again.
    let mut only = None;
    let reads = |at: usize| fixpoint.notes[at].takes_first();
    if !records.is_empty() && (0..blocks).any(reads) {
        let ops = program.ops.iter();
        let loads = ops.filter(|op| first_load(op).is_some()).count();
        let bytes = (loads * lots + (loads * lots).div_ceil(2)) * size_of::<(u32, i32)>()
            + loads * size_of::<u32>();
        meter.charge(program.ops.len() as u64 + sort_work(loads * lots))?;
        meter.hold(held + bytes as u64)?;
        first.reserve_exact(loads * lots);
        for records in records.chunks_mut(LOT) {
            let mut lot = Lot::of(records, code, meter)?;
            lot.mix(code, meter)?;
            for at in 0..blocks {
                if lot.seen[at] {
                    lot.follow(code, at, &mut Look::First(&mut first), meter)?;
                }
            }
            only = (lots <= 1).then_some((lot.entry, lot.seen, lot.mixed, lot.frames));
        }
        // The lowest record of every lot is the last one.
        sort_held(&mut first);
        first.dedup_by_key(|&mut (site, _)| site);
    }
    let loads = first.capacity() * size_of::<(u32, i32)>();
    // The last ESP that is known. A record without a place is taken to be below it, which one opened
    // after the removal of two arguments or more is not. ESP is lost too where paths with other ones
    // meet, but there the locals may be below it, as after a loop of pushes.
    let lost = match is_placed {
        true => None,
        false => {
            meter.charge(blocks as u64)?;
            let lost = fixpoint.notes.iter().map(|noted| noted.lost).max();
            lost.filter(|&lost| lost != i32::MIN)
        }
    };
    let Places {
        writes: reaches,
        links,
    } = places::places(code, &records, &first, lost, held + loads as u64, meter)?;
    if !first.is_empty() {
        let sites = first.iter().filter(|&&(_, at)| at == UNTOLD);
        untold.reserve_exact(sites.clone().count());
        untold.extend(sites.map(|&(site, _)| site));
        first.retain(|&(_, at)| at != UNTOLD);
    }
    let listed = first.capacity() * size_of::<(u32, i32)>() + untold.capacity() * size_of::<u32>();
    let listed = listed + reaches.capacity() * size_of::<Reach>();
    let room = held + listed as u64;
    let Shown {
        registers,
        writes,
        below,
    } = shown::shown(code, &first, room, meter)?;
    let mut found = Found {
        // `fs:[0]` gets another record, whichever is linked.
        handler: links.then_some(HypothesisSet::EMPTY),
        frames: Vec::with_capacity(records.len()),
        below,
        registers,
    };
    let written = Written {
        shown: &writes,
        reaches: &reaches,
        untold: &untold,
    };
    for records in records.chunks_mut(LOT) {
        let mut lot = match only.take() {
            Some((entry, seen, mixed, frames)) => Lot {
                mixed,
                frames,
                ..Lot::with(records, entry, seen)
            },
            None => {
                let mut lot = Lot::of(records, code, meter)?;
                if leaves.first {
                    lot.mix(code, meter)?;
                }
                lot
            }
        };
        lot.lost = lost;
        lot.look(code, written, leaves.any, meter)?;
        if let Some(under) = lot.handler {
            found.handler = Some(least(found.handler, under));
        }
        let changed = lot.records.iter().enumerate();
        let changed = changed.filter(|&(index, _)| lot.frames & 1 << index != 0);
        found.frames.extend(changed.map(|(_, record)| record.block));
    }
    Ok(found)
}

/// The load of `op` that may be of `fs:[0]`.
fn first_load(op: &Op) -> Option<Mem> {
    let (Op::Move {
        src: Src::Load(mem),
        ..
    }
    | Op::Push {
        src: Some(Src::Load(mem)),
        ..
    }) = *op
    else {
        return None;
    };
    (mem.segment == Segment::Fs && mem.size == 4).then_some(mem)
}

impl<'a> Lot<'a> {
    fn with(records: &'a mut [Record], entry: Vec<Linked>, seen: Vec<bool>) -> Self {
        Lot {
            lost: None,
            records,
            entry,
            seen,
            mixed: 0,
            handler: None,
            frames: 0,
            edi: None,
        }
    }

    /// What each block has linked at its entry. A block is seen again only when more records are.
    fn of(
        records: &'a mut [Record],
        code: Code<'_>,
        meter: &mut dyn Meter,
    ) -> Result<Self, Exhaustion> {
        let program = code.program;
        let blocks = program.blocks.len();
        let mut queued = vec![false; blocks];
        let mut queue = Vec::with_capacity(blocks);
        for record in &*records {
            if !std::mem::replace(&mut queued[record.block as usize], true) {
                queue.push(record.block);
            }
        }
        let mut lot = Lot::with(
            records,
            vec![Linked::default(); blocks],
            vec![false; blocks],
        );
        while let Some(at) = queue.pop() {
            let at = at as usize;
            queued[at] = false;
            lot.seen[at] = true;
            let exit = lot.exit(code, at, meter)?;
            let block = &program.blocks[at];
            meter.charge(u64::from(block.succs))?;
            for succ in program.succs(block) {
                let target = succ.target as usize;
                let out = lot.given(at, exit, succ);
                let to = &mut lot.entry[target];
                if out.records & !to.records != 0 && code.fixpoint.entry[target].reached() {
                    to.records |= out.records;
                    to.low = to.low.or(out.low);
                    if !std::mem::replace(&mut queued[target], true) {
                        queue.push(succ.target);
                    }
                }
            }
        }
        Ok(lot)
    }

    /// What `succ`, a way out of the block at `at`, starts with when the block ends with `exit`.
    fn given(&self, at: usize, exit: Linked, succ: &Succ) -> Linked {
        if !succ.exceptional {
            return exit;
        }
        // The RTL takes the record of a handler out, with the ones inside it.
        Linked {
            records: exit.records & self.entry[at].records,
            low: None,
        }
    }

    /// Finds the records that not every path to a block links.
    fn mix(&mut self, code: Code<'_>, meter: &mut dyn Meter) -> Result<(), Exhaustion> {
        let program = code.program;
        meter.charge((program.blocks.len() + program.succs.len()) as u64)?;
        self.mixed = self.entry[program.entry as usize].records;
        for (at, block) in program.blocks.iter().enumerate() {
            if !code.fixpoint.entry[at].reached() {
                continue;
            }
            let exit = match self.seen[at] {
                true => self.exit(code, at, meter)?,
                false => Linked::default(),
            };
            for succ in program.succs(block) {
                let target = succ.target as usize;
                if code.fixpoint.entry[target].reached() {
                    let given = self.given(at, exit, succ).records;
                    self.mixed |= given ^ self.entry[target].records;
                }
            }
        }
        Ok(())
    }

    /// The records that the block at `at` links, by their bits.
    fn linked_by(&self, at: usize) -> impl Iterator<Item = (usize, &Record)> {
        let records = self.records.iter().enumerate();
        records.filter(move |(_, record)| record.block as usize == at)
    }

    /// What is linked at the end of the block at `at`.
    fn exit(
        &mut self,
        code: Code<'_>,
        at: usize,
        meter: &mut dyn Meter,
    ) -> Result<Linked, Exhaustion> {
        meter.charge(1 + self.records.len() as u64)?;
        let block = &code.program.blocks[at];
        let last = block.first_op + block.ops - 1;
        let links = code.fixpoint.notes[at].links;
        let esp = match code.fixpoint.exit_esp[at].kind() {
            Kind::Entry { reg: ESP, delta } => Some(i64::from(delta)),
            _ => None,
        };
        let mut own = 0;
        // The operation that links a record is the first of the block that changes `fs:[0]`, or
        // the block has to be read.
        let mut plain = links == 0 || links == block.ops;
        for (index, record) in self.linked_by(at) {
            own |= 1 << index;
            plain &= record.op == last;
        }
        if plain && esp.is_some() && (links == 0) == (own == 0) {
            return Ok(Linked {
                records: self.entry[at].records | own,
                low: esp,
            });
        }
        self.follow(code, at, &mut Look::Nothing, meter)
    }

    /// Looks at the writes of the blocks that may reach a record.
    fn look(
        &mut self,
        code: Code<'_>,
        written: Written<'_>,
        leaves: bool,
        meter: &mut dyn Meter,
    ) -> Result<(), Exhaustion> {
        let program = code.program;
        let left = |op: &Op| match *op {
            Op::Call { summary } => {
                let summary = program.summaries.get(summary as usize);
                summary.is_some_and(|summary| !summary.left.is_empty())
            }
            _ => false,
        };
        let blocks = program.blocks.len();
        meter.charge((blocks * self.records.len()) as u64)?;
        for at in 0..blocks {
            if !self.seen[at] {
                continue;
            }
            let block = &program.blocks[at];
            let noted = &code.fixpoint.notes[at];
            let last = block.first_op + block.ops - 1;
            let mut linked = self.entry[at].records;
            for (index, record) in self.linked_by(at) {
                if record.op != last {
                    linked |= 1 << index;
                }
            }
            if linked == 0 {
                continue;
            }
            let ats = self.records.iter().enumerate();
            let ats = ats.filter(|&(index, _)| linked & 1 << index != 0);
            let ats = ats.filter_map(|(_, record)| record.at);
            let (lowest, highest) = ats.fold((i64::MAX, i64::MIN), |(low, high), at| {
                (low.min(at), high.max(at))
            });
            let Written {
                shown,
                reaches,
                untold,
            } = written;
            meter.charge(search_work(shown.len()) + search_work(reaches.len()))?;
            let through = shown.partition_point(|&(op, _)| op < block.first_op);
            let through = shown.get(through).is_some_and(|&(op, _)| op <= last);
            let reach = reaches.partition_point(|reach| reach.op < block.first_op);
            let through = through || reaches.get(reach).is_some_and(|reach| reach.op <= last);
            meter.charge(if leaves { block.ops.into() } else { 0 })?;
            let left = leaves && program.ops(block).iter().any(left);
            // A record without a place is below the last ESP that is known.
            let is_near = i64::from(noted.low) < highest.saturating_add(END)
                || self.is_below(noted.low.into(), linked)
                || i64::from(noted.high) > lowest
                || noted.has(Marks::BLIND)
                || through
                || left
                || !untold.is_empty();
            if is_near {
                self.follow(code, at, &mut Look::Writes(written), meter)?;
            }
        }
        Ok(())
    }

    /// What is linked at the end of the block at `at`, read one operation at a time.
    fn follow(
        &mut self,
        code: Code<'_>,
        at: usize,
        look: &mut Look<'_>,
        meter: &mut dyn Meter,
    ) -> Result<Linked, Exhaustion> {
        let Code { program, sets, .. } = code;
        let mut linked = self.entry[at];
        let ops = program.blocks[at].ops as usize;
        let each = match look {
            Look::Writes(written) => {
                let searches = search_work(written.shown.len())
                    + search_work(written.reaches.len())
                    + search_work(written.untold.len());
                searches + self.records.len() as u64
            }
            _ => 0,
        };
        meter.charge(self.records.len() as u64 + ops as u64 * (1 + each))?;
        self.edi = None;
        // The record that the last operation links, and the one of a constructor.
        let own = {
            let mut own = self.linked_by(at).map(|(index, record)| (record.op, index));
            let two = [own.next(), own.next()];
            debug_assert!(own.next().is_none());
            two
        };
        walk(code, at, meter, |index, site, state, pay| {
            let op = program.ops[index as usize];
            let esp = match state.reg(ESP).kind() {
                Kind::Entry { reg: ESP, delta } => Some(i64::from(delta)),
                _ => linked.low,
            };
            let links = own.iter().flatten().find(|&&(op, _)| op == index);
            let links = links.map(|&(_, own)| own);
            if linked.records != 0 {
                match look {
                    Look::Nothing => {}
                    Look::First(first) => {
                        if let Some(mem) = first_load(&op)
                            && transfer::place(state, mem, sets).0 == Place::Thread(Some(0))
                            && let Some(last) = self.last(linked.records)
                        {
                            let told = linked.records & self.mixed == 0;
                            let at = self.records[last].at.filter(|_| told);
                            first.push((site, at.map_or(UNTOLD, |at| at as i32)));
                        }
                    }
                    Look::Writes(written) => {
                        self.see(code, state, index, linked, *written, pay)?;
                    }
                }
            }
            if links.is_none() && linked.records != 0 {
                if let Op::Call { summary } = op {
                    let summary = program.summaries.get(summary as usize);
                    if summary.unwrap_or(&UNKNOWN_CALL).caller_frame
                        && let Some(last) = self.last(linked.records)
                    {
                        // `TryFinallyExit`, which gives the body the EBP of its call. What a
                        // routine that was read leaves there is another one.
                        let now = state.reg(EBP).kind();
                        let other = self.records[last].ebp;
                        let other = other.is_some_and(|kept| kept.kind() != now);
                        self.frames |= u64::from(other) << last;
                        linked.records &= !(1 << last);
                    }
                }
                let mut unlinks = false;
                writes(&op, |mem, _| {
                    unlinks |= transfer::place(state, mem, sets).0 == Place::Thread(Some(0));
                });
                if unlinks && let Some(esp) = esp {
                    pay(linked.records.count_ones().into())?;
                    // The one that goes out is above ESP by then.
                    let up = match op {
                        Op::Pop { delta, .. } => i64::from(delta),
                        _ => 0,
                    };
                    let mut left = linked.records;
                    while left != 0 {
                        spend(1);
                        let index = left.trailing_zeros();
                        left &= left - 1;
                        let at = self.records[index as usize].at;
                        if at.is_none_or(|at| at < esp + up) {
                            linked.records &= !(1 << index);
                        }
                    }
                } else if unlinks && let Some(last) = self.last(linked.records) {
                    linked.records &= !(1 << last);
                }
            }
            let by = stepped(&op, &program.summaries);
            linked.low = esp.zip(by).map(|(esp, by)| esp + by);
            if let Some(own) = links {
                if self.records[own].at.is_none()
                    && let Some(last) = self.last(linked.records)
                {
                    // As far from the one that it goes over as the path says.
                    self.records[own].hypotheses = self.records[last].hypotheses;
                    self.records[own].at = linked.low;
                }
                linked.records |= 1 << own;
                linked.low = self.records[own].at;
            }
            Ok(())
        })?;
        Ok(linked)
    }

    /// Looks at what the operation at `index` writes while the records of `linked` are there.
    ///
    /// A write whose address rests on a hypothesis counts as any other. Either the hypothesis holds,
    /// and the record changes, or it does not, and the answer rests on what the code denies.
    ///
    /// One that may go to more than one place counts for each record where it may go, and one by the
    /// record that `fs:[0]` has on some of the paths is over each of them.
    fn see(
        &mut self,
        code: Code<'_>,
        state: &State,
        index: u32,
        linked: Linked,
        written: Written<'_>,
        pay: &mut Pay<'_>,
    ) -> Result<(), Exhaustion> {
        let op = &code.program.ops[index as usize];
        let reaches = written.reaches;
        let reaches = &reaches[reaches.partition_point(|reach| reach.op < index)..];
        let reaches = &reaches[..reaches.partition_point(|reach| reach.op == index)];
        pay((reaches.len() * self.records.len()) as u64)?;
        if let Op::Call { summary } = *op {
            let esp = state.reg(ESP);
            if let Kind::Entry { reg: ESP, delta } = esp.kind() {
                // The callee writes from its return address down.
                let write = Write {
                    at: i32::MIN.into(),
                    size: i64::from(delta) - i64::from(i32::MIN),
                    value: None,
                };
                self.over(write, linked.records, esp.hypotheses());
            }
            let summary = code.program.summaries.get(summary as usize);
            let is_told = match summary {
                Some(summary) => self.receive(code, state, summary, linked, pay)?,
                None => false,
            };
            let is_other = |reach: &&Reach| !is_told || reach.by != By::Received;
            for reach in reaches.iter().filter(is_other) {
                self.reach(reach, linked);
            }
        }
        let edi = self.edi;
        if changed(op, &code.program.summaries) & 1 << EDI != 0 {
            self.edi = None;
        }
        let mut write = None;
        writes(op, |mem, src| write = Some((mem, src)));
        let Some((mem, src)) = write else {
            return Ok(());
        };
        // An index that is a number only under hypotheses is as an address that rests on them.
        let from = transfer::address(state, mem, code.sets).and_then(|(at, rests)| match at {
            Kind::Entry { reg: ESP, delta } => Some((i64::from(delta), rests)),
            _ => None,
        });
        let plain = mem.index == NO_REG && mem.bit == NO_REG && mem.segment == Segment::Flat;
        let low = self.low(state, linked).filter(|_| plain && mem.base == ESP);
        let low = low.map(|(low, under)| (low + i64::from(mem.disp as i32), under));
        let shown = written.shown.binary_search_by_key(&index, |&(op, _)| op);
        let shown = shown.ok().map(|at| i64::from(written.shown[at].1));
        let shown = shown.map(|shown| (shown, HypothesisSet::EMPTY));
        let edi = edi.filter(|_| plain && mem.base == EDI);
        let edi = edi.map(|(at, under)| (at + i64::from(mem.disp as i32), under));
        let size = match repeats(state, op) {
            Some(bytes) => bytes,
            None => mem.size.into(),
        };
        let value = match src {
            Some(Src::Reg(view)) if view.part == Part::Full => Some(state.reg(view.reg)),
            Some(Src::Imm(number)) => Some(Value::constant(number)),
            _ => None,
        };
        let Some((at, under)) = from.or(low).or(shown).or(edi).filter(|_| size != 0) else {
            for reach in reaches {
                self.reach(reach, linked);
            }
            let Some(base) = state.regs.get(usize::from(mem.base)).filter(|_| plain) else {
                return Ok(());
            };
            let more = i64::from(mem.disp as i32);
            let within = more < END && more + size > 0;
            if let Kind::Origin {
                site,
                kind: OriginKind::Load,
                ..
            } = base.kind()
                && within
                && written.untold.binary_search(&site).is_ok()
            {
                let count = self.records.len();
                pay((count * count) as u64)?;
                for index in 0..count {
                    if let Some(start) = self.records[index].at {
                        let at = start + more;
                        let write = Write { at, size, value };
                        self.over(write, linked.records, base.hypotheses());
                    }
                }
            }
            return Ok(());
        };
        if from.is_none() && low.is_some() {
            // How far ESP is from the record is what one path says, and another one may move it.
            for reach in reaches.iter().filter(|reach| reach.by == By::Address) {
                self.reach(reach, linked);
            }
        }
        if let Op::Generic { also, .. } = op
            && also.step() != 0
        {
            self.edi = Some((at + size, under));
        }
        if mem.base != ESP {
            self.write_below(at, linked, under);
        }
        self.write(code, state, Write { at, size, value }, linked, under, pay)
    }

    /// Looks at a write that may go to any place between two, while the records of `linked` are there.
    fn reach(&mut self, reach: &Reach, linked: Linked) {
        let low = i64::from(reach.low);
        let mut high = i64::from(reach.high);
        if let By::Esp {
            least,
            more,
            handled,
            above,
        } = reach.by
            && let Some(at) = self.lowest(linked.records)
        {
            let most = match least {
                None => i64::MIN,
                Some(least) if i64::from(least) <= at => at + i64::from(more),
                Some(_) => i64::MAX,
            };
            high = high.min(most.max(i64::from(handled).min(at + i64::from(above))));
        }
        if low < high {
            let write = Write {
                at: low,
                size: high - low,
                value: None,
            };
            self.over(write, linked.records, reach.under);
        }
        // One that may go anywhere, or below the locals, may go to a record whose place is not known,
        // and one by ESP goes as far into it as it goes above ESP.
        let is_open = reach.low == i32::MIN || reach.high == i32::MAX || reach.is_below;
        let above = match reach.by {
            By::Esp {
                least, more, above, ..
            } => least.map_or(above, |_| more.max(above)).into(),
            By::Address | By::Received if is_open => END,
            By::Address | By::Received => 0,
        };
        for (index, record) in self.records.iter().enumerate() {
            let is_lost = record.at.is_none() && linked.records & 1 << index != 0;
            if is_lost && above > 0 {
                self.handler = Some(least(self.handler, reach.under));
            }
            self.frames |= u64::from(is_lost && above > FRAME) << index;
        }
    }

    /// ESP where the dataflow does not know it. How far it is from the last record is certain,
    /// whatever the place of that rests on.
    fn low(&self, state: &State, linked: Linked) -> Option<(i64, HypothesisSet)> {
        let unknown = !matches!(state.reg(ESP).kind(), Kind::Entry { reg: ESP, .. });
        let low = linked.low.filter(|_| unknown)?;
        let last = self.last(linked.records)?;
        Some((low, self.records[last].hypotheses))
    }

    /// Looks at what the callee of `summary` leaves while the records of `linked` are there. Gives
    /// whether it is known where that is.
    fn receive(
        &mut self,
        code: Code<'_>,
        state: &State,
        summary: &CallSummary,
        linked: Linked,
        pay: &mut Pay<'_>,
    ) -> Result<bool, Exhaustion> {
        if summary.left.is_empty() {
            return Ok(true);
        }
        let keys = &code.fixpoint.keys;
        let reached = left::written(state, summary, &[], keys, &mut *pay)?;
        if let Some(cut) = reached.cut {
            return Err(Exhaustion::Cfg(cut));
        }
        let writes = summary.left.writes();
        pay(writes.len() as u64 * (1 + self.records.len() as u64))?;
        let parts = summary.left.parts(&mut *pay)?;
        let some = linked.records & self.mixed != 0;
        let last = self.last(linked.records).filter(|_| !some);
        let last =
            last.and_then(|last| Some((self.records[last].at?, self.records[last].hypotheses)));
        let base = match summary.left.base() {
            Received::Record => last.map(|(at, _)| (at, HypothesisSet::EMPTY)),
            // The callee has the return address at its ESP.
            Received::Register(ESP) => self.low(state, linked).map(|(low, under)| (low - 4, under)),
            _ => None,
        };
        // Every position of the frame rests on the same after the call.
        let framed = reached.base.map(i64::from);
        let framed = framed.map(|base| (base, reached.hypotheses));
        let base = framed.or(base);
        // `fs:[0]` has one of the records on some paths, and another on the others.
        let any = some && summary.left.base() == Received::Record;
        if base.is_none() {
            if !any {
                return Ok(false);
            }
            // Each place is looked at in every record.
            pay((parts.places().count() * self.records.len()) as u64)?;
        }
        for writes in parts.places() {
            let left = writes[0];
            let mut value = None;
            for write in writes {
                let one = match write.value {
                    Some(Put::Number(number)) => Some(Value::constant(number)),
                    Some(Put::Received(Received::Record, more)) => last.map(|(at, rests)| {
                        let delta = (at + i64::from(more)) as i32;
                        Value::new(Kind::Entry { reg: ESP, delta }, rests)
                    }),
                    Some(Put::Received(from, more)) => {
                        left::given(state, from, more, keys, &mut *pay)?
                    }
                    None => None,
                };
                // The one that may change nothing, when some path leaves it.
                let is_same = |one: &Value| {
                    let mut kept = self.records.iter().filter_map(|record| record.ebp);
                    kept.any(|kept| kept.kind() == one.kind())
                };
                if value.is_none() || one.as_ref().is_some_and(is_same) {
                    value = one;
                }
            }
            let write = |base: i64| Write {
                at: base + i64::from(left.disp),
                size: i64::from(left.size),
                value,
            };
            if let Some((base, under)) = base {
                if framed.is_some() {
                    self.write_below(base + i64::from(left.disp), linked, under);
                }
                self.write(code, state, write(base), linked, under, pay)?;
                continue;
            }
            for index in 0..self.records.len() {
                if let Some(start) = self.records[index].at {
                    self.over(
                        write(start),
                        linked.records & 1 << index,
                        HypothesisSet::EMPTY,
                    );
                }
            }
        }
        Ok(true)
    }

    /// Whether a write at `at` is where only a record of `linked` without a place may be.
    fn is_below(&self, at: i64, linked: u64) -> bool {
        let mut records = self.records.iter().enumerate();
        self.lost.is_some_and(|lost| at < lost.into())
            && records.any(|(index, record)| linked & 1 << index != 0 && record.at.is_none())
    }

    /// Takes a write at `at`, not by ESP, as one over each record without a place when it is below the
    /// last ESP that is known. A local is above that, and what was pushed after it is written by ESP.
    fn write_below(&mut self, at: i64, linked: Linked, under: HypothesisSet) {
        if !self.is_below(at, linked.records) {
            return;
        }
        self.handler = Some(least(self.handler, under));
        for (index, record) in self.records.iter().enumerate() {
            let is_lost = record.at.is_none() && linked.records & 1 << index != 0;
            self.frames |= u64::from(is_lost) << index;
        }
    }

    /// Looks at one write, by an address under `under`, while the records of `linked` are there.
    fn write(
        &mut self,
        code: Code<'_>,
        state: &State,
        write: Write,
        linked: Linked,
        under: HypothesisSet,
        pay: &mut Pay<'_>,
    ) -> Result<(), Exhaustion> {
        let Write { at, size, value } = write;
        let reaches = |(index, record): (usize, &Record)| {
            let start = record.at.filter(|_| linked.records & 1 << index != 0);
            start.is_some_and(|start| at < start + END && at + size > start)
        };
        if !self.records.iter().enumerate().any(reaches) {
            return Ok(());
        }
        // The number that is there changes nothing, as the same handler. One that is the same only
        // under a hypothesis may be another.
        if let Some(value) = value
            && size == 4
            && matches!(value.kind(), Kind::Const(_))
            && value.hypotheses().is_empty()
        {
            let keys = &code.fixpoint.keys;
            pay(2 * search_work(keys.len()))?;
            spend(2 * search_work(keys.len()));
            let there = i32::try_from(at)
                .ok()
                .and_then(|at| keys.binary_search(&at).ok());
            if there.is_some_and(|there| state.slot(there, keys).kind() == value.kind()) {
                return Ok(());
            }
        }
        self.over(write, linked.records, under);
        Ok(())
    }

    /// Notes what `write` changes in the records `places`. Its address rests on `under`.
    fn over(&mut self, write: Write, places: u64, under: HypothesisSet) {
        let Write {
            at: offset,
            size,
            value,
        } = write;
        let mut left = places;
        while left != 0 {
            spend(1);
            let index = left.trailing_zeros();
            left &= left - 1;
            let record = self.records[index as usize];
            let Some(at) = record.at else {
                continue;
            };
            let over = |word: i64| {
                let word = at + word;
                offset < word + 4 && offset + size > word
            };
            // The handler of the record outside, which may be of a caller, is not the next one when
            // the link goes elsewhere.
            if over(HANDLER) || over(0) {
                self.handler = Some(least(self.handler, under));
            }
            // The same EBP under a hypothesis that the record does not have may be another one.
            let same = value.zip(record.ebp).is_some_and(|(one, other)| {
                let shared = other.hypotheses().union(record.hypotheses);
                let shared = shared.with(Hypothesis::EbpHandler);
                one.kind() == other.kind() && one.hypotheses().is_subset(shared)
            });
            let same = same && offset == at + FRAME && size == 4;
            self.frames |= u64::from(over(FRAME) && !same) << index;
        }
    }

    /// The place of the lowest of the records `linked` that have one.
    fn lowest(&self, linked: u64) -> Option<i64> {
        let ats = self.records.iter().enumerate();
        let ats = ats.filter(|&(index, _)| linked & 1 << index != 0);
        ats.filter_map(|(_, record)| record.at).min()
    }

    /// The record that was linked last, the lowest one. Of the ones without a place it is the last of
    /// the code.
    fn last(&self, linked: u64) -> Option<usize> {
        let linked = (0..self.records.len()).filter(|&index| linked & 1 << index != 0);
        linked.rev().min_by_key(|&index| self.records[index].at)
    }
}

/// What to say that a change rests on, where another one was seen that rests on `old`. Either is enough.
fn least(old: Option<HypothesisSet>, new: HypothesisSet) -> HypothesisSet {
    old.filter(|old| old.is_subset(new)).unwrap_or(new)
}

/// The bytes that `op` writes when it is a string instruction that repeats a known count of times
/// other than none. It writes the first element at EDI and goes up or down from there.
pub(super) fn repeats(state: &State, op: &Op) -> Option<i64> {
    const BOTH: u8 = 1 << EDI | 1 << ECX;
    let Op::Generic {
        writes,
        also,
        store: Some(mem),
        ..
    } = *op
    else {
        return None;
    };
    let count = state.reg(ECX);
    let Kind::Const(times @ 1..) = count.kind() else {
        return None;
    };
    let known =
        writes & BOTH == BOTH && (mem.base, mem.size) == (EDI, 0) && count.hypotheses().is_empty();
    known.then_some(i64::from(times) * i64::from(also.step().max(1)))
}

/// How far up `op` moves ESP, `None` when that is not known.
pub(super) fn stepped(op: &Op, summaries: &[CallSummary]) -> Option<i64> {
    let own = |view: View| view.reg == ESP;
    match *op {
        Op::Push { delta, .. } | Op::PushAll { delta } => Some(delta.into()),
        Op::Pop { dst, .. } if dst.is_some_and(own) => None,
        Op::Pop { delta, .. } => Some(delta.into()),
        Op::Binary {
            op: op @ (BinOp::Add | BinOp::Sub),
            dst,
            src: Src::Imm(number),
        } if own(dst) => {
            let number = i64::from(number as i32);
            Some(if op == BinOp::Add { number } else { -number })
        }
        Op::Call { summary } => {
            let summary = summaries.get(summary as usize)?;
            match summary.stack {
                StackDelta::CalleePops(bytes) if summary.stack_hypotheses.is_empty() => {
                    Some(bytes.into())
                }
                _ => None,
            }
        }
        Op::Leave | Op::PopAll { .. } | Op::Ret { .. } => None,
        Op::Move { dst, .. } | Op::Binary { dst, .. } | Op::CondMove { dst, .. } if own(dst) => {
            None
        }
        Op::Lea { dst: ESP, .. } => None,
        Op::Xchg { a, b } if own(a) || own(b) => None,
        Op::Generic {
            writes,
            partial,
            conditional,
            incomplete,
            ..
        } if incomplete || (writes | partial | conditional) & 1 << ESP != 0 => None,
        _ => Some(0),
    }
}
