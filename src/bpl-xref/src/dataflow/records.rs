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
//! [`super::shown`] follows, the one that `fs:[0]` has included. Any other pointer may go there too,
//! and the answer keeps the hypothesis. After a call whose count of arguments is supposed the places
//! of the frame rest on that. An address under a hypothesis goes to a record whose place, or what is
//! there after the call, rests on it too, and to no other. A write that may start at one of many known
//! places goes to every record there.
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
use super::shown::{self, Code, Known, Pay, Shown, changed, spread, walk, writes};
use super::solve::{Fixpoint, Meter, Program, Succ};
use super::state::{State, spend};
use super::transfer::{self, BinOp, Mem, NO_REG, Op, Place, Segment, Src, View};
use crate::cfg::{search_work, sort_work};
use crate::dataflow::{HypothesisSet, Sets};
use crate::locate::Exhaustion;
use crate::sorting::sort_held;

/// Where the handler and the EBP are in a record, after the link to the one outside, and its end.
const HANDLER: i64 = 4;
const FRAME: i64 = 8;
const END: i64 = 12;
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
struct Record {
    block: u32,
    /// The operation that links it.
    op: u32,
    /// `None` until a path gives it, for one that the dataflow does not place, as the ones inside a
    /// constructor.
    at: Option<i64>,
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
    /// Where EDI is after the string instructions of the block, which the dataflow does not follow,
    /// and what that rests on. The convention leaves the direction flag clear, so they go up.
    edi: Option<(i64, Asks)>,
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

/// When a write by an address under some hypotheses is over a record.
#[derive(Clone, Copy)]
enum Asks {
    /// Always. The answer supposes them whatever it uses of the frame.
    Nothing(HypothesisSet),
    /// Where the place of the record, or what is there, rests on them too.
    Shared(HypothesisSet),
}

impl Asks {
    fn hypotheses(self) -> HypothesisSet {
        match self {
            Self::Nothing(hypotheses) | Self::Shared(hypotheses) => hypotheses,
        }
    }
}

/// Where [`Look::First`] puts the record of a load that is not always the same one. No record is there.
const UNTOLD: i32 = i32::MIN;

/// What a walk looks at besides what is linked.
enum Look<'a> {
    Nothing,
    /// The loads of `fs:[0]`, by their address, and the record that it has there.
    First(&'a mut Vec<(u32, i32)>),
    /// The writes, with the ones that the dataflow does not place, and the loads of `fs:[0]` that do
    /// not always give the same record, by their address.
    Writes(&'a [(u32, i32)], &'a [u32]),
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
    for at in (0..blocks).filter(|&at| opens(at)) {
        let block = &program.blocks[at];
        let esp = fixpoint.exit_esp[at];
        let known = match esp.kind() {
            Kind::Entry { reg: ESP, delta } => Some(delta.into()),
            // Only the record of a constructor leaves such an ESP with a place on one path.
            _ if constructor.is_some() => None,
            _ => continue,
        };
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
        let sites = first.iter().filter(|&&(_, at)| at == UNTOLD);
        untold.reserve_exact(sites.clone().count());
        untold.extend(sites.map(|&(site, _)| site));
        first.retain(|&(_, at)| at != UNTOLD);
    }
    let listed = first.capacity() * size_of::<(u32, i32)>() + untold.capacity() * size_of::<u32>();
    let room = held + listed as u64;
    let Shown {
        registers,
        writes,
        below,
    } = shown::shown(code, &first, room, meter)?;
    let mut found = Found {
        handler: None,
        frames: Vec::with_capacity(records.len()),
        below,
        registers,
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
        lot.look(code, &writes, &untold, leaves.any, meter)?;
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
        shown: &[(u32, i32)],
        untold: &[u32],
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
            let ats = self.records.iter().enumerate();
            let ats = ats.filter(|&(index, _)| linked & 1 << index != 0);
            let ats = ats.filter_map(|(_, record)| record.at);
            let Some((lowest, highest)) = ats.fold(None, |span: Option<(i64, i64)>, at| {
                let (low, high) = span.unwrap_or((at, at));
                Some((low.min(at), high.max(at)))
            }) else {
                continue;
            };
            meter.charge(search_work(shown.len()))?;
            let through = shown.partition_point(|&(op, _)| op < block.first_op);
            let through = shown.get(through).is_some_and(|&(op, _)| op <= last);
            meter.charge(if leaves { block.ops.into() } else { 0 })?;
            let left = leaves && program.ops(block).iter().any(left);
            let reaches = i64::from(noted.low) < highest + END
                || i64::from(noted.high) > lowest
                || noted.blind
                || through
                || left
                || !untold.is_empty();
            if reaches {
                self.follow(code, at, &mut Look::Writes(shown, untold), meter)?;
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
            Look::Writes(shown, untold) => {
                let searches = search_work(shown.len()) + search_work(untold.len());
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
                    Look::Writes(shown, untold) => {
                        let found = shown.binary_search_by_key(&index, |&(op, _)| op);
                        let shown = found.ok().map(|at| shown[at].1);
                        self.see(code, state, &op, linked, shown, untold, pay)?;
                        if let Op::Call { summary } = op
                            && let Some(summary) = program.summaries.get(summary as usize)
                        {
                            self.receive(code, state, summary, linked, pay)?;
                        }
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
                if unlinks {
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
                        if esp.zip(at).is_none_or(|(esp, at)| at < esp + up) {
                            linked.records &= !(1 << index);
                        }
                    }
                }
            }
            linked.low = esp.and_then(|esp| Some(esp + stepped(&op, &program.summaries)?));
            if let Some(own) = links {
                if self.records[own].at.is_none()
                    && let Some(last) = self.last(linked.records)
                {
                    // As far from the one that it goes over as the path says.
                    self.records[own].hypotheses = self.records[last].hypotheses;
                    self.records[own].at = linked.low;
                }
                if let Some(at) = self.records[own].at {
                    linked.records |= 1 << own;
                    linked.low = Some(at);
                }
            }
            Ok(())
        })?;
        Ok(linked)
    }

    /// Looks at what `op` writes while the records of `linked` are there. `shown` is where it writes
    /// when the dataflow does not say.
    ///
    /// An address under a hypothesis denies only a record whose place rests on it too, or what is
    /// there does after a call. The answer that supposes the one supposes the other. EBP rests on
    /// `ebp-handler` once a handler comes back, and that takes no write away from a record outside.
    ///
    /// A write by an index of a known range changes the records that have, together, all the places where
    /// it may go. One that may also go out of them tells nothing, as an index that the program keeps
    /// in its array. One by the record that `fs:[0]` has on some of the paths is over each of them.
    #[allow(clippy::too_many_arguments)]
    fn see(
        &mut self,
        code: Code<'_>,
        state: &State,
        op: &Op,
        linked: Linked,
        shown: Option<i32>,
        untold: &[u32],
        pay: &mut Pay<'_>,
    ) -> Result<(), Exhaustion> {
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
            Kind::Entry { reg: ESP, delta } => Some((i64::from(delta), Asks::Shared(rests))),
            _ => None,
        });
        let plain = mem.index == NO_REG && mem.bit == NO_REG && mem.segment == Segment::Flat;
        let low = self.low(state, linked).filter(|_| plain && mem.base == ESP);
        let low = low.map(|(low, asks)| (low + i64::from(mem.disp as i32), asks));
        let shown = shown.map(|shown| (i64::from(shown), Asks::Nothing(HypothesisSet::EMPTY)));
        let edi = edi.filter(|_| plain && mem.base == EDI);
        let edi = edi.map(|(at, asks)| (at + i64::from(mem.disp as i32), asks));
        let size = match repeats(state, op) {
            Some(bytes) => bytes,
            None => mem.size.into(),
        };
        let value = match src {
            Some(Src::Reg(view)) if view.part == Part::Full => Some(state.reg(view.reg)),
            Some(Src::Imm(number)) => Some(Value::constant(number)),
            _ => None,
        };
        let Some((at, asks)) = from.or(low).or(shown).or(edi) else {
            let there = HypothesisSet::EMPTY;
            if let Some((low, high, under)) = spread(state, mem) {
                let size = high - low + size;
                let places = linked.records & self.places(Asks::Shared(under), there);
                let count = self.records.len();
                pay((count * count) as u64)?;
                if low + size <= self.end(places, low) {
                    let write = Write {
                        at: low,
                        size,
                        value: None,
                    };
                    self.over(write, places, under);
                }
                return Ok(());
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
                && untold.binary_search(&site).is_ok()
            {
                let under = base.hypotheses();
                let places = linked.records & self.places(Asks::Shared(under), there);
                let count = self.records.len();
                pay((count * count) as u64)?;
                for index in 0..count {
                    if let Some(start) = self.records[index].at {
                        let at = start + more;
                        self.over(Write { at, size, value }, places, under);
                    }
                }
            }
            return Ok(());
        };
        if let Op::Generic { also, .. } = op
            && also.step() != 0
            && size != 0
        {
            self.edi = Some((at + size, asks));
        }
        self.write(code, state, Write { at, size, value }, linked, asks, pay)
    }

    /// Where the bytes from `low` on stop being of one of the records `places`, which may follow each
    /// other.
    fn end(&self, places: u64, low: i64) -> i64 {
        let mut end = low;
        let after = |end: i64| {
            self.records.iter().enumerate().find_map(|(index, record)| {
                let at = record.at.filter(|_| places & 1 << index != 0)?;
                (at <= end && end < at + END).then_some(at + END)
            })
        };
        while let Some(next) = after(end) {
            end = next;
        }
        end
    }

    /// ESP where the dataflow does not know it. How far it is from the last record is certain,
    /// whatever the place of that rests on.
    fn low(&self, state: &State, linked: Linked) -> Option<(i64, Asks)> {
        let unknown = !matches!(state.reg(ESP).kind(), Kind::Entry { reg: ESP, .. });
        let low = linked.low.filter(|_| unknown)?;
        let last = self.last(linked.records)?;
        Some((low, Asks::Shared(self.records[last].hypotheses)))
    }

    /// Looks at what the callee of `summary` leaves while the records of `linked` are there.
    fn receive(
        &mut self,
        code: Code<'_>,
        state: &State,
        summary: &CallSummary,
        linked: Linked,
        pay: &mut Pay<'_>,
    ) -> Result<(), Exhaustion> {
        if summary.left.is_empty() {
            return Ok(());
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
            Received::Record => last.map(|(at, _)| (at, Asks::Nothing(HypothesisSet::EMPTY))),
            // The callee has the return address at its ESP.
            Received::Register(ESP) => self.low(state, linked).map(|(low, asks)| (low - 4, asks)),
            _ => None,
        };
        // Every position of the frame rests on the same after the call.
        let framed = reached.base.map(i64::from);
        let framed = framed.map(|base| (base, Asks::Nothing(reached.hypotheses)));
        let base = framed.or(base);
        // `fs:[0]` has one of the records on some paths, and another on the others.
        let any = some && summary.left.base() == Received::Record;
        if base.is_none() {
            if !any {
                return Ok(());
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
            if let Some((base, asks)) = base {
                self.write(code, state, write(base), linked, asks, pay)?;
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
        Ok(())
    }

    /// Looks at one write, by an address under `asks`, while the records of `linked` are there.
    fn write(
        &mut self,
        code: Code<'_>,
        state: &State,
        write: Write,
        linked: Linked,
        asks: Asks,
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
        // The first position that it goes over, and what is there.
        let keys = &code.fixpoint.keys;
        pay(2 * search_work(keys.len()))?;
        spend(2 * search_work(keys.len()));
        let first = keys.partition_point(|&key| i64::from(key) + 4 <= at);
        let there = keys.get(first).copied().map(i64::from);
        let there = there.filter(|&key| key < at + size);
        let there = there.map(|key| (key, state.slot(first, keys)));
        // The number that is there changes nothing, as the same handler. One that is the same only
        // under a hypothesis may be another.
        let same = there.zip(value).is_some_and(|((key, there), value)| {
            key == at
                && size == 4
                && matches!(value.kind(), Kind::Const(_))
                && value.kind() == there.kind()
                && value.hypotheses().is_empty()
        });
        if same {
            return Ok(());
        }
        let there = there.map_or(HypothesisSet::EMPTY, |(_, there)| there.hypotheses());
        let places = linked.records & self.places(asks, there);
        self.over(write, places, asks.hypotheses());
        Ok(())
    }

    /// The records, by their bits, that a write by an address under `asks` counts for, where what is
    /// there rests on `there`.
    fn places(&self, asks: Asks, there: HypothesisSet) -> u64 {
        let there = there.union(HypothesisSet::of(Hypothesis::EbpHandler));
        let places = self.records.iter().enumerate();
        let places = places.filter(|(_, record)| match asks {
            Asks::Nothing(_) => true,
            Asks::Shared(rests) => rests.is_subset(record.hypotheses.union(there)),
        });
        places.fold(0, |all, (index, _)| all | 1 << index)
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

    /// The record that was linked last, the lowest one.
    fn last(&self, linked: u64) -> Option<usize> {
        let linked = (0..self.records.len()).filter(|&index| linked & 1 << index != 0);
        linked.min_by_key(|&index| self.records[index].at)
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
fn stepped(op: &Op, summaries: &[CallSummary]) -> Option<i64> {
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
