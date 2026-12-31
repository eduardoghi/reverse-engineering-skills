//! What the function writes in the objects that its list reads.
//!
//! The types of a list come from what the files declare, and an object is supposed to keep the
//! table that it was created with. That ends when the function writes in the first dword of the
//! object, on every way to who reads it. Who reads the types says whether what it last wrote there
//! is the table of a class that the object can have. Here are the writes.
//!
//! A write is only given when the flow has every way, it certainly happens and nothing between it
//! and the read may have changed the table again. A call may, and so may a write through an address
//! that is not known to be of another place. One that puts a number is given too, since that may
//! leave no table of the class wherever it is. A routine that writes nothing in memory changes
//! none, and what one leaves for certain in what it receives is a write of the call. When it has
//! the object by a place of the frame, that only counts for who has the object just after it.
//! Another part of the same object is another place. So is one of the frame below what the caller
//! has, unless the object can be there, which one of an entry of the function is not, nor any other
//! one while no address of the frame got out. Two registers have one object when one definition
//! gives both. An object can also have been in a place of the frame or have had a number added
//! once. The object of a load is also what an earlier load of that place got, when nothing between
//! them may have changed it. Each way can have an earlier load of its own. What the last write
//! before the load of a fixed address or of a field left there, in one block, is what the load
//! gets.
//!
//! No hypothesis counts here, since what one gives cannot deny another one. What is written
//! under one that the object does not rest on is given apart ([`WrittenValue::Supposed`]). After a
//! call that is only supposed to keep a register, a write through it is of the object of the reader
//! when nothing changed the register between the two. Both have the same value then, whatever it
//! is. For the place that an object was loaded from, that is only looked for in one block. A value
//! that is known only under one is no write that says something. [`Hypothesis::PrivateFrame`] alone
//! is none of these ([`HypothesisSet::is_of_the_frame`]). It holds while no address of the frame
//! got out, which already tells where an object is not.
//!
//! [`Hypothesis::PrivateFrame`]: crate::dataflow::Hypothesis::PrivateFrame

use std::cell::Cell;

use super::{
    BinOp, Closing, DefSite, Defined, Definitions, Effect, Gpr, HypothesisSet, Id, Kind, Mem,
    NO_REG, Op, Origin, PLACES, Part, Reaching, Read, Segment, Src, State, UNREAD, Value, of_frame,
    operation, reads_of, spend, step_work, transfer,
};
use crate::cfg::search_work;
use crate::dataflow::domain::{EAX, EBP, ECX, EDX, ESP, GPRS};
use crate::dataflow::solve::Meter;
use crate::dataflow::{CallSummary, FlowMeter, Put, Received, Stop, left};
use crate::semantics::ops::{Also, View};
use crate::sorting::{sort_by_key, sort_held};
use crate::{Budget, Va};

/// A table that the function writes in the object that `to` reads. Together, those of one reader
/// are the last writes there on every way.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Written {
    pub to: Reader,
    /// The instruction.
    pub at: Va,
    pub value: WrittenValue,
}

/// What reads the object after a write.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Reader {
    /// A load through the object, by the definition that it makes.
    Load(DefSite),
    /// Who has the object in a register asked, by the position of the question.
    Asked(u32),
    /// The load of a field, by the definition that it makes. The write is of the field, and not of
    /// the table of the object that has it.
    Field(DefSite),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WrittenValue {
    /// A number that is an address of the image, or can be one, or that the code calculated.
    Address(u32),
    /// A number that the image says to be no address of it.
    Number(u32),
    /// What a register had. Its definitions are in the list.
    Register(Reaching),
    /// Nothing that can be told, or not one whole dword at the start of the object.
    Unknown,
    /// This number in so many bytes, after the last write and wherever that is. It may have changed
    /// any part of the dword.
    Later { number: u32, size: u8 },
    /// Something of the function writes in a way that is not followed, and may have written there.
    Lost,
    /// This number is written there if these hold, by the function or by a routine that it calls,
    /// and the object of the reader does not rest on them all. One hypothesis denies no other, so it is not known.
    Supposed { number: u32, needs: HypothesisSet },
    /// This number is written, on some way, over the first dword of what a place of the frame has,
    /// which may be the object.
    Elsewhere(u32),
}

/// Where a function has an address that can be the one of a table, for a value that is not known.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TableSource {
    /// In an instruction.
    Address(u32),
    /// In the dword that it reads at a fixed address.
    Cell(Va),
    /// In the first dword of what can be an object, that the instruction there reads. It is the
    /// start of the image when the code goes back, since then it can be before any other.
    Object(Va),
}

/// The most operations that a program lists of those that can write in the first dword of an object.
const FIRST_DWORDS: usize = 32;

/// Which operations of a program can write in the first dword of an object, noted as it is made.
#[derive(Debug, Default)]
pub(crate) struct FirstDwords {
    /// Those that do through the address of the object, and those at any displacement from it.
    plain: Noted,
    based: Noted,
    /// Which places the writes may reach from their register, and where the object of each
    /// addition is from what that gives, one bit for each remainder of 64.
    reached: u64,
    added: u64,
    /// Whether ESP gets what another register than EBP has, which can be the object.
    moves_stack: bool,
    /// Whether it gets what EBP has, and EBP what another one than ESP has.
    by_frame: bool,
    moves_frame: bool,
    /// Whether [`Read::find_changed`] has something to look for. That is a number that a routine
    /// that it calls leaves in what it receives, or what it puts itself in a field.
    pub(super) is_changed: bool,
}

/// Some operations, in order.
#[derive(Debug, Default)]
struct Noted {
    first: [u32; FIRST_DWORDS],
    count: usize,
}

impl Noted {
    fn add(&mut self, at: u32) {
        if let Some(place) = self.first.get_mut(self.count) {
            *place = at;
        }
        self.count += 1;
    }
}

impl FirstDwords {
    pub(crate) fn note(&mut self, at: u32, op: &Op, summaries: &[CallSummary]) {
        if let &Op::Call { summary } = op
            && let Some(summary) = summaries.get(summary as usize)
        {
            self.is_changed |= received_by(summary).is_some() || by_argument(summary).is_some();
            // The nearest to what was received is the first one.
            if number_left(summary, 0).is_some() {
                self.plain.add(at);
                self.based.add(at);
            }
        }
        self.moves_stack |= gives(op, ESP).is_some_and(|from| from != EBP);
        self.by_frame |= gives(op, ESP) == Some(EBP);
        self.moves_frame |= gives(op, EBP).is_some_and(|from| from != ESP);
        if let Some((_, disp)) = addition(op) {
            self.added |= 1 << (disp.wrapping_neg() & 63);
        }
        let Some((mem, _)) = write_of(op) else {
            return;
        };
        // An object is not at ESP.
        if base_of(&mem).is_none_or(|base| base == ESP) {
            return;
        }
        if mem.size == 0 || !happens(op) {
            return;
        }
        self.is_changed |= matches!(op, Op::Store { .. }) && mem.size == 4 && mem.disp != 0;
        self.based.add(at);
        let Some((_, disp)) = based(&mem) else {
            // What the index adds is only known later.
            self.plain.add(at);
            return;
        };
        if reaches(disp, mem.size, 0) {
            self.plain.add(at);
        }
        for near in disp.wrapping_sub(3)..disp.wrapping_add(i32::from(mem.size)) {
            self.reached |= 1 << (near & 63);
        }
    }

    /// The operations to look at. They end the list with every one from the last on when they do
    /// not fit in it.
    fn list(&self) -> (&[u32], bool) {
        let noted = match self.reached & self.added {
            0 => &self.plain,
            _ => &self.based,
        };
        let listed = noted.count.min(FIRST_DWORDS);
        (&noted.first[..listed], noted.count > FIRST_DWORDS)
    }
}

/// Which of the two registers that are read at a call its routine leaves something through.
fn received_by(summary: &CallSummary) -> Option<usize> {
    let left = &summary.left;
    let Received::Register(base) = left.base() else {
        return None;
    };
    let which = [EAX, EDX].iter().position(|&reg| reg == base)?;
    (!left.writes().is_empty()).then_some(which)
}

/// The number that the routine of a call leaves in the dword at `disp` of what it receives there.
fn number_left(summary: &CallSummary, disp: i32) -> Option<(usize, u32)> {
    let which = received_by(summary)?;
    let mut writes = summary.left.writes().iter();
    let write = match disp {
        0 => writes.next().filter(|write| write.disp == 0),
        _ => writes.find(|write| write.disp == disp),
    }?;
    match write.value? {
        Put::Number(number) => Some((which, number)),
        Put::Received(..) => None,
    }
}

/// The number that is written in an object if `needs` hold, where the reader has it by what
/// `rests` says.
fn left_under(number: u32, needs: HypothesisSet, rests: HypothesisSet) -> WrittenValue {
    match needs.is_subset(rests) {
        true => WrittenValue::Address(number),
        false => WrittenValue::Supposed { number, needs },
    }
}

/// What a write goes through.
#[derive(Clone, Copy, Debug)]
enum Holder {
    /// The word of the frame that is this argument of the routine of a call, by its distance from
    /// the ESP of the entry.
    Word(i32),
    /// This one of the two registers that are read at the write.
    Read(usize),
}

/// The number that the routine of a call leaves at `disp` of what its base has.
fn left_at(summary: &CallSummary, disp: i32) -> Option<u32> {
    let mut writes = summary.left.writes().iter();
    match writes.find(|write| write.disp == disp)?.value? {
        Put::Number(number) => Some(number),
        Put::Received(..) => None,
    }
}

/// The stack argument that has the address of what the routine of a call leaves, by its distance
/// from the ESP of the entry.
fn by_argument(summary: &CallSummary) -> Option<i32> {
    match summary.left.base() {
        Received::Argument(at) if !summary.left.writes().is_empty() => Some(at),
        _ => None,
    }
}

/// The other register whose value `op` leaves in `to`, with a number added or not, or that has the
/// address of what it loads there.
fn gives(op: &Op, to: Gpr) -> Option<Gpr> {
    let from = match *op {
        Op::Move { dst, src } if dst.reg == to => match src {
            Src::Reg(from) => from.reg,
            Src::Load(mem) => mem.base,
            _ => return None,
        },
        Op::Lea { dst, base, .. } if dst == to => base,
        Op::Xchg { a, b } if a.reg == to => b.reg,
        Op::Xchg { a, b } if b.reg == to => a.reg,
        Op::Leave if to == ESP => EBP,
        _ => return None,
    };
    (u32::from(from) < PLACES && from != to).then_some(from)
}

/// How much more than EBP `op` leaves in ESP, but for a `mov`, which gives ESP the same definition.
fn from_frame(op: &Op) -> Option<i32> {
    match *op {
        Op::Lea {
            dst: ESP,
            base: EBP,
            index: NO_REG,
            disp,
            ..
        } => Some(disp as i32),
        Op::Leave => Some(4),
        _ => None,
    }
}

/// How much `op` adds to ESP, when that is all that it does to it.
fn stack_step(op: &Op) -> Option<i32> {
    match *op {
        Op::Push { delta, .. } | Op::PushAll { delta } => Some(delta),
        Op::Pop {
            dst: Some(dst),
            delta,
            ..
        } if dst.reg != ESP => Some(delta),
        Op::Lea {
            dst: ESP,
            base: ESP,
            index: NO_REG,
            disp,
            ..
        } => Some(disp as i32),
        Op::Binary {
            op: op @ (BinOp::Add | BinOp::Sub),
            dst,
            src: Src::Imm(number),
        } if dst.reg == ESP && dst.part == Part::Full => Some(match op {
            BinOp::Add => number as i32,
            _ => number.wrapping_neg() as i32,
        }),
        _ => None,
    }
}

/// The register that `op` adds a number to, and the number, unless it is one of the frame.
pub(super) fn addition(op: &Op) -> Option<(Gpr, i32)> {
    let (base, disp) = match *op {
        Op::Lea {
            base,
            index: NO_REG,
            disp,
            ..
        } if u32::from(base) < PLACES => (base, disp),
        Op::Binary {
            op: op @ (BinOp::Add | BinOp::Sub),
            dst,
            src: Src::Imm(number),
        } if dst.part == Part::Full => match op {
            BinOp::Add => (dst.reg, number),
            _ => (dst.reg, number.wrapping_neg()),
        },
        _ => return None,
    };
    (base != EBP && base != ESP).then_some((base, disp as i32))
}

/// Whether `size` bytes at `at` have some byte of the dword at `other`.
fn reaches(at: i32, size: u8, other: i32) -> bool {
    let (at, other) = (i64::from(at), i64::from(other));
    at < other + 4 && other < at + i64::from(size)
}

/// An operation that writes in memory.
#[derive(Clone, Copy, Debug)]
pub(super) struct Touch {
    op: u32,
    /// Where, when it is at a displacement from what one definition gives.
    place: Option<Place>,
    /// Whether it certainly writes there, and not something that is known only under a hypothesis.
    sure: bool,
    /// The definition whose value it writes, when that is one.
    puts: Option<DefSite>,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Place {
    base: DefSite,
    disp: i32,
    /// In bytes, 0 when the extent is not fixed.
    size: u8,
    /// The operation that has the base in a register, the write or the addition.
    by: u32,
    /// Whether it has it in the index of its address.
    by_index: bool,
    /// What it takes for that to be the definition.
    values: HypothesisSet,
}

impl Place {
    /// Whether that is the definition without any hypothesis.
    fn sure(&self) -> bool {
        self.values.is_of_the_frame()
    }

    /// Whether it has no byte of the dword at `disp` of the same object.
    fn is_apart(&self, disp: i32) -> bool {
        self.size != 0 && !reaches(self.disp, self.size, disp)
    }

    /// `place`, whose base is what ESP has here.
    fn past(self, place: Place) -> Place {
        Place {
            disp: place.disp.wrapping_add(self.disp),
            size: place.size,
            ..self
        }
    }
}

/// Where the step of ESP by `op` left it, when that was already followed.
fn left_by(
    op: usize,
    closing: &Closing,
    meter: &mut FlowMeter<'_, '_>,
) -> Result<Option<Place>, Stop> {
    meter.charge(search_work(closing.steps.len()))?;
    let at = closing.steps.binary_search_by(|&(step, _)| {
        spend(1);
        (step as usize).cmp(&op)
    });
    Ok(at.ok().map(|at| closing.steps[at].1))
}

/// A place of the memory, by what gives its base and the displacement from there.
type Spot = (DefSite, i32);

/// A write in what an earlier load of the place of the object got.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Through {
    load: DefSite,
    /// Its operation, and that of the write.
    from: usize,
    write: usize,
}

/// The register and the displacement of an address without anything else.
pub(super) fn based(mem: &Mem) -> Option<(Gpr, i32)> {
    let base = base_of(mem).filter(|_| mem.index == NO_REG)?;
    Some((base, mem.disp as i32))
}

/// The base of an address, with an index or not.
pub(super) fn base_of(mem: &Mem) -> Option<Gpr> {
    let plain = mem.bit == NO_REG && mem.segment == Segment::Flat;
    (plain && u32::from(mem.base) < PLACES).then_some(mem.base)
}

/// The index of the address of a write that has a base as well, and what is written. Only the
/// values tell which of the two registers has the object.
fn write_by_index(op: &Op) -> Option<(Gpr, Option<Src>)> {
    let (mem, src) = write_of(op)?;
    let has_both = mem.index != NO_REG && base_of(&mem).is_some();
    has_both.then_some((mem.index, src))
}

/// Where `op` writes in memory and what, when it certainly leaves that there. Not for `push`, which
/// writes only through ESP. A `rep stosd` is given as if it ran once.
pub(super) fn write_of(op: &Op) -> Option<(Mem, Option<Src>)> {
    let (mem, src) = match *op {
        Op::Store { mem, src } => Some((mem, Some(src))),
        Op::XchgMem { reg, mem } => Some((mem, Some(Src::Reg(reg)))),
        Op::Push { .. } | Op::PushAll { .. } => None,
        Op::Generic {
            also: Also::Fills,
            store: Some(mem),
            ..
        } => {
            let whole = View {
                reg: EAX,
                part: Part::Full,
            };
            Some((Mem { size: 4, ..mem }, Some(Src::Reg(whole))))
        }
        _ => transfer::stored(op).map(|mem| (mem, None)),
    }?;
    // One register is the base, whichever way the encoding says it.
    let (base, index) = match mem.base {
        NO_REG if mem.scale == 1 => (mem.index, NO_REG),
        base => (base, mem.index),
    };
    Some((Mem { base, index, ..mem }, src))
}

/// The registers of `op` whose number says where or how much it writes, the index and the base of a
/// write that has both, or ECX of a `rep stosd`.
fn counted(op: &Op) -> Option<[Gpr; 2]> {
    let (mem, _) = write_of(op)?;
    if matches!(
        op,
        Op::Generic {
            also: Also::Fills,
            ..
        }
    ) {
        return Some([ECX; 2]);
    }
    let base = base_of(&mem).filter(|_| mem.index != NO_REG)?;
    Some([mem.index, base])
}

/// The displacement of `mem` from its base, or from its index when that is what the first of the two
/// says. What the other register adds is in it when `numbers`, those of the index and of the base,
/// have it.
fn disp_of(mem: &Mem, [index, base]: [Option<u32>; 2]) -> Option<(bool, i32)> {
    if mem.index == NO_REG || base_of(mem).is_none() {
        return based(mem).map(|(_, disp)| (false, disp));
    }
    let past = |added| mem.disp.wrapping_add(added) as i32;
    if let Some(number) = index {
        let added = number.wrapping_mul(u32::from(mem.scale));
        return Some((false, past(added)));
    }
    let number = base.filter(|_| mem.scale == 1)?;
    Some((true, past(number)))
}

/// The number that `op` writes in `state` and in how many bytes, when the code gives it.
fn number_stored(op: &Op, state: &State) -> Option<(u32, u8)> {
    let (src, size) = match *op {
        Op::Store { mem, src } => (src, mem.size),
        Op::Push { delta: -4, src } => (src?, 4),
        _ => return None,
    };
    let number = match src {
        Src::Imm(number) => number,
        Src::Reg(view) if view.part == Part::Full => number_of(state.reg(view.reg))?,
        _ => return None,
    };
    (1..=4).contains(&size).then_some((number, size))
}

/// The number of `value`, when no hypothesis but the one of the frame gives it.
fn number_of(value: Value) -> Option<u32> {
    match value.kind() {
        Kind::Const(number) if value.hypotheses().is_of_the_frame() => Some(number),
        _ => None,
    }
}

/// Whether the write of `op` happens each time that it runs, a `rep stosd` by its count.
fn happens(op: &Op) -> bool {
    match *op {
        // A `push` of a segment writes at least the low half of its dword.
        Op::Store { .. }
        | Op::XchgMem { .. }
        | Op::Pop { .. }
        | Op::Push { .. }
        | Op::PushAll { .. } => true,
        Op::Generic {
            incomplete,
            also,
            store,
            ..
        } => {
            let repeats = matches!(also, Also::Steps(_)) && store.is_some_and(|mem| mem.size == 0);
            !incomplete && !repeats && also != Also::MayStore
        }
        _ => false,
    }
}

/// The numbers of [`Read::numbers_before`] in one block, by the operations.
#[derive(Debug, Default)]
pub(super) struct Counts {
    block: Option<usize>,
    found: Vec<(u32, [Option<u32>; 2])>,
}

impl Counts {
    /// A block of another function can have the same number.
    pub(super) fn forget(&mut self) {
        self.block = None;
    }
}

/// What the searches fill again for each list.
#[derive(Debug, Default)]
pub(super) struct Room {
    /// The list, in order.
    origins: Vec<(DefSite, Origin)>,
    /// The object of each write of a table, and the place that each one was loaded from, in order.
    aims: Vec<DefSite>,
    places: Vec<Spot>,
    /// What the indexes of [`Closing::indexes`] have, in order.
    indexes: Vec<DefSite>,
    /// Each block with one that goes on to it, and whether that is by an exception. None until a
    /// search needs them.
    before: Vec<(u32, u32, bool)>,
    /// The last turn in which the end of each block was looked at, for each [`Step`], and the turn
    /// of now.
    seen: Vec<u32>,
    turn: u32,
    open: Vec<(usize, Step)>,
    /// The last writes, by their positions in `touches`.
    found: Vec<u32>,
    /// Those of them through an earlier load, by that load.
    through: Vec<Through>,
    /// The operations of the blocks looked at that write only below what the caller has, and the
    /// part of each block there.
    own: Vec<(u32, Apart)>,
    /// The writes that a way got to and that are of the object only if something else holds, each
    /// with its number and with that.
    supposed: Vec<(u32, u32, HypothesisSet)>,
    /// The writes after them that can be anywhere, each with its number and in how many bytes.
    later: Vec<(u32, u32, u8)>,
    looked: Vec<(u32, u32)>,
    numbers: Numbers,
}

/// Whether the function puts what `site` gives in a field that the list reads.
fn is_put(site: DefSite, closing: &Closing, meter: &mut FlowMeter<'_, '_>) -> Result<bool, Stop> {
    if closing.puts.is_empty() {
        return Ok(false);
    }
    meter.charge(search_work(closing.puts.len()))?;
    Ok(closing.puts.binary_search(&site).is_ok())
}

/// What is known of a write that is not known to be in an object.
#[derive(Clone, Copy, Debug, Default)]
struct Apart {
    /// All of it is in the frame of the function, below what the caller has.
    is_own: bool,
    /// The number that it writes and in how many bytes, when the code gives it.
    number: Option<(u32, u8)>,
}

/// The values of the registers in one block, a number for each. The first ones are of the entry of
/// the block, by register. Each call gives every register another one, since what it keeps is only
/// supposed.
#[derive(Debug, Default)]
struct Numbers {
    block: Option<usize>,
    /// Of what [`Read::regs_of`] says of each operation.
    ops: Vec<(u32, [Id; 2])>,
    /// Those of the end of the block.
    end: [Id; GPRS],
}

impl Numbers {
    fn of(
        &self,
        op: u32,
        by_index: bool,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Option<[Id; 2]>, Stop> {
        meter.charge(search_work(self.ops.len()))?;
        let at = self.ops.partition_point(|&(other, _)| {
            spend(1);
            other < op
        });
        let found = self.ops.get(at + usize::from(by_index));
        Ok(found
            .filter(|(other, _)| *other == op)
            .map(|&(_, regs)| regs))
    }
}

impl Read<'_> {
    /// Finds what the function writes, when some of it may be in an object of the list, and adds
    /// to the list what tells where.
    pub(super) fn find_writes(
        &self,
        found: &[Option<Defined>],
        asked: &dyn Fn(usize) -> (u32, Option<Gpr>),
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        // A way that the flow does not show may have no write.
        if !self.flow.exhaustive() {
            return Ok(());
        }
        if self.program.first_dwords.is_changed {
            self.find_changed(found, asked, closing, meter)?;
        }
        let (listed, has_more) = self.program.first_dwords.list();
        let rest = match listed.last() {
            Some(&last) if has_more => last as usize + 1..self.program.ops.len(),
            None if !self.moves_stack() => return Ok(()),
            _ => 0..0,
        };
        meter.charge(closing.origins.len() as u64)?;
        let mut loads = 0u64;
        for (_, origin) in &closing.origins {
            if let Origin::Load { disp, .. } = origin {
                loads |= 1 << (disp >> 2 & 63);
            }
        }
        for at in 0..closing.origins.len() {
            let (site, origin) = closing.origins[at];
            if matches!(origin, Origin::Load { .. })
                && let Some(op) = self.op_of(site, meter)?
                && let Some(stored) = self.put_before(op, closing, meter)?
                && let Definitions::One(site) = stored.from
            {
                let budget = meter.budget.parent_mut();
                budget.push(&mut closing.puts, site)?;
            }
        }
        meter.budget.parent_mut().sort(closing.puts.len())?;
        sort_held(&mut closing.puts);
        closing.puts.dedup();
        let mut useful = self.moves_stack();
        for op in listed.iter().map(|&op| op as usize).chain(rest) {
            if useful {
                break;
            }
            useful = self.may_be_useful(op, loads, closing, meter)?
                && self.is_useful(op, closing, meter)?;
        }
        if !useful {
            return Ok(());
        }
        for op in 0..self.program.ops.len() {
            if let Some(touch) = self.touch_of(op, closing, meter)? {
                self.note_lost(&touch, closing, meter)?;
                let budget = meter.budget.parent_mut();
                budget.push(&mut closing.touches, touch)?;
            }
        }
        for at in 0..closing.touches.len() + closing.indexes.len() {
            let base = match closing.touches.get(at) {
                Some(touch) => touch.place.map(|place| place.base),
                None => Some(closing.indexes[at - closing.touches.len()]),
            };
            if let Some(base) = base
                && let Some(op) = self.op_of(base, meter)?
                && matches!(
                    self.program.ops[op],
                    Op::Move {
                        src: Src::Load(_),
                        ..
                    }
                )
            {
                let id = self.id_of(base, meter)?;
                closing.need(id, base, meter.budget.parent_mut())?;
            }
        }
        for at in 0..closing.puts.len() {
            let site = closing.puts[at];
            let id = self.id_of(site, meter)?;
            closing.need(id, site, meter.budget.parent_mut())?;
        }
        Ok(())
    }

    /// Whether [`Read::is_useful`] can hold for `op`, by the instructions just before it. `loads`
    /// has a bit for each remainder of 64 of the displacements of the list, in dwords.
    fn may_be_useful(
        &self,
        op: usize,
        loads: u64,
        closing: &Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<bool, Stop> {
        meter.charge(1)?;
        let what = &self.program.ops[op];
        if let Some((which, _)) = self.table_left(op) {
            return self.may_have_object([EAX, EDX][which], op, loads, closing, meter);
        }
        let written = write_of(what).filter(|_| happens(what));
        let Some(base) = written.and_then(|(mem, _)| base_of(&mem)) else {
            return Ok(false);
        };
        if self.may_have_object(base, op, loads, closing, meter)? {
            return Ok(true);
        }
        match write_by_index(what) {
            Some((index, _)) => self.may_have_object(index, op, loads, closing, meter),
            None => Ok(false),
        }
    }

    /// Whether `reg` may have an object of the list before `op`. It reads no block whole, since
    /// most functions write in memory and few of them in an object.
    fn may_have_object(
        &self,
        mut reg: Gpr,
        op: usize,
        loads: u64,
        closing: &Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<bool, Stop> {
        const LOOKED: usize = 16;
        let program = self.program;
        let first = program.blocks[self.block_of(op, meter)?].first_op as usize;
        for at in (first..op).rev().take(LOOKED) {
            meter.charge(1)?;
            let before = &program.ops[at];
            let id = operation(program.blocks.len(), at) + Id::from(reg);
            if matches!(before, Op::Call { .. }) {
                // It may keep the register.
                if closing.has(id) {
                    return Ok(true);
                }
                if [EAX, ECX, EDX].contains(&reg) {
                    return Ok(false);
                }
                continue;
            }
            if before.written() & 1 << reg == 0 {
                continue;
            }
            return Ok(match *before {
                Op::Move {
                    src: Src::Reg(from),
                    dst,
                } if dst.part == Part::Full && from.part == Part::Full => {
                    reg = from.reg;
                    continue;
                }
                Op::Move {
                    src: Src::Load(mem),
                    ..
                } => match based(&mem) {
                    Some((EBP, _)) => true,
                    Some((_, disp)) => loads & 1 << (disp >> 2 & 63) != 0,
                    // What the function stores there can only be read just after.
                    None => {
                        at > first
                            && matches!(program.ops[at - 1], Op::Store { mem: to, .. } if to == mem)
                    }
                },
                _ if addition(before).is_some() || !closing.puts.is_empty() => true,
                _ => closing.has(id),
            });
        }
        Ok(true)
    }

    /// Whether `op` certainly writes in the first dword of what can be an object of the list, by a
    /// definition of the list or by a load, which can be of the same place.
    fn is_useful(
        &self,
        op: usize,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<bool, Stop> {
        let Some(Touch { place, sure, .. }) = self.touch_of(op, closing, meter)? else {
            return Ok(false);
        };
        let Some(place) = place.filter(|_| sure) else {
            let index = self.lost_index(op, place.is_some(), closing, meter)?;
            return match index {
                Some(index) => self.may_be_object(index, closing, meter),
                None => Ok(false),
            };
        };
        if place.is_apart(0) {
            return Ok(false);
        }
        self.may_be_object(place.base, closing, meter)
    }

    /// Whether what `site` gives can be an object of the list.
    fn may_be_object(
        &self,
        site: DefSite,
        closing: &Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<bool, Stop> {
        if closing.has(self.id_of(site, meter)?) || is_put(site, closing, meter)? {
            return Ok(true);
        }
        let made = self.op_of(site, meter)?.map(|op| &self.program.ops[op]);
        Ok(matches!(
            made,
            Some(Op::Move {
                src: Src::Load(_),
                ..
            })
        ))
    }

    /// What gives the index of the write of `op`, when what the base adds to it is not known.
    fn lost_index(
        &self,
        op: usize,
        is_known: bool,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Option<DefSite>, Stop> {
        if is_known || write_by_index(&self.program.ops[op]).is_none() {
            return Ok(None);
        }
        let [index, _] = self.look_by(op, true, closing, meter)?;
        Ok(match index.from {
            Definitions::One(site) => Some(site),
            _ => None,
        })
    }

    /// Notes the number that `touch` puts in the first dword of what a place of the frame has.
    fn note_table(
        &self,
        touch: &Touch,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        let Some(Place {
            base,
            disp: 0,
            size: 4,
            ..
        }) = touch.place
        else {
            return Ok(());
        };
        let ops = &self.program.ops;
        let number = match (write_of(&ops[touch.op as usize]), touch.puts) {
            (Some((_, Some(Src::Imm(number)))), _) => Some(number),
            (_, Some(site)) => match self.op_of(site, meter)?.map(|op| &ops[op]) {
                Some(&Op::Move {
                    src: Src::Imm(number),
                    ..
                }) => Some(number),
                _ => None,
            },
            _ => None,
        };
        if let Some(number) = number
            && let Some(op) = self.op_of(base, meter)?
            && of_frame(&ops[op]).is_some()
            && closing.tables.last() != Some(&number)
        {
            meter
                .budget
                .parent_mut()
                .push(&mut closing.tables, number)?;
        }
        Ok(())
    }

    /// Notes a write that can be of the table of an object with nothing that tells it. That is a
    /// `push` where ESP is what the function put there in a way that is not followed, one with the
    /// object in the index and something not known in the base, and one of the table of a class in
    /// what a place of the frame has.
    fn note_lost(
        &self,
        touch: &Touch,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        let op = touch.op as usize;
        if let Some(index) = self.lost_index(op, touch.place.is_some(), closing, meter)? {
            let budget = meter.budget.parent_mut();
            budget.push(&mut closing.indexes, index)?;
        }
        self.note_table(touch, closing, meter)?;
        let what = &self.program.ops[op];
        let is_push = self.moves_stack() && matches!(what, Op::Push { .. } | Op::PushAll { .. });
        if is_push {
            closing.is_lost |= match touch.place {
                None => true,
                Some(place) => match (place.base, self.op_of(place.base, meter)?) {
                    (DefSite::Operation(_, ESP), Some(op)) => {
                        !matches!(self.program.ops[op], Op::Call { .. } | Op::Pop { .. })
                    }
                    (DefSite::Operation(_, EBP), Some(_)) => true,
                    _ => false,
                },
            };
        }
        Ok(())
    }

    /// What `op` writes, if it writes in memory.
    fn touch_of(
        &self,
        op: usize,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Option<Touch>, Stop> {
        meter.charge(1)?;
        let mut touch = Touch {
            op: op as u32,
            place: None,
            sure: false,
            puts: None,
        };
        let what = &self.program.ops[op];
        if let Some((which, _)) = self.table_left(op) {
            let base = self.look(op, closing, meter)?[which];
            if let Definitions::One(from) = base.from {
                touch.sure = true;
                touch.place = Some(Place {
                    base: from,
                    disp: 0,
                    size: 4,
                    by: op as u32,
                    by_index: false,
                    values: base.values,
                });
            }
            return Ok(Some(touch));
        }
        let (mut mem, src) = match *what {
            Op::Call { summary } if self.writes_nothing(summary) => return Ok(None),
            Op::Push { .. } | Op::PushAll { .. } if !self.moves_stack() => {
                return Ok(Some(touch));
            }
            Op::Push { delta, src } => (Mem::stack(delta, delta.unsigned_abs() as u8), src),
            Op::PushAll { delta } => (Mem::stack(delta, delta.unsigned_abs() as u8), None),
            _ => match write_of(what) {
                Some(write) => write,
                None => return Ok(None),
            },
        };
        let fills = matches!(
            what,
            Op::Generic {
                also: Also::Fills,
                ..
            }
        );
        let numbers = self.numbers_before(op, closing, meter)?;
        // One dword is the same in both directions.
        if fills && numbers[0] != Some(1) {
            mem.size = 0;
        }
        let Some((by_index, disp)) = disp_of(&mem, numbers) else {
            return Ok(Some(touch));
        };
        let [base, stored] = self.look_by(op, by_index, closing, meter)?;
        if let Definitions::One(from) = base.from {
            let place = Place {
                base: from,
                disp,
                size: mem.size,
                by: op as u32,
                by_index,
                values: base.values,
            };
            let place = self.below_stack(place, closing, meter)?;
            touch.place = Some(self.without_addition(place, closing, meter)?);
        }
        touch.puts = match (src, stored.from) {
            (Some(Src::Reg(view)), Definitions::One(site)) if view.part == Part::Full => Some(site),
            _ => None,
        };
        touch.sure = mem.size != 0
            && happens(what)
            && (!matches!(src, Some(Src::Reg(_))) || stored.values.is_of_the_frame());
        Ok(Some(touch))
    }

    /// The numbers that the registers of [`counted`] have before `op` whatever the caller does, when
    /// the code gives them. A block is read once for all of its writes, which are asked in order.
    fn numbers_before(
        &self,
        op: usize,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<[Option<u32>; 2], Stop> {
        if counted(&self.program.ops[op]).is_none() {
            return Ok([None; 2]);
        }
        let at = self.block_of(op, meter)?;
        if closing.counts.block != Some(at) {
            self.count_in(at, &mut closing.counts, meter)?;
        }
        let found = &closing.counts.found;
        meter.charge(search_work(found.len()))?;
        let place = found.binary_search_by(|(other, _)| {
            spend(1);
            (*other as usize).cmp(&op)
        });
        Ok(place.map_or([None; 2], |place| found[place].1))
    }

    fn count_in(
        &self,
        at: usize,
        counts: &mut Counts,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        let block = &self.program.blocks[at];
        let (entry, ops) = (&self.solution.states[at], self.program.ops(block));
        counts.block = None;
        counts.found.clear();
        meter.charge(ops.len() as u64)?;
        // The registers written so far, and past the last operation that reads one of them.
        let (mut changed, mut steps) = (0, 0);
        for (index, op) in ops.iter().enumerate() {
            if let Some(regs) = counted(op) {
                let id = block.first_op + index as u32;
                let numbers = regs.map(|reg| number_of(entry.reg(reg)));
                let budget = meter.budget.parent_mut();
                budget.push(&mut counts.found, (id, numbers))?;
                if regs.iter().any(|reg| changed & 1 << reg != 0) {
                    steps = index + 1;
                }
            }
            changed |= match op {
                Op::Call { .. }
                | Op::Generic {
                    incomplete: true, ..
                } => u8::MAX,
                _ => op.written(),
            };
        }
        if steps != 0 {
            let mut found = counts.found.iter_mut().peekable();
            self.each_state(at, steps, meter, |index, state, _| {
                if let Some((_, numbers)) = found.next_if(|(op, _)| *op as usize == index)
                    && let Some(regs) = counted(&self.program.ops[index])
                {
                    *numbers = regs.map(|reg| number_of(state.reg(reg)));
                }
                Ok(())
            })?;
        }
        counts.block = Some(at);
        Ok(())
    }

    /// Lists where the function has the address of a table, when what some write leaves is not a
    /// number.
    pub(super) fn list_sources(
        &self,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        meter.charge(closing.written.len() as u64)?;
        let is_open = |one: &Written| {
            use WrittenValue as W;
            matches!(one.value, W::Register(_) | W::Unknown)
        };
        if !closing.written.iter().any(is_open) {
            return Ok(());
        }
        let sources = &mut closing.sources;
        let program = self.program;
        meter.charge((program.ops.len() + program.succs.len() + program.blocks.len()) as u64)?;
        let goes_back = program.blocks.iter().enumerate().any(|(at, block)| {
            let mut succs = program.succs(block).iter();
            succs.any(|succ| succ.target as usize <= at)
        });
        for (at, op) in program.ops.iter().enumerate() {
            let site = if goes_back { 0 } else { program.sites[at] };
            let number = match *op {
                Op::Move {
                    src: Src::Imm(value),
                    ..
                }
                | Op::Store {
                    src: Src::Imm(value),
                    ..
                }
                | Op::Push {
                    src: Some(Src::Imm(value)),
                    ..
                } => self.is_address(at, meter)?.then_some(value),
                Op::Lea {
                    base: NO_REG,
                    index: NO_REG,
                    disp,
                    ..
                } => Some(disp),
                _ => None,
            };
            // What an instruction changes in place goes nowhere else.
            let read = match *op {
                Op::Generic { load, store, .. } if load != store => load,
                Op::Generic { .. } | Op::Store { .. } => None,
                _ => {
                    let mut first = None;
                    transfer::memory_operands(op, |mem| first = first.or(Some(mem)));
                    first
                }
            };
            let budget = meter.budget.parent_mut();
            if let Some(number) = number {
                budget.push(sources, TableSource::Address(number))?;
            }
            let Some(mem) = read else {
                continue;
            };
            match based(&mem) {
                Some((EBP | ESP, _)) => {}
                Some((_, disp)) => {
                    if mem.size == 0 || reaches(disp, mem.size, 0) {
                        let site = Va(self.base + u64::from(site));
                        budget.push(sources, TableSource::Object(site))?;
                    }
                }
                None if mem.base == NO_REG && mem.index == NO_REG => {
                    for past in (0..u32::from(mem.size.max(1))).step_by(4) {
                        let at = Va(u64::from(mem.disp.wrapping_add(past)));
                        budget.push(sources, TableSource::Cell(at))?;
                    }
                }
                // It may read the first dword of an object.
                None => {
                    let site = Va(self.base + u64::from(site));
                    budget.push(sources, TableSource::Object(site))?;
                }
            }
        }
        Ok(())
    }

    /// What `touch` leaves in the first dword of its object, `None` when that is known only under
    /// a hypothesis or can be any table.
    fn value_of(
        &self,
        touch: &Touch,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Option<WrittenValue>, Stop> {
        meter.charge(1)?;
        let op = touch.op as usize;
        if let Some((_, number)) = self.table_left(op) {
            return Ok(Some(WrittenValue::Address(number)));
        }
        let is_whole = matches!(
            touch.place,
            Some(Place {
                disp: 0,
                size: 4,
                ..
            })
        );
        // `None` for a `pop`, which leaves what is at ESP.
        let written = match self.program.ops[op] {
            Op::Push { src, .. } => src,
            ref what => write_of(what).and_then(|(_, src)| src),
        };
        let from = match written {
            _ if is_whole && matches!(self.program.ops[op], Op::Pop { .. }) => None,
            Some(Src::Imm(value)) if is_whole => {
                let is_none = self.relocations.required() == Some(true);
                return Ok(Some(match is_none && !self.is_address(op, meter)? {
                    true => WrittenValue::Number(value),
                    false => WrittenValue::Address(value),
                }));
            }
            Some(Src::Reg(view)) if is_whole && view.part == Part::Full => Some(view.reg),
            _ => return Ok(Some(WrittenValue::Unknown)),
        };
        if from.is_some() {
            let [_, stored] = self.look(op, closing, meter)?;
            if self.is_told(&stored, meter)? {
                return Ok(Some(WrittenValue::Register(stored)));
            }
        }
        let at = self.block_of(op, meter)?;
        let steps = op + 1 - self.program.blocks[at].first_op as usize;
        let mut value = None;
        self.each_state(at, steps, meter, |index, state, cx| {
            if index == op {
                value = Some(match from {
                    Some(reg) => state.reg(reg),
                    None => transfer::load(state, Mem::stack(0, 4), self.program.sites[op], cx)?,
                });
            }
            Ok(())
        })?;
        let sets = &self.solution.sets;
        let is_number = |value: &Value| matches!(value.kind(), Kind::Const(_));
        Ok(value.and_then(|value| match value.kind() {
            Kind::Const(number) if value.hypotheses().is_of_the_frame() => {
                Some(WrittenValue::Address(number))
            }
            // It comes from outside of the function, and can be any table.
            Kind::Entry { .. } | Kind::Arg { .. } | Kind::Origin { .. } => None,
            Kind::Set(id) if !sets.atoms(id).iter().all(is_number) => None,
            // It can be a value that the frame kept.
            _ => value
                .hypotheses()
                .is_empty()
                .then_some(WrittenValue::Unknown),
        }))
    }

    /// Whether the origins of the definitions of `value` say all that is known of it.
    fn is_told(&self, value: &Reaching, meter: &mut FlowMeter<'_, '_>) -> Result<bool, Stop> {
        for &site in value.sites() {
            let Some(op) = self.op_of(site, meter)? else {
                continue;
            };
            let is_told = match &self.program.ops[op] {
                Op::Call { .. } => true,
                Op::Move { dst, src } => {
                    dst.part == Part::Full
                        && matches!(src, Src::Imm(_) | Src::Load(_))
                        && of_frame(&self.program.ops[op]).is_none()
                }
                _ => false,
            };
            if !is_told {
                return Ok(false);
            }
        }
        Ok(!value.sites().is_empty())
    }

    /// Finds the last writes of what the list reads from `from` on, with what they write in the
    /// list. `asked` has the address of each question with the definitions that answer it.
    pub(super) fn match_writes(
        &self,
        from: usize,
        asked: &[(u32, Option<Reaching>)],
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        let budget: &mut Budget = meter.budget.parent_mut();
        let count = closing.origins.len();
        budget.work(count as u64)?;
        let mut room = std::mem::take(&mut closing.room);
        room.origins.clear();
        room.before.clear();
        room.own.clear();
        room.looked.clear();
        room.seen.clear();
        room.numbers.block = None;
        budget.allocate(&mut room.looked, self.program.blocks.len())?;
        room.looked.resize(self.program.blocks.len(), UNREAD);
        budget.allocate(&mut room.origins, count)?;
        room.origins.extend_from_slice(&closing.origins);
        budget.sort(count)?;
        sort_by_key(&mut room.origins, budget, |&(site, _)| site)?;
        self.follow_places(&mut room.origins, closing, meter)?;
        let mut ways = Ways {
            read: self,
            touches: std::mem::take(&mut closing.touches),
            room,
        };
        ways.aim(&closing.indexes, meter)?;
        for at in from..count {
            meter.charge(1)?;
            let (site, origin) = closing.origins[at];
            if let Origin::Load { base, .. } = origin
                && let Some(op) = self.op_of(site, meter)?
            {
                let reader = (Reader::Load(site), op, &base);
                self.keep_last(reader, &mut ways, closing, meter)?;
            }
        }
        for (at, (va, read)) in asked.iter().enumerate() {
            if let Some(read) = read {
                let reader = (Reader::Asked(at as u32), self.op_at(*va, meter)?, read);
                self.keep_last(reader, &mut ways, closing, meter)?;
            }
        }
        (closing.touches, closing.room) = (ways.touches, ways.room);
        Ok(())
    }

    fn keep_last(
        &self,
        (to, op, base): (Reader, usize, &Reaching),
        ways: &mut Ways<'_, '_>,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        let is_found = ways.find(op, base, meter)?;
        for &(op, number, needs) in &ways.room.supposed {
            let written = Written {
                to,
                at: Va(self.base + u64::from(self.program.sites[op as usize])),
                value: WrittenValue::Supposed { number, needs },
            };
            let budget = meter.budget.parent_mut();
            budget.push(&mut closing.written, written)?;
        }
        if !is_found {
            let is_lost = closing.is_lost || ways.is_by_index(base, meter)?;
            let lost = is_lost.then_some(WrittenValue::Lost);
            let tables = closing.tables.iter().copied().map(WrittenValue::Elsewhere);
            for value in lost.into_iter().chain(tables) {
                let at = Va(self.base);
                let written = Written { to, at, value };
                let budget = meter.budget.parent_mut();
                budget.push(&mut closing.written, written)?;
            }
            return Ok(());
        }
        let first = closing.written.len();
        for at in 0..ways.room.found.len() {
            let touch = ways.touches[ways.room.found[at] as usize];
            let Some(value) = self.value_of(&touch, closing, meter)? else {
                closing.written.truncate(first);
                return Ok(());
            };
            if let WrittenValue::Register(value) = value {
                for &site in value.sites() {
                    let id = self.id_of(site, meter)?;
                    closing.need(id, site, meter.budget.parent_mut())?;
                }
            }
            let written = Written {
                to,
                at: Va(self.base + u64::from(self.program.sites[touch.op as usize])),
                value,
            };
            let budget = meter.budget.parent_mut();
            budget.push(&mut closing.written, written)?;
        }
        for &(op, number, size) in &ways.room.later {
            let written = Written {
                to,
                at: Va(self.base + u64::from(self.program.sites[op as usize])),
                value: WrittenValue::Later { number, size },
            };
            let budget = meter.budget.parent_mut();
            budget.push(&mut closing.written, written)?;
        }
        Ok(())
    }

    /// Puts in `origins` where the loads of a place of the frame that the states lost read, and
    /// what a load of a fixed address, or of a field, gets from the write before it.
    fn follow_places(
        &self,
        origins: &mut [(DefSite, Origin)],
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        for (site, origin) in origins {
            let is_cell = match origin {
                Origin::Cell { .. } | Origin::Load { .. } => true,
                Origin::Held { entry, .. } if entry.values.is_of_the_frame() => continue,
                Origin::Held { .. } | Origin::Stored { .. } | Origin::Unfollowed(_) => false,
                _ => continue,
            };
            let Some(op) = self.op_of(*site, meter)? else {
                continue;
            };
            if is_cell {
                let stored = match origin {
                    Origin::Load { .. } => self.put_before(op, closing, meter)?,
                    _ => self.stored_before(op, closing, meter)?,
                };
                if let Some(stored) = stored {
                    let reach = HypothesisSet::EMPTY;
                    *origin = Origin::Held {
                        entry: stored,
                        reach,
                    };
                }
            } else if let Some(mem) = of_frame(&self.program.ops[op])
                && let Some((EBP, disp)) = based(&mem)
            {
                let [base, _] = self.look(op, closing, meter)?;
                *origin = Origin::Load { base, disp };
            }
        }
        Ok(())
    }

    /// What the last write before the load of a fixed address by `op` left there, when it is in the
    /// block and of a register with one definition.
    fn stored_before(
        &self,
        op: usize,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Option<Reaching>, Stop> {
        meter.charge(search_work(closing.touches.len()))?;
        let next = closing.touches.partition_point(|touch| {
            spend(1);
            (touch.op as usize) < op
        });
        let Some(before) = next
            .checked_sub(1)
            .map(|at| closing.touches[at].op as usize)
        else {
            return Ok(None);
        };
        let (
            Op::Store {
                mem,
                src: Src::Reg(view),
            },
            Op::Move {
                src: Src::Load(loaded),
                ..
            },
        ) = (&self.program.ops[before], &self.program.ops[op])
        else {
            return Ok(None);
        };
        if mem != loaded || view.part != Part::Full {
            return Ok(None);
        }
        if self.block_of(before, meter)? != self.block_of(op, meter)? {
            return Ok(None);
        }
        let [_, stored] = self.look(before, closing, meter)?;
        let is_one = matches!(stored.from, Definitions::One(_)) && stored.values.is_of_the_frame();
        Ok(is_one.then_some(stored))
    }

    /// What the load of a field by `op` gets, when its block put it there from a register with one
    /// definition. Between the two, what the block writes through registers is another part of the
    /// object that has the field, or the table of the one that is there. That one has its table in
    /// its first dword, so the field is not there too.
    fn put_before(
        &self,
        op: usize,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Option<Reaching>, Stop> {
        let program = self.program;
        let Op::Move {
            src: Src::Load(field),
            ..
        } = &program.ops[op]
        else {
            return Ok(None);
        };
        let Some((base, disp)) = based(field).filter(|(base, _)| ![EBP, ESP].contains(base)) else {
            return Ok(None);
        };
        let first = program.blocks[self.block_of(op, meter)?].first_op as usize;
        let mut object = None;
        for at in (first..op).rev() {
            meter.charge(1)?;
            let before = &program.ops[at];
            let used = 1 << base | object.map_or(0, |reg: Gpr| 1 << reg);
            let is_other = matches!(
                before,
                Op::Call { .. }
                    | Op::Push { .. }
                    | Op::PushAll { .. }
                    | Op::Generic {
                        incomplete: true,
                        ..
                    }
            );
            if is_other || before.written() & used != 0 {
                return Ok(None);
            }
            let Some((mem, _)) = write_of(before) else {
                continue;
            };
            match based(&mem) {
                Some((from, at)) if from == base && mem.size != 0 => {
                    if !reaches(at, mem.size, disp) {
                        continue;
                    }
                }
                Some((from, 0)) if mem.size == 4 && object.is_none_or(|reg| reg == from) => {
                    object = Some(from);
                    continue;
                }
                _ => return Ok(None),
            }
            let is_put = matches!(*before, Op::Store { src: Src::Reg(view), .. }
                if view.part == Part::Full && object.is_none_or(|reg| reg == view.reg));
            if !is_put || (mem.disp, mem.size) != (field.disp, field.size) {
                return Ok(None);
            }
            let [_, stored] = self.look(at, closing, meter)?;
            let is_one = matches!(stored.from, Definitions::One(_));
            return Ok((is_one && stored.values.is_of_the_frame()).then_some(stored));
        }
        Ok(None)
    }

    /// The number that the routine of the call `op` leaves in the first dword of what it receives,
    /// and in which of the two registers that are read there it receives that.
    fn table_left(&self, op: usize) -> Option<(usize, u32)> {
        let &Op::Call { summary } = &self.program.ops[op] else {
            return None;
        };
        number_left(self.program.summaries.get(summary as usize)?, 0)
    }

    /// Finds the readers of an object that get from it the number that was written there just before.
    /// A write of the table through a register with the definition of the reader is found with the
    /// other ones.
    fn find_changed(
        &self,
        found: &[Option<Defined>],
        asked: &dyn Fn(usize) -> (u32, Option<Gpr>),
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        for at in 0..closing.origins.len() {
            meter.charge(1)?;
            let (site, origin) = closing.origins[at];
            if let Origin::Load { base, disp } = origin
                && let Some(op) = self.op_of(site, meter)?
                && let Op::Move {
                    src: Src::Load(mem),
                    ..
                } = &self.program.ops[op]
                && let Some((reg, _)) = based(mem)
            {
                let to = match disp {
                    0 => Reader::Load(site),
                    _ => Reader::Field(site),
                };
                self.note_changed(to, (op, reg, &base), disp, closing, meter)?;
            }
        }
        for (at, found) in found.iter().enumerate() {
            meter.charge(1)?;
            if let Some(found) = found
                && let (rva, Some(reg)) = asked(at)
            {
                let base = Reaching {
                    from: found.definitions,
                    values: found.values,
                };
                let op = self.op_at(rva, meter)?;
                let to = Reader::Asked(at as u32);
                self.note_changed(to, (op, reg, &base), 0, closing, meter)?;
            }
        }
        Ok(())
    }

    fn note_changed(
        &self,
        to: Reader,
        reader: (usize, Gpr, &Reaching),
        disp: i32,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        if let Some((at, value)) = self.left_before(reader, disp, closing, meter)? {
            let at = Va(self.base + u64::from(self.program.sites[at]));
            let budget = meter.budget.parent_mut();
            budget.push(&mut closing.written, Written { to, at, value })?;
        }
        Ok(())
    }

    /// The write that left a number at `disp` of the object of the reader, with the number, when it
    /// is in the block of the reader and nothing between the two writes in memory. It is of the
    /// function or of a routine that it calls. What tells that both have one object is all in what
    /// the object rests on, or the number is only supposed.
    fn left_before(
        &self,
        (op, reg, base): (usize, Gpr, &Reaching),
        disp: i32,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Option<(usize, WrittenValue)>, Stop> {
        let program = self.program;
        if op >= program.ops.len() || !matches!(base.from, Definitions::One(_)) {
            return Ok(None);
        }
        let first = program.blocks[self.block_of(op, meter)?].first_op as usize;
        for at in (first..op).rev() {
            meter.charge(1)?;
            let before = &program.ops[at];
            let (holder, number) = match *before {
                Op::Call { summary } if self.writes_nothing(summary) => continue,
                Op::Call { summary } => {
                    let Some(summary) = program.summaries.get(summary as usize) else {
                        return Ok(None);
                    };
                    meter.charge(summary.left.writes().len() as u64)?;
                    let holder = match by_argument(summary) {
                        Some(argument) => Some((Holder::Word(argument), left_at(summary, disp))),
                        None => number_left(summary, disp)
                            .map(|(which, number)| (Holder::Read(which), Some(number))),
                    };
                    let Some((holder, Some(number))) = holder else {
                        return Ok(None);
                    };
                    (holder, Some(number))
                }
                _ if left::touches(before) => {
                    let write = write_of(before).filter(|_| happens(before) && disp != 0);
                    let is_there = |mem: &Mem| {
                        let at = based(mem).filter(|(base, _)| ![EBP, ESP].contains(base));
                        mem.size == 4 && at.is_some_and(|(_, at)| at == disp)
                    };
                    if !write.is_some_and(|(mem, _)| is_there(&mem)) {
                        return Ok(None);
                    }
                    (Holder::Read(0), None)
                }
                _ => continue,
            };
            let mut same = None;
            if let Holder::Read(which) = holder {
                let given = self.look(at, closing, meter)?[which];
                if given.from == base.from {
                    if disp == 0 {
                        return Ok(None);
                    }
                    same = Some((given.values, base.values));
                }
            }
            if same.is_none() {
                same = self.shares((at, holder), (op, reg, base), closing, meter)?;
            }
            let Some((needs, rests)) = same else {
                return Ok(None);
            };
            // What the function puts in a field that is known to be the same one denies nothing,
            // since what creates the object may change its table later.
            let number = match number {
                None if needs.is_subset(rests) => None,
                None => self.number_put(at, meter)?,
                number => number,
            };
            return Ok(number.map(|number| (at, left_under(number, needs, rests))));
        }
        Ok(None)
    }

    /// The dword that the store `op` puts, when the code gives it.
    fn number_put(&self, op: usize, meter: &mut FlowMeter<'_, '_>) -> Result<Option<u32>, Stop> {
        let block = self.block_of(op, meter)?;
        let first = self.program.blocks[block].first_op as usize;
        let mut number = None;
        self.each_state(block, op + 1 - first, meter, |index, state, _| {
            if index == op {
                number = number_stored(&self.program.ops[op], state);
            }
            Ok(())
        })?;
        Ok(number.map(|(number, _)| number))
    }

    /// The load of a dword of the frame that gives `site`, with its place there.
    fn loaded_by(
        &self,
        site: DefSite,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Option<(usize, Mem)>, Stop> {
        let op = self.op_of(site, meter)?;
        let loaded = op.and_then(|op| Some((op, of_frame(&self.program.ops[op])?)));
        Ok(loaded.filter(|(_, mem)| mem.size == 4))
    }

    /// What it takes for what the write `write` goes through to be the object of the reader `op`,
    /// which has it in `reg` in the same block, and what that object rests on. The two are one when
    /// both were loaded from one place of the frame, the one of the reader after the write, or when
    /// both have one value.
    fn shares(
        &self,
        (write, holder): (usize, Holder),
        (op, reg, base): (usize, Gpr, &Reaching),
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Option<(HypothesisSet, HypothesisSet)>, Stop> {
        let Definitions::One(site) = base.from else {
            return Ok(None);
        };
        meter.charge(closing.origins.len() as u64)?;
        let rests = closing.origins.iter().find(|(own, _)| *own == site);
        let rests = base.values.union(match rests {
            Some((_, Origin::Held { entry, reach })) => entry.values.union(*reach),
            Some((_, Origin::Stored { value, reach, .. })) => value.values.union(*reach),
            _ => HypothesisSet::EMPTY,
        });
        let after = self.loaded_by(site, meter)?.filter(|&(at, _)| at > write);
        let (through, before) = match holder {
            Holder::Word(_) => (None, None),
            Holder::Read(which) => {
                let read = reads_of(&self.program.ops[write]).map(|regs| regs[which]);
                let before = match self.look(write, closing, meter)?[which].from {
                    Definitions::One(site) => self.loaded_by(site, meter)?,
                    _ => None,
                };
                (read, before.filter(|&(at, _)| at < write))
            }
        };
        let sets = &self.solution.sets;
        let block = self.block_of(op, meter)?;
        let first = self.program.blocks[block].first_op as usize;
        // The place of the frame that has the object, and what tells that.
        let mut place: Option<(i32, HypothesisSet)> = None;
        let mut given: Option<(Value, HypothesisSet)> = None;
        let (mut by_place, mut by_value) = (None, None);
        self.each_state(block, op + 1 - first, meter, |index, state, cx| {
            let what = &self.program.ops[index];
            let in_frame = |mem| match transfer::place(state, mem, sets) {
                (transfer::Place::Frame(at), needs) => Some((at, needs)),
                _ => None,
            };
            if index == write {
                if let Holder::Word(argument) = holder {
                    let esp = state.reg(ESP);
                    // The call puts the return address below it.
                    let word = match esp.kind() {
                        Kind::Entry { reg: ESP, delta } => delta
                            .checked_sub(4)
                            .and_then(|top| top.checked_add(argument)),
                        _ => None,
                    };
                    place = word.map(|word| (word, esp.hypotheses()));
                    (cx.pay)(search_work(cx.keys.len()))?;
                    if let Some(slot) = word.and_then(|word| cx.keys.binary_search(&word).ok()) {
                        let value = state.slot_paid(slot, cx.keys, &mut cx.pay)?;
                        given = Some((value, esp.hypotheses()));
                    }
                } else {
                    given = through.map(|reg| (state.reg(reg), HypothesisSet::EMPTY));
                }
            } else if index < write {
                if let Some((at, mem)) = before
                    && at == index
                {
                    place = in_frame(mem);
                } else if let Some((at, needs)) = place
                    && left::touches(what)
                {
                    // Only a write in another place of the frame keeps it there.
                    let other = transfer::stored(what);
                    let other = other.and_then(|mem| Some((in_frame(mem)?, mem.size)));
                    place = other
                        .filter(|&((to, _), size)| size != 0 && !reaches(to, size, at))
                        .map(|((_, own), _)| (at, needs.union(own)));
                }
            } else if let Some((at, mem)) = after
                && at == index
            {
                by_place = match (in_frame(mem), place) {
                    (Some((at, needs)), Some((from, own))) if at == from => Some(needs.union(own)),
                    _ => None,
                };
            }
            if index == op
                && let Some((given, needs)) = given
            {
                let read = state.reg(reg);
                let is_one = match given.kind() {
                    Kind::Entry { reg, .. } => reg != ESP,
                    kind => matches!(kind, Kind::Origin { .. }),
                };
                let needs = needs.union(given.hypotheses()).union(read.hypotheses());
                by_value = (is_one && given.kind() == read.kind()).then_some(needs);
            }
            Ok(())
        })?;
        // One of the two is enough.
        let known = [by_place, by_value].into_iter().flatten();
        let known = known
            .clone()
            .find(|needs| needs.is_subset(rests))
            .or(by_place)
            .or(by_value);
        Ok(known.map(|needs| (needs, rests)))
    }

    /// Whether the routine of a call only writes below what the function has.
    fn writes_nothing(&self, summary: u32) -> bool {
        let summary = self.program.summaries.get(summary as usize);
        summary.is_some_and(|summary| summary.writes_nothing)
    }

    /// Whether a write by ESP can be in an object.
    fn moves_stack(&self) -> bool {
        let noted = &self.program.first_dwords;
        noted.moves_stack || noted.by_frame && noted.moves_frame
    }

    /// The registers that `op` reads, with ESP when a write by it can be in an object. The second
    /// ones have the index of a write in the place of its base.
    pub(super) fn regs_of(&self, op: &Op) -> [Option<[Gpr; 2]>; 2] {
        let first = match *op {
            _ if !self.moves_stack() => reads_of(op),
            _ if from_frame(op).is_some() => Some([EBP; 2]),
            _ if stack_step(op).is_none() => reads_of(op),
            Op::Push {
                src: Some(Src::Reg(from)),
                ..
            } => Some([ESP, from.reg]),
            _ => Some([ESP; 2]),
        };
        let by_index = write_by_index(op).map(|(index, src)| match src {
            Some(Src::Reg(from)) => [index, from.reg],
            _ => [index; 2],
        });
        [first, by_index]
    }

    /// The write of `op`, when it was read already.
    fn touched(
        &self,
        op: usize,
        closing: &Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Option<Touch>, Stop> {
        meter.charge(search_work(closing.touches.len()))?;
        let at = closing.touches.binary_search_by(|touch| {
            spend(1);
            (touch.op as usize).cmp(&op)
        });
        Ok(at.ok().map(|at| closing.touches[at]))
    }

    /// The same place from what ESP had before all that only moved it.
    fn below_stack(
        &self,
        mut place: Place,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Place, Stop> {
        let mut first = None;
        // A `pop` of EBP and a `leave` move ESP and give EBP another value.
        while place.sure() && self.moves_stack() && matches!(place.base, DefSite::Operation(_, ESP))
        {
            let Some(op) = self.op_of(place.base, meter)? else {
                break;
            };
            if let Some(left) = left_by(op, closing, meter)? {
                place = left.past(place);
                break;
            }
            let what = &self.program.ops[op];
            let Some(step) = stack_step(what).or_else(|| from_frame(what)) else {
                break;
            };
            if matches!(what, Op::Push { .. } | Op::PushAll { .. })
                && let Some(before) = self.touched(op, closing, meter)?
            {
                // Where it wrote is where it left ESP.
                if let Some(before) = before.place {
                    place = before.past(place);
                }
                break;
            }
            first.get_or_insert((op as u32, place.disp));
            let [from, _] = self.look(op, closing, meter)?;
            let Definitions::One(base) = from.from else {
                break;
            };
            place = Place {
                base,
                disp: place.disp.wrapping_add(step),
                by: op as u32,
                by_index: false,
                values: from.values,
                ..place
            };
        }
        // The next write goes back to here and no further.
        if let Some((op, disp)) = first
            && closing.steps.last().is_none_or(|&(last, _)| last < op)
        {
            let left = Place {
                disp: place.disp.wrapping_sub(disp),
                ..place
            };
            let budget = meter.budget.parent_mut();
            budget.push(&mut closing.steps, (op, left))?;
        }
        Ok(place)
    }

    /// The same place from what something was added to once.
    fn without_addition(
        &self,
        place: Place,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Place, Stop> {
        if is_put(place.base, closing, meter)? {
            return Ok(place);
        }
        let Some(op) = self.op_of(place.base, meter)? else {
            return Ok(place);
        };
        let Some((_, disp)) = addition(&self.program.ops[op]) else {
            return Ok(place);
        };
        let [from, _] = self.look(op, closing, meter)?;
        Ok(match from.from {
            Definitions::One(base) if place.sure() => Place {
                base,
                disp: place.disp.wrapping_add(disp),
                by: op as u32,
                by_index: false,
                values: from.values,
                ..place
            },
            _ => place,
        })
    }

    fn number(
        &self,
        at: usize,
        numbers: &mut Numbers,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        let (blocks, block) = (self.program.blocks.len(), &self.program.blocks[at]);
        numbers.block = None;
        numbers.ops.clear();
        let mut effect = Effect::NONE;
        for (op, id) in self.program.ops(block).iter().zip(block.first_op..) {
            meter.charge(step_work(op))?;
            spend(1);
            for regs in self.regs_of(op).into_iter().flatten() {
                let regs = regs.map(|reg| effect.regs[usize::from(reg)].id);
                let budget = meter.budget.parent_mut();
                budget.push(&mut numbers.ops, (id, regs))?;
            }
            let first = operation(blocks, id as usize);
            match op {
                Op::Call { .. } => effect.define_all(u8::MAX, first),
                _ => effect.step(op, first, &self.program.summaries),
            }
        }
        numbers.end = effect.regs.map(|held| held.id);
        numbers.block = Some(at);
        Ok(())
    }
}

/// What a way back from a read still has to find.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Step {
    /// The write, where a register has the object.
    Held,
    /// The write, before the load that got the object.
    Loaded,
    /// The earlier load that gave the object to the write.
    Written,
}

const STEPS: usize = 3;

/// The ways back from a read.
struct Ways<'r, 'c> {
    read: &'r Read<'c>,
    /// In the order of the operations.
    touches: Vec<Touch>,
    room: Room,
}

/// The object of a read.
struct Object {
    base: DefSite,
    /// The reader, when it has the object only under a hypothesis.
    near: Option<usize>,
    /// What it takes for the reader to have it.
    values: HypothesisSet,
    /// The operation that reads.
    reader: usize,
    /// Whether it was loaded from a place of the frame that the states lost, or can be there.
    framed: bool,
    /// Whether it is known not to be in the frame of the function, once that was looked for.
    outside: Cell<Option<bool>>,
    /// The register that has what the reader has since before its block.
    kept: Option<Gpr>,
    /// The operation that gave it, when that is no entry.
    made: Option<usize>,
    /// The place that it was loaded from.
    from: Option<(DefSite, i32, Option<usize>)>,
    /// The operation that loaded it, when that had the place only under a hypothesis.
    near_place: Option<usize>,
    /// The earlier load looked for, with its operation.
    earlier: Option<(DefSite, usize)>,
}

impl Ways<'_, '_> {
    fn aim(&mut self, indexes: &[DefSite], meter: &mut FlowMeter<'_, '_>) -> Result<(), Stop> {
        let budget = meter.budget.parent_mut();
        self.room.aims.clear();
        self.room.places.clear();
        budget.allocate(&mut self.room.aims, self.touches.len())?;
        budget.allocate(&mut self.room.places, self.touches.len())?;
        for at in 0..self.touches.len() {
            meter.charge(1)?;
            let touch = self.touches[at];
            if let Some(place) = touch.place.filter(|place| touch.sure && !place.is_apart(0)) {
                let base = self.root(place.base, meter)?;
                self.room.aims.push(base);
                if let Some((from, _)) = self.loaded(base, meter)? {
                    self.room.places.push(from);
                }
            }
        }
        let budget = meter.budget.parent_mut();
        budget.sort(self.room.aims.len())?;
        sort_held(&mut self.room.aims);
        self.room.aims.dedup();
        budget.sort(self.room.places.len())?;
        sort_held(&mut self.room.places);
        self.room.places.dedup();
        self.room.indexes.clear();
        budget.allocate(&mut self.room.indexes, indexes.len())?;
        for &index in indexes {
            let index = self.root(index, meter)?;
            self.room.indexes.push(index);
        }
        meter.budget.parent_mut().sort(indexes.len())?;
        sort_held(&mut self.room.indexes);
        self.room.indexes.dedup();
        Ok(())
    }

    /// Whether `base` is in the index of a write whose base is not known.
    fn is_by_index(&self, base: &Reaching, meter: &mut FlowMeter<'_, '_>) -> Result<bool, Stop> {
        let Definitions::One(base) = base.from else {
            return Ok(false);
        };
        if self.room.indexes.is_empty() {
            return Ok(false);
        }
        let base = self.root(base, meter)?;
        meter.charge(search_work(self.room.indexes.len()))?;
        let found = self.room.indexes.binary_search_by(|index| {
            spend(1);
            index.cmp(&base)
        });
        Ok(found.is_ok())
    }

    /// Whether some write can be the last one of the table of `object`, wherever it is.
    fn is_aimed_at(&self, object: &Object, meter: &mut FlowMeter<'_, '_>) -> Result<bool, Stop> {
        let (aims, places) = (&self.room.aims, &self.room.places);
        meter.charge(search_work(aims.len()) + search_work(places.len()))?;
        let found = aims.binary_search_by(|aim| {
            spend(1);
            aim.cmp(&object.base)
        });
        let from = object.from.map(|(from, disp, _)| (from, disp));
        let is_loaded = |from: Spot| {
            let found = places.binary_search_by(|place| {
                spend(1);
                place.cmp(&from)
            });
            found.is_ok()
        };
        Ok(found.is_ok() || from.is_some_and(is_loaded))
    }

    fn find_blocks_before(&mut self, meter: &mut FlowMeter<'_, '_>) -> Result<(), Stop> {
        let program = self.read.program;
        let budget = meter.budget.parent_mut();
        budget.work((program.blocks.len() + program.succs.len()) as u64)?;
        budget.allocate(&mut self.room.before, program.succs.len())?;
        for (from, block) in program.blocks.iter().enumerate() {
            let succs = program.succs(block).iter();
            let before = succs.map(|succ| (succ.target, from as u32, succ.exceptional));
            self.room.before.extend(before);
        }
        budget.sort(self.room.before.len())?;
        sort_held(&mut self.room.before);
        Ok(())
    }

    fn origin(&self, site: DefSite, meter: &mut FlowMeter<'_, '_>) -> Result<Option<Origin>, Stop> {
        meter.charge(search_work(self.room.origins.len()))?;
        let at = self.room.origins.binary_search_by(|(own, _)| {
            spend(1);
            own.cmp(&site)
        });
        Ok(at.ok().map(|at| self.room.origins[at].1))
    }

    /// Whether the list says what `site` left, which no address of the frame is.
    fn is_followed(&self, site: DefSite, meter: &mut FlowMeter<'_, '_>) -> Result<bool, Stop> {
        let origin = self.origin(site, meter)?;
        Ok(!matches!(
            origin,
            None | Some(Origin::Stored { .. } | Origin::Unfollowed(_))
        ))
    }

    /// The one definition that gives what `site` left, which is the entry when a place of the
    /// frame kept what the function received.
    fn root(&self, site: DefSite, meter: &mut FlowMeter<'_, '_>) -> Result<DefSite, Stop> {
        Ok(match self.origin(site, meter)? {
            Some(Origin::Held { entry, .. }) if entry.values.is_of_the_frame() => {
                match entry.from {
                    Definitions::One(entry) => entry,
                    _ => site,
                }
            }
            _ => site,
        })
    }

    /// Where the object of `site` was loaded from, when that has one definition, and whether that
    /// needs no hypothesis.
    fn loaded(
        &self,
        site: DefSite,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Option<(Spot, bool)>, Stop> {
        Ok(match self.origin(site, meter)? {
            Some(Origin::Load { base, disp }) => match base.from {
                Definitions::One(from) => Some((
                    (self.root(from, meter)?, disp),
                    base.values.is_of_the_frame(),
                )),
                _ => None,
            },
            _ => None,
        })
    }

    fn number(&mut self, block: usize, meter: &mut FlowMeter<'_, '_>) -> Result<(), Stop> {
        if self.room.numbers.block != Some(block) {
            self.read.number(block, &mut self.room.numbers, meter)?;
        }
        Ok(())
    }

    /// The values of the registers that `reader` reads, but for one that only moves ESP.
    fn read_by(
        &self,
        reader: usize,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Option<[Id; 2]>, Stop> {
        match stack_step(&self.read.program.ops[reader]) {
            Some(_) => Ok(None),
            None => self.room.numbers.of(reader as u32, false, meter),
        }
    }

    /// Whether the registers through which `one` and `reader` get to memory have the same value, by
    /// what the block of both does, and `write` is between the two there.
    fn is_near(
        &mut self,
        (one, by_index, write): (u32, bool, u32),
        reader: usize,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<bool, Stop> {
        let block = self.read.block_of(reader, meter)?;
        let first = self.read.program.blocks[block].first_op;
        if !(first <= one && one <= write && (write as usize) < reader) {
            return Ok(false);
        }
        self.number(block, meter)?;
        let one = self.room.numbers.of(one, by_index, meter)?;
        let both = self.read_by(reader, meter)?;
        // Which of the two registers of a call is asked is not said.
        Ok(one.is_some_and(|[one, _]| both == Some([one; 2])))
    }

    fn is_call(&self, touch: &Touch) -> bool {
        matches!(self.read.program.ops[touch.op as usize], Op::Call { .. })
    }

    /// Whether `touch` writes through what the reader of `object` has.
    fn is_same(
        &mut self,
        touch: &Touch,
        place: &Place,
        object: &Object,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<bool, Stop> {
        let Some(reader) = object.near else {
            return Ok(place.sure());
        };
        // What the routine of a call changes is read after the call, by a register that it keeps.
        // The answer rests on that too.
        if self.is_call(touch) {
            return Ok(place.values.is_subset(object.values));
        }
        if self.is_near((place.by, place.by_index, touch.op), reader, meter)? {
            return Ok(true);
        }
        let block = self.read.block_of(touch.op as usize, meter)?;
        let Some(kept) = object.kept else {
            return Ok(false);
        };
        if self.read.block_of(reader, meter)? == block {
            return Ok(false);
        }
        // The blocks between the two keep the register.
        self.number(block, meter)?;
        let one = self.room.numbers.of(place.by, place.by_index, meter)?;
        Ok(one.is_some_and(|[one, _]| one == self.room.numbers.end[usize::from(kept)]))
    }

    /// Whether every way back from `op` has a write of the table of the object in `base`, with
    /// nothing after it that may change the table. The writes go to `found`. `op` can be any
    /// operation, as the one that returns.
    fn find(
        &mut self,
        op: usize,
        read: &Reaching,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<bool, Stop> {
        self.room.found.clear();
        self.room.supposed.clear();
        self.room.later.clear();
        self.room.through.clear();
        let near = (!read.values.is_of_the_frame()).then_some(op);
        let Definitions::One(base) = read.from else {
            return Ok(false);
        };
        let has = base;
        let base = self.root(base, meter)?;
        let made = self.read.op_of(base, meter)?;
        let mut framed = made.is_some_and(|op| of_frame(&self.read.program.ops[op]).is_some());
        let mut near_place = None;
        let from = match self.loaded(base, meter)? {
            Some(((from, _), _)) if !framed && !self.is_followed(from, meter)? => {
                return Ok(false);
            }
            Some(((from, at), sure)) if near.is_none() => {
                near_place = made.filter(|_| !sure);
                Some((from, at, self.read.op_of(from, meter)?))
            }
            _ => None,
        };
        if !self.is_followed(base, meter)? {
            // What the function put somewhere can be an address of its frame.
            if has == base {
                return Ok(false);
            }
            framed = true;
        }
        let mut object = Object {
            base,
            near,
            values: read.values,
            reader: op,
            framed,
            outside: Cell::new(None),
            kept: None,
            made,
            from,
            near_place,
            earlier: None,
        };
        if !self.is_aimed_at(&object, meter)? {
            return Ok(false);
        }
        if self.room.before.is_empty() {
            self.find_blocks_before(meter)?;
        }
        let count = self.read.program.blocks.len();
        let budget = meter.budget.parent_mut();
        if self.room.seen.is_empty() {
            budget.work((STEPS * count) as u64)?;
            budget.allocate(&mut self.room.seen, STEPS * count)?;
            self.room.seen.resize(STEPS * count, 0);
            self.room.turn = 0;
        }
        self.room.turn += 1;
        self.room.open.clear();
        budget.allocate(&mut self.room.open, STEPS * count + 1)?;
        let block = self.read.block_of(op, meter)?;
        if near.is_some() {
            self.number(block, meter)?;
            object.kept = match self.read_by(op, meter)? {
                Some([one, other]) if one == other && one < PLACES => Some(one as Gpr),
                _ => None,
            };
        }
        if !self.goes_back((block, op), Step::Held, &object, meter)? {
            return Ok(false);
        }
        meter.budget.parent_mut().sort(self.room.through.len())?;
        sort_held(&mut self.room.through);
        for at in 0..self.room.through.len() {
            let Through { load, from, write } = self.room.through[at];
            if object.earlier.is_none_or(|(before, _)| before != load) {
                // Each load has ways of its own.
                self.room.turn += 1;
                object.earlier = Some((load, from));
            }
            let block = self.read.block_of(write, meter)?;
            if !self.goes_back((block, write), Step::Written, &object, meter)? {
                return Ok(false);
            }
        }
        Ok(!self.room.found.is_empty())
    }

    /// Whether every way back from before an operation of a block has what `step` needs.
    fn goes_back(
        &mut self,
        (block, op): (usize, usize),
        step: Step,
        object: &Object,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<bool, Stop> {
        // The other ways can still have a write that is only supposed.
        let mut is_known = self.back(block, op, step, object, meter)?;
        while let Some((block, step)) = self.room.open.pop() {
            let last = &self.read.program.blocks[block];
            let end = (last.first_op + last.ops) as usize;
            is_known &= self.back(block, end, step, object, meter)?;
        }
        Ok(is_known)
    }

    /// Goes back in `block` from before the operation at `end`, and on to the blocks before it
    /// when nothing in it ends the way. Says whether what the way needs may still be there.
    fn back(
        &mut self,
        block: usize,
        end: usize,
        mut step: Step,
        object: &Object,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<bool, Stop> {
        let program = self.read.program;
        let first = program.blocks[block].first_op as usize;
        // The way starts in the middle of the block of the reader.
        let is_whole = end == first + program.blocks[block].ops as usize;
        meter.charge(search_work(self.touches.len()))?;
        let mut next = self.touches.partition_point(|touch| {
            spend(1);
            (touch.op as usize) < end
        });
        let mut end = end;
        loop {
            meter.charge(1)?;
            let touch = next.checked_sub(1).map(|at| self.touches[at]);
            let touch = touch.filter(|touch| touch.op as usize >= first);
            // What gives the object of this step, from which on it is not this one.
            let gives = match step {
                Step::Held => object.made,
                Step::Loaded => None,
                Step::Written => object.earlier.map(|(_, op)| op),
            };
            let place_gives = match (step, object.from) {
                (Step::Loaded | Step::Written, Some((_, _, op))) => op,
                _ => None,
            };
            let low = touch.map_or(first, |touch| touch.op as usize);
            let within = |op: Option<usize>| op.filter(|op| (low..end).contains(op));
            if let Some(op) = within(gives) {
                match step {
                    Step::Written => return Ok(within(place_gives).is_none_or(|at| at < op)),
                    _ if object.from.is_none() => return Ok(false),
                    _ => {
                        (step, end) = (Step::Loaded, op);
                        continue;
                    }
                }
            }
            if within(place_gives).is_some() {
                return Ok(false);
            }
            let Some(touch) = touch else {
                if step == Step::Held && object.near.is_some() {
                    let Some(kept) = object.kept else {
                        return Ok(false);
                    };
                    self.number(block, meter)?;
                    if is_whole && self.room.numbers.end[usize::from(kept)] != Id::from(kept) {
                        return Ok(false);
                    }
                }
                return self.go_before(block, step, meter);
            };
            next -= 1;
            end = touch.op as usize;
            if !self.look_at(next as u32, &touch, step, object, meter)? {
                return Ok(false);
            }
            if step != Step::Written && self.room.found.last() == Some(&(next as u32)) {
                return Ok(true);
            }
        }
    }

    /// Adds the blocks before `block`, and says whether each way to it is known.
    fn go_before(
        &mut self,
        block: usize,
        step: Step,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<bool, Stop> {
        let mut is_known = block != self.read.program.entry as usize;
        meter.charge(search_work(self.room.before.len()))?;
        let first = self.room.before.partition_point(|&(to, ..)| {
            spend(1);
            (to as usize) < block
        });
        for at in first..self.room.before.len() {
            meter.charge(1)?;
            let (to, from, exceptional) = self.room.before[at];
            if to as usize != block {
                break;
            }
            if exceptional {
                is_known = false;
                continue;
            }
            let seen = &mut self.room.seen[from as usize * STEPS + step as usize];
            if std::mem::replace(seen, self.room.turn) != self.room.turn {
                self.room.open.push((from as usize, step));
            }
        }
        // Nothing goes on to a handler or to a block that no way gets to.
        let before = self.room.before.get(first);
        Ok(is_known && before.is_some_and(|&(to, ..)| to as usize == block))
    }

    /// Whether the way goes on after `touch`, or ends there with the write that it needs.
    fn look_at(
        &mut self,
        at: u32,
        touch: &Touch,
        step: Step,
        object: &Object,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<bool, Stop> {
        // The routine of a call may also change any other place.
        let place = touch.place;
        let place = place.filter(|_| step == Step::Held || !self.is_call(touch));
        let Some(place) = place else {
            return self.passes(touch.op, step, object, meter);
        };
        let base = self.root(place.base, meter)?;
        if step == Step::Held {
            // The place that has the object is not where that has its table.
            if base != object.base
                && let Some(puts) = touch.puts
                && self.root(puts, meter)? == object.base
            {
                return Ok(true);
            }
            if base != object.base || !self.is_same(touch, &place, object, meter)? {
                if base == object.base && touch.sure && (place.disp, place.size) == (0, 4) {
                    let number = match self.read.table_left(touch.op as usize) {
                        Some((_, number)) => Some(number),
                        None => {
                            let number = self.apart(touch.op, meter)?.number;
                            number
                                .filter(|&(_, size)| size == 4)
                                .map(|(number, _)| number)
                        }
                    };
                    if let Some(number) = number {
                        let one = (touch.op, number, place.values);
                        let budget = meter.budget.parent_mut();
                        budget.push(&mut self.room.supposed, one)?;
                    }
                }
                return self.passes(touch.op, step, object, meter);
            }
            if place.is_apart(0) {
                return Ok(true);
            }
            if touch.sure {
                meter.budget.parent_mut().push(&mut self.room.found, at)?;
            }
            return Ok(touch.sure);
        }
        let Some((from, from_disp, _)) = object.from else {
            return Ok(false);
        };
        // The object may be the one that the place is in.
        let is_apart = place.is_apart(from_disp);
        let in_place = base == from
            && match object.near_place {
                None => place.sure(),
                Some(near) => self.is_near((place.by, place.by_index, touch.op), near, meter)?,
            };
        if in_place {
            return Ok(is_apart && (step == Step::Written || place.is_apart(0)));
        }
        if step == Step::Written
            && place.sure()
            && object.earlier.is_some_and(|(earlier, _)| earlier == base)
        {
            return Ok(is_apart);
        }
        let same = match self.loaded(base, meter)? {
            Some((loaded, sure)) if step == Step::Loaded && place.sure() => {
                loaded == (from, from_disp)
                    && match (object.near_place, self.read.op_of(base, meter)?) {
                        (None, _) => sure,
                        (Some(near), Some(op)) => {
                            self.is_near((op as u32, false, touch.op), near, meter)?
                        }
                        _ => false,
                    }
            }
            _ => false,
        };
        if !same {
            return self.passes(touch.op, step, object, meter);
        }
        if !is_apart || place.is_apart(0) {
            return Ok(is_apart);
        }
        let Some(op) = self.read.op_of(base, meter)? else {
            return Ok(false);
        };
        if touch.sure {
            let budget = meter.budget.parent_mut();
            budget.push(&mut self.room.found, at)?;
            let through = Through {
                load: base,
                from: op,
                write: touch.op as usize,
            };
            budget.push(&mut self.room.through, through)?;
        }
        Ok(touch.sure)
    }

    /// Whether what `op` writes is known not to be in `object`, nor in the place that it was loaded
    /// from, because it is in the frame of the function and they are not. A number that may be in an
    /// object that was already loaded goes to `later`, since who reads the types can tell what it
    /// leaves there.
    fn passes(
        &mut self,
        op: u32,
        step: Step,
        object: &Object,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<bool, Stop> {
        let apart = self.apart(op, meter)?;
        if apart.is_own && self.is_outside(object, meter)? {
            return Ok(true);
        }
        let Some((number, size)) = apart.number.filter(|_| step == Step::Held) else {
            return Ok(false);
        };
        let budget = meter.budget.parent_mut();
        budget.push(&mut self.room.later, (op, number, size))?;
        Ok(true)
    }

    /// Whether `object` is not in the frame of the function. One that the function received is not.
    /// Any other one can only be there after an address of the frame got out.
    fn is_outside(&self, object: &Object, meter: &mut FlowMeter<'_, '_>) -> Result<bool, Stop> {
        if object.framed || matches!(object.base, DefSite::Entry(_)) {
            return Ok(!object.framed);
        }
        if let Some(outside) = object.outside.get() {
            return Ok(outside);
        }
        let at = self.read.block_of(object.reader, meter)?;
        let steps = object.reader + 1 - self.read.program.blocks[at].first_op as usize;
        let mut outside = false;
        self.read.each_state(at, steps, meter, |index, state, _| {
            outside = index == object.reader && !state.escaped();
            Ok(())
        })?;
        object.outside.set(Some(outside));
        Ok(outside)
    }

    /// What is known of the write of `op` wherever the object is.
    fn apart(&mut self, op: u32, meter: &mut FlowMeter<'_, '_>) -> Result<Apart, Stop> {
        let block = self.read.block_of(op as usize, meter)?;
        if self.room.looked[block] == UNREAD {
            let first = self.room.own.len() as u32;
            self.find_own(block, meter)?;
            self.room.looked[block] = (first, self.room.own.len() as u32);
        }
        let (first, last) = self.room.looked[block];
        let own = &self.room.own[first as usize..last as usize];
        meter.charge(search_work(own.len()))?;
        let found = own.binary_search_by(|(other, _)| {
            spend(1);
            other.cmp(&op)
        });
        Ok(found.map_or_else(|_| Apart::default(), |at| own[at].1))
    }

    fn find_own(&mut self, at: usize, meter: &mut FlowMeter<'_, '_>) -> Result<(), Stop> {
        let count = self.read.program.blocks[at].ops as usize;
        let (needed, held) = (self.room.own.len() + count, self.room.own.capacity());
        if needed > held {
            let budget = meter.budget.parent_mut();
            budget.allocate(&mut self.room.own, needed.max(2 * held))?;
        }
        let (sets, own) = (&self.read.solution.sets, &mut self.room.own);
        self.read.each_state(at, count, meter, |index, state, _| {
            let op = &self.read.program.ops[index];
            let mem = transfer::stored(op);
            let apart = Apart {
                is_own: mem.is_some_and(|mem| transfer::is_own(state, mem, sets)),
                number: number_stored(op, state),
            };
            if apart.is_own || apart.number.is_some() {
                own.push((index as u32, apart));
            }
            Ok(())
        })
    }
}
