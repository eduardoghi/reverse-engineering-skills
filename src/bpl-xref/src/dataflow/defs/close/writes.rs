//! What the function writes in the objects that its list reads.
//!
//! The types of a list come from what the files declare, and an object is supposed to keep the
//! table that it was created with. The flow of the function denies that when the table was last
//! written, on every way to who reads the object, with one that it cannot have. Who reads the types
//! says which ones it can have. Here are the writes.
//!
//! A write is only given when the flow has every way and nothing between the write and the read may
//! have changed the table. A call may, and so may a write through an address that is not known to
//! be of another place, one of other than a whole dword and one that may not happen. A place of the
//! frame below what the caller has is another place, and so is another part of the same object. Two
//! registers have one object when one definition gives both. An object of an entry of the function
//! can also have been in a place of the frame or have had something added by one `lea`. The object
//! of a load is also what an earlier load of that place got, when nothing between them may have
//! changed it. No hypothesis counts here, since what one gives cannot deny another one.

use super::{
    Closing, DefSite, Definitions, Gpr, Mem, NO_REG, Op, Origin, PLACES, Part, Reaching, Read,
    Segment, Src, UNREAD, spend, transfer,
};
use crate::cfg::search_work;
use crate::dataflow::domain::{EBP, ESP};
use crate::dataflow::solve::Meter;
use crate::dataflow::{FlowMeter, Stop};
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
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WrittenValue {
    /// An address of the image, in the instruction.
    Address(u32),
    /// What a register had. Its definitions are in the list.
    Register(Reaching),
}

/// An operation that writes in memory.
#[derive(Clone, Copy, Debug)]
pub(super) struct Touch {
    op: u32,
    /// Where, when it is at a displacement from what one definition gives.
    place: Option<Place>,
    /// Whether it certainly leaves there, as a whole dword, something that can be told.
    whole: bool,
}

#[derive(Clone, Copy, Debug)]
struct Place {
    base: DefSite,
    disp: i32,
    /// In bytes, 0 when the extent is not fixed.
    size: u8,
    /// Whether one `lea` made the address.
    added: bool,
}

impl Place {
    /// Whether it has no byte of the dword at `disp` of the same object.
    fn is_apart(&self, disp: i32) -> bool {
        let (own, other) = (i64::from(self.disp), i64::from(disp));
        self.size != 0 && (own + i64::from(self.size) <= other || other + 4 <= own)
    }
}

/// The register and the displacement of an address without anything else.
pub(super) fn based(mem: &Mem) -> Option<(Gpr, i32)> {
    let plain = mem.index == NO_REG && mem.bit == NO_REG && mem.segment == Segment::Flat;
    (plain && u32::from(mem.base) < PLACES).then_some((mem.base, mem.disp as i32))
}

/// Where `op` writes in memory and what, when it certainly leaves that there. Not for `push`, which
/// writes only through ESP.
pub(super) fn write_of(op: &Op) -> Option<(Mem, Option<Src>)> {
    match *op {
        Op::Store { mem, src } => Some((mem, Some(src))),
        Op::XchgMem { reg, mem } => Some((mem, Some(Src::Reg(reg)))),
        Op::Push { .. } | Op::PushAll { .. } => None,
        _ => transfer::stored(op).map(|mem| (mem, None)),
    }
}

/// What the searches fill again for each list.
#[derive(Debug, Default)]
pub(super) struct Room {
    /// The list, in order.
    origins: Vec<(DefSite, Origin)>,
    /// The object of each write of a table that can be told, in order.
    aims: Vec<DefSite>,
    /// Each block with one that goes on to it, and whether that is by an exception. None until a
    /// search needs them.
    before: Vec<(u32, u32, bool)>,
    /// The blocks whose end was looked at, for each [`Step`].
    seen: Vec<bool>,
    open: Vec<(usize, Step)>,
    /// The last writes, by their positions in `touches`.
    found: Vec<u32>,
    /// The operations of the blocks looked at that write only below what the caller has, and the
    /// part of each block there.
    own: Vec<u32>,
    looked: Vec<(u32, u32)>,
}

impl Read<'_> {
    /// Finds what the function writes, when some of it may be in an object of the list, and adds
    /// to the list what tells where.
    pub(super) fn find_writes(
        &self,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        // A way that the flow does not show may have no write.
        if !self.flow.exhaustive() {
            return Ok(());
        }
        meter.charge(self.program.ops.len() as u64)?;
        let frame = [EBP, ESP].map(u32::from);
        let adds = self.program.ops.iter().any(|op| {
            spend(1);
            matches!(*op, Op::Lea { base, index: NO_REG, .. }
                if u32::from(base) < PLACES && !frame.contains(&u32::from(base)))
        });
        let mut useful = false;
        for op in 0..self.program.ops.len() {
            useful = self.is_useful(op, adds, closing, meter)?;
            if useful {
                break;
            }
        }
        if !useful {
            return Ok(());
        }
        for op in 0..self.program.ops.len() {
            if let Some(touch) = self.touch_of(op, closing, meter)? {
                let budget = meter.budget.parent_mut();
                budget.push(&mut closing.touches, touch)?;
            }
        }
        for at in 0..closing.touches.len() {
            if let Some(Place { base, .. }) = closing.touches[at].place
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
        Ok(())
    }

    /// Whether `op` writes a table that can be told. `adds` says that an address can come from a
    /// `lea`.
    fn is_useful(
        &self,
        op: usize,
        adds: bool,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<bool, Stop> {
        meter.charge(1)?;
        let Some((mem, Some(_))) = write_of(&self.program.ops[op]) else {
            return Ok(false);
        };
        if !based(&mem).is_some_and(|(_, disp)| adds || disp == 0) {
            return Ok(false);
        }
        let Some(Touch {
            place: Some(Place { disp: 0, .. }),
            whole: true,
            ..
        }) = self.touch_of(op, closing, meter)?
        else {
            return Ok(false);
        };
        match self.value_of(op, closing, meter)? {
            Some(WrittenValue::Register(value)) => self.has_address(&value, meter),
            value => Ok(value.is_some()),
        }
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
            whole: false,
        };
        let what = &self.program.ops[op];
        if matches!(what, Op::Push { .. } | Op::PushAll { .. }) {
            return Ok(Some(touch));
        }
        let Some((mem, src)) = write_of(what) else {
            return Ok(None);
        };
        let Some((_, disp)) = based(&mem) else {
            return Ok(Some(touch));
        };
        let [base, stored] = self.look(op, closing, meter)?;
        if let Definitions::One(from) = base.from
            && base.values.is_empty()
        {
            let place = Place {
                base: from,
                disp,
                size: mem.size,
                added: false,
            };
            touch.place = Some(self.without_lea(place, closing, meter)?);
        }
        touch.whole = match src {
            Some(Src::Imm(_)) => mem.size == 4 && self.is_address(op, meter)?,
            Some(Src::Reg(view)) => view.part == Part::Full && stored.values.is_empty(),
            _ => false,
        };
        Ok(Some(touch))
    }

    /// What a write of a whole dword leaves there.
    fn value_of(
        &self,
        op: usize,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Option<WrittenValue>, Stop> {
        meter.charge(1)?;
        Ok(match write_of(&self.program.ops[op]) {
            Some((_, Some(Src::Imm(value)))) => Some(WrittenValue::Address(value)),
            Some((_, Some(Src::Reg(_)))) => {
                let [_, stored] = self.look(op, closing, meter)?;
                Some(WrittenValue::Register(stored))
            }
            _ => None,
        })
    }

    /// Finds the last writes of what the list reads, with what they write in the list. `asked` has
    /// the address of each question with the definitions that answer it.
    pub(super) fn match_writes(
        &self,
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
        budget.allocate(&mut room.looked, self.program.blocks.len())?;
        room.looked.resize(self.program.blocks.len(), UNREAD);
        budget.allocate(&mut room.origins, count)?;
        room.origins.extend_from_slice(&closing.origins);
        budget.sort(count)?;
        sort_by_key(&mut room.origins, budget, |&(site, _)| site)?;
        let mut ways = Ways {
            read: self,
            touches: std::mem::take(&mut closing.touches),
            room,
        };
        ways.aim(meter)?;
        for at in 0..count {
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
        closing.touches.clear();
        Ok(())
    }

    fn keep_last(
        &self,
        (to, op, base): (Reader, usize, &Reaching),
        ways: &mut Ways<'_, '_>,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        if !ways.find(op, base, meter)? {
            return Ok(());
        }
        for at in 0..ways.room.found.len() {
            let touch = ways.touches[ways.room.found[at] as usize];
            let Some(value) = self.value_of(touch.op as usize, closing, meter)? else {
                continue;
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
        Ok(())
    }

    /// The same place from what one `lea` added something to.
    fn without_lea(
        &self,
        place: Place,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Place, Stop> {
        let Some(op) = self.op_of(place.base, meter)? else {
            return Ok(place);
        };
        let Op::Lea {
            base,
            index: NO_REG,
            disp,
            ..
        } = self.program.ops[op]
        else {
            return Ok(place);
        };
        if u32::from(base) >= PLACES {
            return Ok(place);
        }
        let [from, _] = self.look(op, closing, meter)?;
        Ok(match from.from {
            Definitions::One(base) if from.values.is_empty() => Place {
                base,
                disp: place.disp.wrapping_add(disp as i32),
                added: true,
                ..place
            },
            _ => place,
        })
    }

    /// Whether some definition of `value` is the address of something of the image or what a cell
    /// has, as a reference to a class is.
    fn has_address(&self, value: &Reaching, meter: &mut FlowMeter<'_, '_>) -> Result<bool, Stop> {
        for &site in value.sites() {
            let Some(op) = self.op_of(site, meter)? else {
                continue;
            };
            let has = match self.program.ops[op] {
                Op::Move {
                    src: Src::Imm(_), ..
                } => self.is_address(op, meter)?,
                Op::Move {
                    src: Src::Load(mem),
                    ..
                } => mem.base == NO_REG && mem.index == NO_REG,
                _ => false,
            };
            if has {
                return Ok(true);
            }
        }
        Ok(false)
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
    /// The operation that gave it, when that is no entry.
    made: Option<usize>,
    /// The place that it was loaded from.
    from: Option<(DefSite, i32, Option<usize>)>,
    /// The earlier load through which it was written, with its operation.
    earlier: Option<(DefSite, usize)>,
}

impl Ways<'_, '_> {
    fn aim(&mut self, meter: &mut FlowMeter<'_, '_>) -> Result<(), Stop> {
        let budget = meter.budget.parent_mut();
        self.room.aims.clear();
        budget.allocate(&mut self.room.aims, self.touches.len())?;
        for at in 0..self.touches.len() {
            meter.charge(1)?;
            let touch = self.touches[at];
            if let (Some(place @ Place { disp: 0, .. }), true) = (touch.place, touch.whole) {
                let base = self.root(place.base, meter)?;
                self.room.aims.push(base);
            }
        }
        meter.budget.parent_mut().sort(self.room.aims.len())?;
        sort_held(&mut self.room.aims);
        self.room.aims.dedup();
        Ok(())
    }

    /// Whether some write can be the last one of the table of `object`, wherever it is.
    fn is_aimed_at(&self, object: &Object, meter: &mut FlowMeter<'_, '_>) -> Result<bool, Stop> {
        let from = object.from.map(|(from, disp, _)| (from, disp));
        for &base in &self.room.aims {
            meter.charge(1)?;
            if base == object.base || from.is_some() && self.loaded(base, meter)? == from {
                return Ok(true);
            }
        }
        Ok(false)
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
            Some(Origin::Held { entry, .. }) if entry.values.is_empty() => match entry.from {
                Definitions::One(entry) => entry,
                _ => site,
            },
            _ => site,
        })
    }

    /// Where the object of `site` was loaded from, when that has one definition.
    fn loaded(
        &self,
        site: DefSite,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Option<(DefSite, i32)>, Stop> {
        Ok(match self.origin(site, meter)? {
            Some(Origin::Load { base, disp }) if base.values.is_empty() => match base.from {
                Definitions::One(base) => Some((self.root(base, meter)?, disp)),
                _ => None,
            },
            _ => None,
        })
    }

    /// Whether every way back from `op` has a write of the table of the object in `base`, with
    /// nothing after it that may change the table. The writes go to `found`. `op` can be any
    /// operation, as the one that returns.
    fn find(
        &mut self,
        op: usize,
        base: &Reaching,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<bool, Stop> {
        self.room.found.clear();
        let values = base.values;
        let Definitions::One(base) = base.from else {
            return Ok(false);
        };
        if !values.is_empty() {
            return Ok(false);
        }
        let base = self.root(base, meter)?;
        let from = match self.loaded(base, meter)? {
            Some((from, at)) if self.is_followed(from, meter)? => {
                Some((from, at, self.read.op_of(from, meter)?))
            }
            Some(_) => return Ok(false),
            None => None,
        };
        if !self.is_followed(base, meter)? {
            return Ok(false);
        }
        let mut object = Object {
            base,
            made: self.read.op_of(base, meter)?,
            from,
            earlier: None,
        };
        if !self.is_aimed_at(&object, meter)? {
            return Ok(false);
        }
        if self.room.before.is_empty() {
            self.find_blocks_before(meter)?;
        }
        let count = self.read.program.blocks.len();
        meter.charge((STEPS * count) as u64)?;
        let budget = meter.budget.parent_mut();
        self.room.seen.clear();
        budget.allocate(&mut self.room.seen, STEPS * count)?;
        self.room.seen.resize(STEPS * count, false);
        self.room.open.clear();
        budget.allocate(&mut self.room.open, STEPS * count + 1)?;
        let block = self.read.block_of(op, meter)?;
        if !self.back(block, op, Step::Held, &mut object, meter)? {
            return Ok(false);
        }
        while let Some((block, step)) = self.room.open.pop() {
            let last = &self.read.program.blocks[block];
            let end = (last.first_op + last.ops) as usize;
            if !self.back(block, end, step, &mut object, meter)? {
                return Ok(false);
            }
        }
        Ok(!self.room.found.is_empty())
    }

    /// Goes back in `block` from before the operation at `end`, and on to the blocks before it
    /// when nothing in it ends the way. Says whether what the way needs may still be there.
    fn back(
        &mut self,
        block: usize,
        end: usize,
        mut step: Step,
        object: &mut Object,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<bool, Stop> {
        let first = self.read.program.blocks[block].first_op as usize;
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
                return self.go_before(block, step, meter);
            };
            next -= 1;
            end = touch.op as usize;
            if !self.look_at(next as u32, &touch, &mut step, object, meter)? {
                return Ok(false);
            }
            if step == Step::Held && self.room.found.last() == Some(&(next as u32)) {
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
        if block == self.read.program.entry as usize {
            return Ok(false);
        }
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
                return Ok(false);
            }
            let seen = &mut self.room.seen[from as usize * STEPS + step as usize];
            if !std::mem::replace(seen, true) {
                self.room.open.push((from as usize, step));
            }
        }
        // Nothing goes on to a handler or to a block that no way gets to.
        Ok(self
            .room
            .before
            .get(first)
            .is_some_and(|&(to, ..)| to as usize == block))
    }

    /// Whether the way goes on after `touch`, or ends there with the write that it needs.
    fn look_at(
        &mut self,
        at: u32,
        touch: &Touch,
        step: &mut Step,
        object: &mut Object,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<bool, Stop> {
        let Some(place) = touch.place else {
            return self.is_own(touch.op, meter);
        };
        let base = self.root(place.base, meter)?;
        let whole = place.disp == 0 && place.size == 4 && touch.whole;
        // With something added a register may have what an earlier turn of a loop gave.
        if place.added && !matches!(base, DefSite::Entry(_)) {
            return self.is_own(touch.op, meter);
        }
        if *step == Step::Held {
            if base != object.base {
                return self.is_own(touch.op, meter);
            }
            if place.is_apart(0) {
                return Ok(true);
            }
            if whole {
                meter.budget.parent_mut().push(&mut self.room.found, at)?;
            }
            return Ok(whole);
        }
        let Some((from, from_disp, _)) = object.from else {
            return Ok(false);
        };
        // The object may be the one that the place is in.
        let is_apart = place.is_apart(from_disp);
        if base == from {
            return Ok(is_apart && (*step == Step::Written || place.is_apart(0)));
        }
        if *step == Step::Written && object.earlier.is_some_and(|(earlier, _)| earlier == base) {
            return Ok(is_apart);
        }
        if *step == Step::Written || self.loaded(base, meter)? != Some((from, from_disp)) {
            return self.is_own(touch.op, meter);
        }
        if !is_apart || place.is_apart(0) {
            return Ok(is_apart);
        }
        let Some(op) = self.read.op_of(base, meter)? else {
            return Ok(false);
        };
        if !whole || object.earlier.is_some_and(|earlier| earlier != (base, op)) {
            return Ok(false);
        }
        object.earlier = Some((base, op));
        meter.budget.parent_mut().push(&mut self.room.found, at)?;
        *step = Step::Written;
        Ok(true)
    }

    /// Whether all that `op` writes is in the frame of the function, below what the caller has.
    fn is_own(&mut self, op: u32, meter: &mut FlowMeter<'_, '_>) -> Result<bool, Stop> {
        let block = self.read.block_of(op as usize, meter)?;
        if self.room.looked[block] == UNREAD {
            let first = self.room.own.len() as u32;
            self.find_own(block, meter)?;
            self.room.looked[block] = (first, self.room.own.len() as u32);
        }
        let (first, last) = self.room.looked[block];
        let own = &self.room.own[first as usize..last as usize];
        meter.charge(search_work(own.len()))?;
        let found = own.binary_search_by(|other| {
            spend(1);
            other.cmp(&op)
        });
        Ok(found.is_ok())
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
            let mem = transfer::stored(&self.read.program.ops[index]);
            if mem.is_some_and(|mem| transfer::is_own(state, mem, sets)) {
                own.push(index as u32);
            }
            Ok(())
        })
    }
}
