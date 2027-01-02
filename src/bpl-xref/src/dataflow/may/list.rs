//! What the body of a routine may write in what it received, on some path.
//!
//! The states of the body give the address of each write and the value. What they do not have is
//! where a load read from, which is noted here, so a write through what the routine loaded from an
//! object that it received is told, and one that puts back what a load read is known for that.
//!
//! A write leaves the list when every path from it to a return makes a certain one over all of its
//! bytes. One that puts back what a load read takes the ones between the load and it, and not the
//! ones before the load. An exception can come right after any write in a region with a handler, so
//! what the path through the handler leaves counts too.
//!
//! A string instruction whose EDI the states lost is as many bytes away as the ones before it moved
//! EDI, in either direction, since the direction flag is not known.

use super::super::domain::{ECX, EDI, GPRS, Kind, OriginKind, Part, Sets, Value};
use super::super::left::{DWORD, Near, SHARED, received};
use super::super::solve::{JOIN_WORK, charge_budget};
use super::super::state::State;
use super::super::transfer::{self, Mem, NO_REG, Op, Segment, Src};
use super::super::{CfgBudget, Exhaustion, Program, left};
use super::{Base, Extent, MayWrite, Put};
use crate::cfg::{search_work, sort_work};

/// Most places whose certain writes take others out of the list. The writes under any other stay in
/// it.
const PLACES: usize = u64::BITS as usize;

/// Where an address or a value starts.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Root {
    Given(Base),
    /// What the load at this address gave.
    Loaded(u32),
}

/// A root and the distance from it.
type Place = (Root, i32);

/// Where a write may be.
#[derive(Clone, Copy, Debug)]
struct Reach {
    place: Place,
    /// How much of what is from there on it may change.
    extent: Extent,
    /// The same in bytes, when the code tells them.
    bytes: Option<u32>,
    /// Whether the place is one that every caller has.
    is_exact: bool,
    /// Whether an index may take it to a part of a dword, and of the one after it.
    is_apart: bool,
}

impl Reach {
    /// By an address that no index moves.
    fn plain(place: Place, bytes: Option<u32>, is_exact: bool) -> Self {
        Self {
            place,
            extent: extent(bytes),
            bytes,
            is_exact,
            is_apart: false,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Stored {
    Number(u32),
    At(Place),
    Unknown,
    Made,
}

/// A write of the body.
#[derive(Clone, Copy, Debug)]
struct Event {
    block: u32,
    op: u32,
    site: u32,
    place: Place,
    extent: Extent,
    value: Stored,
    /// Whether it writes the whole dword whenever it runs.
    is_certain: bool,
}

/// A load of a dword from what the routine received.
#[derive(Clone, Copy, Debug)]
struct Load {
    site: u32,
    op: u32,
    base: Base,
    disp: i32,
}

/// The writes of a body, noted while its operations are replayed.
#[derive(Debug, Default)]
pub(in crate::dataflow) struct Listing {
    events: Vec<Event>,
    /// In the order of the addresses, as the blocks are.
    loads: Vec<Load>,
    /// Where EDI was when a string instruction first moved it in the block, and the bytes that they
    /// moved it since.
    moved: Option<(Place, u32)>,
}

/// What every path from a point to a return does to the places, by their bits.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Cover {
    /// The ones that it writes, and puts none back.
    certain: u64,
    /// The same and the ones that it puts back as a load read them, from the load on.
    covered: u64,
    /// The ones that some path leaves as a load read them.
    restored: u64,
    /// There is no such path.
    is_dead: bool,
}

impl Cover {
    const ALL: Self = Self {
        certain: u64::MAX,
        covered: u64::MAX,
        restored: 0,
        is_dead: true,
    };
    const NONE: Self = Self {
        certain: 0,
        covered: 0,
        restored: 0,
        is_dead: false,
    };

    fn and(self, other: Self) -> Self {
        Self {
            certain: self.certain & other.certain,
            covered: self.covered & other.covered,
            restored: self.restored | other.restored,
            is_dead: self.is_dead && other.is_dead,
        }
    }
}

/// The least and the most that `kind` can be, when the most is no negative number.
fn limits(kind: Kind, sets: &Sets) -> Option<(u32, u32)> {
    let (least, most) = match kind {
        Kind::Const(number) => (number, number),
        Kind::Bits { mask, value } => (value, value | !mask),
        Kind::Set(set) => {
            let mut numbers = sets.atoms(set).iter().map(|atom| match atom.kind() {
                Kind::Const(number) => Some(number),
                _ => None,
            });
            numbers.try_fold((u32::MAX, 0), |(least, most), number| {
                number.map(|number| (least.min(number), most.max(number)))
            })?
        }
        _ => return None,
    };
    (most <= i32::MAX as u32).then_some((least, most))
}

/// What is told of a write in `bytes`.
fn extent(bytes: Option<u32>) -> Extent {
    let told = |bytes| u8::try_from(bytes).map_or(Extent::Past, Extent::Bytes);
    bytes.map_or(Extent::From, told)
}

/// Whether any two numbers that `kind` can be, `scale` times each, are a multiple of four apart.
fn by_dwords(kind: Kind, scale: u8, sets: &Sets) -> bool {
    // The bits of the number that say where in a dword it is.
    let low = 4_u32.div_ceil(scale.into()) - 1;
    match kind {
        _ if low == 0 => true,
        Kind::Const(_) => true,
        Kind::Bits { mask, .. } => mask & low == low,
        Kind::Set(set) => {
            let mut atoms = sets.atoms(set).iter().map(|atom| match atom.kind() {
                Kind::Const(number) => Some(number & low),
                _ => None,
            });
            atoms
                .next()
                .flatten()
                .is_some_and(|first| atoms.all(|one| one == Some(first)))
        }
        _ => false,
    }
}

/// Where what the routine received put `kind`, or what a load gave.
fn root_of(state: &State, near: &Near, reg: u8) -> Option<Place> {
    if usize::from(reg) >= GPRS {
        return None;
    }
    if let Some((site, disp)) = near.of(state, reg) {
        return Some((Root::Loaded(site), disp));
    }
    given(state.reg(reg).kind())
}

/// The place that `kind` is an address of, by what the routine received.
fn given(kind: Kind) -> Option<Place> {
    let (from, disp) = received(kind)?;
    Some((Root::Given(from.into()), disp))
}

impl Listing {
    /// The most bytes that the notes of a program with `stores` operations that write need, the ones
    /// of its list included. A vector that grows may hold twice what it has.
    pub(in crate::dataflow) fn bytes(program: &Program, stores: usize) -> usize {
        let blocks = program.blocks.len() * 3 * size_of::<Cover>();
        let marks = 2 * size_of::<Mark>() + size_of::<(Base, i32)>() + size_of::<bool>();
        let covers = size_of::<Cover>();
        let each = 2 * (size_of::<Event>() + size_of::<MayWrite>()) + marks + covers;
        blocks + 2 * stores * each + 2 * program.ops.len() * size_of::<Load>()
    }

    pub(in crate::dataflow) fn start_block(&mut self) {
        self.moved = None;
    }

    /// Notes `op`, the one at `at` of the program, which runs in `state`. `popped` is what a `pop`
    /// to memory brings.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::dataflow) fn see(
        &mut self,
        state: &State,
        near: &Near,
        op: &Op,
        (block, at, site): (u32, u32, u32),
        popped: Option<Value>,
        sets: &Sets,
    ) {
        if let Op::Move {
            src: Src::Load(mem),
            ..
        }
        | Op::Push {
            src: Some(Src::Load(mem)),
            ..
        } = *op
            && mem.size == DWORD
            && let Some((address, _)) = transfer::address(state, mem, sets)
            && let Some((Root::Given(base), disp)) = given(address)
            && (base != Base::Frame || disp >= 4)
        {
            self.loads.push(Load {
                site,
                op: at,
                base,
                disp,
            });
        }
        if let Some((mem, src)) = left::store_of(state, op) {
            let is_plain = !matches!(op, Op::Generic { .. }) || src.is_some();
            let is_whole = mem.size == DWORD && is_plain;
            let value = match (src, popped) {
                _ if !is_whole => Stored::Made,
                (Some(Src::Imm(number)), _) => Stored::Number(number),
                (Some(Src::Reg(view)), _) if view.part == Part::Full => {
                    match near.of(state, view.reg) {
                        Some((load, disp)) => Stored::At((Root::Loaded(load), disp)),
                        None => stored(state.reg(view.reg)),
                    }
                }
                (Some(Src::Reg(_)), _) => Stored::Made,
                (_, Some(popped)) => stored(popped),
                _ => Stored::Unknown,
            };
            let places = self.places(state, near, op, mem, sets);
            for one in places.into_iter().flatten() {
                let (place, extent, is_exact) = (one.place, one.extent, one.is_exact);
                let value = match one.is_apart {
                    true => Stored::Made,
                    false => value,
                };
                self.events.push(Event {
                    block,
                    op: at,
                    site,
                    place,
                    extent,
                    value,
                    is_certain: is_exact && is_whole,
                });
            }
        }
        self.follow(state, near, op);
    }

    /// The places that `op` may write at `mem`, each with whether it is one that every caller has.
    /// None in the frame of the routine, in the data of the image by an index that is not known, and by
    /// an address that comes from somewhere else.
    fn places(
        &self,
        state: &State,
        near: &Near,
        op: &Op,
        mem: Mem,
        sets: &Sets,
    ) -> [Option<Reach>; 2] {
        if mem.segment != Segment::Flat {
            return [None; 2];
        }
        let whole = match (mem.size, op) {
            (0, &Op::Generic { also, .. }) if also.step() != 0 => {
                let most = limits(state.reg(ECX).kind(), sets).map(|(_, most)| most);
                most.and_then(|most| most.checked_mul(also.step().into()))
            }
            (0, _) => None,
            (size, _) => Some(size.into()),
        };
        if whole == Some(0) {
            return [None; 2];
        }
        let plain = |place, is_exact| Reach::plain(place, whole, is_exact);
        let found = match transfer::address(state, mem, sets) {
            Some((Kind::Const(at), rests)) => {
                let place = (Root::Given(Base::Fixed), at as i32);
                [Some(plain(place, rests.is_subset(SHARED))), None]
            }
            Some((kind, rests)) if let Some(place) = given(kind) => {
                [Some(plain(place, rests.is_subset(SHARED))), None]
            }
            _ => match self.moved {
                Some(((root, disp), by)) if mem.base == EDI && mem.index == NO_REG => {
                    let disp = disp.wrapping_add_unsigned(mem.disp);
                    let more = by.checked_mul(2);
                    let bytes = whole
                        .zip(more)
                        .and_then(|(size, more)| size.checked_add(more));
                    let extent = match extent(bytes) {
                        Extent::From => Extent::Anywhere,
                        told => told,
                    };
                    let start = (root, disp.saturating_sub_unsigned(by));
                    let one = Reach {
                        extent,
                        bytes,
                        ..plain(start, false)
                    };
                    [Some(one), None]
                }
                _ => indexed(state, near, mem, whole, sets),
            },
        };
        // Below the return address it is of the routine.
        let is_own = |one: &Reach| {
            let (root, disp) = one.place;
            root == Root::Given(Base::Frame)
                && match one.bytes {
                    Some(bytes) => i64::from(disp) + i64::from(bytes) <= 4,
                    None => disp < 4,
                }
        };
        found.map(|one| one.filter(|one| !is_own(one)))
    }

    /// Goes past `op`, which runs in `state`.
    fn follow(&mut self, state: &State, near: &Near, op: &Op) {
        let step = match *op {
            Op::Generic {
                also,
                store: Some(mem),
                ..
            } if mem.size != 0 => u32::from(also.step()),
            _ => 0,
        };
        if step != 0 {
            let start = self.moved.or_else(|| Some((root_of(state, near, EDI)?, 0)));
            self.moved = start.map(|(place, by)| (place, by.saturating_add(step)));
        } else if op.written() >> EDI & 1 != 0 || matches!(op, Op::Call { .. }) {
            self.moved = None;
        }
    }

    fn load_at(&self, site: u32) -> Option<&Load> {
        let at = self.loads.binary_search_by_key(&site, |load| load.site);
        at.ok().map(|at| &self.loads[at])
    }

    /// The load of the place of `event` that gave what it puts back there, by its operation, and
    /// `None` for what an argument had at the entry.
    fn puts_back(&self, event: &Event) -> Option<Option<u32>> {
        let (Root::Given(base), disp) = event.place else {
            return None;
        };
        match event.value {
            _ if !event.is_certain => None,
            Stored::At((Root::Loaded(site), 0)) => {
                let load = self.load_at(site)?;
                ((load.base, load.disp) == (base, disp)).then_some(Some(load.op))
            }
            Stored::At((Root::Given(Base::Argument(at)), 0)) => {
                (base == Base::Frame && at == disp).then_some(None)
            }
            _ => None,
        }
    }

    /// What the body of `program` may leave.
    pub(in crate::dataflow) fn finish(
        mut self,
        budget: &mut CfgBudget<'_>,
        program: &Program,
        states: &[State],
    ) -> Result<Vec<MayWrite>, Exhaustion> {
        if self.events.is_empty() {
            return Ok(Vec::new());
        }
        let count = self.events.len();
        // Both come in the order of the blocks.
        charge_budget(budget, (self.loads.len() + count) as u64)?;
        if !self.loads.is_sorted_by_key(|load| load.site) {
            charge_budget(budget, sort_work(self.loads.len()))?;
            self.loads.sort_unstable_by_key(|load| load.site);
        }
        if !self.events.is_sorted_by_key(|event| event.op) {
            charge_budget(budget, sort_work(count))?;
            self.events.sort_unstable_by_key(|event| event.op);
        }
        let mut places: Vec<(Base, i32)> = Vec::with_capacity(count);
        places.extend(self.events.iter().filter_map(|event| match event.place {
            (Root::Given(base), disp) if event.is_certain => Some((base, disp)),
            _ => None,
        }));
        charge_budget(budget, sort_work(places.len()))?;
        places.sort_unstable();
        places.dedup();
        places.truncate(PLACES);
        let bit = |event: &Event| {
            let (Root::Given(base), disp) = event.place else {
                return 0;
            };
            let found = places.binary_search(&(base, disp)).ok();
            found
                .filter(|_| event.is_certain)
                .map_or(0, |at| 1u64 << at)
        };
        // The loads up to which what is put back is covered.
        let search = 2 * search_work(places.len()) + search_work(self.loads.len());
        charge_budget(budget, search * count as u64)?;
        let mut marks: Vec<Mark> = Vec::with_capacity(2 * count);
        let mut back = vec![false; count];
        for (at, event) in self.events.iter().enumerate() {
            let bit = bit(event);
            let load = self.puts_back(event);
            back[at] = load.is_some();
            if let Some(Some(load)) = load {
                marks.push(Mark {
                    op: load,
                    bit,
                    does: Does::Loads,
                });
            }
            let does = match load {
                Some(_) => Does::PutsBack,
                None => Does::Writes,
            };
            marks.push(Mark {
                op: event.op,
                bit,
                does,
            });
        }
        if !marks.is_sorted_by_key(|mark| mark.op) {
            charge_budget(budget, sort_work(marks.len()))?;
            marks.sort_unstable_by_key(|mark| mark.op);
        }
        let covers = Covers::read(budget, program, states, &marks)?;
        // Each one with the places from the first that has a byte of it on, one of which covers a byte
        // at least.
        let near = |event: &Event| match event.extent {
            Extent::Bytes(size) => places.len().min(usize::from(size) + 4),
            Extent::Past | Extent::From | Extent::Anywhere => 0,
        };
        let near: usize = self.events.iter().map(near).sum();
        charge_budget(budget, (2 * count + marks.len() + near) as u64)?;
        let after = covers.after(program, &marks, &self.events);
        // What is left of the write without the bytes at each end that are written again.
        let rest = |event: &Event, cover: Cover| {
            if cover.is_dead {
                return None;
            }
            let (_, disp) = event.place;
            let ((Root::Given(base), _), Extent::Bytes(size)) = (event.place, event.extent) else {
                return Some((disp, event.extent));
            };
            let start = i64::from(disp);
            let (mut from, mut end) = (start, start + i64::from(size));
            let first = places.partition_point(|&(own, one)| {
                (own, i64::from(one)) <= (base, start - i64::from(DWORD))
            });
            // The last places in a row.
            let mut row = (start, start);
            for (at, &(own, disp)) in places.iter().enumerate().skip(first) {
                let disp = i64::from(disp);
                if own != base || disp >= end {
                    break;
                }
                if cover.covered >> at & 1 == 0 {
                    continue;
                }
                if disp > row.1 {
                    row.0 = disp;
                }
                row.1 = disp + i64::from(DWORD);
                if row.0 <= start {
                    from = row.1;
                }
            }
            if row.1 >= end {
                end = end.min(row.0);
            }
            let is_left = from < end;
            is_left.then(|| (from as i32, Extent::Bytes((end - from) as u8)))
        };
        let mut out: Vec<MayWrite> = Vec::with_capacity(count);
        let always = covers.entry(program).certain;
        for (at, event) in self.events.iter().enumerate() {
            let Some((from, extent)) = rest(event, after[at]) else {
                continue;
            };
            let (root, _) = event.place;
            let Some((base, via, disp)) = self.told((root, from)).filter(|_| !back[at]) else {
                continue;
            };
            let value = match event.value {
                _ if extent != event.extent => Put::Made,
                Stored::Number(number) => Put::Number(number),
                Stored::At((Root::Given(base), disp)) => Put::Received(base, disp),
                Stored::At((Root::Loaded(_), 0)) | Stored::Unknown => Put::Unknown,
                Stored::At((Root::Loaded(_), _)) | Stored::Made => Put::Made,
            };
            out.push(MayWrite {
                base,
                via,
                disp,
                extent,
                value,
                always: always & bit(event) != 0,
                image: 0,
                site: event.site,
            });
        }
        charge_budget(budget, 2 * sort_work(out.len()))?;
        out.sort_unstable_by_key(MayWrite::order);
        out.dedup_by(|one, before| one.order().0 == before.order().0);
        alone(&mut out);
        Ok(out)
    }

    /// `place` by what the routine received.
    fn told(&self, (root, disp): Place) -> Option<(Base, Option<i32>, i32)> {
        match root {
            Root::Given(base) => Some((base, None, disp)),
            Root::Loaded(site) => {
                let load = self.load_at(site)?;
                Some((load.base, Some(load.disp), disp))
            }
        }
    }
}

/// Leaves as certain only the writes of the sorted `list` that no other of the same base may be over.
fn alone(list: &mut [MayWrite]) {
    let mut first = 0;
    while first < list.len() {
        let is_same = |one: &MayWrite| (one.base, one.via) == (list[first].base, list[first].via);
        let count = list[first..].iter().take_while(|one| is_same(one)).count();
        let of_base = &mut list[first..first + count];
        first += count;
        // One may be before the place where it starts.
        let is_loose = of_base.iter().any(|one| one.extent == Extent::Anywhere);
        let mut end = i64::MIN;
        let mut last: Option<usize> = None;
        for at in 0..of_base.len() {
            let (from, to) = of_base[at].bytes();
            let is_over = is_loose || from < end;
            if is_over {
                of_base[at].always = false;
                if let Some(last) = last {
                    of_base[last].always = false;
                }
            }
            if to >= end {
                (end, last) = (to, Some(at));
            }
        }
    }
}

/// What a store of a register that no load of the block gave puts there.
fn stored(value: Value) -> Stored {
    match value.kind() {
        Kind::Origin {
            site,
            kind: OriginKind::Load,
            ..
        } => Stored::At((Root::Loaded(site), 0)),
        _ if !value.hypotheses().is_subset(SHARED) => Stored::Unknown,
        Kind::Const(number) => Stored::Number(number),
        kind => given(kind).map_or(Stored::Unknown, Stored::At),
    }
}

/// The places of `mem` when a register of it has an address that the routine received or loaded, and
/// what the other one adds is not known. Two such registers may each have the address.
fn indexed(
    state: &State,
    near: &Near,
    mem: Mem,
    whole: Option<u32>,
    sets: &Sets,
) -> [Option<Reach>; 2] {
    let past = |(root, disp): Place, more: u32| (root, disp.wrapping_add_unsigned(more));
    let root = |reg: u8| root_of(state, near, reg).map(|place| past(place, mem.disp));
    if mem.index == NO_REG && mem.bit == NO_REG {
        let plain = |place| Reach::plain(place, whole, false);
        return [root(mem.base).map(plain), None];
    }
    // The dwords from the address to the ones of the bit, whose offset has a sign, in 16 bits for an
    // operand of 16.
    let (whole, bits) = match usize::from(mem.bit) < GPRS {
        true => {
            // Of a count or an index such a byte tells nothing, so a write that starts in the frame of
            // the routine is taken to stay there.
            let bits = match state.reg(mem.bit).kind() {
                Kind::Byte => Some((0, 0xff)),
                kind => limits(kind, sets),
            };
            let bits = bits.filter(|&(_, most)| most <= i16::MAX as u32);
            let dwords = bits.map(|(least, most)| (least / 32 * 4, most / 32 * 4));
            (Some(DWORD.into()), dwords)
        }
        false => (whole, Some((0, 0))),
    };
    let reach = |place: Option<Place>, index: u8, scale: u8| {
        let place = place?;
        let kind = match usize::from(index) < GPRS {
            true => state.reg(index).kind(),
            false => Kind::Const(0),
        };
        let is_apart = !by_dwords(kind, scale.max(1), sets);
        let ends = limits(kind, sets).zip(bits).and_then(|(index, bits)| {
            let sum = |one: u32, bits: u32| one.checked_mul(scale.max(1).into())?.checked_add(bits);
            Some((sum(index.0, bits.0)?, sum(index.1, bits.1)?))
        });
        let Some((least, most)) = ends else {
            return Some(Reach {
                extent: Extent::Anywhere,
                is_apart,
                ..Reach::plain(place, None, false)
            });
        };
        let bytes = whole.and_then(|size| size.checked_add(most - least));
        Some(Reach {
            is_apart,
            ..Reach::plain(past(place, least), bytes, false)
        })
    };
    let of_index = root(mem.index).filter(|_| mem.scale <= 1);
    [
        reach(root(mem.base), mem.index, mem.scale),
        reach(of_index, mem.base, 1),
    ]
}

/// Something that the walk back over a block meets.
#[derive(Clone, Copy, Debug)]
struct Mark {
    op: u32,
    bit: u64,
    does: Does,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Does {
    Writes,
    /// It puts back what a load read.
    PutsBack,
    /// It is the load.
    Loads,
}

/// What every path from the start of each block writes before a return.
struct Covers {
    starts: Vec<Cover>,
    /// What every handler of a region that the block is in leaves covered.
    caught: Vec<Cover>,
    ends: Vec<Cover>,
}

impl Covers {
    fn read(
        budget: &mut CfgBudget<'_>,
        program: &Program,
        states: &[State],
        marks: &[Mark],
    ) -> Result<Self, Exhaustion> {
        let blocks = program.blocks.len();
        let mut all = Self {
            starts: vec![Cover::ALL; blocks],
            caught: vec![Cover::ALL; blocks],
            ends: vec![Cover::ALL; blocks],
        };
        let round = (blocks + program.succs.len() + marks.len()) as u64;
        let mut is_new = true;
        while is_new {
            is_new = false;
            charge_budget(budget, JOIN_WORK * round)?;
            for at in (0..blocks).rev() {
                let block = &program.blocks[at];
                if !states[at].reached() {
                    continue;
                }
                let succs = program.succs(block).iter();
                // An instruction that ends the body leaves the places as they are there.
                let end = match block.return_pop.is_some() || block.jumps_out {
                    true => Cover::NONE,
                    false => succs.fold(Cover::ALL, |end, succ| {
                        end.and(all.starts[succ.target as usize])
                    }),
                };
                all.ends[at] = end;
                let own = &marks[span(marks, block.first_op, block.first_op + block.ops)];
                let caught = all.caught_in(program, at);
                let start = back(own, end.and(caught), caught);
                is_new |= start != all.starts[at];
                all.starts[at] = start;
            }
            for at in 0..blocks {
                let succs = program.succs(&program.blocks[at]);
                let caught = all.caught_in(program, at);
                for succ in succs {
                    // The handler is out of the region that it handles.
                    let around = match succ.exceptional {
                        true => all.caught[at],
                        false => caught,
                    };
                    let own = &mut all.caught[succ.target as usize];
                    let next = own.and(around);
                    is_new |= next != *own;
                    *own = next;
                }
            }
        }
        Ok(all)
    }

    fn entry(&self, program: &Program) -> Cover {
        self.starts[program.entry as usize]
    }

    /// What every path from right after each of `events` writes. Each mark is gone over once.
    fn after(&self, program: &Program, marks: &[Mark], events: &[Event]) -> Vec<Cover> {
        let mut all = vec![Cover::NONE; events.len()];
        let mut left = marks.len();
        let mut of_block: Option<(u32, Cover, Cover)> = None;
        for (event, after) in events.iter().zip(&mut all).rev() {
            let (cover, caught) = match of_block {
                Some((block, cover, caught)) if block == event.block => (cover, caught),
                _ => {
                    let at = event.block as usize;
                    let block = &program.blocks[at];
                    left = span(marks, block.first_op, block.first_op + block.ops).end;
                    let caught = self.caught_in(program, at);
                    (self.ends[at].and(caught), caught)
                }
            };
            let since = marks[..left].iter().rev();
            let since = since.take_while(|mark| mark.op > event.op).count();
            let cover = back(&marks[left - since..left], cover, caught);
            left -= since;
            *after = cover;
            of_block = Some((event.block, cover, caught));
        }
        all
    }

    /// What an exception in the block `at` leaves covered, by the handlers of the regions that it is
    /// in and of the one that it opens.
    fn caught_in(&self, program: &Program, at: usize) -> Cover {
        let succs = program.succs(&program.blocks[at]).iter();
        let handlers = succs.filter(|succ| succ.exceptional);
        handlers.fold(self.caught[at], |caught, succ| {
            caught.and(self.starts[succ.target as usize])
        })
    }
}

/// The positions of `marks` from the operation `from` to before `to`.
fn span(marks: &[Mark], from: u32, to: u32) -> std::ops::Range<usize> {
    let before = |op: u32| marks.partition_point(|mark| mark.op < op);
    before(from)..before(to)
}

/// `end` before `marks`, where an exception may leave with no more than `caught`.
fn back(marks: &[Mark], end: Cover, caught: Cover) -> Cover {
    marks.iter().rev().fold(end, |mut cover, mark| {
        crate::look();
        match mark.does {
            Does::Writes => {
                // The place ends with what a load gave, and not with this, where it is put back.
                cover.certain |= mark.bit & !cover.restored;
                cover.covered |= mark.bit;
            }
            Does::PutsBack => {
                cover.restored |= mark.bit & !cover.covered;
                cover.covered |= mark.bit;
            }
            Does::Loads => cover.covered &= cover.certain | !mark.bit,
        }
        cover.and(caught)
    })
}
