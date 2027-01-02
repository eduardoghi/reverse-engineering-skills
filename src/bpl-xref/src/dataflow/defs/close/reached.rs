//! What some path may leave in a place before who reads it.
//!
//! The class of an object is supposed of what the code does not show, so it falls when the code
//! puts another thing where it comes from, even by one path only. The places are the first dword of
//! each object that the list reads, which has its table, and the fields that the list loads.
//!
//! [`super::writes`] finds what is there by every path. Here each path that the flow shows is
//! followed back from the reader until a write that is certain to be in the same place, and every
//! write on the way that can be there is given. Who reads the types says which of them the place
//! can have, so a write that the place admits ends its path as any other.
//!
//! A place is named by where its address comes from and the loads from there, so two registers can
//! have the same place without one definition. That says that a write can be there. It is certain
//! only with the same definition, not made again in between. A write by an address that comes from
//! somewhere else is not given, since nothing in the code says that it is the same object. The
//! exceptions are an address that is only calculated and an object of the file, which can be the
//! one that the function got from somewhere.
//!
//! A value that was read from the place and is written back there takes the path to the read, since
//! what was done in between is gone.
//!
//! The registers that a call keeps under a hypothesis are followed as if it held, since one that
//! the answer does not name can also contradict it. A write ends a path only by what the reader
//! rests on too.

use super::writes::{base_of, based, from_frame, happens, reaches, stack_step, write_of};
use super::*;
use crate::cfg::{EDGE_CONDITIONAL_FALSE, EDGE_CONDITIONAL_TRUE};
use crate::dataflow::may::{self, Base, Extent, MayWrite, Put};
use crate::dataflow::{CallSummary, GivesBack, Part, StackDelta};
use crate::rtti::{VmtLayout, read_u32_at};
use crate::semantics::ops::{Also, UnOp, source_of};
use crate::sorting::sort_by_key;
use crate::x86::Instruction;

#[cfg(test)]
thread_local! {
    /// The work of the searches of the thread.
    pub(crate) static WORK: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// The bytes that were paid for the last lists of a frame, and the ones that making them took.
    pub(crate) static LISTED: std::cell::Cell<(u64, u64)> = const { std::cell::Cell::new((0, 0)) };
}

/// Something that a path may leave in the place of a reader.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Reached {
    pub to: Reader,
    /// The instruction.
    pub at: Va,
    /// The address of the object of the file that is written, when nothing says that it is the one
    /// of the reader.
    pub fixed: Option<u32>,
    pub value: ReachedValue,
    pub place: PlaceBy,
    /// Whether a limit left open that it is certain to be in the place, where it would end the path.
    pub may_end: bool,
}

/// What says that a write can be in the place of a reader.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PlaceBy {
    /// The code.
    Code,
    /// The code, but only past a write that [may end](Reached::may_end) the path.
    CodePast,
    /// Only that a limit ended the search for what one of the two addresses comes from, or for the
    /// comparisons that say what the place has.
    Limit,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReachedValue {
    Number(u32),
    /// The address of a dword of the module that has this number.
    Object(u32),
    /// What this definition of the list left, whole.
    Defined(DefSite),
    /// A whole value that comes from somewhere that is not told.
    Unknown,
    /// A value that the code makes by a calculation or in parts.
    Made,
    /// One that a limit ended the search for. It can be any.
    Cut,
}

impl ReachedValue {
    /// The value with `disp` added, which makes another one of what is not a number.
    fn plus(self, disp: i32) -> Self {
        match self {
            _ if disp == 0 => self,
            Self::Number(number) => Self::Number(number.wrapping_add_signed(disp)),
            _ => Self::Made,
        }
    }
}

/// The most loads from its root that a name has.
const LOADS: usize = 3;
/// The most names of one address.
const NAMES: usize = 8;
/// The most definitions that are followed for the names of one address, or for one value. An address
/// with more than one of these limits allows is [cut](Cut::Limit), and so is a value. So is one that
/// comes from a register with more than [`DEFINITIONS`](super::super::DEFINITIONS).
const FOLLOWED: u32 = 32;

/// Where an address starts.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Root {
    /// The image, by the address.
    Fixed,
    /// The stack argument at this distance from the ESP of the entry.
    Argument(i32),
    Site(DefSite),
}

/// A root and the displacements of the loads from there.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Path {
    root: Root,
    count: u8,
    loads: [i32; LOADS],
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Name {
    path: Path,
    disp: i32,
    /// Whether something that is not known is added too.
    any: bool,
    /// Whether it is only where a limit ended the search, so it can also be another one.
    stopped: bool,
}

impl Name {
    /// Whether it is one address of the image.
    fn is_fixed(&self) -> bool {
        self.path.root == Root::Fixed && self.path.count == 0 && !self.any
    }
}

/// Whether an address can have other names than the ones that were found. It may then be the same as
/// any other address.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Cut {
    No,
    /// A limit ended the search for them.
    Limit,
    /// Nothing tells them, whatever the limits are.
    Untold,
}

/// The names that one address can have.
#[derive(Clone, Copy, Debug)]
struct Names {
    all: [Name; NAMES],
    count: u8,
    /// Whether it can be one that comes from nowhere, only calculated.
    made: bool,
    cut: Cut,
    /// The place in [`Followed::open`] of the earliest definition that these came back to, and
    /// whether something was added on the way, as in a loop.
    turn: Option<(u8, bool)>,
}

/// The definitions that are followed for the names of one address.
struct Followed {
    left: u32,
    /// The ones that the one of now was reached through.
    open: [Option<DefSite>; FOLLOWED as usize],
    depth: usize,
}

impl Followed {
    fn new() -> Self {
        Self {
            left: FOLLOWED,
            open: [None; FOLLOWED as usize],
            depth: 0,
        }
    }
}

/// What an address lacks when nothing tells the others only if `is_untold`.
fn untold_if(is_untold: bool) -> Cut {
    match is_untold {
        true => Cut::Untold,
        false => Cut::No,
    }
}

impl Names {
    const NONE: Names = Names {
        all: [Name {
            path: Path {
                root: Root::Fixed,
                count: 0,
                loads: [0; LOADS],
            },
            disp: 0,
            any: false,
            stopped: false,
        }; NAMES],
        count: 0,
        made: false,
        cut: Cut::No,
        turn: None,
    };

    fn one(root: Root, disp: i32) -> Self {
        let mut names = Self::NONE;
        names.all[0].path.root = root;
        names.all[0].disp = disp;
        names.count = 1;
        names
    }

    fn iter(&self) -> impl Iterator<Item = &Name> {
        self.all[..usize::from(self.count)].iter()
    }

    /// The only one, when there are no others.
    fn single(&self) -> Option<&Name> {
        match self.count {
            1 if !self.made && self.cut == Cut::No => self.all.first(),
            _ => None,
        }
    }

    /// The only one that they can be for a write to be certain by it, `None` when there can be none.
    /// It is not known, `Some(None)`, where a limit ended the search before the first one.
    fn possible(&self) -> Option<Option<&Name>> {
        let mut found = self.iter().filter(|name| !name.stopped);
        let first = found.next();
        let is_told = first.is_none_or(|name| !name.any && name.path.count == 0);
        let can_be = is_told && found.next().is_none() && !self.made && self.cut != Cut::Untold;
        can_be.then_some(first)
    }

    /// The same, and with the others of `cut`.
    fn or_cut(mut self, cut: Cut) -> Self {
        self.cut = self.cut.max(cut);
        self
    }

    /// The same, as far from all of them as `other`, whose own ones are not taken.
    fn with(mut self, other: &Names) -> Self {
        self.cut = self.cut.max(other.cut);
        self.turn = match (self.turn, other.turn) {
            (Some((one, adds)), Some((two, other))) => Some((one.min(two), adds || other)),
            (one, two) => one.or(two),
        };
        self
    }

    /// Those of the definition at `depth` once all that gives them was followed. One that comes
    /// back to itself with something added has any number of them.
    fn closed(mut self, depth: usize, own: Names) -> Self {
        let Some((to, adds)) = self.turn else {
            return self;
        };
        if adds {
            self = self.any();
        }
        if usize::from(to) >= depth {
            self.turn = None;
            if self.count == 0 && !self.made {
                return own.or_cut(self.cut);
            }
        }
        self
    }

    fn any(mut self) -> Self {
        for name in &mut self.all[..usize::from(self.count)] {
            name.any = true;
        }
        self
    }

    /// Adds those of `other`.
    fn join(&mut self, other: &Names) {
        self.made |= other.made;
        *self = self.with(other);
        for name in other.iter() {
            self.add(name);
        }
    }

    fn add(&mut self, name: &Name) {
        let count = usize::from(self.count);
        let mut same = self.all[..count]
            .iter_mut()
            .filter(|own| own.path == name.path);
        if same.any(|own| own.any || own.disp == name.disp && own.any == name.any) {
            return;
        }
        if let Some(slot) = self.all.get_mut(count) {
            *slot = *name;
            self.count += 1;
        } else if let Some(own) = self.all.iter_mut().find(|own| own.path == name.path) {
            own.any = true;
        } else {
            self.cut = self.cut.max(Cut::Limit);
        }
    }

    /// The same with `disp` added, and with something not known when `any`.
    fn plus(mut self, disp: i32, any: bool) -> Self {
        for name in &mut self.all[..usize::from(self.count)] {
            name.disp = name.disp.wrapping_add(disp);
            name.any |= any;
        }
        if let Some((_, adds)) = &mut self.turn {
            *adds |= any || disp != 0;
        }
        self
    }

    /// The names of what is at `disp` from these addresses, which `site` loads.
    fn loaded(&self, disp: i32, site: Root) -> Self {
        // Each turn of a loop that loads what the next one loads from has a name of its own.
        let cut = match self.turn {
            Some(_) => Cut::Untold,
            None => self.cut,
        };
        let own = Self::one(site, 0).or_cut(cut);
        if self.count == 0 {
            return own;
        }
        let mut names = Self::NONE.or_cut(cut);
        for name in self.iter() {
            let count = usize::from(name.path.count);
            if name.any || count == LOADS {
                names.join(&own.or_cut(if name.any { Cut::No } else { Cut::Limit }));
                continue;
            }
            let mut path = name.path;
            path.loads[count] = name.disp.wrapping_add(disp);
            path.count += 1;
            let mut one = Self::NONE;
            one.all[0].path = path;
            one.count = 1;
            names.join(&one);
        }
        names
    }
}

/// A write that can be in a place of the list.
#[derive(Clone, Copy, Debug)]
struct Store {
    op: usize,
    write: MayWrite,
    names: Names,
    from: From,
    /// The values in [`Reaches::values`], once they were looked for.
    values: Option<(u32, u32)>,
    /// The last reader that has them.
    given: Option<Reader>,
    /// The last reader whose place the code says that it can be in, and by what.
    told: Option<(Reader, PlaceBy)>,
    /// It is no write. The place has the value only where the block goes on to this one.
    to: Option<u32>,
}

impl Store {
    /// Whether a limit left out where it can be.
    fn is_cut(&self) -> bool {
        self.names.cut == Cut::Limit || self.write.extent == Extent::Past
    }
}

/// What a register has where an address is taken from it.
#[derive(Clone, Copy, Debug)]
struct From {
    reached: Reaching,
    /// The block and what holds the value there, which is one value for the whole block.
    held: Option<(usize, Id)>,
}

/// A place of the list, and who reads it.
#[derive(Clone, Copy, Debug)]
struct Place {
    to: Reader,
    op: usize,
    /// From what the register has.
    disp: i32,
    names: Names,
    from: From,
    look: Look,
}

/// What a way back to the writes of a place takes from the limits.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Look {
    /// An address that one of them cut can be any other.
    All,
    /// The same, and the writes that the code says are noted on the way, which is the one of
    /// [`Look::Told`] when the address of the place is whole.
    Both,
    /// It is only what was found, so only the writes that the code says are left.
    Told,
    /// The same, and a write ends the way where it would if its address were that of the place.
    Ending,
}

/// What a way back still looks for.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Way {
    /// The names whose root was not made again since, by one bit for each.
    names: u8,
    /// Whether the register of the reader may have been defined again since.
    crossed: bool,
}

/// How a way gets to the end of a block.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum By {
    /// From inside of it, or to a block that says nothing of what it had.
    Any,
    /// By an exception, which may have left the block anywhere.
    Exception,
    /// To this block, by a jump that says what a place has.
    Test(u32),
}

/// The kinds of ways that the end of a block has, by [`By`] and [`Way::crossed`].
const WAYS: usize = 6;

/// A part of a block to go back through, from before the operation at `end`.
#[derive(Clone, Copy, Debug)]
struct Turn {
    block: usize,
    end: usize,
    way: Way,
    by: By,
}

/// What a function does with the places of its frame, each from the ESP of its entry. The ones by
/// ESP are also without a place.
#[derive(Debug, Default)]
pub(super) struct Frame {
    /// The places with the register and the operation that put something there, in order.
    slots: Vec<(Option<i32>, Gpr, u32)>,
    /// The operations that read a place, in order.
    reads: Vec<(u32, Option<i32>)>,
    /// The first and the last operation of its loops, in order.
    loops: Vec<(u32, u32)>,
}

impl Frame {
    /// The bytes of the lists and of the sort of the longest one.
    #[cfg(test)]
    fn taken(&self) -> u64 {
        let slots = self.slots.capacity() * size_of::<(Option<i32>, Gpr, u32)>();
        let reads = self.reads.capacity() * size_of::<(u32, Option<i32>)>();
        let sort = crate::sorting::sort_room::<(Option<i32>, Gpr, u32)>(self.slots.len());
        (slots + reads) as u64 + sort
    }

    /// Adds what `what`, the operation `op`, puts and reads, which the lists have room for. Returns
    /// whether all its places are known by [`frame_held`] before it.
    fn note(&mut self, op: u32, what: &Op, held: [Option<i32>; 2]) -> bool {
        let mut is_told = true;
        if let Some((to, _)) = kept_in_frame(what) {
            let place = place_by(to, held);
            is_told = place.is_some();
            self.slots.extend(place.map(|at| (Some(at), to.0, op)));
            self.slots.extend((to.0 == ESP).then_some((None, ESP, op)));
        }
        if let Some(from) = read_in_frame(what) {
            let place = place_by(from, held);
            is_told &= place.is_some();
            self.reads.push((op, place));
        }
        is_told
    }
}

/// The lists of [`Read::list_reached`], kept from one function to the next.
#[derive(Debug, Default)]
pub(super) struct Reaches {
    /// In the order of the operations.
    stores: Vec<Store>,
    places: Vec<Place>,
    /// Whether a limit cut the address of one of the stores.
    cuts_store: bool,
    /// Whether it cut the address of the place of now or of a store that can be there by that.
    is_cut: bool,
    /// Whether the way back from that place passed a store that [may end](Reached::may_end) it.
    may_end: bool,
    values: Vec<ReachedValue>,
    /// The block that an edge goes to, the one that it leaves and how.
    before: Vec<(u32, u32, By)>,
    /// For each block, and for the end, its first store and the first edge that goes to it.
    firsts: Vec<(u32, u32)>,
    /// The names that already went back from the end of each block, for each kind of way.
    seen: Vec<[u8; WAYS]>,
    marked: Vec<u32>,
    open: Vec<Turn>,
    /// How many of the stores that can be in the place of now no way came to yet, and of those that
    /// the code says, which only [`Look::Both`] counts apart.
    left: usize,
    untold: usize,
    /// The store of each of the last ones of [`Closing::reached`], the ones of the place of now.
    owners: Vec<u32>,
    /// The operations that make again something that a place depends on.
    turns: Vec<(usize, Way)>,
    /// The blocks that end in a test, with the one where both sides are the same.
    tested: Vec<(u32, u32)>,
}

/// What of a program may say what an object has, noted as it is made.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Near {
    /// Whether it or a routine that it calls writes by something else than ESP.
    writes: bool,
    tests: Tests,
}

/// The most tests of a program that are read. With one more, every place of the list can have what
/// is not known, by [a limit](PlaceBy::Limit).
const TESTS: usize = 16;

/// The comparisons of a program that can tell which table an object has where a jump goes.
#[derive(Clone, Copy, Debug, Default)]
struct Tests {
    all: [Option<Test>; TESTS],
    count: usize,
    /// The jump of the first one that is not read.
    past: Option<u32>,
    /// The registers that have what may be a table, and those that have a number of the code, since
    /// the start of the block.
    tables: u8,
    numbers: u8,
    /// The last one of the block, as long as the flags are its own, and the register that is zero
    /// when both sides are the same.
    last: Option<(Test, Option<Gpr>)>,
}

/// A comparison, and the jump by it.
#[derive(Clone, Copy, Debug)]
struct Test {
    op: u32,
    jump: u32,
    /// Whether it jumps when both sides are the same.
    is_taken: bool,
    /// What may be a table.
    table: Src,
    number: Src,
}

impl Tests {
    fn note(&mut self, at: u32, op: &Op, instruction: &Instruction) {
        use iced_x86::Mnemonic as M;
        let is_zero = |reg: Gpr| match *op {
            Op::Generic {
                reads, writes: 0, ..
            } => reads == 1 << reg,
            Op::Binary {
                op: BinOp::Or | BinOp::And,
                dst,
                src,
            } => dst.reg == reg && src == Src::Reg(dst),
            _ => false,
        };
        match (instruction.mnemonic, self.last) {
            (M::Cmp | M::Sub | M::Xor, _) => self.last = self.compared(at, instruction),
            (M::Je | M::Jne, Some((test, _))) => match self.all.get_mut(self.count) {
                Some(slot) => {
                    *slot = Some(Test {
                        jump: at,
                        is_taken: instruction.mnemonic == M::Je,
                        ..test
                    });
                    self.count += 1;
                }
                None => self.past = self.past.or(Some(at)),
            },
            (M::Test | M::Or | M::And, Some((_, Some(reg)))) if is_zero(reg) => {}
            _ if instruction.access.modified_flags() != 0 => self.last = None,
            _ => {}
        }
        let written = op.written();
        self.tables &= !written;
        self.numbers &= !written;
        for reg in 0..PLACES as Gpr {
            if written & 1 << reg == 0 {
                continue;
            }
            let is_table = loaded_by(op, reg).is_some_and(|mem| is_first(&mem));
            self.tables |= u8::from(is_table) << reg;
            let is_number = number_given(op, reg).is_some_and(is_address);
            let is_cell = loaded_by(op, reg).is_some_and(|mem| is_cell(&mem));
            self.numbers |= u8::from(is_number || is_cell) << reg;
        }
    }

    fn compared(&self, op: u32, instruction: &Instruction) -> Option<(Test, Option<Gpr>)> {
        let [first, second] = instruction.operands() else {
            return None;
        };
        let sides = [first, second].map(|operand| source_of(instruction, operand.kind));
        let is_table = |src: &Src| match src {
            Src::Load(mem) => mem.size == 4 && is_first(mem),
            Src::Reg(view) => view.part == Part::Full && self.tables & 1 << view.reg != 0,
            _ => false,
        };
        let is_number = |src: &Src| match src {
            Src::Imm(number) => is_address(*number),
            Src::Load(mem) => mem.size == 4 && is_cell(mem),
            Src::Reg(view) => view.part == Part::Full && self.numbers & 1 << view.reg != 0,
            Src::Unknown => false,
        };
        let (table, number) = match sides {
            [table, number] if is_table(&table) && is_number(&number) => (table, number),
            [number, table] if is_table(&table) && is_number(&number) => (table, number),
            _ => return None,
        };
        let is_changed = instruction.mnemonic != iced_x86::Mnemonic::Cmp;
        let zero = match sides[0] {
            Src::Reg(view) if is_changed => Some(view.reg),
            _ => None,
        };
        let test = Test {
            op,
            jump: op,
            is_taken: true,
            table,
            number,
        };
        Some((test, zero))
    }
}

/// Whether `mem` can be the first dword of an object.
fn is_first(mem: &Mem) -> bool {
    matches!(writes::based(mem), Some((base, 0)) if ![ESP, EBP].contains(&base))
}

fn is_cell(mem: &Mem) -> bool {
    mem.base == NO_REG && mem.index == NO_REG && mem.segment == Segment::Flat
}

/// Whether `number` can be an address, which none of the first ones of the memory is.
fn is_address(number: u32) -> bool {
    number >= 0x1_0000
}

impl Near {
    /// Starts a block.
    pub(super) fn enter(&mut self) {
        self.tests.tables = 0;
        self.tests.numbers = 0;
        self.tests.last = None;
    }

    pub(super) fn note_test(&mut self, at: u32, op: &Op, instruction: &Instruction) {
        self.tests.note(at, op, instruction);
    }

    /// Notes `op`, where `writes` has what the routines called may write.
    pub(super) fn note(&mut self, op: &Op, summaries: &[CallSummary], writes: &[MayWrite]) {
        if self.writes {
            return;
        }
        let is_apart = |write: MayWrite| write.base != Base::Register(ESP);
        self.writes = match *op {
            Op::Call { summary } => summaries
                .get(summary as usize)
                .is_some_and(|summary| may::at_call(summary.may.of(writes), 0).any(is_apart)),
            _ => own_writes(op, [None; 2], None, 0)
                .into_iter()
                .flatten()
                .any(is_apart),
        };
    }
}

/// Where `op` itself may write, by the registers before it. `index` and `count` are the numbers of
/// the index of the address and of how many times a string operation repeats, when they are known.
/// An address with an index that is not known has a write for each register that can have the
/// object.
fn own_writes(
    op: &Op,
    [index, base]: [Option<u32>; 2],
    count: Option<u32>,
    site: u32,
) -> [Option<MayWrite>; 2] {
    const NONE: [Option<MayWrite>; 2] = [None; 2];
    let found = match *op {
        Op::Push { delta, src } => Some((Mem::stack(delta, delta.unsigned_abs() as u8), src)),
        _ => write_of(op),
    };
    let Some((mem, src)) = found else {
        return NONE;
    };
    if mem.segment != Segment::Flat || mem.base == crate::semantics::ops::UNKNOWN_BASE {
        return NONE;
    }
    let register = |reg| Put::Received(Base::Register(reg), 0);
    let also = match *op {
        Op::Generic { also, .. } => also,
        _ => Also::Nothing,
    };
    let is_string = also.step() != 0;
    let repeats = also == Also::Fills || is_string && mem.size == 0;
    if repeats && count == Some(0) {
        return NONE;
    }
    let extent = match mem.size {
        _ if mem.bit != NO_REG || repeats && count != Some(1) => Extent::Anywhere,
        0 => Extent::Anywhere,
        size => Extent::Bytes(if repeats { also.step() } else { size }),
    };
    let is_whole = matches!(extent, Extent::Bytes(4)) || is_string && also.step() == 4;
    let value = match src {
        _ if !is_whole || mem.bit != NO_REG => Put::Made,
        Some(Src::Imm(number)) => Put::Number(number),
        Some(Src::Reg(view)) if view.part == Part::Full => register(view.reg),
        Some(Src::Load(_)) => Put::Unknown,
        Some(_) => Put::Made,
        None => match *op {
            // What is at ESP.
            Op::Pop { .. } => Put::Received(Base::Argument(0), 0),
            Op::Generic {
                also: Also::Steps(_) | Also::Fills,
                load: None,
                ..
            } => register(EAX),
            Op::Generic {
                also: Also::Steps(_),
                ..
            } => Put::Unknown,
            // It leaves what one of the registers has, and the other one is EAX.
            Op::Generic {
                also: Also::MayStore,
                reads,
                ..
            } => {
                let used = [mem.base, mem.index].into_iter().filter(|&reg| reg < 8);
                let used = used.fold(1 << EAX, |all, reg| all | 1 << reg);
                match reads & !used {
                    one if one.is_power_of_two() => register(one.trailing_zeros() as Gpr),
                    _ => Put::Unknown,
                }
            }
            _ => Put::Made,
        },
    };
    let one = MayWrite {
        base: Base::Fixed,
        via: None,
        disp: mem.disp as i32,
        extent,
        value,
        always: happens(op),
        image: 0,
        site,
    };
    let has_index = mem.index != NO_REG;
    // One that does not go by whole dwords may leave parts of the value in two.
    let moved = MayWrite {
        extent: Extent::Anywhere,
        value: if mem.scale < 4 { Put::Made } else { value },
        ..one
    };
    match base_of(&Mem { bit: NO_REG, ..mem }) {
        None if mem.base != NO_REG => NONE,
        None if has_index => [Some(moved), None],
        None => [Some(one), None],
        Some(base) if !has_index => [
            Some(MayWrite {
                base: Base::Register(base),
                ..one
            }),
            None,
        ],
        Some(from) => match (index, base.filter(|_| mem.scale == 1)) {
            (Some(number), _) => [
                Some(MayWrite {
                    base: Base::Register(from),
                    disp: mem.disp.wrapping_add(number.wrapping_mul(mem.scale.into())) as i32,
                    ..one
                }),
                None,
            ],
            (None, Some(number)) => [
                Some(MayWrite {
                    base: Base::Register(mem.index),
                    disp: mem.disp.wrapping_add(number) as i32,
                    ..one
                }),
                None,
            ],
            (None, None) => {
                let any = |reg| MayWrite {
                    base: Base::Register(reg),
                    ..moved
                };
                [Some(any(from)), (mem.scale == 1).then(|| any(mem.index))]
            }
        },
    }
}

/// The register with the address where `op` puts a whole register or a dword that it loads, which
/// may be in the frame, what is added to it, and what is put there.
fn kept_in_frame(op: &Op) -> Option<((Gpr, i32), Src)> {
    let (place, src) = match *op {
        Op::Push { src: Some(src), .. } => ((ESP, -4), src),
        Op::Store { mem, src } => (based(&mem)?, src),
        _ => return None,
    };
    let is_whole = match src {
        Src::Reg(view) => view.part == Part::Full,
        Src::Load(mem) => is_dword(&mem),
        _ => false,
    };
    (is_whole && matches!(place.0, ESP | EBP)).then_some((place, src))
}

/// How far ESP and EBP are from the ESP of the entry.
fn frame_held(state: &State) -> [Option<i32>; 2] {
    [ESP, EBP].map(|reg| match state.reg(reg).kind() {
        Kind::Entry { reg: ESP, delta } => Some(delta),
        _ => None,
    })
}

/// The place that is `disp` past `reg`, by [`frame_held`].
fn place_by((reg, disp): (Gpr, i32), [esp, ebp]: [Option<i32>; 2]) -> Option<i32> {
    let held = match reg {
        ESP => esp,
        EBP => ebp,
        _ => None,
    };
    held.map(|at| at.wrapping_add(disp))
}

/// The register with the address where `op` loads a register from or a `pop` reads, which may be in
/// the frame, and what is added to it.
fn read_in_frame(op: &Op) -> Option<(Gpr, i32)> {
    match op {
        Op::Pop { .. } => Some((ESP, 0)),
        _ => based(&of_frame(op)?),
    }
}

/// The register that `op` moves by a number into `to`, and the number.
fn moved(op: &Op, to: Gpr) -> Option<(Gpr, i32)> {
    if to == ESP {
        if let Some(step) = stack_step(op) {
            return Some((ESP, step));
        }
        if let Some(step) = from_frame(op) {
            return Some((EBP, step));
        }
    }
    match *op {
        Op::Lea {
            dst,
            base,
            index: NO_REG,
            disp,
            ..
        } if dst == to && u32::from(base) < PLACES => Some((base, disp as i32)),
        Op::Binary {
            op: op @ (BinOp::Add | BinOp::Sub),
            dst,
            src: Src::Imm(number),
        } if dst.reg == to && dst.part == Part::Full => Some((
            to,
            match op {
                BinOp::Add => number as i32,
                _ => number.wrapping_neg() as i32,
            },
        )),
        Op::Unary {
            op: op @ (UnOp::Inc | UnOp::Dec),
            dst,
        } if dst.reg == to && dst.part == Part::Full => {
            Some((to, if op == UnOp::Inc { 1 } else { -1 }))
        }
        _ => None,
    }
}

/// The number that `op` leaves in `to`, when it has it.
fn number_given(op: &Op, to: Gpr) -> Option<u32> {
    match *op {
        Op::Move {
            dst,
            src: Src::Imm(number),
        } if dst.reg == to && dst.part == Part::Full => Some(number),
        Op::Lea {
            dst,
            base: NO_REG,
            index: NO_REG,
            disp,
            ..
        } if dst == to => Some(disp),
        Op::Binary {
            op: BinOp::Xor | BinOp::Sub,
            dst,
            src: Src::Reg(src),
        } if src == dst && dst.reg == to && dst.part == Part::Full => Some(0),
        _ => None,
    }
}

/// The memory whose dword `op` leaves in `to`, whole.
fn loaded_by(op: &Op, to: Gpr) -> Option<Mem> {
    match *op {
        Op::Move {
            dst,
            src: Src::Load(mem),
        }
        | Op::XchgMem { reg: dst, mem }
            if dst.reg == to && dst.part == Part::Full =>
        {
            Some(mem)
        }
        // The value of one that a `pop` or a load of the frame gets back is told by the `push`.
        Op::Push {
            src: Some(Src::Load(mem)),
            ..
        } => Some(mem),
        _ => None,
    }
    .filter(is_dword)
}

/// Whether `mem` is a dword of the memory that every address names.
fn is_dword(mem: &Mem) -> bool {
    mem.size == 4 && mem.bit == NO_REG && mem.segment == Segment::Flat
}

/// The registers whose values are in what `op` calculates.
fn calculated_from(op: &Op) -> u8 {
    let of = |src: Src| match src {
        Src::Reg(view) => 1 << view.reg,
        _ => 0u8,
    };
    match *op {
        Op::Binary { dst, src, .. } | Op::CondMove { dst, src } => 1 << dst.reg | of(src),
        Op::Unary { dst, .. } | Op::Shift { dst, .. } | Op::SetCond { dst } => 1 << dst.reg,
        Op::Extend { dst, src, .. } | Op::Move { dst, src } => match dst.part {
            Part::Full => of(src),
            _ => 1 << dst.reg | of(src),
        },
        Op::Lea { base, index, .. } => {
            let used = [base, index].into_iter().filter(|&reg| reg < 8);
            used.fold(0, |all, reg| all | 1 << reg)
        }
        Op::Xchg { a, b } => 1 << a.reg | 1 << b.reg,
        Op::Cdq => 1 << EAX,
        Op::Generic { reads, .. } => reads,
        _ => 0,
    }
}

/// What a routine gives back in EAX, which can be one of the two when it has both.
struct Given {
    /// A number of its code or the object that it puts at one.
    value: Option<ReachedValue>,
    /// What it received there.
    is_received: bool,
}

/// A word that a call gives to its routine, as the states tell it.
#[derive(Clone, Copy, Debug)]
pub(super) struct Word {
    value: Value,
    /// Its place by EBP, when both are of the frame of the function.
    place: Option<i32>,
}

impl Word {
    fn none() -> Self {
        Self {
            value: Value::top(HypothesisSet::EMPTY),
            place: None,
        }
    }
}

/// Whether the address of `write` is in a word that the function gives to the routine.
fn by_word(write: &MayWrite) -> bool {
    write.via.is_some() || matches!(write.base, Base::Argument(_))
}

/// What a state says of a register or of what is at the top of the stack.
#[derive(Clone, Copy)]
enum Told {
    Register(Gpr),
    /// The dword at this distance from ESP.
    Stack(i32),
    Memory(Mem),
}

impl Read<'_> {
    /// Fills `closing` with what some path may leave in the places that the list reads, with what
    /// the values are of in the list. `at` is where the list goes on from.
    pub(super) fn list_reached(
        &self,
        at: &mut usize,
        found: &[Option<Defined>],
        asked: &dyn Fn(usize) -> (u32, Option<Gpr>),
        closing: &mut Closing,
        wants: &mut Wants<'_>,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        #[cfg(test)]
        let spent = meter.budget.parent_mut().used().work;
        let mut reaches = std::mem::take(&mut closing.reaches);
        reaches.stores.clear();
        reaches.values.clear();
        reaches.seen.clear();
        reaches.cuts_store = false;
        let mut from = 0;
        if !closing.origins.is_empty() && self.may_store() {
            self.list_stores(&mut reaches, closing, meter)?;
        }
        // Each value can come from another field, which has writes of its own.
        while from < closing.origins.len() {
            if reaches.stores.is_empty() && self.program.first_dwords.near.tests.past.is_none() {
                break;
            }
            reaches.places.clear();
            let last = closing.origins.len();
            for place in from..last {
                self.add_field(place, &mut reaches, closing, meter)?;
            }
            if from == 0 {
                for (at, found) in found.iter().enumerate() {
                    if let Some(found) = found {
                        let (rva, reg) = asked(at);
                        self.add_asked(at, (rva, reg), found, &mut reaches, closing, meter)?;
                    }
                }
            }
            for place in 0..reaches.places.len() {
                let place = reaches.places[place];
                if let Some(past) = self.program.first_dwords.near.tests.past {
                    let reached = Reached {
                        to: place.to,
                        at: Va(self.base + u64::from(self.program.sites[past as usize])),
                        fixed: None,
                        value: ReachedValue::Made,
                        place: PlaceBy::Limit,
                        may_end: false,
                    };
                    closing.is_cut = true;
                    let budget = meter.budget.parent_mut();
                    budget.push(&mut closing.reached, reached)?;
                }
                self.go_back(&place, &mut reaches, closing, meter)?;
            }
            from = last;
            self.follow(at, false, closing, wants, meter)?;
        }
        self.list_objects(&mut reaches, closing, meter)?;
        closing.reaches = reaches;
        #[cfg(test)]
        WORK.set(WORK.get() + meter.budget.parent_mut().used().work - spent);
        Ok(())
    }

    /// Whether the program has a write that can be in an object, or a test of a table.
    fn may_store(&self) -> bool {
        let noted = &self.program.first_dwords.near;
        noted.writes || noted.tests.count != 0 || self.moves_stack()
    }

    /// Lists the writes that can be in an object, all but those in the frame of the function.
    fn list_stores(
        &self,
        reaches: &mut Reaches,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        reaches.stores.clear();
        reaches.tested.clear();
        reaches.before.clear();
        meter.charge(self.program.blocks.len() as u64)?;
        for (at, block) in self.program.blocks.iter().enumerate() {
            let state = &self.solution.states[at];
            if !state.reached() {
                continue;
            }
            let ops = self.program.ops(block);
            meter.charge(ops.len() as u64)?;
            self.list_words(at, closing, meter)?;
            let all = std::mem::take(&mut closing.words);
            let mut word = 0;
            let mut framed = matches!(state.reg(EBP).kind(), Kind::Entry { reg: ESP, .. });
            for (index, op) in ops.iter().enumerate() {
                let id = block.first_op as usize + index;
                let site = self.program.sites[id];
                let mut writes = [None; 2];
                let called = self.called(op);
                meter.charge(called.len() as u64)?;
                match op {
                    Op::Call { .. } => {}
                    _ => {
                        writes = own_writes(op, [None; 2], None, site);
                        let is_open = matches!(
                            writes[0],
                            Some(MayWrite {
                                extent: Extent::Anywhere,
                                ..
                            })
                        );
                        if is_open && writes::counted(op).is_some() {
                            let numbers = self.numbers_before(id, closing, meter)?;
                            writes = own_writes(op, numbers, numbers[0], site);
                        }
                    }
                }
                for write in writes
                    .into_iter()
                    .flatten()
                    .chain(may::at_call(called, site))
                {
                    let given = all.get(word).filter(|_| by_word(&write));
                    word += usize::from(given.is_some());
                    let is_near = match write.base {
                        Base::Register(ESP) => self.moves_stack(),
                        Base::Register(EBP) => !framed,
                        _ => true,
                    };
                    if is_near && let Some(store) = self.store(id, write, given, closing, meter)? {
                        let budget = meter.budget.parent_mut();
                        budget.push(&mut reaches.stores, store)?;
                        reaches.cuts_store |= store.is_cut();
                    }
                }
                if op.written() & 1 << EBP != 0 {
                    framed = false;
                }
            }
            closing.words = all;
        }
        self.list_tests(reaches, closing, meter)
    }

    /// Lists the tests of the program as writes of what the place has where both sides are the
    /// same. The place is read there, or before in the block.
    fn list_tests(
        &self,
        reaches: &mut Reaches,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        let tests = self.program.first_dwords.near.tests.all;
        let count = reaches.stores.len();
        for test in tests.into_iter().flatten() {
            let (op, jump) = (test.op as usize, test.jump as usize);
            let block = self.block_of(op, meter)?;
            let last = &self.program.blocks[block];
            if jump + 1 != (last.first_op + last.ops) as usize
                || !self.solution.states[block].reached()
            {
                continue;
            }
            let Some(number) = self.number_tested(op, test.number, closing, meter)? else {
                continue;
            };
            let (at, mem) = match test.table {
                Src::Load(mem) => (op, mem),
                Src::Reg(view) => {
                    let from = self.held_before(op, view.reg, closing, meter)?;
                    let Definitions::One(site @ DefSite::Operation(_, reg)) = from.reached.from
                    else {
                        continue;
                    };
                    let Some(at) = self.op_of(site, meter)? else {
                        continue;
                    };
                    match loaded_by(&self.program.ops[at], reg) {
                        Some(mem) if (last.first_op as usize..op).contains(&at) => (at, mem),
                        _ => continue,
                    }
                }
                Src::Imm(_) | Src::Unknown => continue,
            };
            let Some((base, disp)) = writes::based(&mem) else {
                continue;
            };
            let kind = match test.is_taken {
                true => EDGE_CONDITIONAL_TRUE,
                false => EDGE_CONDITIONAL_FALSE,
            };
            let edges = &self.flow.blocks[block];
            let edges =
                &self.flow.edges[edges.edge_first as usize..][..usize::from(edges.edge_count)];
            meter.charge(edges.len() as u64)?;
            let mut succs = self.program.succs(last).iter().zip(edges);
            let Some((to, _)) = succs.find(|(_, edge)| edge.kind == kind) else {
                continue;
            };
            // Both ways can go to one block.
            let targets = self.program.succs(last).iter();
            if targets.filter(|succ| succ.target == to.target).count() != 1 {
                continue;
            }
            let write = MayWrite {
                base: Base::Register(base),
                via: None,
                disp,
                extent: Extent::Bytes(4),
                value: Put::Number(number),
                always: true,
                image: 0,
                site: self.program.sites[op],
            };
            if let Some(store) = self.store(at, write, None, closing, meter)? {
                let store = Store {
                    to: Some(to.target),
                    ..store
                };
                let budget = meter.budget.parent_mut();
                budget.push(&mut reaches.stores, store)?;
                reaches.cuts_store |= store.is_cut();
                budget.push(&mut reaches.tested, (block as u32, to.target))?;
            }
        }
        if reaches.stores.len() != count {
            let budget = meter.budget.parent_mut();
            budget.sort(reaches.stores.len())?;
            sort_by_key(&mut reaches.stores, budget, |store| store.op)?;
        }
        Ok(())
    }

    /// The number of a side of a test, when nothing can change it.
    fn number_tested(
        &self,
        op: usize,
        side: Src,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Option<u32>, Stop> {
        let mem = match side {
            Src::Imm(number) => return Ok(Some(number)),
            Src::Load(mem) => mem,
            Src::Reg(view) => {
                let from = self.held_before(op, view.reg, closing, meter)?;
                let Definitions::One(site @ DefSite::Operation(_, reg)) = from.reached.from else {
                    return Ok(None);
                };
                let Some(op) = self.op_of(site, meter)? else {
                    return Ok(None);
                };
                let what = &self.program.ops[op];
                match (number_given(what, reg), loaded_by(what, reg)) {
                    (Some(number), _) => return Ok(Some(number)),
                    (None, Some(mem)) if is_cell(&mem) => mem,
                    _ => return Ok(None),
                }
            }
            Src::Unknown => return Ok(None),
        };
        let at = Va(mem.disp.into());
        let budget = meter.budget.parent_mut();
        budget.work(self.image.sections().len() as u64)?;
        let rva = self.image.va_to_rva(at);
        let section = rva.and_then(|rva| self.image.section_at(rva));
        match section.is_some_and(|section| !section.writable) {
            true => Ok(read_u32_at(self.image, at, budget)?),
            false => Ok(None),
        }
    }

    /// `write`, of the operation `op`, with the names of its place, `None` when it is in the frame
    /// of the function. `words` has what the function gives for it ([`Read::list_words`]).
    fn store(
        &self,
        op: usize,
        write: MayWrite,
        words: Option<&[Word; 2]>,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Option<Store>, Stop> {
        // One past what a size tells is told apart in each place ([`Place::hit`]).
        let any = matches!(write.extent, Extent::From | Extent::Anywhere);
        let mut from = From {
            reached: UNTOLD,
            held: None,
        };
        let mut names = match write.base {
            Base::Fixed => Names::one(Root::Fixed, 0),
            Base::Any => Names {
                made: true,
                ..Names::NONE
            },
            Base::Register(reg) => {
                from = self.held_before(op, reg, closing, meter)?;
                self.names_of(&from.reached, &mut Followed::new(), closing, meter)?
            }
            Base::Argument(_) => match words {
                Some([base, _]) => self.names_held(op, base, closing, meter)?,
                None => return Ok(None),
            },
            // The places of the frame and the record are not in an object of the list.
            Base::Frame | Base::Record => return Ok(None),
        };
        if let Some(via) = write.via {
            // What a place of the frame has is what was put there.
            let held = match words {
                Some([_, held]) => self.names_held(op, held, closing, meter)?,
                None => Names::NONE,
            };
            names = match held.count {
                0 => names.loaded(via, Root::Site(self.site_of(op, EAX))),
                _ => held,
            };
            from = From {
                reached: UNTOLD,
                held: None,
            };
        }
        let is_frame = |name: &Name| {
            matches!(
                name.path,
                Path {
                    root: Root::Site(DefSite::Entry(ESP) | DefSite::Operation(_, ESP)),
                    count: 0,
                    ..
                }
            )
        };
        if names.count != 0 && !names.made && names.cut == Cut::No && names.iter().all(is_frame) {
            return Ok(None);
        }
        Ok(Some(Store {
            op,
            write,
            names: names.plus(write.disp, any),
            from,
            values: None,
            given: None,
            told: None,
            to: None,
        }))
    }

    /// The distance from ESP, before `op`, of what is at `at` from the ESP of the entry of its
    /// routine. For what is no call that is its own ESP.
    fn past_stack(&self, op: usize, at: i32) -> i32 {
        match self.program.ops[op] {
            Op::Call { .. } => at.wrapping_sub(4),
            _ => at,
        }
    }

    fn site_of(&self, op: usize, reg: Gpr) -> DefSite {
        let at = Va(self.base + u64::from(self.program.sites[op]));
        DefSite::Operation(at, reg)
    }

    /// Whether the file has the table of a class at `at`, as each object that it has does.
    fn is_object(&self, at: u32, meter: &mut FlowMeter<'_, '_>) -> Result<bool, Stop> {
        let budget = meter.budget.parent_mut();
        let Some(table) = read_u32_at(self.image, Va(at.into()), budget)? else {
            return Ok(false);
        };
        self.is_vmt(table, meter)
    }

    fn is_vmt(&self, table: u32, meter: &mut FlowMeter<'_, '_>) -> Result<bool, Stop> {
        if table == 0 {
            return Ok(false);
        }
        let budget = meter.budget.parent_mut();
        for layout in [VmtLayout::Delphi2To2007, VmtLayout::Delphi2009OrLater] {
            let own = u64::from(table).checked_add_signed(layout.own_offset().into());
            if let Some(own) = own
                && read_u32_at(self.image, Va(own), budget)? == Some(table)
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Lists the tables that the function writes at fixed addresses, when it may put one of those
    /// addresses in a field.
    fn list_objects(
        &self,
        reaches: &mut Reaches,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        meter.charge(closing.reached.len() as u64)?;
        let has_field = closing.reached.iter().any(|one| {
            let is_address = !matches!(
                one.value,
                ReachedValue::Unknown | ReachedValue::Made | ReachedValue::Cut
            );
            is_address && matches!(one.to, Reader::Field(_))
        });
        if !has_field {
            return Ok(());
        }
        meter.charge(self.program.ops.len() as u64)?;
        for (op, what) in self.program.ops.iter().enumerate() {
            let [Some(write), None] = own_writes(what, [None; 2], None, self.program.sites[op])
            else {
                continue;
            };
            let is_whole = write.extent == Extent::Bytes(4) && write.value != Put::Made;
            if !is_whole || write.base == Base::Register(ESP) {
                continue;
            }
            let Some(store) = self.store(op, write, None, closing, meter)? else {
                continue;
            };
            let at = match store.names.single() {
                Some(name) if name.is_fixed() => Some(name.disp as u32),
                None if store.names.cut == Cut::Limit => None,
                _ => continue,
            };
            let first = reaches.values.len();
            self.list_values(&store, reaches, closing, meter)?;
            for value in first..reaches.values.len() {
                let table = match reaches.values[value] {
                    ReachedValue::Number(table) if self.is_vmt(table, meter)? => Some(table),
                    ReachedValue::Cut => None,
                    _ => continue,
                };
                if at.is_some() || table.is_some() {
                    closing.is_cut |= at.is_none() || table.is_none();
                    let one = (at, table);
                    let budget = meter.budget.parent_mut();
                    budget.push(&mut closing.objects, one)?;
                }
            }
        }
        Ok(())
    }

    /// The definitions of `reg` before `op`, with what tells that another one has the same value.
    fn held_before(
        &self,
        op: usize,
        reg: Gpr,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<From, Stop> {
        let recorded = self.regs_of(&self.program.ops[op])[0];
        let place = recorded.and_then(|regs| regs.iter().position(|&one| one == reg));
        let (at, held) = match place {
            Some(place) => {
                let (at, regs) = self.held(op, false, closing, meter)?;
                (at, regs[place])
            }
            None => self.effect_before(op, reg, meter)?,
        };
        meter.charge(1)?;
        Ok(From {
            reached: self.reaching(at, held),
            held: Some((at, held.id)),
        })
    }

    /// What `reg` holds before `op`, by reading the block again up to there.
    fn effect_before(
        &self,
        op: usize,
        reg: Gpr,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(usize, Held), Stop> {
        let at = self.block_of(op, meter)?;
        let (blocks, first) = (
            self.program.blocks.len(),
            self.program.blocks[at].first_op as usize,
        );
        let mut effect = Effect::NONE;
        for before in first..op {
            let what = &self.program.ops[before];
            meter.charge(step_work(what))?;
            spend(1);
            effect.step(what, operation(blocks, before), &self.program.summaries);
        }
        Ok((at, effect.regs[usize::from(reg)]))
    }

    /// The value of `what` before `op`, `None` where nothing gets.
    fn told(
        &self,
        op: usize,
        what: Told,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Option<Value>, Stop> {
        let at = self.block_of(op, meter)?;
        let steps = op + 1 - self.program.blocks[at].first_op as usize;
        let mut value = None;
        self.each_state(at, steps, meter, |index, state, cx| {
            if index == op {
                let mem = match what {
                    Told::Register(reg) => {
                        value = Some(state.reg(reg));
                        return Ok(());
                    }
                    Told::Stack(at) => Mem::stack(at, 4),
                    Told::Memory(mem) => mem,
                };
                value = Some(transfer::load(state, mem, self.program.sites[op], cx)?);
            }
            Ok(())
        })?;
        Ok(value)
    }

    /// The value that the load of the frame `op` gets, `None` when it is no such load.
    fn told_of_frame(
        &self,
        op: usize,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Option<Value>, Stop> {
        let Some(mem) = of_frame(&self.program.ops[op]) else {
            return Ok(None);
        };
        Ok(match self.finds(op, closing, meter)? {
            Some(Finds::Entry { reg, values, .. }) => {
                Some(Value::new(Kind::Entry { reg, delta: 0 }, values))
            }
            Some(Finds::Lost(value)) => Some(value),
            _ if mem.base == EBP && !self.has_frame(op, meter)? => None,
            _ => self.told(op, Told::Memory(mem), meter)?,
        })
    }

    /// Whether EBP has an address of the frame before `op`.
    fn has_frame(&self, op: usize, meter: &mut FlowMeter<'_, '_>) -> Result<bool, Stop> {
        let value = self.told(op, Told::Register(EBP), meter)?;
        Ok(value.is_some_and(|value| matches!(value.kind(), Kind::Entry { reg: ESP, .. })))
    }

    fn names_of(
        &self,
        reached: &Reaching,
        followed: &mut Followed,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Names, Stop> {
        let mut names = Names::NONE;
        // There are more than the solver keeps.
        if reached.from == Definitions::Unknown {
            names.cut = Cut::Limit;
        }
        for &site in reached.sites() {
            names.join(&self.names_of_site(site, followed, closing, meter)?);
        }
        Ok(names)
    }

    /// The names of what the function puts, anywhere, where the load or the `pop` at `op` reads, and
    /// `own`, since something else may be there.
    fn names_stored(
        &self,
        op: usize,
        own: Names,
        followed: &mut Followed,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Names, Stop> {
        let reads = &self.frame_of(closing, meter)?.reads;
        meter.charge(search_work(reads.len()))?;
        let Ok(at) = reads.binary_search_by_key(&(op as u32), |&(op, _)| op) else {
            return Ok(own);
        };
        let place = reads[at].1;
        self.names_put(op, place, own, followed, closing, meter)
    }

    /// The places of the frame, listed the first time that a name asks for one.
    fn frame_of<'a>(
        &self,
        closing: &'a mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<&'a Frame, Stop> {
        if closing.frame.is_none() {
            #[cfg(test)]
            let paid = meter.budget.parent_mut().used().memory_bytes;
            let frame = self.list_frame(meter)?;
            #[cfg(test)]
            LISTED.set((
                meter.budget.parent_mut().used().memory_bytes - paid,
                frame.taken(),
            ));
            closing.frame = Some(frame);
        }
        Ok(closing.frame.get_or_insert_default())
    }

    /// The names of what the `pop` at `op` takes when its block put a register there by a `push` and
    /// then added something to it at ESP.
    fn names_popped(
        &self,
        op: usize,
        followed: &mut Followed,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Option<Names>, Stop> {
        let first = self.program.blocks[self.block_of(op, meter)?].first_op as usize;
        // What was added, and whether something that is not known was.
        let mut sum: Option<(i32, bool)> = None;
        for at in (first..op).rev() {
            meter.charge(1)?;
            match self.program.ops[at] {
                Op::Generic {
                    load: Some(mem),
                    store: Some(to),
                    writes: 0,
                    adds,
                    ..
                } if mem == to && to == Mem::stack(0, 4) => {
                    let (added, any) = sum.unwrap_or_default();
                    sum = Some((added.wrapping_add(adds.into()), any || adds == 0));
                }
                Op::Push {
                    src: Some(Src::Reg(view)),
                    ..
                } if view.part == Part::Full => {
                    let Some((added, any)) = sum else {
                        break;
                    };
                    let from = self.held_before(at, view.reg, closing, meter)?;
                    let names = self.names_of(&from.reached, followed, closing, meter)?;
                    return Ok(Some(names.plus(added, any)));
                }
                ref one if write_of(one).is_none() && one.written() & 1 << ESP == 0 => {}
                _ => break,
            }
        }
        Ok(None)
    }

    /// The names of what `word`, which the call `op` reads, has there, or of all that the function
    /// stores in its place when the states have lost it.
    fn names_held(
        &self,
        op: usize,
        word: &Word,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Names, Stop> {
        let followed = &mut Followed::new();
        let names = self.names_told(word.value, followed, closing, meter)?;
        match word.place {
            Some(_) if names.count == 0 => {
                let mut names = self.names_put(op, word.place, names, followed, closing, meter)?;
                // Something else may be there.
                if names.count != 0 {
                    let site = self.site_of(op, EAX);
                    names.join(&Names::one(Root::Site(site), 0));
                }
                Ok(names)
            }
            _ => Ok(names),
        }
    }

    /// Lists in `closing` the words that the calls of the block at `at` give to the routines whose
    /// lists write by them, in the order of the writes. The block is read once for all of them, to
    /// the last of these calls.
    fn list_words(
        &self,
        at: usize,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        closing.words.clear();
        let block = &self.program.blocks[at];
        // Here, for the count and for the words.
        let listed = |op: &Op| self.called(op).len() as u64;
        let listed: u64 = self.program.ops(block).iter().map(listed).sum();
        meter.charge(block.ops as u64 + 2 * listed)?;
        let (mut count, mut steps) = (0, 0);
        for (at, op) in self.program.ops(block).iter().enumerate() {
            let of_op = self.called(op).iter().filter(|one| by_word(one)).count();
            if of_op != 0 {
                (count, steps) = (count + of_op, at + 1);
            }
        }
        if count == 0 {
            return Ok(());
        }
        let parent = meter.budget.parent_mut();
        parent.allocate(&mut closing.words, count)?;
        let words = &mut closing.words;
        self.each_state(at, steps, meter, |index, state, cx| {
            let of_frame = |reg| match state.reg(reg).kind() {
                Kind::Entry { reg: ESP, delta } => Some(delta),
                _ => None,
            };
            let esp = of_frame(ESP);
            let site = self.program.sites[index];
            let called = self.called(&self.program.ops[index]);
            for write in may::at_call(called, site).filter(by_word) {
                // The word at this distance from ESP.
                let word = |at: i32, cx: &mut Cx<'_>| {
                    let value = transfer::load(state, Mem::stack(at, 4), site, cx)?;
                    let place = esp.map(|esp| esp.wrapping_add(at));
                    Ok::<_, Exhaustion>(Word { value, place })
                };
                let base = match write.base {
                    Base::Argument(at) => word(at.wrapping_sub(4), cx)?,
                    Base::Register(reg) => Word {
                        value: state.reg(reg),
                        place: None,
                    },
                    _ => Word::none(),
                };
                let held = match (write.via, base.value.kind(), esp) {
                    (Some(via), Kind::Entry { reg: ESP, delta }, Some(esp)) => {
                        word(delta.wrapping_add(via).wrapping_sub(esp), cx)?
                    }
                    _ => Word::none(),
                };
                words.push([base, held]);
            }
            Ok(())
        })
    }

    /// What the routine that `op` calls may write.
    fn called(&self, op: &Op) -> &[MayWrite] {
        let &Op::Call { summary } = op else {
            return &[];
        };
        let summary = self.program.summaries.get(summary as usize);
        summary.map_or(&[], |summary| summary.may.of(&self.program.writes))
    }

    /// The names of what the function puts at `place`, which is from the ESP of its entry, and may be
    /// there before `op`, and `names`. When no place is known it is all that it puts by ESP.
    fn names_put(
        &self,
        op: usize,
        place: Option<i32>,
        mut names: Names,
        followed: &mut Followed,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Names, Stop> {
        let Frame { slots, loops, .. } = self.frame_of(closing, meter)?;
        meter.charge(8 * search_work(slots.len()) + search_work(loops.len()))?;
        // What some path may run before the load is before it, or in the loop where it is.
        let around = loops.partition_point(|&(_, end)| end as usize <= op);
        let last = match loops.get(around) {
            Some(&(first, end)) if first as usize <= op => end,
            _ => op as u32,
        };
        let past = |by, op: u32| slots.partition_point(|&slot| slot < (place, by, op));
        let here = self.program.blocks[self.block_of(op, meter)?].first_op;
        // The last one before the load in its block is the only one.
        let nearest = [EBP, ESP].into_iter().filter_map(|by| {
            let at = past(by, op as u32);
            (place.is_some() && at > past(by, here)).then(|| at - 1)
        });
        let [stored, pushed] = [EBP, ESP].map(|by| past(by, 0)..past(by, last));
        let stores = match nearest.max_by_key(|&at| slots[at].2) {
            Some(at) => at..at + 1,
            // A `push` where the function stores something by EBP only makes room for that.
            None if !stored.is_empty() => stored,
            None => pushed,
        };
        let mut next_block = u32::MAX;
        for at in stores.rev() {
            let (.., store) = self.frame_of(closing, meter)?.slots[at];
            meter.charge(1)?;
            // Another one follows it in the block.
            if place.is_some() && store >= next_block {
                continue;
            }
            let Some(left) = followed.left.checked_sub(place.is_none().into()) else {
                names.cut = names.cut.max(Cut::Limit);
                break;
            };
            followed.left = left;
            next_block = self.program.blocks[self.block_of(store as usize, meter)?].first_op;
            names.join(&self.names_kept(store as usize, followed, closing, meter)?);
        }
        Ok(names)
    }

    /// The names of what `op` puts in the frame.
    fn names_kept(
        &self,
        op: usize,
        followed: &mut Followed,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Names, Stop> {
        match kept_in_frame(&self.program.ops[op]) {
            Some((_, Src::Reg(view))) => {
                let from = self.held_before(op, view.reg, closing, meter)?;
                self.names_of(&from.reached, followed, closing, meter)
            }
            Some((_, Src::Load(mem))) => {
                let site = self.site_of(op, EAX);
                let own = Names::one(Root::Site(site), 0);
                let names = self.names_loaded(op, &mem, own, followed, closing, meter)?;
                self.names_pointed(op, &mem, names, site, followed, closing, meter)
            }
            _ => Ok(Names::NONE),
        }
    }

    /// The parts of the operations that a jump back goes over, joined and in order.
    fn list_loops(&self, meter: &mut FlowMeter<'_, '_>) -> Result<Vec<(u32, u32)>, Stop> {
        let program = self.program;
        let mut loops = Vec::new();
        meter.charge((program.blocks.len() + program.succs.len()) as u64)?;
        for block in &program.blocks {
            let end = block.first_op + block.ops;
            for succ in program.succs(block) {
                let first = program.blocks[succ.target as usize].first_op;
                if first <= block.first_op {
                    meter.budget.parent_mut().push(&mut loops, (first, end))?;
                }
            }
        }
        let budget = meter.budget.parent_mut();
        budget.sort(loops.len())?;
        sort_by_key(&mut loops, budget, |&one| one)?;
        loops.dedup_by(|next, last| {
            let is_joined = next.0 <= last.1;
            if is_joined {
                last.1 = last.1.max(next.1);
            }
            is_joined
        });
        Ok(loops)
    }

    /// Lists what the function puts in its frame and what it reads from there. How far ESP and EBP
    /// are from the ESP of the entry is told by each operation alone, and by the states in a block
    /// where that does not say it, as when EBP comes back from another register.
    fn list_frame(&self, meter: &mut FlowMeter<'_, '_>) -> Result<Frame, Stop> {
        let mut frame = Frame::default();
        meter.charge((self.program.blocks.len() + self.program.ops.len()) as u64)?;
        let all = self.program.ops.iter();
        let (puts, reads) = all.fold((0, 0), |(puts, reads), op| {
            let puts = puts + usize::from(kept_in_frame(op).is_some());
            (puts, reads + usize::from(read_in_frame(op).is_some()))
        });
        let budget = meter.budget.parent_mut();
        budget.allocate(&mut frame.slots, 2 * puts)?;
        budget.allocate(&mut frame.reads, reads)?;
        for (at, block) in self.program.blocks.iter().enumerate() {
            let state = &self.solution.states[at];
            if !state.reached() {
                continue;
            }
            let ops = self.program.ops(block);
            meter.charge(ops.len() as u64)?;
            let (slots, reads) = (frame.slots.len(), frame.reads.len());
            let mut held = frame_held(state);
            // Whether one of the two was given something else, and a place by them is not known since.
            let (mut strays, mut is_lost) = (false, false);
            for (op, what) in (block.first_op..).zip(ops) {
                is_lost |= !frame.note(op, what, held) && strays;
                held = [ESP, EBP].map(|reg| match self.frame_step(what, reg) {
                    Some(from @ (ESP | EBP, _)) => place_by(from, held),
                    _ => {
                        strays |= !matches!(what, Op::Call { .. });
                        None
                    }
                });
            }
            if is_lost {
                frame.slots.truncate(slots);
                frame.reads.truncate(reads);
                self.each_state(at, ops.len(), meter, |op, state, _| {
                    frame.note(op as u32, &self.program.ops[op], frame_held(state));
                    Ok(())
                })?;
            }
        }
        let budget = meter.budget.parent_mut();
        budget.sort(frame.slots.len())?;
        sort_by_key(&mut frame.slots, budget, |&slot| slot)?;
        frame.loops = self.list_loops(meter)?;
        Ok(frame)
    }

    /// What `op` leaves in `reg`, ESP or EBP, as a register and what it adds to that.
    fn frame_step(&self, op: &Op, reg: Gpr) -> Option<(Gpr, i32)> {
        match *op {
            Op::Move {
                dst,
                src: Src::Reg(src),
            } if dst.reg == reg && dst.part == Part::Full && src.part == Part::Full => {
                Some((src.reg, 0))
            }
            Op::Pop {
                dst: None, delta, ..
            } if reg == ESP => Some((ESP, delta)),
            Op::Call { summary } if reg == ESP => {
                match self.program.summaries.get(summary as usize)?.stack {
                    StackDelta::CalleePops(bytes) => Some((ESP, bytes.into())),
                    _ => None,
                }
            }
            _ => moved(op, reg).or_else(|| (op.written() & 1 << reg == 0).then_some((reg, 0))),
        }
    }

    /// The names of what `site` left.
    fn names_of_site(
        &self,
        site: DefSite,
        followed: &mut Followed,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Names, Stop> {
        meter.charge(1)?;
        let own = Names::one(Root::Site(site), 0);
        let (Some(op), DefSite::Operation(_, reg)) = (self.op_of(site, meter)?, site) else {
            return Ok(own);
        };
        let depth = followed.depth;
        let mut open = followed.open[..depth].iter();
        if let Some(at) = open.position(|&open| open == Some(site)) {
            let mut names = Names::NONE;
            names.turn = Some((at as u8, false));
            return Ok(names);
        }
        let Some(left) = followed.left.checked_sub(1) else {
            let mut own = own.or_cut(Cut::Limit);
            own.all[0].stopped = true;
            return Ok(own);
        };
        followed.left = left;
        followed.open[depth] = Some(site);
        followed.depth += 1;
        let names = self.names_made((op, reg), site, followed, closing, meter)?;
        followed.depth = depth;
        Ok(names.closed(depth, own))
    }

    /// The names of what the operation makes in the register, which is `site`.
    fn names_made(
        &self,
        (op, reg): (usize, Gpr),
        site: DefSite,
        followed: &mut Followed,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Names, Stop> {
        let own = Names::one(Root::Site(site), 0);
        let what = &self.program.ops[op];
        if let Some(number) = number_given(what, reg) {
            return Ok(Names::one(Root::Fixed, number as i32));
        }
        if let Some((from, disp)) = moved(what, reg) {
            let from = self.held_before(op, from, closing, meter)?;
            let names = self.names_of(&from.reached, followed, closing, meter)?;
            return Ok(names.plus(disp, false));
        }
        if let Some(value) = self.told_of_frame(op, closing, meter)? {
            let names = self.names_told(value, followed, closing, meter)?;
            // That it is what the load itself gave says nothing.
            if names.iter().all(|name| name.path.root == Root::Site(site)) {
                let own = own.with(&names);
                let is_lost = matches!(self.finds(op, closing, meter)?, Some(Finds::Lost(_)));
                let by_esp = of_frame(what).is_some_and(|mem| mem.base == ESP);
                return match is_lost || by_esp {
                    true => self.names_stored(op, own, followed, closing, meter),
                    false => Ok(own),
                };
            }
            return Ok(names);
        }
        if let Some(mem) = loaded_by(what, reg) {
            let names = self.names_loaded(op, &mem, own, followed, closing, meter)?;
            return self.names_pointed(op, &mem, names, site, followed, closing, meter);
        }
        if let Some(given) = self.given_by(op, reg) {
            let mut names = match given.value {
                Some(ReachedValue::Number(number)) => Names::one(Root::Fixed, number as i32),
                // Which address it is, is not told.
                value => Names::NONE.or_cut(untold_if(value.is_some())),
            };
            if given.is_received {
                let from = self.held_before(op, EAX, closing, meter)?;
                names.join(&self.names_of(&from.reached, followed, closing, meter)?);
            }
            return Ok(match names.count {
                0 if !names.made => own.with(&names),
                _ => names,
            });
        }
        match *what {
            Op::Pop { dst: Some(dst), .. } if dst.reg == reg && dst.part == Part::Full => {
                if let Some(names) = self.names_popped(op, followed, closing, meter)? {
                    return Ok(names);
                }
                let value = self.told(op, Told::Stack(0), meter)?;
                let names = match value {
                    Some(value) => self.names_told(value, followed, closing, meter)?,
                    None => own,
                };
                if names.count != 0 {
                    return Ok(names);
                }
                let own = own.with(&names);
                return self.names_stored(op, own, followed, closing, meter);
            }
            Op::Call { .. }
            | Op::Pop { .. }
            | Op::PopAll { .. }
            | Op::Leave
            | Op::Push { .. }
            | Op::PushAll { .. }
            | Op::Ret { .. }
            | Op::Generic {
                incomplete: true, ..
            } => return Ok(own),
            // What it loads with an index comes from somewhere.
            Op::Move {
                src: Src::Load(_) | Src::Unknown,
                ..
            }
            | Op::XchgMem { .. } => return Ok(own),
            // It can be any pointer that the function had, kept in another register or calculated
            // from what it loads, as by `movd` and `movbe`.
            Op::Generic {
                untracked: true, ..
            } => return Ok(own.or_cut(Cut::Untold)),
            Op::Generic {
                load: Some(_),
                store: None,
                writes,
                ..
            } => return Ok(own.or_cut(untold_if(writes == 1 << reg))),
            Op::Generic { load: Some(_), .. } => return Ok(own),
            _ => {}
        }
        let is_choice = matches!(what, Op::CondMove { .. });
        let mut names = Names::NONE;
        let mut from = calculated_from(what);
        let mut is_followed = from != 0;
        while from != 0 {
            let reg = from.trailing_zeros() as Gpr;
            from &= from - 1;
            let from = self.held_before(op, reg, closing, meter)?;
            is_followed &= from.reached.from != Definitions::Unknown;
            let one = self.names_of(&from.reached, followed, closing, meter)?;
            names.join(&one.plus(0, !is_choice));
        }
        match *what {
            Op::CondMove {
                src: Src::Load(mem),
                ..
            }
            | Op::Binary {
                src: Src::Load(mem),
                ..
            } if is_dword(&mem) => {
                let one = self.names_loaded(op, &mem, own, followed, closing, meter)?;
                names.join(&one.plus(0, !is_choice));
            }
            Op::CondMove {
                src: Src::Load(_), ..
            }
            | Op::Binary {
                src: Src::Load(_), ..
            }
            | Op::Extend {
                src: Src::Load(_), ..
            } => names.join(&own),
            _ => {}
        }
        if is_choice {
            return Ok(if names.count != 0 || names.made {
                names
            } else {
                own.with(&names)
            });
        }
        // A number that is added to an address says nothing of where that is, and one that the code
        // calculates alone is of nowhere.
        let mut places = Names::NONE.with(&names);
        for name in names.iter() {
            let is_number = name.path.root == Root::Fixed && name.path.count == 0;
            if !is_number
                || self
                    .image
                    .va_to_rva(Va((name.disp as u32).into()))
                    .is_some()
            {
                places.add(name);
            }
        }
        if places.count == 0 && !is_followed {
            return Ok(own.with(&places));
        }
        places.made = places.count == 0;
        Ok(places)
    }

    /// What the body of the routine that `op` calls shows that it gives back in `reg`.
    fn given_by(&self, op: usize, reg: Gpr) -> Option<Given> {
        let Op::Call { summary } = self.program.ops[op] else {
            return None;
        };
        let summary = self.solution.summary(summary as usize);
        let (value, is_received) = match summary.filter(|_| reg == EAX)?.gives_eax {
            GivesBack::Unknown | GivesBack::Unshown => return None,
            GivesBack::Received => (None, true),
            GivesBack::Number(number) => (Some(ReachedValue::Number(number)), false),
            GivesBack::NumberOrReceived(number) => (Some(ReachedValue::Number(number)), true),
            GivesBack::Object(table) => (Some(ReachedValue::Object(table)), false),
            GivesBack::ObjectOrReceived(table) => (Some(ReachedValue::Object(table)), true),
        };
        Some(Given { value, is_received })
    }

    /// The names of the dword at `mem`, which `op` reads.
    fn names_loaded(
        &self,
        op: usize,
        mem: &Mem,
        own: Names,
        followed: &mut Followed,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Names, Stop> {
        let from = match writes::based(mem) {
            Some((base, _)) => {
                let from = self.held_before(op, base, closing, meter)?;
                self.names_of(&from.reached, followed, closing, meter)?
            }
            None if mem.base == NO_REG && mem.index == NO_REG => Names::one(Root::Fixed, 0),
            None => return Ok(own),
        };
        Ok(from.loaded(mem.disp as i32, own.all[0].path.root))
    }

    /// `names`, which `op` loads at `mem` and are of `site`, or the ones of what the frame has there
    /// when the address is one of the frame.
    #[expect(clippy::too_many_arguments)]
    fn names_pointed(
        &self,
        op: usize,
        mem: &Mem,
        names: Names,
        site: DefSite,
        followed: &mut Followed,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Names, Stop> {
        let of_frame = |name: &Name| match name.path {
            Path {
                root: Root::Site(DefSite::Entry(ESP)),
                count: 1,
                loads: [at, ..],
            } => Some(at),
            _ => None,
        };
        let Some(at) = names.iter().find_map(of_frame) else {
            return Ok(names);
        };
        let Some(value) = self.told(op, Told::Memory(*mem), meter)? else {
            return Ok(names);
        };
        let found = self.names_told(value, followed, closing, meter)?;
        if found.iter().any(|name| name.path.root != Root::Site(site)) {
            return Ok(found);
        }
        // The states have lost the place, where what the function puts there can be.
        self.names_put(op, Some(at), names, followed, closing, meter)
    }

    /// The names of a value that the states tell, none when they do not say where it comes from.
    fn names_told(
        &self,
        value: Value,
        followed: &mut Followed,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Names, Stop> {
        let sets = &self.solution.sets;
        let alone = [value];
        let atoms = match value.kind() {
            Kind::Set(id) => sets.atoms(id),
            _ => &alone[..],
        };
        let mut names = Names::NONE;
        for atom in atoms {
            meter.charge(1)?;
            names.join(&match atom.kind() {
                Kind::Const(number) => Names::one(Root::Fixed, number as i32),
                Kind::Entry { reg, delta } => Names::one(Root::Site(DefSite::Entry(reg)), delta),
                Kind::Arg { offset, delta } => Names::one(Root::Argument(offset), delta),
                Kind::Origin { site, .. } => match self.given_at(site, meter)? {
                    Some((op, site)) => match self.program.ops[op] {
                        Op::Push {
                            src: Some(Src::Load(mem)),
                            ..
                        } if followed.left != 0 => {
                            let own = Names::one(Root::Site(site), 0);
                            self.names_loaded(op, &mem, own, followed, closing, meter)?
                        }
                        _ => self.names_of_site(site, followed, closing, meter)?,
                    },
                    None => continue,
                },
                _ => continue,
            });
        }
        Ok(names)
    }

    /// The operation at `rva` with the definition of the value that the states say that it gave.
    fn given_at(
        &self,
        rva: u32,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Option<(usize, DefSite)>, Stop> {
        let op = self.op_at(rva, meter)?;
        let Some(what) = self.program.ops.get(op) else {
            return Ok(None);
        };
        let reg = match *what {
            Op::Move { dst, .. } | Op::XchgMem { reg: dst, .. } => dst.reg,
            Op::Pop { dst: Some(dst), .. } => dst.reg,
            Op::Call { .. } | Op::Push { .. } => EAX,
            _ => return Ok(None),
        };
        Ok(Some((op, self.site_of(op, reg))))
    }

    /// Adds the places that the load at `at` of the list reads, the table of the object and the
    /// field.
    fn add_field(
        &self,
        at: usize,
        reaches: &mut Reaches,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        meter.charge(1)?;
        let (site, origin) = closing.origins[at];
        let (Origin::Load { disp, .. }, Some(op)) = (origin, self.op_of(site, meter)?) else {
            return Ok(());
        };
        let Op::Move {
            src: Src::Load(mem),
            ..
        } = &self.program.ops[op]
        else {
            return Ok(());
        };
        let from = self.held_before(op, mem.base, closing, meter)?;
        let names = self.names_of(&from.reached, &mut Followed::new(), closing, meter)?;
        let table = Place {
            to: Reader::Load(site),
            op,
            disp: 0,
            names,
            from,
            look: Look::All,
        };
        let budget = meter.budget.parent_mut();
        budget.push(&mut reaches.places, table)?;
        if disp != 0 {
            let field = Place {
                to: Reader::Field(site),
                disp,
                names: names.plus(disp, false),
                ..table
            };
            budget.push(&mut reaches.places, field)?;
        }
        Ok(())
    }

    /// Adds the table of the object that a register asked has.
    fn add_asked(
        &self,
        at: usize,
        (rva, reg): (u32, Option<Gpr>),
        found: &Defined,
        reaches: &mut Reaches,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        let op = self.op_at(rva, meter)?;
        let reached = Reaching {
            from: found.definitions,
            values: found.values,
        };
        let held = match (reg, reached.from) {
            // One definition says enough.
            (Some(reg), Definitions::Few(_)) => self.held_before(op, reg, closing, meter)?.held,
            _ => None,
        };
        let from = From { reached, held };
        let place = Place {
            to: Reader::Asked(at as u32),
            op,
            disp: 0,
            names: self.names_of(&reached, &mut Followed::new(), closing, meter)?,
            from,
            look: Look::All,
        };
        let budget = meter.budget.parent_mut();
        Ok(budget.push(&mut reaches.places, place)?)
    }
}

/// No definition that is known.
const UNTOLD: Reaching = Reaching {
    from: Definitions::Unknown,
    values: HypothesisSet::EMPTY,
};

/// How a write can be in the place that is looked for.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Hit {
    /// It is there, by something that each of the two can be.
    Same,
    /// It is of an object of the file, at this address.
    Fixed(u32),
}

impl Place {
    /// Where the place is in the object.
    fn disp_of(&self) -> i32 {
        match self.to {
            Reader::Field(_) => self.disp,
            _ => 0,
        }
    }

    /// Whether it can be at any address too.
    fn is_open(&self) -> bool {
        match self.look {
            Look::All | Look::Both => self.names.cut != Cut::No,
            Look::Told | Look::Ending => self.names.cut == Cut::Untold,
        }
    }

    /// The way before anything was made again. One that can be at any address can have no name at
    /// all, and is looked for as the others are.
    fn all_ways(&self) -> Way {
        Way {
            names: match self.is_open() {
                true => u8::MAX,
                false => ((1u32 << self.names.count) - 1) as u8,
            },
            crossed: false,
        }
    }

    /// How `store` can be in the place by the names of `way`, `None` when nothing says so.
    fn hit(&self, store: &Store, way: Way) -> Option<Hit> {
        if store.names.made {
            return Some(Hit::Same);
        }
        let counts = match self.look {
            Look::All | Look::Both => Cut::Limit,
            Look::Told | Look::Ending => Cut::Untold,
        };
        let (size, is_past) = match store.write.extent {
            Extent::Bytes(size) => (size, false),
            // It has that many bytes at least, and where it ends is for a limit to hide.
            Extent::Past => (u8::MAX, counts == Cut::Limit),
            _ => (0, false),
        };
        for (at, own) in self.names.iter().enumerate() {
            if way.names & 1 << at == 0 {
                continue;
            }
            let mut names = store.names.iter().filter(|name| name.path == own.path);
            if names
                .any(|name| is_past || name.any || own.any || reaches(name.disp, size, own.disp))
            {
                return Some(Hit::Same);
            }
        }
        if self.cut_with(store) >= counts {
            return Some(Hit::Same);
        }
        // One with a known address is that one.
        match store.names.single() {
            Some(name) if name.is_fixed() && !self.names.iter().all(Name::is_fixed) => {
                Some(Hit::Fixed(name.disp.wrapping_sub(self.disp_of()) as u32))
            }
            _ => None,
        }
    }

    /// Whether the code says that `store` can be in the place by the names of `way`.
    fn told(&self, store: &Store, way: Way) -> bool {
        let told = Place {
            look: Look::Told,
            ..*self
        };
        told.hit(store, way).is_some()
    }

    /// What the two addresses lack.
    fn cut_with(&self, store: &Store) -> Cut {
        self.names.cut.max(store.names.cut)
    }

    /// Whether a limit left open that `store`, which can be in the place, is certain to be.
    fn may_be_certain(&self, store: &Store) -> bool {
        let is_whole = store.write.always && store.write.extent == Extent::Bytes(4);
        let is_same = match (self.names.possible(), store.names.possible()) {
            (Some(Some(own)), Some(Some(name))) => own == name,
            (own, name) => own.is_some() && name.is_some(),
        };
        is_whole && is_same && self.cut_with(store) == Cut::Limit
    }

    /// Whether `store`, that can be in the place, is certain to be, and leaves a whole dword there.
    /// `block` has both when it is given.
    fn is_certain(&self, store: &Store, way: Way) -> bool {
        if !store.write.always || store.write.extent != Extent::Bytes(4) {
            return false;
        }
        let rests = self.from.reached.values;
        let needs = store.from.reached.values;
        if !needs.is_of_the_frame() && !needs.is_subset(rests) {
            return false;
        }
        let is_there = store.write.via.is_none() && store.write.disp == self.disp;
        if is_there && !way.crossed {
            let (one, other) = (self.from.reached.from, store.from.reached.from);
            if matches!(one, Definitions::One(_)) && one == other {
                return true;
            }
            if self.from.held.is_some() && self.from.held == store.from.held {
                return true;
            }
        }
        match (self.names.single(), store.names.single()) {
            (Some(own), Some(name)) => own == name && !own.any && own.path.count == 0,
            _ => false,
        }
    }
}

impl Read<'_> {
    /// Gives what each path may leave in `place`. Where a limit cut an address, what the code says by
    /// itself is found too, and a write that is not of that is there only by the limit.
    fn go_back(
        &self,
        place: &Place,
        reaches: &mut Reaches,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        reaches.is_cut = match place.names.cut {
            Cut::No => reaches.cuts_store,
            Cut::Limit => true,
            Cut::Untold => false,
        };
        if !reaches.is_cut {
            return self.look_back(place, reaches, closing, meter);
        }
        reaches.may_end = false;
        reaches.owners.clear();
        let as_found = |look| Place { look, ..*place };
        if place.names.cut == Cut::No {
            self.look_back(&as_found(Look::Both), reaches, closing, meter)?;
        } else {
            self.look_back(&as_found(Look::Told), reaches, closing, meter)?;
            self.look_back(place, reaches, closing, meter)?;
        }
        if reaches.may_end {
            self.look_back(&as_found(Look::Ending), reaches, closing, meter)?;
        }
        let owners = &reaches.owners;
        meter.charge(owners.len() as u64)?;
        let first = closing.reached.len() - owners.len();
        for (one, &owner) in closing.reached[first..].iter_mut().zip(owners) {
            one.place = match reaches.stores[owner as usize].told {
                Some((to, by)) if to == place.to => match reaches.may_end {
                    true => by,
                    false => PlaceBy::Code,
                },
                _ => PlaceBy::Limit,
            };
            closing.is_cut |= one.place != PlaceBy::Code;
        }
        Ok(())
    }

    /// Goes back from `place` by every path.
    fn look_back(
        &self,
        place: &Place,
        reaches: &mut Reaches,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        let all = place.all_ways();
        meter.charge(reaches.stores.len() as u64)?;
        (reaches.left, reaches.untold) = (0, 0);
        for store in &reaches.stores {
            if place.hit(store, all).is_some() {
                reaches.left += 1;
                // What the code says is among them.
                if place.look == Look::Both {
                    meter.charge(1)?;
                    reaches.untold += usize::from(place.told(store, all));
                }
            }
        }
        if reaches.left == 0 {
            return Ok(());
        }
        self.list_turns(place, reaches, meter)?;
        if reaches.before.is_empty() {
            let budget = meter.budget.parent_mut();
            self.list_before(reaches, budget)?;
        }
        let blocks = self.program.blocks.len();
        if reaches.seen.is_empty() {
            let budget = meter.budget.parent_mut();
            budget.work(blocks as u64)?;
            budget.allocate(&mut reaches.seen, blocks)?;
            reaches.seen.resize(blocks, [0; WAYS]);
        }
        reaches.open.clear();
        let block = self.block_of(place.op, meter)?;
        let budget = meter.budget.parent_mut();
        let first = Turn {
            block,
            end: place.op,
            way: all,
            by: By::Any,
        };
        budget.push(&mut reaches.open, first)?;
        // Once each one that can be in the place was seen, the ways say nothing more.
        while (reaches.left, reaches.untold) != (0, 0)
            && let Some(turn) = reaches.open.pop()
        {
            self.go_through(turn, place, reaches, closing, meter)?;
        }
        for block in reaches.marked.drain(..) {
            reaches.seen[block as usize] = [0; WAYS];
        }
        Ok(())
    }

    /// Lists the edges by where they go, and what each block has.
    fn list_before(&self, reaches: &mut Reaches, budget: &mut Budget) -> Result<(), Stop> {
        let program = self.program;
        let (blocks, edges) = (program.blocks.len(), program.succs.len());
        let tested = edges * reaches.tested.len();
        budget.work((2 * blocks + 2 * edges + tested + reaches.stores.len()) as u64)?;
        budget.allocate(&mut reaches.before, edges)?;
        for (from, block) in program.blocks.iter().enumerate() {
            for succ in program.succs(block) {
                let (from, to) = (from as u32, succ.target);
                let by = match succ.exceptional {
                    true => By::Exception,
                    false if reaches.tested.contains(&(from, to)) => By::Test(to),
                    false => By::Any,
                };
                reaches.before.push((to, from, by));
            }
        }
        budget.sort(edges)?;
        sort_held(&mut reaches.before);
        reaches.firsts.clear();
        budget.allocate(&mut reaches.firsts, blocks + 1)?;
        let (mut store, mut edge) = (0, 0);
        for at in 0..=blocks {
            let first = program
                .blocks
                .get(at)
                .map_or(program.ops.len(), |block| block.first_op as usize);
            let is_before = |one: &Store| one.op < first;
            while reaches.stores.get(store).is_some_and(is_before) {
                store += 1;
            }
            while reaches
                .before
                .get(edge)
                .is_some_and(|&(to, ..)| (to as usize) < at)
            {
                edge += 1;
            }
            reaches.firsts.push((store as u32, edge as u32));
        }
        Ok(())
    }

    /// Lists the operations that make again what `place` is named by.
    fn list_turns(
        &self,
        place: &Place,
        reaches: &mut Reaches,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        reaches.turns.clear();
        let mut add = |site, way, meter: &mut FlowMeter<'_, '_>| {
            if let Some(op) = self.op_of(site, meter)? {
                let budget = meter.budget.parent_mut();
                budget.push(&mut reaches.turns, (op, way))?;
            }
            Ok::<_, Stop>(())
        };
        for &site in place.from.reached.sites() {
            let way = Way {
                names: u8::MAX,
                crossed: true,
            };
            add(site, way, meter)?;
        }
        // The names that are not known may be from before any of these.
        let names = place.names.iter().filter(|_| !place.is_open());
        for (at, name) in names.enumerate() {
            if let Root::Site(site) = name.path.root {
                let way = Way {
                    names: !(1 << at),
                    crossed: false,
                };
                add(site, way, meter)?;
            }
        }
        let budget = meter.budget.parent_mut();
        budget.sort(reaches.turns.len())?;
        Ok(sort_by_key(&mut reaches.turns, budget, |&(op, way)| {
            (std::cmp::Reverse(op), way.names)
        })?)
    }

    /// Goes back in a block from before the operation at `end`, and on to the ones before it.
    fn go_through(
        &self,
        Turn {
            block,
            end,
            mut way,
            by,
        }: Turn,
        place: &Place,
        reaches: &mut Reaches,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        let this = self.program.blocks[block];
        let first = this.first_op as usize;
        let (from, edges) = reaches.firsts[block];
        let (past, last) = reaches.firsts[block + 1];
        let mut next = past as usize;
        if end != first + this.ops as usize {
            let stores = &reaches.stores[from as usize..next];
            meter.charge(search_work(stores.len()))?;
            next = from as usize + stores.partition_point(|store| store.op < end);
        }
        // A place has few names and few definitions, and so few turns.
        meter.charge(1)?;
        let turns = reaches.turns.iter();
        let mut turn = turns.take_while(|&&(op, _)| op >= end).count();
        while let Some(at) = next.checked_sub(1).filter(|&at| at >= from as usize) {
            meter.charge(1)?;
            let op = reaches.stores[at].op;
            // What the operation makes is not what it wrote through.
            turn = cross(&reaches.turns, turn, op, &mut way);
            if way.names == 0 {
                return Ok(());
            }
            // The writes of one operation are together.
            let mut is_over = false;
            while next > 0 && reaches.stores[next - 1].op == op {
                next -= 1;
                meter.charge(1)?;
                let store = reaches.stores[next];
                if store.to.is_some_and(|to| by != By::Test(to)) {
                    continue;
                }
                // Past the last write that the code says there is none to hide.
                let looks = match place.look {
                    Look::All => false,
                    Look::Both => reaches.untold != 0,
                    Look::Told | Look::Ending => true,
                };
                if looks && by != By::Exception && place.may_be_certain(&store) {
                    reaches.may_end = true;
                    is_over |= place.look == Look::Ending;
                }
                if place.look == Look::Both && place.told(&store, way) {
                    let told = &mut reaches.stores[next].told;
                    let is_new = told.replace((place.to, PlaceBy::CodePast))
                        != Some((place.to, PlaceBy::CodePast));
                    reaches.untold -= usize::from(is_new);
                }
                let Some(hit) = place.hit(&store, way) else {
                    continue;
                };
                if let Hit::Fixed(object) = hit
                    && !self.is_object(object, meter)?
                {
                    continue;
                }
                let is_certain =
                    by != By::Exception && hit == Hit::Same && place.is_certain(&store, way);
                if is_certain && let Some(load) = self.kept_from(place, &store, closing, meter)? {
                    let block = self.block_of(load, meter)?;
                    let budget = meter.budget.parent_mut();
                    let before = Turn {
                        block,
                        end: load,
                        way,
                        by,
                    };
                    budget.push(&mut reaches.open, before)?;
                    is_over = true;
                    continue;
                }
                is_over |= is_certain;
                self.give(place, next, hit, reaches, closing, meter)?;
            }
            if is_over {
                return Ok(());
            }
        }
        cross(&reaches.turns, turn, first, &mut way);
        if way.names == 0 {
            return Ok(());
        }
        for at in edges..last {
            meter.charge(1)?;
            let (_, from, by) = reaches.before[at as usize];
            let seen = &mut reaches.seen[from as usize];
            let is_new = *seen == [0; WAYS];
            let kind = match by {
                By::Any => 0,
                By::Exception => 1,
                By::Test(_) => 2,
            };
            let seen = &mut seen[usize::from(way.crossed) + 2 * kind];
            let names = way.names & !*seen;
            if names == 0 {
                continue;
            }
            *seen |= way.names;
            let budget = meter.budget.parent_mut();
            if is_new {
                budget.push(&mut reaches.marked, from)?;
            }
            let last = &self.program.blocks[from as usize];
            let end = (last.first_op + last.ops) as usize;
            let before = Turn {
                block: from as usize,
                end,
                way,
                by,
            };
            budget.push(&mut reaches.open, before)?;
        }
        Ok(())
    }

    /// The load that got what `store` puts back in `place`, when nothing says that it may be of
    /// another place.
    fn kept_from(
        &self,
        place: &Place,
        store: &Store,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Option<usize>, Stop> {
        let Put::Received(from, 0) = store.write.value else {
            return Ok(None);
        };
        if matches!(self.program.ops[store.op], Op::Call { .. }) {
            return Ok(None);
        }
        let load = match from {
            Base::Register(reg) => {
                let from = self.held_before(store.op, reg, closing, meter)?;
                match from.reached {
                    Reaching {
                        from: Definitions::One(site),
                        values,
                    } if values.is_of_the_frame() => self.load_of(site, closing, meter)?,
                    _ => None,
                }
            }
            Base::Argument(at) => match self.told(store.op, Told::Stack(at), meter)? {
                Some(value) if value.hypotheses().is_of_the_frame() => {
                    self.load_told(value, meter)?
                }
                _ => None,
            },
            Base::Frame | Base::Fixed | Base::Record | Base::Any => None,
        };
        let Some((load, reg)) = load else {
            return Ok(None);
        };
        let Some((base, disp)) =
            loaded_by(&self.program.ops[load], reg).and_then(|mem| writes::based(&mem))
        else {
            return Ok(None);
        };
        let from = self.held_before(load, base, closing, meter)?;
        let is_there = store.write.via.is_none() && store.write.disp == disp;
        let (Definitions::One(one), Definitions::One(other)) =
            (from.reached.from, store.from.reached.from)
        else {
            return Ok(None);
        };
        if !is_there || one != other || !from.reached.values.is_subset(place.from.reached.values) {
            return Ok(None);
        }
        // The register of both can have been given again in between.
        let is_kept = match self.op_of(one, meter)? {
            None => true,
            Some(made) => {
                let block = self.block_of(load, meter)?;
                block == self.block_of(store.op, meter)?
                    && load < store.op
                    && !(load..store.op).contains(&made)
            }
        };
        Ok(is_kept.then_some(load))
    }

    /// The operation that loaded what `site` left, past a place of the frame that kept it, and the
    /// register that it loaded.
    fn load_of(
        &self,
        site: DefSite,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Option<(usize, Gpr)>, Stop> {
        let (Some(op), DefSite::Operation(_, reg)) = (self.op_of(site, meter)?, site) else {
            return Ok(None);
        };
        let value = match self.program.ops[op] {
            Op::Pop { dst: Some(dst), .. } if dst.reg == reg && dst.part == Part::Full => {
                self.told(op, Told::Stack(0), meter)?
            }
            _ => match self.told_of_frame(op, closing, meter)? {
                None => return Ok(Some((op, reg))),
                value => value,
            },
        };
        match value.filter(|value| value.hypotheses().is_of_the_frame()) {
            Some(value) => self.load_told(value, meter),
            None => Ok(None),
        }
    }

    fn load_told(
        &self,
        value: Value,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<Option<(usize, Gpr)>, Stop> {
        let Kind::Origin { site, .. } = value.kind() else {
            return Ok(None);
        };
        Ok(match self.given_at(site, meter)? {
            Some((op, DefSite::Operation(_, reg))) => Some((op, reg)),
            _ => None,
        })
    }

    /// Gives the values of the store at `at` to the reader of `place`, once.
    fn give(
        &self,
        place: &Place,
        at: usize,
        hit: Hit,
        reaches: &mut Reaches,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        meter.charge(1)?;
        let by = match place.look {
            Look::All | Look::Both => None,
            Look::Told => Some((place.to, PlaceBy::CodePast)),
            Look::Ending => Some((place.to, PlaceBy::Code)),
        };
        let store = &mut reaches.stores[at];
        if by.is_some() {
            reaches.left -= usize::from(store.told != by);
            store.told = by;
            return Ok(());
        }
        if store.given.replace(place.to) == Some(place.to) {
            return Ok(());
        }
        reaches.left -= 1;
        let (first, last) = match reaches.stores[at].values {
            Some(values) => values,
            None => {
                let store = reaches.stores[at];
                let first = reaches.values.len() as u32;
                self.list_values(&store, reaches, closing, meter)?;
                let values = (first, reaches.values.len() as u32);
                reaches.stores[at].values = Some(values);
                values
            }
        };
        let store = &reaches.stores[at];
        let is_part = match (store.write.extent, hit) {
            (Extent::Bytes(size), Hit::Same)
                if !store.names.made && place.cut_with(store) == Cut::No =>
            {
                // One that is not known can be of more than the dword.
                let past = match store.write.value {
                    Put::Unknown => i32::from(size) - 4,
                    _ => 0,
                };
                let mut names = store.names.iter();
                !names.any(|name| {
                    let mut own = place.names.iter().filter(|own| own.path == name.path);
                    own.any(|own| {
                        let at = own.disp.wrapping_sub(name.disp);
                        own.any || name.any || at == 0 || at > 0 && at <= past
                    })
                })
            }
            // It is over each dword from where it starts on, and a part of any other one.
            (Extent::Past | Extent::From, Hit::Same)
                if !store.names.made && place.cut_with(store) == Cut::No =>
            {
                !store.names.iter().any(|name| {
                    let mut own = place.names.iter().filter(|own| own.path == name.path);
                    own.any(|own| own.any || own.disp.wrapping_sub(name.disp) % 4 == 0)
                })
            }
            _ => false,
        };
        let fixed = match hit {
            Hit::Same => None,
            Hit::Fixed(at) => Some(at),
        };
        let may_end = place.may_be_certain(store);
        for value in first..last {
            let value = match is_part {
                true => ReachedValue::Made,
                false => reaches.values[value as usize],
            };
            if let ReachedValue::Defined(site) = value {
                let id = self.id_of(site, meter)?;
                closing.need(id, site, meter.budget.parent_mut())?;
            }
            let reached = Reached {
                to: place.to,
                at: Va(self.base + u64::from(store.write.site)),
                fixed,
                value,
                place: PlaceBy::Code,
                may_end,
            };
            closing.is_cut |= value == ReachedValue::Cut;
            let budget = meter.budget.parent_mut();
            budget.push(&mut closing.reached, reached)?;
            if reaches.is_cut {
                budget.push(&mut reaches.owners, at as u32)?;
            }
        }
        Ok(())
    }

    /// Lists what `store` can write.
    fn list_values(
        &self,
        store: &Store,
        reaches: &mut Reaches,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        let values = &mut reaches.values;
        let (from, disp) = match store.write.value {
            Put::Received(from, disp) => (from, disp),
            value => {
                let value = match value {
                    Put::Number(number) => ReachedValue::Number(number),
                    Put::Made => ReachedValue::Made,
                    _ => ReachedValue::Unknown,
                };
                return Ok(meter.budget.parent_mut().push(values, value)?);
            }
        };
        match from {
            Base::Register(reg) => {
                let from = self.held_before(store.op, reg, closing, meter)?;
                if from.reached.from == Definitions::Unknown {
                    let value = ReachedValue::Cut;
                    return Ok(meter.budget.parent_mut().push(values, value)?);
                }
                if from.reached.sites().is_empty() {
                    let value = self.told(store.op, Told::Register(reg), meter)?;
                    return self.add_told(value, disp, &mut { FOLLOWED }, values, closing, meter);
                }
                for &site in from.reached.sites() {
                    self.add_value(site, disp, &mut { FOLLOWED }, values, closing, meter)?;
                }
                Ok(())
            }
            Base::Argument(at) => {
                let at = self.past_stack(store.op, at);
                let value = self.told(store.op, Told::Stack(at), meter)?;
                self.add_told(value, disp, &mut { FOLLOWED }, values, closing, meter)
            }
            Base::Frame | Base::Fixed | Base::Record | Base::Any => {
                Ok(meter
                    .budget
                    .parent_mut()
                    .push(values, ReachedValue::Unknown)?)
            }
        }
    }

    /// Adds what `site` left plus `disp`.
    fn add_value(
        &self,
        site: DefSite,
        disp: i32,
        fuel: &mut u32,
        values: &mut Vec<ReachedValue>,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        meter.charge(1)?;
        let mut push = |value, meter: &mut FlowMeter<'_, '_>| {
            let budget = meter.budget.parent_mut();
            Ok::<_, Stop>(budget.push(values, value)?)
        };
        let whole = ReachedValue::Defined(site).plus(disp);
        let (Some(op), DefSite::Operation(_, reg)) = (self.op_of(site, meter)?, site) else {
            return push(whole, meter);
        };
        let Some(left) = fuel.checked_sub(1) else {
            return push(ReachedValue::Cut, meter);
        };
        *fuel = left;
        let what = &self.program.ops[op];
        if let Some(number) = number_given(what, reg) {
            return push(ReachedValue::Number(number).plus(disp), meter);
        }
        let from = match *what {
            Op::CondMove {
                dst,
                src: Src::Reg(src),
            } if dst.part == Part::Full && src.part == Part::Full => {
                [Some((dst.reg, 0)), Some((src.reg, 0))]
            }
            Op::Call { .. } => match self.given_by(op, reg) {
                Some(given) => {
                    if let Some(value) = given.value {
                        push(value.plus(disp), meter)?;
                    }
                    if !given.is_received {
                        return Ok(());
                    }
                    [Some((EAX, 0)), None]
                }
                None => return push(whole, meter),
            },
            _ => [moved(what, reg), None],
        };
        if from[0].is_some() {
            for (from, more) in from.into_iter().flatten() {
                let disp = disp.wrapping_add(more);
                let from = self.held_before(op, from, closing, meter)?;
                if from.reached.sites().is_empty() {
                    let value = match from.reached.from {
                        Definitions::Unknown => ReachedValue::Cut,
                        _ => ReachedValue::Unknown.plus(disp),
                    };
                    meter.budget.parent_mut().push(values, value)?;
                }
                for &site in from.reached.sites() {
                    self.add_value(site, disp, fuel, values, closing, meter)?;
                }
            }
            return Ok(());
        }
        if let Some(value) = self.told_of_frame(op, closing, meter)? {
            return match value.kind() {
                Kind::Const(number) => push(ReachedValue::Number(number).plus(disp), meter),
                // The body of a routine tells what it gives back.
                Kind::Origin { site, .. }
                    if let Some((call, given)) = self.given_at(site, meter)?
                        && self.given_by(call, EAX).is_some() =>
                {
                    self.add_value(given, disp, fuel, values, closing, meter)
                }
                Kind::Set(_) => self.add_told(Some(value), disp, fuel, values, closing, meter),
                // The pass over the frame can say more of it.
                _ => push(whole, meter),
            };
        }
        match *what {
            Op::Pop { dst: Some(dst), .. } if dst.reg == reg && dst.part == Part::Full => {
                let value = self.told(op, Told::Stack(0), meter)?;
                self.add_told(value, disp, fuel, values, closing, meter)
            }
            Op::Generic {
                incomplete: true, ..
            }
            | Op::PopAll { .. }
            | Op::Leave => push(ReachedValue::Unknown, meter),
            _ if loaded_by(what, reg).is_some() => push(whole, meter),
            // Through an index or a segment.
            Op::Move {
                dst,
                src: Src::Load(_) | Src::Unknown,
            } if dst.part == Part::Full => push(whole, meter),
            _ => push(ReachedValue::Made, meter),
        }
    }

    /// Adds a value that the states tell, plus `disp`.
    fn add_told(
        &self,
        value: Option<Value>,
        disp: i32,
        fuel: &mut u32,
        values: &mut Vec<ReachedValue>,
        closing: &mut Closing,
        meter: &mut FlowMeter<'_, '_>,
    ) -> Result<(), Stop> {
        let Some(value) = value else {
            return Ok(());
        };
        let alone = [value];
        let atoms = match value.kind() {
            Kind::Set(id) => self.solution.sets.atoms(id),
            _ => &alone[..],
        };
        for atom in atoms {
            meter.charge(1)?;
            let value = match atom.kind() {
                Kind::Const(number) => ReachedValue::Number(number).plus(disp),
                Kind::Entry { reg, delta } if delta.wrapping_add(disp) == 0 => {
                    ReachedValue::Defined(DefSite::Entry(reg))
                }
                Kind::Entry { .. } => ReachedValue::Made,
                Kind::Arg { delta, .. } => ReachedValue::Unknown.plus(delta.wrapping_add(disp)),
                Kind::Origin { site, .. } => match self.given_at(site, meter)? {
                    Some((op, site)) if matches!(self.program.ops[op], Op::Call { .. }) => {
                        self.add_value(site, disp, fuel, values, closing, meter)?;
                        continue;
                    }
                    Some((_, site)) => ReachedValue::Defined(site).plus(disp),
                    None => ReachedValue::Unknown.plus(disp),
                },
                _ => ReachedValue::Unknown.plus(disp),
            };
            meter.budget.parent_mut().push(values, value)?;
        }
        Ok(())
    }
}

/// Takes from `way` what the operations from `turn` on, down to `op`, make again, and gives the
/// first one that is before `op`.
fn cross(turns: &[(usize, Way)], mut turn: usize, op: usize, way: &mut Way) -> usize {
    while let Some(&(_, made)) = turns.get(turn).filter(|&&(at, _)| at >= op) {
        way.names &= made.names;
        way.crossed |= made.crossed;
        turn += 1;
    }
    turn
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dataflow::domain::ECX;

    /// The address at `disp` from what the register `reg` was given first.
    fn from(reg: u8, disp: i32) -> Names {
        Names::one(Root::Site(DefSite::Entry(reg)), disp)
    }

    fn store(names: Names) -> Store {
        let write = MayWrite {
            base: Base::Register(ECX),
            via: None,
            disp: 0,
            extent: Extent::Bytes(4),
            value: Put::Unknown,
            always: true,
            image: 0,
            site: 0,
        };
        Store {
            op: 0,
            write,
            names,
            from: From {
                reached: UNTOLD,
                held: None,
            },
            values: None,
            given: None,
            told: None,
            to: None,
        }
    }

    fn place(names: Names) -> Place {
        Place {
            to: Reader::Asked(0),
            op: 1,
            disp: 0,
            names,
            from: store(names).from,
            look: Look::All,
        }
    }

    const WAY: Way = Way {
        names: u8::MAX,
        crossed: false,
    };

    #[test]
    fn the_only_name_is_one_with_no_other_possible() {
        let one = from(EAX, 4);
        assert!(one.single().is_some());
        assert!(one.or_cut(Cut::Limit).single().is_none());
        assert!(Names { made: true, ..one }.single().is_none());
        let mut two = one;
        two.join(&from(EAX, 8));
        assert!(two.single().is_none());
        // Of one that can have others nothing is certain.
        assert!(place(one).is_certain(&store(one), WAY));
        assert!(!place(one).is_certain(&store(one.or_cut(Cut::Limit)), WAY));
        assert!(!place(one.or_cut(Cut::Limit)).is_certain(&store(one), WAY));
    }

    #[test]
    fn a_name_with_something_not_known_stands_for_the_others_of_its_path() {
        let mut names = from(EAX, 4).any();
        names.join(&from(EAX, 8));
        assert_eq!(names.count, 1);
        names.join(&from(ECX, 8));
        assert_eq!(names.count, 2);
    }

    #[test]
    fn a_turn_that_adds_something_leaves_any_number_of_it() {
        let turn = |disp, any| {
            // The way around the loop, and what comes into it.
            let around = Names {
                turn: Some((0, false)),
                ..Names::NONE
            };
            let mut names = from(EAX, 0);
            names.join(&around.plus(disp, any));
            names.closed(0, Names::NONE).all[0].any
        };
        assert_eq!(
            [turn(0, false), turn(4, false), turn(0, true)],
            [false, true, true]
        );
    }

    /// Nothing says that an address with no name is another one.
    #[test]
    fn an_address_that_a_limit_cut_can_be_any_other() {
        let (one, other) = (from(EAX, 0), from(ECX, 0));
        assert_eq!(place(one).hit(&store(other), WAY), None);
        for (own, name) in [
            (Names::NONE.or_cut(Cut::Limit), other),
            (one, Names::NONE.or_cut(Cut::Limit)),
        ] {
            assert_eq!(place(own).hit(&store(name), WAY), Some(Hit::Same));
        }
    }

    /// Without what a limit says, an address that it cut is only what was found. One that nothing tells
    /// is any other still.
    #[test]
    fn an_address_that_a_limit_cut_is_only_what_was_found_past_it() {
        let (one, other) = (from(EAX, 0), from(ECX, 0));
        for look in [Look::Told, Look::Ending] {
            let hit = |own: Names, name: Names| {
                let own = Place { look, ..place(own) };
                own.hit(&store(name), own.all_ways())
            };
            let same = Some(Hit::Same);
            for (cut, expected) in [(Cut::No, None), (Cut::Limit, None), (Cut::Untold, same)] {
                assert_eq!(hit(one.or_cut(cut), other), expected, "{look:?} {cut:?}");
                assert_eq!(hit(one, other.or_cut(cut)), expected, "{look:?} {cut:?}");
                assert_eq!(hit(one, one.or_cut(cut)), same, "{look:?} {cut:?}");
            }
        }
    }

    /// What is not known of one name stays when the same one comes without it, and a load from it is one
    /// of its own, that no limit cut.
    #[test]
    fn what_is_added_to_a_name_and_is_not_known_is_no_limit() {
        let mut names = from(EAX, 0);
        names.join(&from(EAX, 0).any());
        assert!(names.iter().any(|name| name.any));
        let root = Root::Argument(4);
        assert_eq!(from(EAX, 0).any().loaded(0, root).cut, Cut::No);
        let mut names = from(EAX, 0);
        for count in 0..=LOADS {
            assert_eq!(names.cut, Cut::No, "{count}");
            names = names.loaded(0, root);
        }
        assert_eq!(names.cut, Cut::Limit);
        let turned = Names {
            turn: Some((0, false)),
            ..from(EAX, 0)
        };
        assert_eq!(turned.loaded(0, root).cut, Cut::Untold);
    }

    /// Only an address with one name at most can be certain, and one where the search ended may have
    /// another.
    #[test]
    fn a_limit_leaves_open_that_a_write_is_certain_unless_its_names_say_no() {
        let limit = |names: Names| names.or_cut(Cut::Limit);
        let (one, other) = (from(EAX, 0), from(ECX, 0));
        let mut two = one;
        two.join(&other);
        let mut stopped = limit(other);
        stopped.all[0].stopped = true;
        let mut with_stopped = one;
        with_stopped.join(&stopped);
        let mut loaded = one.loaded(0, Root::Argument(4));
        loaded.cut = Cut::Limit;
        let made = Names { made: true, ..one };
        for (own, name, expected) in [
            (one, one, false),
            (one, limit(one), true),
            (limit(one), one, true),
            (one, limit(other), false),
            (one, stopped, true),
            (one, with_stopped, true),
            (other, with_stopped, false),
            (one, limit(two), false),
            (limit(two), one, false),
            (one, limit(one.any()), false),
            (limit(one.any()), limit(one.any()), false),
            (loaded, loaded, false),
            (one, limit(made), false),
            (one, one.or_cut(Cut::Untold), false),
            (one.or_cut(Cut::Untold), stopped, false),
        ] {
            let found = place(own).may_be_certain(&store(name));
            assert_eq!(found, expected, "{own:?} {name:?}");
        }
        let certain = store(limit(one));
        for write in [
            MayWrite {
                always: false,
                ..certain.write
            },
            MayWrite {
                extent: Extent::Bytes(2),
                ..certain.write
            },
        ] {
            assert!(!place(one).may_be_certain(&Store { write, ..certain }));
        }
    }
}
