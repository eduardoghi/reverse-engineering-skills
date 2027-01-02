//! The code that a call through a table of methods can reach.
//!
//! `call [reg+offset]` takes its target from a VMT, that of an object or of a
//! class reference, or from the method table of an interface. A
//! [`SlotReader`] lists what the slot at that offset leads to in each table
//! that the call can read, by what is known of the receiver, and says why the
//! list may lack some ([`Bound`]).
//!
//! A slot of a VMT holds the method. Those of `TObject` are at negative
//! offsets, between the pointer to the parent and the VMT. A slot of an
//! interface holds a stub, which turns the interface pointer back into the
//! object and goes on to the method, or calls a virtual method of the object,
//! which each class below can override ([`Path`]).

use crate::cfg::search_work;
use crate::classes::{ClassId, ClassLink, ClassWorld, OpenCause, OpenSet};
use crate::images::{CellTarget, External, ImageVa};
use crate::interfaces::{InterfaceKey, InterfaceWorld, Standing};
use crate::locate::Exhaustion;
use crate::program::ProgramSet;
use crate::rtti::section_work;
use crate::sites::parent_exhaustion;
use crate::symbols::{ImportTarget, Relocations};
use crate::x86::{
    BranchKind, Code, DecodeError, Decoder, FlowControl, Instruction, Mnemonic, OperandKind,
    Register,
};
use crate::{Budget, Error, PeView, Result, Va};

#[cfg(test)]
mod tests;

/// Instructions that a stub can have. The longest one that the compilers
/// write has 7, and calls the method that gives the object of an interface
/// that a property implements.
const MAX_STUB: usize = 8;

/// The routine of the RTL that the slot of an abstract method holds, which
/// raises an error.
const ABSTRACT_ERROR: &[u8] = b"@System@@AbstractError$qqrv";

/// What is known of the table that a call reads.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Receiver<'a> {
    /// The VMT of this class.
    Exactly(ClassId),
    /// The VMT of this class or of one below it.
    Below(ClassId),
    /// The VMT of the class of this import, which the images do not have, or
    /// of one below it.
    BelowImport(External<'a>),
    /// The VMT of some class.
    AnyClass,
    /// The method table of this interface or of one that descends from it.
    Interface(InterfaceKey),
    /// The method table of an entry that may be of this interface, or of one
    /// that descends from it, or not ([`SlotAnswer::untied`]).
    Untied(InterfaceKey),
    /// The method table of some interface.
    AnyInterface,
}

/// One table that the call can read and what its slot leads to.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SlotTarget {
    /// The method, in the image of `class`. In a package it is often a jump
    /// through an import ([`crate::images::ImageSet::import_jump`]).
    pub code: Va,
    /// The class of the table that leads to it.
    pub class: ClassId,
    pub path: Path,
    /// Whether each slot on the way is known to be in its table, because it is
    /// before the VMT or a known structure follows the table. The slot of a
    /// target that is not may be past the end, and what it holds no method of
    /// the class.
    pub bounded: bool,
    /// What it supposes to be a target of [`Receiver::Interface`], and nothing
    /// for any other.
    pub program: ProgramSet,
}

/// How a slot leads to the code of a [`SlotTarget`]. An entry is a position in
/// `ClassEntry::interfaces`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Path {
    /// The slot is of the VMT.
    Vmt,
    /// The slot is of an interface. Its stub takes the offset of the entry
    /// back from the interface pointer, which gives the object of `class`, and
    /// goes on to the method.
    Interface { entry: u8 },
    /// The slot is of an interface of the class `of`, and its stub calls the
    /// virtual method at `slot`, after the same adjustment.
    Virtual { of: ClassId, entry: u8, slot: i32 },
    /// The slot is of an interface, and its stub goes on to this code with
    /// another object or without the adjustment that the entry asks for, as
    /// one that passes the call to the object of a property. The code need not
    /// be a method of `class`, and nothing confirms the offset of the entry.
    Unadjusted { entry: u8 },
    /// The slot is of an interface, and the code is that of the slot itself,
    /// which has none of the known forms of a stub.
    Stub { entry: u8 },
}

/// Whether a list has every target.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Bound {
    /// It has all of them, under what the answer supposes and the condition
    /// on the shape of the classes in [`crate::classes`].
    Closed,
    /// It may lack some, for these reasons.
    Open(OpenSet),
    /// The quota ran out. The list has what was found before that.
    Refused(Exhaustion),
}

/// The targets of one call, borrowed from the [`SlotReader`] until its next
/// question. They come by class, and by entry in each class.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SlotAnswer<'r> {
    pub targets: &'r [SlotTarget],
    pub bound: Bound,
    /// What the ties of the classes read to the one asked about suppose, or
    /// those of the interfaces of the targets. An open list says nothing of
    /// what it leaves out.
    pub program: ProgramSet,
    /// Tables of the receiver that end before the slot, or that start after
    /// it. The call reads none of them, so with a target the receiver is of
    /// one of the other classes, as when a method of a class turns `Self` into
    /// a class below it.
    pub lacking: usize,
    /// The class of the first of those tables. Of a class and the ones below
    /// it, each comes before those below it.
    pub first_lacking: Option<ClassId>,
    /// Classes that have the slot in an entry that may be of the interface asked
    /// about or not, as [`OpenCause::UnknownInterface`] says. Only
    /// [`Receiver::Untied`] lists them.
    pub untied: u32,
}

impl<'r> SlotAnswer<'r> {
    /// Every target of the call, `None` when some may be missing or the list
    /// supposes more than `allowed`. An empty one is a contradiction. No
    /// class that the receiver can have has the slot, so what is known of the
    /// receiver and the call cannot both be right.
    pub fn complete_under(&self, allowed: ProgramSet) -> Option<&'r [SlotTarget]> {
        (self.bound == Bound::Closed && self.program.is_subset(allowed)).then_some(self.targets)
    }
}

/// Reads the slots of the classes of a world. It keeps no answer, so what it
/// says does not depend on what was asked before.
pub struct SlotReader<'w, 's, 'a> {
    classes: &'w ClassWorld<'s, 'a>,
    interfaces: &'w InterfaceWorld<'a>,
    /// One for each image of the set.
    decoders: Vec<Decoder<'a>>,
    /// Where the VMT of each class ends, when a known structure says it.
    ends: Vec<Option<u32>>,
    /// The buffers of the last answer, whose memory is charged only when they
    /// grow.
    targets: Vec<SlotTarget>,
    standings: Vec<Standing>,
}

/// A table of methods in an image.
#[derive(Clone, Copy)]
struct Table {
    image: usize,
    /// Where the slot at offset 0 is.
    start: Va,
    end: Option<Va>,
}

/// Whether the table of an interface can have a slot at `offset`.
pub(crate) fn is_interface_slot(offset: i32) -> bool {
    offset >= 0 && offset % 4 == 0
}

/// What a table has at an offset.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Slot {
    Code {
        va: Va,
        bounded: bool,
    },
    /// The table has no slot there.
    Absent,
    /// The slot does not hold the address of code. Without a known end, it
    /// may be past the table.
    Unread {
        bounded: bool,
    },
}

/// What an answer says besides its targets.
#[derive(Default)]
struct Facts {
    open: OpenSet,
    program: ProgramSet,
    /// What it supposes that the entry of an interface being read is of the one
    /// asked about.
    tie: ProgramSet,
    lacking: usize,
    first_lacking: Option<ClassId>,
    /// The classes of [`SlotAnswer::untied`] and the last one counted.
    untied: u32,
    last_untied: Option<ClassId>,
}

impl<'w, 's, 'a> SlotReader<'w, 's, 'a> {
    pub fn new(
        classes: &'w ClassWorld<'s, 'a>,
        interfaces: &'w InterfaceWorld<'a>,
        budget: &mut Budget,
    ) -> Result<Self> {
        let images = classes.set().images();
        let mut decoders = Vec::new();
        budget.allocate(&mut decoders, images.len())?;
        for tables in images {
            decoders.push(
                Decoder::new(tables.view(), budget).map_err(|error| match error {
                    DecodeError::Budget(error) => error,
                    _ => Error::Malformed("slots require 32-bit x86 code"),
                })?,
            );
        }
        let ends = vmt_ends(classes, budget)?;
        Ok(Self {
            classes,
            interfaces,
            decoders,
            ends,
            targets: Vec::new(),
            standings: Vec::new(),
        })
    }

    /// What the slot at `offset` leads to in each table that `receiver` can
    /// have.
    pub fn targets(
        &mut self,
        receiver: Receiver<'_>,
        offset: i32,
        budget: &mut Budget,
    ) -> Result<SlotAnswer<'_>> {
        self.targets.clear();
        let mut facts = Facts::default();
        let bound = match self.list(receiver, offset, &mut facts, budget) {
            Ok(()) if facts.open.is_closed() => Bound::Closed,
            Ok(()) => Bound::Open(facts.open),
            Err(error) => Bound::Refused(parent_exhaustion(&error).ok_or(error)?),
        };
        Ok(SlotAnswer {
            targets: &self.targets,
            bound,
            program: facts.program,
            lacking: facts.lacking,
            first_lacking: facts.first_lacking,
            untied: facts.untied,
        })
    }

    /// Whether a symbol says that `target` is an abstract method, that of the
    /// import that it jumps through or that of an export. A program without
    /// symbols has the routine too, and there the answer is always `false`.
    pub fn is_known_abstract(&self, target: &SlotTarget, budget: &mut Budget) -> Result<bool> {
        let set = self.classes.set();
        let mut code = ImageVa {
            image: self.classes.vmt(target.class).image,
            va: target.code,
        };
        match set.import_jump(code, budget)? {
            None => {}
            Some(CellTarget::Address(there)) => code = there.fact,
            Some(CellTarget::External(external)) => {
                budget.work(ABSTRACT_ERROR.len() as u64)?;
                return Ok(matches!(external.symbol, ImportTarget::Name { name, .. }
                    if name == ABSTRACT_ERROR));
            }
            Some(CellTarget::Unreadable) => return Ok(false),
        }
        set.exports_as(code, ABSTRACT_ERROR, budget)
    }

    fn list(
        &mut self,
        receiver: Receiver<'_>,
        offset: i32,
        facts: &mut Facts,
        budget: &mut Budget,
    ) -> Result<()> {
        let classes = self.classes;
        match receiver {
            Receiver::Exactly(class) => {
                self.list_vmts(&[class], offset, Path::Vmt, true, facts, budget)
            }
            Receiver::Below(class) => {
                self.list_below(class, offset, Path::Vmt, true, facts, budget)
            }
            Receiver::BelowImport(base) => {
                facts.open = classes.open().with(OpenCause::ClassNotGiven);
                for (class, parent) in classes.external() {
                    budget.work(base.compare_work())?;
                    if base.same_symbol(parent) {
                        self.list_below(*class, offset, Path::Vmt, true, facts, budget)?;
                    }
                }
                Ok(())
            }
            Receiver::AnyClass => {
                facts.open = classes.unseen().with(OpenCause::OtherModules);
                for class in classes.classes() {
                    self.list_vmts(&[class], offset, Path::Vmt, true, facts, budget)?;
                }
                Ok(())
            }
            Receiver::Interface(key) | Receiver::Untied(key) => {
                let untied = matches!(receiver, Receiver::Untied(_));
                let mut standings = std::mem::take(&mut self.standings);
                let listed = self
                    .interfaces
                    .compare(key, &mut standings, budget)
                    .and_then(|()| {
                        self.list_entries(Some((key, &standings, untied)), offset, facts, budget)
                    });
                self.standings = standings;
                listed
            }
            Receiver::AnyInterface => self.list_entries(None, offset, facts, budget),
        }
    }

    /// Adds what the VMT of `class` and of each one below it has at `offset`.
    fn list_below(
        &mut self,
        class: ClassId,
        offset: i32,
        path: Path,
        bounded: bool,
        facts: &mut Facts,
        budget: &mut Budget,
    ) -> Result<()> {
        let below = self.classes.descendants(class);
        facts.open = facts.open.union(below.open);
        facts.program = facts.program.union(below.program);
        self.list_vmts(below.classes, offset, path, bounded, facts, budget)
    }

    /// Adds what the VMT of each of `classes` has at `offset`. `bounded` is
    /// that of the table that leads there.
    fn list_vmts(
        &mut self,
        classes: &[ClassId],
        offset: i32,
        path: Path,
        bounded: bool,
        facts: &mut Facts,
        budget: &mut Budget,
    ) -> Result<()> {
        for &class in classes {
            budget.work(1)?;
            let slot = self.vmt_slot(class, offset, budget)?;
            if let Some((code, ended)) = facts.keep(class, slot) {
                let target = SlotTarget {
                    code,
                    class,
                    path,
                    bounded: bounded && ended,
                    program: facts.tie,
                };
                budget.push(&mut self.targets, target)?;
            }
        }
        Ok(())
    }

    /// Adds what the interface tables lead to, those of the interface of
    /// `wanted`, those that may be of it or all of them.
    fn list_entries(
        &mut self,
        wanted: Option<(InterfaceKey, &[Standing], bool)>,
        offset: i32,
        facts: &mut Facts,
        budget: &mut Budget,
    ) -> Result<()> {
        // Any module can implement an interface.
        let classes = self.classes;
        facts.open = classes.unseen().with(OpenCause::OtherModules);
        if !is_interface_slot(offset) {
            return Ok(());
        }
        if self.interfaces.has_unread() {
            facts.open = facts.open.with(OpenCause::UnreadInterfaces);
        }
        for held in self.interfaces.entries() {
            budget.work(1)?;
            let standing = match wanted {
                Some((key, standings, _)) => {
                    self.interfaces.standing(held, key, standings, budget)?
                }
                None => Standing::Yes(ProgramSet::EMPTY),
            };
            if standing == Standing::No {
                continue;
            }
            let class = held.class;
            let image = classes.vmt(class).image;
            let Some(methods) = held.methods else {
                facts.open = facts.open.with(OpenCause::MethodTableMissing);
                if standing == Standing::Unknown {
                    facts.open = facts.open.with(OpenCause::UnknownInterface);
                }
                continue;
            };
            let table = Table {
                image,
                start: methods.start,
                end: methods.end,
            };
            let slot = self.slot(table, offset, budget)?;
            let untied = matches!(wanted, Some((.., true)));
            let program = match standing {
                Standing::Yes(program) if !untied => program,
                Standing::Unknown if slot != Slot::Absent => {
                    facts.open = facts.open.with(OpenCause::UnknownInterface);
                    let last = facts.last_untied.replace(class);
                    facts.untied += u32::from(last != Some(class));
                    if !untied {
                        continue;
                    }
                    ProgramSet::EMPTY
                }
                _ => continue,
            };
            let Some((stub, bounded)) = facts.keep(class, slot) else {
                continue;
            };
            facts.program = facts.program.union(program);
            let entry = methods.at;
            let (code, path) = match self.read_stub(image, stub, methods.ioffset, budget)? {
                Stub::Method(code) => (code, Path::Interface { entry }),
                Stub::Slot(slot) => {
                    let path = Path::Virtual {
                        of: class,
                        entry,
                        slot,
                    };
                    facts.tie = program;
                    self.list_below(class, slot, path, bounded, facts, budget)?;
                    continue;
                }
                Stub::Elsewhere(code) => (code, Path::Unadjusted { entry }),
                Stub::Unknown => (stub, Path::Stub { entry }),
            };
            let target = SlotTarget {
                code,
                class,
                path,
                bounded,
                program,
            };
            budget.push(&mut self.targets, target)?;
        }
        Ok(())
    }

    fn vmt_slot(&self, class: ClassId, offset: i32, budget: &mut Budget) -> Result<Slot> {
        let vmt = self.classes.vmt(class);
        let layout = self.classes.set().images()[vmt.image].classes();
        if offset <= layout.parent_offset() {
            return Ok(Slot::Absent);
        }
        let table = Table {
            image: vmt.image,
            start: vmt.va,
            end: self.ends[class.index()].map(|end| Va(u64::from(end))),
        };
        self.slot(table, offset, budget)
    }

    fn slot(&self, table: Table, offset: i32, budget: &mut Budget) -> Result<Slot> {
        let slot = table.start.0.checked_add_signed(i64::from(offset));
        let Some(slot) = slot.filter(|_| offset % 4 == 0).map(Va) else {
            return Ok(Slot::Absent);
        };
        if table.end.is_some_and(|end| slot.0 + 4 > end.0) {
            return Ok(Slot::Absent);
        }
        let bounded = offset < 0 || table.end.is_some();
        let code = self.classes.set().images()[table.image].slot_code(slot, budget)?;
        Ok(match code {
            Some(va) => Slot::Code { va, bounded },
            None => Slot::Unread { bounded },
        })
    }

    /// Where the code at `stub` goes, read as a straight line.
    fn read_stub(
        &mut self,
        image: usize,
        stub: Va,
        ioffset: u32,
        budget: &mut Budget,
    ) -> Result<Stub> {
        let mut steps = [Step::Other; MAX_STUB];
        let mut va = stub;
        for count in 1..=MAX_STUB {
            let ins = match self.decoders[image].decode(va, budget) {
                Ok(ins) => ins,
                Err(DecodeError::Budget(error)) => return Err(error),
                Err(_) => return Ok(Stub::Unknown),
            };
            steps[count - 1] = Step::of(&ins);
            va = Va(va.0 + u64::from(ins.len));
            match ins.flow {
                FlowControl::Next | FlowControl::Call | FlowControl::IndirectCall => {}
                _ => {
                    let known = Stub::of(&steps[..count], ioffset);
                    if let Stub::Method(code) | Stub::Elsewhere(code) = known {
                        let view = self.classes.set().images()[image].view();
                        budget.work(2 * section_work(view))?;
                        if !view.is_code_extent(code) {
                            return Ok(Stub::Unknown);
                        }
                    }
                    return Ok(known);
                }
            }
        }
        Ok(Stub::Unknown)
    }
}

/// Where the VMT of each class ends, by class.
fn vmt_ends(classes: &ClassWorld<'_, '_>, budget: &mut Budget) -> Result<Vec<Option<u32>>> {
    let mut ends = Vec::new();
    budget.allocate(&mut ends, classes.classes().len())?;
    for tables in classes.set().images() {
        let first = ends.len();
        for class in tables.classes().classes() {
            budget.work(1)?;
            let end = tables.vmt_end(class.vmt, budget)?;
            // An address of a PE32 has 32 bits.
            ends.push(end.map(|end| end.0 as u32));
        }
        forget_relocated(tables.view(), &mut ends[first..], budget)?;
    }
    forget_shorter(classes, &mut ends, budget)?;
    Ok(ends)
}

/// Forgets each end where the image relocates a dword. That dword is a slot,
/// and what gives the end there is a field of the class that points into its
/// table. The ends are in the order of the classes, which is theirs too.
fn forget_relocated(
    view: &PeView<'_>,
    ends: &mut [Option<u32>],
    budget: &mut Budget,
) -> Result<()> {
    // Each end is read twice, and each different one looked at once more.
    budget.work(3 * ends.len() as u64)?;
    let mut stops: Vec<(u64, bool)> = Vec::new();
    budget.allocate(&mut stops, ends.len())?;
    for end in ends.iter().flatten().map(|&end| u64::from(end)) {
        if stops.last().is_none_or(|&(last, _)| last != end) {
            stops.push((end, false));
        }
    }
    // Relocated dwords are neighbours, so one search serves all of those
    // between two ends.
    let mut between = 0..0;
    let search = search_work(stops.len());
    Relocations::scan_highlow(view, budget, |budget, patched| {
        budget.work(1)?;
        crate::look();
        let va = patched.va().0;
        if between.contains(&va) {
            return Ok(());
        }
        budget.work(search)?;
        match stops.binary_search_by(|&(end, _)| {
            crate::look();
            end.cmp(&va)
        }) {
            Ok(at) => stops[at].1 = true,
            Err(next) => {
                let first = next.checked_sub(1).map_or(0, |last| stops[last].0 + 1);
                between = first..stops.get(next).map_or(u64::MAX, |&(end, _)| end);
            }
        }
        Ok(())
    })?;
    let mut stop = 0;
    for end in ends {
        let Some(at) = end.map(u64::from) else {
            continue;
        };
        if stops[stop].0 != at {
            stop += 1;
        }
        if stops[stop].1 {
            *end = None;
        }
    }
    Ok(())
}

/// Forgets the end of each table shorter than that of a class above it. A
/// class has at least the slots of the one above, so a field of its own points
/// into the table. Only a parent of the same image counts, since another
/// version of a module can have more methods.
fn forget_shorter(
    classes: &ClassWorld<'_, '_>,
    ends: &mut [Option<u32>],
    budget: &mut Budget,
) -> Result<()> {
    // Bytes of the longest table from each class up.
    let mut longest = Vec::new();
    budget.work(2 * ends.len() as u64)?;
    budget.allocate(&mut longest, ends.len())?;
    longest.resize(ends.len(), 0);
    for &class in classes.in_order() {
        let above = match classes.parent(class) {
            Some(ClassLink::Known(parent)) if parent.program.is_empty() => {
                longest[parent.fact.index()]
            }
            _ => 0,
        };
        let start = classes.vmt(class).va.0 as u32;
        let end = &mut ends[class.index()];
        let length = end.map_or(0, |end| end - start);
        longest[class.index()] = length.max(above);
        *end = end.filter(|_| length >= above);
    }
    Ok(())
}

impl Facts {
    /// The code of `slot`, of a table of `class`, and whether the table has a
    /// known end. What the slot does not say opens the list.
    fn keep(&mut self, class: ClassId, slot: Slot) -> Option<(Va, bool)> {
        let (bounded, code) = match slot {
            Slot::Absent => {
                self.lacking += 1;
                self.first_lacking.get_or_insert(class);
                return None;
            }
            Slot::Code { va, bounded } => (bounded, Some(va)),
            Slot::Unread { bounded } => (bounded, None),
        };
        if !bounded {
            self.open = self.open.with(OpenCause::TableEndUnknown);
        } else if code.is_none() {
            self.open = self.open.with(OpenCause::UnreadSlot);
        }
        code.map(|va| (va, bounded))
    }
}

/// Where the code of an interface slot goes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Stub {
    /// To a method of the object, whose pointer it turns the one that it
    /// receives into.
    Method(Va),
    /// To the virtual method of the object at this offset of its VMT.
    Slot(i32),
    /// To code that receives another object, or this one without the
    /// adjustment.
    Elsewhere(Va),
    Unknown,
}

/// Where a stub finds the interface pointer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Place {
    Eax,
    /// `[esp+n]`, after the return address and, in a function that writes its
    /// result to an address, after that address.
    Stack(i32),
}

impl Place {
    fn is_receiver(self) -> bool {
        matches!(self, Place::Eax | Place::Stack(4 | 8))
    }
}

/// What an instruction does, as far as the forms of a stub go.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Step {
    /// Adds a constant to a place.
    Adjust(Place, i32),
    /// `mov eax, [esp+n]`
    LoadStack(i32),
    /// `mov eax, [eax+n]`
    LoadField(i32),
    PushEax,
    /// `xchg [esp], eax`
    SwapTop,
    /// `ret`, without arguments to drop.
    Return,
    /// `jmp [eax+n]`
    JumpField(i32),
    Jump(Va),
    Other,
}

impl Step {
    fn of(ins: &Instruction) -> Self {
        let mut operands = ins.operands().iter().map(|operand| operand.kind);
        let first = operands.next();
        let second = operands.next();
        let eax = Some(OperandKind::Register(Register::EAX));
        match (ins.mnemonic, first, second) {
            (
                Mnemonic::Add | Mnemonic::Sub,
                Some(to),
                Some(OperandKind::Immediate { value, .. }),
            ) => {
                let by = if ins.mnemonic == Mnemonic::Sub {
                    (value as i32).wrapping_neg()
                } else {
                    value as i32
                };
                match (first == eax, field(to)) {
                    (true, _) => Step::Adjust(Place::Eax, by),
                    (_, Some((Register::ESP, at))) => Step::Adjust(Place::Stack(at), by),
                    _ => Step::Other,
                }
            }
            (Mnemonic::Mov, _, Some(from)) if first == eax => match field(from) {
                Some((Register::ESP, at)) => Step::LoadStack(at),
                Some((Register::EAX, at)) => Step::LoadField(at),
                _ => Step::Other,
            },
            (Mnemonic::Push, _, None) if first == eax => Step::PushEax,
            (Mnemonic::Xchg, Some(one), Some(other)) => {
                let memory = if second == eax { one } else { other };
                if (first == eax || second == eax) && field(memory) == Some((Register::ESP, 0)) {
                    Step::SwapTop
                } else {
                    Step::Other
                }
            }
            (Mnemonic::Ret, ..) if ins.code == Code::Retnd => Step::Return,
            (
                Mnemonic::Jmp,
                Some(OperandKind::NearBranch {
                    target,
                    kind: BranchKind::Near32,
                }),
                _,
            ) => Step::Jump(Va(u64::from(target))),
            (Mnemonic::Jmp, Some(from), _) => match field(from) {
                Some((Register::EAX, at)) => Step::JumpField(at),
                _ => Step::Other,
            },
            _ => Step::Other,
        }
    }
}

impl Stub {
    /// The forms that the compilers write. `ioffset` is where the entry says
    /// that the object has the interface pointer. The files prove it only by
    /// the stub that takes it back, so one that does something else is told
    /// apart. Whatever comes before a direct jump, the target is known.
    fn of(steps: &[Step], ioffset: u32) -> Self {
        let back = (ioffset as i32).wrapping_neg();
        match *steps {
            [Step::Adjust(place, by), Step::Jump(method)] if by == back && place.is_receiver() => {
                Stub::Method(method)
            }
            [.., Step::Jump(code)] => Stub::Elsewhere(code),
            [
                Step::Adjust(Place::Eax, by),
                Step::PushEax,
                Step::LoadField(0),
                Step::LoadField(slot),
                Step::SwapTop,
                Step::Return,
            ] if by == back => Stub::Slot(slot),
            [
                Step::Adjust(place @ Place::Stack(at), by),
                Step::LoadStack(from),
                Step::LoadField(0),
                Step::JumpField(slot),
            ] if by == back && at == from && place.is_receiver() => Stub::Slot(slot),
            _ => Stub::Unknown,
        }
    }
}

/// `[base+n]` of 32 bits, without an index and in the segment of the data.
fn field(operand: OperandKind) -> Option<(Register, i32)> {
    match operand {
        OperandKind::Memory(memory)
            if memory.index == Register::None
                && memory.size.size() == 4
                && !matches!(memory.segment, Register::FS | Register::GS) =>
        {
            Some((memory.base, memory.displacement as i32))
        }
        _ => None,
    }
}
