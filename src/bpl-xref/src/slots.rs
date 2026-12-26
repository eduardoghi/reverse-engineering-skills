//! The code that a call through a table of methods can reach.
//!
//! `call [reg+offset]` takes its target from a VMT, that of an object or of a
//! class reference. A [`SlotReader`] lists what the slot at that offset leads
//! to in each table that the call can read, by what is known of the receiver,
//! and says why the list may lack some ([`Bound`]).
//!
//! A slot of a VMT holds the method. Those of `TObject` are at negative
//! offsets, between the pointer to the parent and the VMT.

use crate::cfg::search_work;
use crate::classes::{ClassId, ClassWorld, OpenCause, OpenSet};
use crate::images::{CellTarget, External, ImageVa};
use crate::locate::Exhaustion;
use crate::program::ProgramSet;
use crate::sites::parent_exhaustion;
use crate::symbols::{ImportTarget, Relocations};
use crate::{Budget, PeView, Result, Va};

#[cfg(test)]
mod tests;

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
}

/// One table that the call can read and what its slot leads to.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SlotTarget {
    /// The method, in the image of `class`. In a package it is often a jump
    /// through an import ([`crate::images::ImageSet::import_jump`]).
    pub code: Va,
    /// The class of the table.
    pub class: ClassId,
    /// Whether the slot is known to be in the table, because it is before the
    /// VMT or a known structure follows the table. The slot of a target that
    /// is not may be past the end, and what it holds no method of the class.
    pub bounded: bool,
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
/// question. They come by class.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SlotAnswer<'r> {
    pub targets: &'r [SlotTarget],
    pub bound: Bound,
    /// What the ties of the classes read to the one asked about suppose.
    pub program: ProgramSet,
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
    /// Where the VMT of each class ends, when a known structure says it.
    ends: Vec<Option<u32>>,
    /// The buffer of the last answer, whose memory is charged only when it
    /// grows.
    targets: Vec<SlotTarget>,
}

/// A table of methods in an image.
#[derive(Clone, Copy)]
struct Table {
    image: usize,
    /// Where the slot at offset 0 is.
    start: Va,
    end: Option<Va>,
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
}

impl<'w, 's, 'a> SlotReader<'w, 's, 'a> {
    pub fn new(classes: &'w ClassWorld<'s, 'a>, budget: &mut Budget) -> Result<Self> {
        let ends = vmt_ends(classes, budget)?;
        Ok(Self {
            classes,
            ends,
            targets: Vec::new(),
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
            Receiver::Exactly(class) => self.list_vmts(&[class], offset, facts, budget),
            Receiver::Below(class) => self.list_below(class, offset, facts, budget),
            Receiver::BelowImport(base) => {
                facts.open = classes.open().with(OpenCause::ClassNotGiven);
                for (class, parent) in classes.external() {
                    budget.work(base.compare_work())?;
                    if base.same_symbol(parent) {
                        self.list_below(*class, offset, facts, budget)?;
                    }
                }
                Ok(())
            }
            Receiver::AnyClass => {
                facts.open = classes.unseen().with(OpenCause::OtherModules);
                for class in classes.classes() {
                    self.list_vmts(&[class], offset, facts, budget)?;
                }
                Ok(())
            }
        }
    }

    /// Adds what the VMT of `class` and of each one below it has at `offset`.
    fn list_below(
        &mut self,
        class: ClassId,
        offset: i32,
        facts: &mut Facts,
        budget: &mut Budget,
    ) -> Result<()> {
        let below = self.classes.descendants(class);
        facts.open = facts.open.union(below.open);
        facts.program = facts.program.union(below.program);
        self.list_vmts(below.classes, offset, facts, budget)
    }

    /// Adds what the VMT of each of `classes` has at `offset`.
    fn list_vmts(
        &mut self,
        classes: &[ClassId],
        offset: i32,
        facts: &mut Facts,
        budget: &mut Budget,
    ) -> Result<()> {
        for &class in classes {
            budget.work(1)?;
            let slot = self.vmt_slot(class, offset, budget)?;
            if let Some((code, bounded)) = facts.keep(slot) {
                let target = SlotTarget {
                    code,
                    class,
                    bounded,
                };
                budget.push(&mut self.targets, target)?;
            }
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
    Relocations::scan_highlow(view, budget, |budget, rva| {
        budget.work(1)?;
        crate::look();
        let va = view.image_base().0 + u64::from(rva.0);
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

impl Facts {
    /// The code of `slot` and whether its table has a known end. What the
    /// slot does not say opens the list.
    fn keep(&mut self, slot: Slot) -> Option<(Va, bool)> {
        let (bounded, code) = match slot {
            Slot::Absent => return None,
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
