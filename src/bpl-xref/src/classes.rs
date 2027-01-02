//! The classes of a set of images and how they descend from one another.
//!
//! A class is its VMT in its image. Its name is only text, since two units
//! can have a class of the same name, so a [`ClassWorld`] ties a class to its
//! parent by the cell of its VMT that names it, and an imported parent by
//! module and symbol ([`crate::images`]).
//!
//! A parent found by an import supposes that the image given for its module
//! is the one that will be loaded. Each answer has that supposition
//! ([`Supposing`]) and none is dropped on the way.
//!
//! A list of the classes below another says why it may lack some
//! ([`OpenSet`]). A class of another module names its parent by an import, so
//! only a class below an exported one can be out of the images. A list
//! without a reason to be open is complete, under what it supposes and as
//! long as every class of the images has the shape of a VMT in one of the two
//! layouts, with its bytes in the file. The dwords of that shape, the cell that
//! the field for the parent leads to and each exported dword that has a VMT
//! are each whole in the headers or in one section. No answer repeats that
//! last condition.

use std::fmt;

use crate::cfg::search_work;
use crate::images::{CellTarget, External, ImageSet, ImageVa};
use crate::program::{ProgramSet, Supposing, Supposition};
use crate::rtti::{read_u32_at, section_work};
use crate::symbols::TableState;
use crate::{Budget, ClassEntry, Error, Result, Va};

#[cfg(test)]
mod tests;

/// One class of a [`ClassWorld`]. The world numbers its classes by image and
/// then by VMT, so the number stands for that pair and only in that world.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ClassId(u32);

impl ClassId {
    pub(crate) fn index(self) -> usize {
        self.0 as usize
    }
}

/// The only class without a parent. The language gives any other one that
/// declares none this parent.
const ROOT: &[u8] = b"TObject";

/// The class that a class cell names. A VMT has a cell for its parent, a
/// published field one for its class, and code one for each class it uses.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ClassLink<'a> {
    Known(Supposing<ClassId>),
    /// An import that the images do not resolve.
    External(External<'a>),
    /// The cell cannot be read or names no class of the images, or it closes
    /// a cycle of parents, with what the way there supposes. A class with
    /// no cell for its parent has this one too, unless it is `TObject`.
    Invalid(ProgramSet),
}

/// Why a list drawn from the images may lack items.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OpenCause {
    /// Another module can import a class of the list and descend from it.
    Exported,
    /// A class of the images has a parent cell that names no class, or none
    /// and is not `TObject`, so it may descend from any.
    InvalidLine,
    /// An image may have classes that were not found, since its relocations
    /// are damaged, its file is cut or something in it has the shape of a
    /// class that [`crate::ClassIndex`] does not take, as one whose name is
    /// not in ASCII, and names a known class as its parent.
    UnseenClasses,
    /// The class asked about is in a module that was not given, which may have
    /// others below it.
    ClassNotGiven,
    /// Any other module can have a class or a table of the kind asked about.
    OtherModules,
    /// No structure of its own class ends a table, so the slot may be past its
    /// end.
    TableEndUnknown,
    /// A slot does not hold the address of code, or an import may fill it.
    UnreadSlot,
    /// A class has an entry of an interface that may be the one asked about,
    /// but the images do not have the type of the interface or its line.
    UnknownInterface,
    /// A class gives an interface of the kind asked about by a property and
    /// has no table of methods for it. The call reads that of the object that
    /// the property gives.
    MethodTableMissing,
    /// The table with the interfaces of a class cannot be read.
    UnreadInterfaces,
    /// The list has only VMTs, and what is asked about may be the table of an
    /// interface.
    InterfaceTables,
}

impl OpenCause {
    pub const ALL: [OpenCause; 11] = [
        OpenCause::Exported,
        OpenCause::InvalidLine,
        OpenCause::UnseenClasses,
        OpenCause::ClassNotGiven,
        OpenCause::OtherModules,
        OpenCause::TableEndUnknown,
        OpenCause::UnreadSlot,
        OpenCause::UnknownInterface,
        OpenCause::MethodTableMissing,
        OpenCause::UnreadInterfaces,
        OpenCause::InterfaceTables,
    ];

    const fn bit(self) -> u16 {
        1 << self as u8
    }

    pub fn as_str(self) -> &'static str {
        match self {
            OpenCause::Exported => "exported",
            OpenCause::InvalidLine => "invalid-line",
            OpenCause::UnseenClasses => "unseen-classes",
            OpenCause::ClassNotGiven => "class-not-given",
            OpenCause::OtherModules => "other-modules",
            OpenCause::TableEndUnknown => "table-end-unknown",
            OpenCause::UnreadSlot => "unread-slot",
            OpenCause::UnknownInterface => "unknown-interface",
            OpenCause::MethodTableMissing => "method-table-missing",
            OpenCause::UnreadInterfaces => "unread-interfaces",
            OpenCause::InterfaceTables => "interface-tables",
        }
    }
}

/// The reasons why a list may lack items. Without any, the list is complete
/// under what it supposes and the condition on the shape of the classes in the
/// documentation of this module.
#[derive(Clone, Copy, Default, Eq, PartialEq)]
pub struct OpenSet(u16);

impl OpenSet {
    pub const CLOSED: OpenSet = OpenSet(0);

    pub const fn with(self, cause: OpenCause) -> Self {
        OpenSet(self.0 | cause.bit())
    }

    pub const fn union(self, other: OpenSet) -> Self {
        OpenSet(self.0 | other.0)
    }

    pub const fn contains(self, cause: OpenCause) -> bool {
        self.0 & cause.bit() != 0
    }

    pub const fn is_closed(self) -> bool {
        self.0 == 0
    }

    pub fn iter(self) -> impl Iterator<Item = OpenCause> {
        OpenCause::ALL
            .into_iter()
            .filter(move |&cause| self.contains(cause))
    }
}

impl fmt::Debug for OpenSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}

/// The classes known to descend from one.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Descendants<'w> {
    /// That class and those below it, each before the ones below it.
    pub classes: &'w [ClassId],
    /// What the ties of these classes suppose.
    pub program: ProgramSet,
    /// Why there may be more of them.
    pub open: OpenSet,
}

impl<'w> Descendants<'w> {
    /// Every class that descends from the first one, `None` when some may be
    /// missing or the list supposes more than `allowed`. The condition on the
    /// shape of the classes in the documentation of this module holds here
    /// too.
    pub fn complete_under(&self, allowed: ProgramSet) -> Option<&'w [ClassId]> {
        (self.open.is_closed() && self.program.is_subset(allowed)).then_some(self.classes)
    }
}

/// The parent of a class, with the parents outside the images apart.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Link {
    /// The class has no parent, as `TObject`.
    Root,
    Known(ClassId),
    /// A position in `ClassWorld::external`.
    External(u32),
    Invalid,
}

#[derive(Clone, Copy)]
struct Node {
    link: Link,
    /// What the link supposes.
    program: ProgramSet,
    image: u32,
    /// The last known class up the line of this one.
    top: ClassId,
    /// How many links from this class up to `top` suppose the images given.
    given: u32,
    /// Where the class is in `ClassWorld::order`, followed by those below it.
    place: u32,
    /// How many classes `order` has from there, this one included.
    count: u32,
    /// Whether another module can name this class or one below it.
    exported: bool,
    /// What the links below this class suppose.
    below: ProgramSet,
}

/// The only supposition that a link between two classes makes, which is what
/// `Node::given` counts. Another one would need its own count, or an answer
/// would drop it.
const LINKS: ProgramSet = ProgramSet::of(Supposition::GivenModules);

/// What a way with `given` links that suppose the images given supposes.
fn supposed(given: u32) -> ProgramSet {
    if given == 0 { ProgramSet::EMPTY } else { LINKS }
}

/// The classes of the images of a set, by image and VMT.
pub struct ClassWorld<'s, 'a> {
    set: &'s ImageSet<'a>,
    /// The first class of each image.
    first: Vec<u32>,
    nodes: Vec<Node>,
    /// Every class before the ones below it, so that the classes below one
    /// follow it.
    order: Vec<ClassId>,
    external: Vec<(ClassId, External<'a>)>,
    /// The reasons that open the list of any class.
    open: OpenSet,
}

impl<'s, 'a> ClassWorld<'s, 'a> {
    pub fn build(set: &'s ImageSet<'a>, budget: &mut Budget) -> Result<Self> {
        let mut world = Self {
            set,
            first: Vec::new(),
            nodes: Vec::new(),
            order: Vec::new(),
            external: Vec::new(),
            open: OpenSet::CLOSED,
        };
        budget.work(set.images().len() as u64)?;
        budget.allocate(&mut world.first, set.images().len())?;
        let mut total = 0usize;
        for tables in set.images() {
            let first = u32::try_from(total).map_err(|_| Error::Limit("class count"))?;
            world.first.push(first);
            total += tables.classes().classes().len();
            if !tables.classes().is_complete() {
                world.open = world.open.with(OpenCause::UnseenClasses);
            }
        }
        u32::try_from(total).map_err(|_| Error::Limit("class count"))?;
        budget.allocate(&mut world.nodes, total)?;
        for (image, tables) in set.images().iter().enumerate() {
            for class in tables.classes().classes() {
                let id = ClassId(world.nodes.len() as u32);
                let (link, program) = world.read_parent(image, id, class, budget)?;
                let node = Node {
                    link,
                    program,
                    image: image as u32,
                    top: id,
                    given: 0,
                    place: 0,
                    count: 1,
                    exported: world.is_exported(image, class.vmt, budget)?,
                    below: ProgramSet::EMPTY,
                };
                world.nodes.push(node);
            }
            world.mark_exported_cells(image, budget)?;
        }
        if !world.open.contains(OpenCause::UnseenClasses) && world.has_unseen(budget)? {
            world.open = world.open.with(OpenCause::UnseenClasses);
        }
        world.cut_cycles(budget)?;
        world.arrange(budget)?;
        Ok(world)
    }

    pub fn set(&self) -> &'s ImageSet<'a> {
        self.set
    }

    /// Every class, by image and then by VMT.
    pub fn classes(&self) -> impl ExactSizeIterator<Item = ClassId> + use<> {
        (0..self.nodes.len() as u32).map(ClassId)
    }

    /// Every class, each one before the ones below it.
    pub(crate) fn in_order(&self) -> &[ClassId] {
        &self.order
    }

    pub fn vmt(&self, class: ClassId) -> ImageVa {
        ImageVa {
            image: self.nodes[class.index()].image as usize,
            va: self.entry(class).vmt,
        }
    }

    pub fn entry(&self, class: ClassId) -> &'s ClassEntry {
        let image = self.nodes[class.index()].image as usize;
        let at = class.0 - self.first[image];
        &self.set.images()[image].classes().classes()[at as usize]
    }

    /// The class whose VMT is at `vmt`.
    pub fn find(&self, vmt: ImageVa, budget: &mut Budget) -> Result<Option<ClassId>> {
        let classes = self.set.images()[vmt.image].classes();
        budget.work(search_work(classes.classes().len()))?;
        Ok(classes
            .position(vmt.va)
            .map(|at| ClassId(self.first[vmt.image] + at as u32)))
    }

    /// The class that the cell at `cell` names.
    pub fn follow(&self, cell: ImageVa, budget: &mut Budget) -> Result<ClassLink<'a>> {
        Ok(match self.set.follow(cell.image, cell.va, budget)? {
            CellTarget::Address(vmt) => match self.find(vmt.fact, budget)? {
                Some(class) => ClassLink::Known(Supposing {
                    fact: class,
                    program: vmt.program,
                }),
                None => ClassLink::Invalid(vmt.program),
            },
            CellTarget::External(external) => ClassLink::External(external),
            CellTarget::Unreadable => ClassLink::Invalid(ProgramSet::EMPTY),
        })
    }

    /// The parent of `class`, `None` for `TObject`.
    pub fn parent(&self, class: ClassId) -> Option<ClassLink<'a>> {
        let node = &self.nodes[class.index()];
        Some(match node.link {
            Link::Root => return None,
            Link::Known(parent) => ClassLink::Known(Supposing {
                fact: parent,
                program: node.program,
            }),
            Link::External(at) => ClassLink::External(self.external[at as usize].1),
            Link::Invalid => ClassLink::Invalid(node.program),
        })
    }

    /// The parent of `class` when its own image has it, which no other image
    /// changes. A cycle that goes through another one cuts the links here.
    pub(crate) fn own_parent(
        &self,
        class: ClassId,
        budget: &mut Budget,
    ) -> Result<Option<ClassId>> {
        budget.work(1)?;
        let node = &self.nodes[class.index()];
        let link = match node.link {
            Link::Known(parent) => (parent, node.program),
            Link::Invalid if !node.program.is_empty() => {
                let ImageVa { image, va } = self.vmt(class);
                let offset = self.set.images()[image].classes().parent_offset();
                let Some(field) = va.0.checked_add_signed(i64::from(offset)) else {
                    return Ok(None);
                };
                let field = ImageVa {
                    image,
                    va: Va(field),
                };
                match self.follow_parent(field, budget)? {
                    Some(ClassLink::Known(parent)) => (parent.fact, parent.program),
                    _ => return Ok(None),
                }
            }
            _ => return Ok(None),
        };
        Ok(link.1.is_empty().then_some(link.0))
    }

    /// The classes whose parent is an import that the images do not resolve,
    /// in order. The line of each class below them leaves the images there.
    pub fn external(&self) -> &[(ClassId, External<'a>)] {
        &self.external
    }

    /// The reasons that open the list of the classes below any class.
    pub(crate) fn open(&self) -> OpenSet {
        self.open
    }

    /// The reason that opens a list of every class of the images, if any. How
    /// they descend from one another does not matter to it.
    pub(crate) fn unseen(&self) -> OpenSet {
        if self.open.contains(OpenCause::UnseenClasses) {
            OpenSet::CLOSED.with(OpenCause::UnseenClasses)
        } else {
            OpenSet::CLOSED
        }
    }

    /// The last known class up the line of `class`, itself when its parent is
    /// not known. The parent of that class says how the line ends. It is the
    /// last one of these images, and one more image can take the line further.
    pub fn top(&self, class: ClassId) -> Supposing<ClassId> {
        let node = &self.nodes[class.index()];
        Supposing {
            fact: node.top,
            program: supposed(node.given),
        }
    }

    /// Whether `class` is `base` or descends from it, `None` when its line
    /// ends before the answer. A denial supposes what the whole line does.
    pub fn descends(&self, class: ClassId, base: ClassId) -> Option<Supposing<bool>> {
        let node = &self.nodes[class.index()];
        let base = &self.nodes[base.index()];
        if (base.place..base.place + base.count).contains(&node.place) {
            return Some(Supposing {
                fact: true,
                program: supposed(node.given - base.given),
            });
        }
        (self.nodes[node.top.index()].link == Link::Root).then(|| Supposing {
            fact: false,
            program: supposed(node.given),
        })
    }

    /// The classes known to descend from `class`, itself first. The list is
    /// borrowed from the world, so it costs nothing to get and its consumer
    /// charges what it does with each class.
    pub fn descendants(&self, class: ClassId) -> Descendants<'_> {
        let node = &self.nodes[class.index()];
        let first = node.place as usize;
        Descendants {
            classes: &self.order[first..first + node.count as usize],
            program: node.below,
            open: if node.exported {
                self.open.with(OpenCause::Exported)
            } else {
                self.open
            },
        }
    }

    /// Whether an image may have a class that is not in the world and is below
    /// one that is. Any can be in the bytes that a cut file lost. One without
    /// a parent is below none, and one whose parent is an import can only be
    /// below an exported class. Without a parent among the known classes it
    /// cannot be told from other data, which has the shape of a class in any
    /// large image.
    fn has_unseen(&self, budget: &mut Budget) -> Result<bool> {
        let mut found = false;
        for (image, tables) in self.set.images().iter().enumerate() {
            budget.work(tables.view().sections().len() as u64)?;
            if tables.view().is_cut() {
                return Ok(true);
            }
            tables
                .classes()
                .visit_unseen(tables.view(), budget, |budget, va| {
                    if !found {
                        found = matches!(
                            self.follow_parent(ImageVa { image, va }, budget)?,
                            Some(ClassLink::Known(_))
                        );
                    }
                    Ok(())
                })?;
            if found {
                break;
            }
        }
        Ok(found)
    }

    /// Whether another module can name the class at `vmt`, by an export of
    /// its VMT or of the cell before it that points there. A damaged table
    /// may have lost one.
    fn is_exported(&self, image: usize, vmt: Va, budget: &mut Budget) -> Result<bool> {
        let tables = &self.set.images()[image];
        let exports = tables.exports();
        // Both addresses and the last look, besides the search.
        budget.work(search_work(exports.address_records()) + 3)?;
        let own = vmt
            .0
            .checked_add_signed(i64::from(tables.classes().self_offset()));
        let first = own.and_then(|own| tables.view().va_to_rva(Va(own)));
        let last = tables.view().va_to_rva(vmt);
        Ok(match exports.status().state() {
            TableState::Absent => false,
            TableState::Complete => first
                .zip(last)
                .is_none_or(|(first, last)| exports.exports_in(first, last)),
            TableState::Partial | TableState::Invalid => true,
        })
    }

    /// Marks each class of `image` whose VMT is in a dword that the image
    /// exports. Another module can have the address of that dword in the
    /// field of a VMT for its parent.
    fn mark_exported_cells(&mut self, image: usize, budget: &mut Budget) -> Result<()> {
        let tables = &self.set.images()[image];
        let (view, classes) = (tables.view(), tables.classes());
        // The section of the dword and the class that it names.
        let search = section_work(view) + search_work(classes.classes().len());
        for rva in tables.exports().addresses() {
            budget.work(search)?;
            let cell = Va(view.image_base().0 + u64::from(rva.0));
            let Some(vmt) = read_u32_at(view, cell, budget)? else {
                continue;
            };
            if let Some(at) = classes.position(Va(u64::from(vmt))) {
                self.nodes[self.first[image] as usize + at].exported = true;
            }
        }
        Ok(())
    }

    /// What the field of a VMT for its parent leads to, `None` when it is
    /// zero. The field holds the address of the cell that names the parent. An
    /// import can fill either of them.
    fn follow_parent(&self, field: ImageVa, budget: &mut Budget) -> Result<Option<ClassLink<'a>>> {
        let cell = match self.set.follow(field.image, field.va, budget)? {
            CellTarget::Address(cell) => cell,
            CellTarget::External(external) => {
                return Ok(Some(ClassLink::Invalid(external.why.program())));
            }
            CellTarget::Unreadable => return Ok(Some(ClassLink::Invalid(ProgramSet::EMPTY))),
        };
        if cell.fact.va == Va(0) {
            return Ok(None);
        }
        Ok(Some(match self.follow(cell.fact, budget)? {
            ClassLink::Known(parent) => ClassLink::Known(Supposing {
                fact: parent.fact,
                program: parent.program.union(cell.program),
            }),
            // The import of a cell in another image would lose what the way to
            // it supposes.
            ClassLink::External(external) if cell.program.is_empty() => {
                ClassLink::External(external)
            }
            ClassLink::External(external) => {
                ClassLink::Invalid(cell.program.union(external.why.program()))
            }
            ClassLink::Invalid(program) => ClassLink::Invalid(cell.program.union(program)),
        }))
    }

    fn read_parent(
        &mut self,
        image: usize,
        class: ClassId,
        entry: &ClassEntry,
        budget: &mut Budget,
    ) -> Result<(Link, ProgramSet)> {
        let offset = self.set.images()[image].classes().parent_offset();
        let field = entry.vmt.0.checked_add_signed(i64::from(offset));
        let Some(va) = field.map(Va) else {
            return Ok((Link::Invalid, ProgramSet::EMPTY));
        };
        let link = match self.follow_parent(ImageVa { image, va }, budget)? {
            None => {
                budget.work(ROOT.len() as u64)?;
                if entry.name == ROOT {
                    Link::Root
                } else {
                    Link::Invalid
                }
            }
            Some(ClassLink::Known(parent)) => {
                return Ok((Link::Known(parent.fact), parent.program));
            }
            Some(ClassLink::External(external)) => {
                let at = self.external.len() as u32;
                budget.push(&mut self.external, (class, external))?;
                Link::External(at)
            }
            Some(ClassLink::Invalid(program)) => return Ok((Link::Invalid, program)),
        };
        Ok((link, ProgramSet::EMPTY))
    }

    /// Makes invalid each link of a cycle of parents. No class is above
    /// itself, so none of them can be right, and the links left form trees.
    /// Each one cut supposes what every link of its cycle does.
    fn cut_cycles(&mut self, budget: &mut Budget) -> Result<()> {
        const UNSEEN: u32 = u32::MAX;
        let count = self.nodes.len();
        // Each class is reached for the first time once, ends one walk and
        // has at most one link in a cycle, read and then cut.
        budget.work(4 * count as u64)?;
        let mut walks = Vec::new();
        budget.allocate(&mut walks, count)?;
        walks.resize(count, UNSEEN);
        for walk in 0..count {
            let mut at = walk;
            while walks[at] == UNSEEN {
                crate::look();
                walks[at] = walk as u32;
                match self.nodes[at].link {
                    Link::Known(parent) => at = parent.index(),
                    _ => break,
                }
            }
            crate::look();
            if walks[at] != walk as u32 {
                continue;
            }
            // The walk came back to a class of its own, unless `at` has no
            // known parent.
            let mut program = ProgramSet::EMPTY;
            let mut member = at;
            while let Link::Known(parent) = self.nodes[member].link {
                crate::look();
                program = program.union(self.nodes[member].program);
                member = parent.index();
                if member == at {
                    break;
                }
            }
            while let Link::Known(parent) = self.nodes[at].link {
                crate::look();
                self.nodes[at].link = Link::Invalid;
                self.nodes[at].program = program;
                at = parent.index();
            }
        }
        Ok(())
    }

    /// Orders the classes so that the ones below each follow it, and takes to
    /// each class what the ones below it say.
    fn arrange(&mut self, budget: &mut Budget) -> Result<()> {
        const NONE: u32 = u32::MAX;
        let count = self.nodes.len();
        // Each class is tied to its parent, looked at as a root, placed and
        // added to its parent, each once.
        budget.work(4 * count as u64)?;
        let mut last_below = Vec::new();
        let mut before = Vec::new();
        let mut pending = Vec::new();
        budget.allocate(&mut last_below, count)?;
        budget.allocate(&mut before, count)?;
        budget.allocate(&mut pending, count)?;
        budget.allocate(&mut self.order, count)?;
        last_below.resize(count, NONE);
        before.resize(count, NONE);
        for (at, node) in self.nodes.iter().enumerate() {
            crate::look();
            match node.link {
                Link::Known(parent) => {
                    before[at] = last_below[parent.index()];
                    last_below[parent.index()] = at as u32;
                }
                Link::Invalid => self.open = self.open.with(OpenCause::InvalidLine),
                Link::Root | Link::External(_) => {}
            }
        }
        for root in 0..count {
            crate::look();
            if let Link::Known(_) = self.nodes[root].link {
                continue;
            }
            pending.push(root as u32);
            while let Some(at) = pending.pop() {
                crate::look();
                let node = self.nodes[at as usize];
                // The parent was placed before, so its count is known.
                let given = match node.link {
                    Link::Known(parent) => {
                        debug_assert!(node.program.is_subset(LINKS), "a supposition is dropped");
                        let above = self.nodes[parent.index()].given;
                        above + u32::from(!node.program.is_empty())
                    }
                    _ => 0,
                };
                let node = &mut self.nodes[at as usize];
                node.given = given;
                node.top = ClassId(root as u32);
                node.place = self.order.len() as u32;
                self.order.push(ClassId(at));
                // The last one first, so that the first one is placed next.
                let mut below = last_below[at as usize];
                while below != NONE {
                    pending.push(below);
                    below = before[below as usize];
                }
            }
        }
        for at in (0..count).rev() {
            crate::look();
            let node = self.nodes[self.order[at].index()];
            if let Link::Known(parent) = node.link {
                let parent = &mut self.nodes[parent.index()];
                parent.count += node.count;
                // The image of the parent exports what the import names, so
                // the link alone says that the parent is exported.
                parent.exported |=
                    node.exported || node.program.contains(Supposition::GivenModules);
                parent.below = parent.below.union(node.below).union(node.program);
            }
        }
        Ok(())
    }
}
