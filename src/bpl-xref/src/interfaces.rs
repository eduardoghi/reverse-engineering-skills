//! The interface types of a set of images and the one that each entry of the
//! interface tables of their classes stands for.
//!
//! An interface is its type info in its image, as a class is its VMT. Two
//! type infos with one GUID are the same contract, because a program looks for
//! the entry of an object by it. An interface can have none, as most of those
//! of a modern program. For an entry of such an interface there is only the
//! type that compilers later than Delphi 2010 write after the entries.
//!
//! Each module that instantiates a generic interface can have a type info of
//! its own for it. Without a GUID nothing here ties one to the other, so who
//! asks about such an interface asks about each one of the same unit and name.

use std::cell::OnceCell;
use std::cmp::Ordering;

use crate::cfg::search_work;
use crate::classes::{ClassId, ClassWorld};
use crate::images::{CellTarget, External, ImageSet, ImageVa};
use crate::methods::bytes_at;
use crate::program::{ProgramSet, Supposing};
use crate::rtti::{InterfaceType, interface_table, interface_types, section_work};
use crate::sorting::{sort_by_key, sort_paying};
use crate::symbols::{ImportTarget, TableState};
use crate::{Budget, Error, PeView, Result, Va};

#[cfg(test)]
mod tests;

pub type Guid = [u8; 16];

/// The GUID of `IUnknown`, which is that of `IInterface` too. Every interface
/// descends from it.
pub const IUNKNOWN: Guid = [0, 0, 0, 0, 0, 0, 0, 0, 0xc0, 0, 0, 0, 0, 0, 0, 0x46];

/// The type info of the interface that all others descend from, which an
/// import names without the module that has it. A program has only one unit
/// `System`. Up to Delphi 5 the interface is `IUnknown`, whose symbol has no
/// unit because it is declared as the one of the headers of Windows.
const ROOTS: [&[u8]; 2] = [b"@$xp$17System@IInterface", b"@$xp$8IUnknown"];

/// Types that a line may go through before it is taken for a cycle. Lines of
/// real programs have a few.
const MAX_LINE: usize = 64;

/// One interface type of an [`InterfaceWorld`], which numbers them by image
/// and then by the address of the type info.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct InterfaceId(u32);

impl InterfaceId {
    fn index(self) -> usize {
        self.0 as usize
    }
}

/// How a caller names an interface.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum InterfaceKey {
    Type(InterfaceId),
    Guid(Guid),
}

/// What a cell that names an interface type leads to.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InterfaceLink {
    /// The cell is zero, as that of the parent of `IInterface`.
    None,
    Known(Supposing<InterfaceId>),
    /// The interface that all others descend from, in a module that the
    /// images do not have.
    Root,
    /// Any other import that the images do not resolve.
    External,
    /// The cell does not lead to an interface type.
    Invalid,
}

/// Whether an interface is the one asked about or descends from it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Standing {
    /// It does, if the program is as the ties between the two suppose.
    Yes(ProgramSet),
    No,
    /// Its type is not known, or its line leaves the images.
    Unknown,
}

#[derive(Clone, Copy)]
struct Interface<'a> {
    name: &'a [u8],
    image: u32,
    /// The address of the type info.
    info: u32,
    /// The cell that names the parent, `None` when the field for it cannot be
    /// read.
    parent_cell: Option<u32>,
    guid: Option<Guid>,
    /// Whether it is a `dispinterface`, which has the GUID of the interface
    /// that it stands for and not its line.
    dispatch: bool,
    parent: InterfaceLink,
}

/// An entry of the interface table of a class.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Entry {
    pub class: ClassId,
    guid: Option<Guid>,
    /// The type that the table names for it, when the images have it.
    named: Option<Supposing<InterfaceId>>,
    /// `None` when the class has no table for the interface, because a
    /// property gives the one of another object.
    pub methods: Option<Methods>,
}

/// The table of methods of an entry.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Methods {
    /// The position of the entry in `ClassEntry::interfaces`.
    pub at: u8,
    pub start: Va,
    pub end: Option<Va>,
    /// `InterfaceEntry::ioffset`, which only a stub that takes it back
    /// confirms.
    pub ioffset: u32,
}

impl Interface<'_> {
    /// The unit that declares it, a string after the GUID of its type info, in
    /// the image of `view`.
    fn unit<'a>(&self, view: &PeView<'a>) -> Option<&'a [u8]> {
        // The kind, the length of the name, the cell of the parent, the flags
        // and the GUID.
        let before = 2 + self.name.len() + 4 + 1 + 16;
        let info = bytes_at(view, self.info)?;
        let (&length, rest) = info.get(before..)?.split_first()?;
        rest.get(..usize::from(length))
    }
}

/// The interface types of the images of a set, by image and address, and the
/// entries of the classes, by class.
#[derive(Default)]
pub struct InterfaceWorld<'a> {
    /// The first type of each image.
    first: Vec<u32>,
    types: Vec<Interface<'a>>,
    /// The types that have a GUID, by it.
    by_guid: Vec<InterfaceId>,
    entries: Vec<Entry>,
    /// Whether the interface table of some class cannot be read.
    unread: bool,
}

/// The [`InterfaceWorld`] of a set and its types by name, each one read when
/// something first needs it.
#[derive(Default)]
pub(crate) struct Interfaces<'a> {
    world: OnceCell<InterfaceWorld<'a>>,
    names: OnceCell<Vec<Declared<'a>>>,
}

/// A unit and a name that the images declare an interface with.
#[derive(Clone, Copy)]
struct Declared<'a> {
    name: &'a [u8],
    unit: &'a [u8],
    /// The first of the types with both, `None` when they have more than one GUID
    /// or one has none, since nothing says that they are one interface.
    found: Option<InterfaceId>,
}

/// What the images have for the unit and the name of an interface.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Named {
    One(InterfaceId),
    None,
    /// Types that nothing says to be one interface.
    Several,
}

impl Declared<'_> {
    /// A decorated name has `@` for each dot of a unit, and the case that the
    /// source that uses the unit gave it.
    fn order(&self, name: &[u8], unit: &[u8]) -> Ordering {
        crate::look();
        let plain = |&byte: &u8| match byte {
            b'.' => b'@',
            _ => byte.to_ascii_lowercase(),
        };
        let units = || self.unit.iter().map(plain).cmp(unit.iter().map(plain));
        self.name.cmp(name).then_with(units)
    }

    /// The bytes that [`Declared::order`] looks at, at most.
    fn width(&self, other: &Self) -> u64 {
        (self.name.len().min(other.name.len()) + self.unit.len().min(other.unit.len())) as u64
    }
}

impl<'a> Interfaces<'a> {
    pub fn get(
        &self,
        classes: &ClassWorld<'_, 'a>,
        budget: &mut Budget,
    ) -> Result<&InterfaceWorld<'a>> {
        if let Some(world) = self.world.get() {
            return Ok(world);
        }
        let world = InterfaceWorld::build(classes, budget)?;
        Ok(self.world.get_or_init(|| world))
    }

    /// `None` when nothing needed it so far.
    pub fn read(&self) -> Option<&InterfaceWorld<'a>> {
        self.world.get()
    }

    /// The interface that `unit` declares as `name`, both as a decorated name
    /// has them.
    ///
    /// The first question sorts the `n` types, in `n * (log2(n) + 1)`
    /// comparisons at most, and each one is a binary search. So `q` questions
    /// take `(n + q) * log(n)` and never `n * q`.
    pub fn named(
        &self,
        classes: &ClassWorld<'_, 'a>,
        (unit, name): (&[u8], &[u8]),
        budget: &mut Budget,
    ) -> Result<Named> {
        let names = match self.names.get() {
            Some(names) => names,
            None => {
                let names = self.get(classes, budget)?.names(classes.set(), budget)?;
                self.names.get_or_init(|| names)
            }
        };
        budget.work(search_work(names.len()) * (1 + unit.len() + name.len()) as u64)?;
        let found = names.binary_search_by(|one| one.order(name, unit));
        Ok(match found.map(|at| names[at].found) {
            Ok(Some(found)) => Named::One(found),
            Ok(None) => Named::Several,
            Err(_) => Named::None,
        })
    }
}

impl<'a> InterfaceWorld<'a> {
    pub fn build(classes: &ClassWorld<'_, 'a>, budget: &mut Budget) -> Result<Self> {
        let set = classes.set();
        let mut world = Self {
            first: Vec::new(),
            types: Vec::new(),
            by_guid: Vec::new(),
            entries: Vec::new(),
            unread: false,
        };
        budget.work(set.images().len() as u64)?;
        budget.allocate(&mut world.first, set.images().len())?;
        for (image, tables) in set.images().iter().enumerate() {
            world.first.push(position(world.types.len())?);
            interface_types(tables.view(), budget, |budget, found: InterfaceType<'a>| {
                let kind = Interface {
                    name: found.name,
                    image: image as u32,
                    info: found.info.0 as u32,
                    parent_cell: tables.field(found.parent, budget)?,
                    guid: found.guid,
                    dispatch: found.dispatch,
                    parent: InterfaceLink::Invalid,
                };
                budget.push(&mut world.types, kind)
            })?;
        }
        position(world.types.len())?;
        for at in 0..world.types.len() {
            budget.work(1)?;
            let kind = world.types[at];
            if let Some(cell) = kind.parent_cell {
                let image = kind.image as usize;
                (world.types[at].parent, _) = world.follow(set, image, cell, budget)?;
            }
        }
        world.sort_guids(budget)?;
        world.read_entries(classes, budget)?;
        Ok(world)
    }

    /// Every interface type, by image and then by address.
    pub fn types(&self) -> impl ExactSizeIterator<Item = InterfaceId> + use<> {
        (0..self.types.len() as u32).map(InterfaceId)
    }

    /// Where the type info is.
    pub fn info(&self, interface: InterfaceId) -> ImageVa {
        let kind = &self.types[interface.index()];
        ImageVa {
            image: kind.image as usize,
            va: Va(u64::from(kind.info)),
        }
    }

    pub fn name(&self, interface: InterfaceId) -> &'a [u8] {
        self.types[interface.index()].name
    }

    pub fn guid(&self, interface: InterfaceId) -> Option<Guid> {
        self.types[interface.index()].guid
    }

    pub fn parent(&self, interface: InterfaceId) -> InterfaceLink {
        self.types[interface.index()].parent
    }

    /// The type whose type info is at `info`.
    pub fn find(&self, info: ImageVa, budget: &mut Budget) -> Result<Option<InterfaceId>> {
        let first = self.first[info.image] as usize;
        let last = self
            .first
            .get(info.image + 1)
            .map_or(self.types.len(), |&next| next as usize);
        let types = &self.types[first..last];
        budget.work(search_work(types.len()))?;
        Ok(types
            .binary_search_by_key(&info.va.0, |kind| {
                crate::look();
                u64::from(kind.info)
            })
            .ok()
            .map(|at| InterfaceId((first + at) as u32)))
    }

    /// Each unit and name of the types once, in the order of
    /// [`Declared::order`].
    fn names(&self, set: &ImageSet<'a>, budget: &mut Budget) -> Result<Vec<Declared<'a>>> {
        let mut names: Vec<Declared<'a>> = Vec::new();
        budget.allocate(&mut names, self.types.len())?;
        for one in self.types() {
            let kind = &self.types[one.index()];
            let view = set.images()[kind.image as usize].view();
            budget.work(section_work(view))?;
            if let Some(unit) = kind.unit(view) {
                names.push(Declared {
                    name: kind.name,
                    unit,
                    found: Some(one),
                });
            }
        }
        let less = |one: &Declared<'_>, other: &Declared<'_>| {
            one.order(other.name, other.unit) == Ordering::Less
        };
        sort_paying(&mut names, budget, Declared::width, less)?;
        for pair in names.windows(2) {
            budget.work(1 + pair[0].width(&pair[1]))?;
        }
        let guid = |one: &Declared<'_>| one.found.and_then(|one| self.guid(one));
        names.dedup_by(|next, first| {
            let same = first.order(next.name, next.unit) == Ordering::Equal;
            if same && (guid(first).is_none() || guid(first) != guid(next)) {
                first.found = None;
            }
            same
        });
        Ok(names)
    }

    pub(crate) fn entries(&self) -> &[Entry] {
        &self.entries
    }

    /// Whether some class may have entries that are not in the world.
    pub(crate) fn has_unread(&self) -> bool {
        self.unread
    }

    /// Writes to `standings` how each type stands to `wanted`.
    pub(crate) fn compare(
        &self,
        wanted: InterfaceKey,
        standings: &mut Vec<Standing>,
        budget: &mut Budget,
    ) -> Result<()> {
        standings.clear();
        budget.allocate(standings, self.types.len())?;
        budget.work(self.types.len() as u64)?;
        let guid = self.guid_of(wanted);
        for start in self.types() {
            let mut at = start;
            let mut program = ProgramSet::EMPTY;
            let mut standing = Standing::Unknown;
            for _ in 0..MAX_LINE {
                budget.work(1)?;
                crate::look();
                let kind = &self.types[at.index()];
                if wanted == InterfaceKey::Type(at) || (guid.is_some() && kind.guid == guid) {
                    standing = Standing::Yes(program);
                    break;
                }
                match kind.parent {
                    InterfaceLink::Known(parent) => {
                        program = program.union(parent.program);
                        at = parent.fact;
                    }
                    InterfaceLink::None | InterfaceLink::Root => {
                        standing = Standing::No;
                        break;
                    }
                    InterfaceLink::External | InterfaceLink::Invalid => break,
                }
            }
            standings.push(standing);
        }
        Ok(())
    }

    /// How the interface of `entry` stands to `wanted`, by the `standings` of
    /// the types.
    pub(crate) fn standing(
        &self,
        entry: &Entry,
        wanted: InterfaceKey,
        standings: &[Standing],
        budget: &mut Budget,
    ) -> Result<Standing> {
        budget.work(2 + search_work(self.by_guid.len()))?;
        let asked = self.guid_of(wanted);
        if asked == Some(IUNKNOWN) || (entry.guid.is_some() && entry.guid == asked) {
            return Ok(Standing::Yes(ProgramSet::EMPTY));
        }
        let Some(guid) = entry.guid else {
            // Only the table can say what the entry is.
            let Some(named) = entry.named else {
                return Ok(Standing::Unknown);
            };
            return Ok(match standings[named.fact.index()] {
                Standing::Yes(program) => Standing::Yes(program.union(named.program)),
                other => other,
            });
        };
        // Every type that declares the GUID is the interface of the entry, so
        // one that descends is enough, the one that supposes less first, and
        // all have to be known to say no. The root is known even when no
        // image has its type. A `dispinterface` has another line, so it counts
        // only without the interface itself, and then it does not say no.
        let mut found = (guid == IUNKNOWN).then_some(Standing::No);
        let mut line = found.is_some();
        let first = self.by_guid.partition_point(|&kind| {
            crate::look();
            self.guid(kind) < Some(guid)
        });
        for &kind in &self.by_guid[first..] {
            budget.work(1)?;
            crate::look();
            if self.guid(kind) != Some(guid) {
                break;
            }
            match (self.types[kind.index()].dispatch, line) {
                (true, true) => continue,
                (false, false) => (found, line) = (None, true),
                _ => {}
            }
            found = Some(match (found, standings[kind.index()]) {
                (Some(Standing::Yes(one)), Standing::Yes(other)) => {
                    Standing::Yes(if one.is_subset(other) { one } else { other })
                }
                (Some(yes @ Standing::Yes(_)), _) | (_, yes @ Standing::Yes(_)) => yes,
                (Some(Standing::Unknown), _) | (_, Standing::Unknown) => Standing::Unknown,
                _ => Standing::No,
            });
        }
        Ok(match found {
            Some(Standing::No) if !line => Standing::Unknown,
            _ => found.unwrap_or(Standing::Unknown),
        })
    }

    fn guid_of(&self, key: InterfaceKey) -> Option<Guid> {
        match key {
            InterfaceKey::Type(kind) => self.guid(kind),
            InterfaceKey::Guid(guid) => Some(guid),
        }
    }

    /// What the cell at `cell` leads to and whether it is by an import.
    fn follow(
        &self,
        set: &ImageSet<'_>,
        image: usize,
        cell: u32,
        budget: &mut Budget,
    ) -> Result<(InterfaceLink, bool)> {
        if cell == 0 {
            return Ok((InterfaceLink::None, false));
        }
        Ok(match set.follow(image, Va(u64::from(cell)), budget)? {
            CellTarget::Address(info) => {
                let link = match self.find(info.fact, budget)? {
                    Some(kind) => InterfaceLink::Known(Supposing {
                        fact: kind,
                        program: info.program,
                    }),
                    None => InterfaceLink::Invalid,
                };
                (link, !info.program.is_empty())
            }
            CellTarget::External(External {
                symbol: ImportTarget::Name { name, .. },
                ..
            }) => {
                budget.work(ROOTS.iter().map(|root| root.len() as u64).sum())?;
                let link = if ROOTS.contains(&name) {
                    InterfaceLink::Root
                } else {
                    InterfaceLink::External
                };
                (link, true)
            }
            CellTarget::External(_) => (InterfaceLink::External, true),
            CellTarget::Unreadable => (InterfaceLink::Invalid, false),
        })
    }

    fn sort_guids(&mut self, budget: &mut Budget) -> Result<()> {
        budget.work(2 * self.types.len() as u64)?;
        let count = self.types.iter().filter(|kind| kind.guid.is_some()).count();
        budget.allocate(&mut self.by_guid, count)?;
        for kind in self.types() {
            if self.guid(kind).is_some() {
                self.by_guid.push(kind);
            }
        }
        budget.sort(count)?;
        let types = &self.types;
        sort_by_key(&mut self.by_guid, budget, |&kind| {
            (types[kind.index()].guid, kind)
        })?;
        Ok(())
    }

    /// The entries of every class, with the type of each one when the dwords
    /// after the table name them. They do when each is the cell of an import
    /// or leads to an interface type of the image with the GUID of its entry.
    /// What another image has where an import leads is only of that entry, so
    /// one of another version leaves the others as they were.
    fn read_entries(&mut self, classes: &ClassWorld<'_, '_>, budget: &mut Budget) -> Result<()> {
        let set = classes.set();
        for class in classes.classes() {
            budget.work(1)?;
            match classes.entry(class).interface_status().state() {
                TableState::Absent => continue,
                TableState::Complete => {}
                TableState::Partial | TableState::Invalid => self.unread = true,
            }
            let ImageVa { image, va } = classes.vmt(class);
            let tables = &set.images()[image];
            let Some(table) = interface_table(tables.view(), tables.classes(), va, budget)? else {
                continue;
            };
            let first = self.entries.len();
            let mut agrees = true;
            let mut at = 0;
            for (entry, cell) in table.entries() {
                budget.work(2)?;
                let mut named = None;
                if agrees {
                    let (link, imported) = self.follow(set, image, cell, budget)?;
                    match link {
                        InterfaceLink::Known(kind) if self.guid(kind.fact) == entry.guid => {
                            named = Some(kind);
                        }
                        _ => agrees = imported,
                    }
                }
                let mut methods = None;
                if entry.vtable != Va(0) {
                    methods = Some(Methods {
                        at,
                        start: entry.vtable,
                        end: tables.method_table_end(&table, entry.vtable, budget)?,
                        ioffset: entry.ioffset,
                    });
                    at += 1;
                }
                let entry = Entry {
                    class,
                    guid: entry.guid,
                    named,
                    methods,
                };
                budget.push(&mut self.entries, entry)?;
            }
            if !agrees {
                for entry in &mut self.entries[first..] {
                    entry.named = None;
                }
            }
        }
        Ok(())
    }
}

fn position(count: usize) -> Result<u32> {
    u32::try_from(count).map_err(|_| Error::Limit("interface count"))
}
