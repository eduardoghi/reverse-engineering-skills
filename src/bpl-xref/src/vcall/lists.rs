//! What the tables of the images have at the offset of each call.
//!
//! A list depends only on what is known of the table and on the offset, so the
//! calls that agree on both share one. The lists are read in the order of
//! those two, whatever the order of the calls. Those of a class come before
//! those of every class, so a quota that ends there takes the answers that say
//! the least first.

use std::cell::OnceCell;
use std::ops::Range;

use super::trace::{Facts, Form, Trace, Typing};
use super::{Assumptions, quota, write};
use crate::cfg::{RelocationIndex, search_work};
use crate::classes::{ClassId, ClassWorld, OpenCause, OpenSet};
use crate::dataflow::DEFINITIONS;
use crate::images::{External, ImageSet, ImageTables, ImageVa, ModuleLink, Unresolved};
use crate::interfaces::{InterfaceId, InterfaceKey, InterfaceWorld, Interfaces};
use crate::locate::Exhaustion;
use crate::program::ProgramSet;
use crate::rtti::interface_cells;
use crate::rtti::section_work;
use crate::slots::{Bound, Path, Receiver, SlotReader, SlotTarget, is_interface_slot};
use crate::sorting::{sort_by_key, sort_paying};
use crate::symbols::{ExportTarget, ImportTarget};
use crate::types::{ClassSymbol, SymbolId, Symbols};
use crate::{Budget, ClassEntry, Error, PeView, Rva, Va};

/// The routine of the RTL that the slot of an abstract method leads to.
const ABSTRACT_ERROR: &[u8] = b"@System@@AbstractError$qqrv";
/// Rows that a call of known VMTs may have, one for each.
const KNOWN_ROWS: usize = DEFINITIONS;

/// The tables that a call may read, in the order of the lists.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Tables {
    Vmt(ClassId),
    /// The VMT of the class or of one below it.
    Below(ClassId),
    /// The VMT of a class of a module that was not given, or of one below it.
    BelowImport(SymbolId),
    /// Only that of the class, which no image has.
    Import(SymbolId),
    /// The VMT of any class.
    AnyVmt,
    /// The method table of the interface or of one below it.
    Interface(InterfaceId),
    /// The VMT of any class or the method table of any interface.
    Any,
}

impl Tables {
    /// Whether they are those of a class and not of all.
    pub fn is_known(self) -> bool {
        !matches!(self, Tables::Any | Tables::AnyVmt)
    }

    /// What a row for `target` supposes to be of these tables.
    fn supposed(self, world: &ClassWorld<'_, '_>, target: &SlotTarget) -> ProgramSet {
        let below = |of| {
            world
                .descends(target.class, of)
                .map_or(ProgramSet::EMPTY, |line| line.program)
        };
        let line = match (target.path, self) {
            // Only the row of a class below the one with the interface needs
            // the line between the two.
            (Path::Virtual { of, .. }, _) => below(of),
            (_, Tables::Below(class)) => below(class),
            // The class below the import is the top one of the line.
            (_, Tables::BelowImport(_)) => world.top(target.class).program,
            _ => ProgramSet::EMPTY,
        };
        line.union(target.program)
    }
}

/// A table and what its slot leads to.
#[derive(Clone, Copy, Debug)]
pub(super) struct Row<'s, 'a> {
    pub target: SlotTarget,
    /// Where the VMT of the class is.
    pub vmt: ImageVa,
    pub class: &'s [u8],
    /// The name that the image of the code exports it by.
    pub name: Option<&'a [u8]>,
    /// The import that the code only jumps through.
    pub import: Option<(&'a [u8], ImportTarget<'a>)>,
}

impl Row<'_, '_> {
    /// Whether a name says that this is what the RTL puts in the slot of an
    /// abstract method, which raises an error.
    pub fn is_abstract(&self) -> bool {
        self.name == Some(ABSTRACT_ERROR)
            || matches!(self.import, Some((_, ImportTarget::Name { name, .. }))
                if name == ABSTRACT_ERROR)
    }
}

#[derive(Clone, Debug)]
pub(super) struct List {
    pub tables: Tables,
    pub offset: i32,
    rows: Range<usize>,
    /// The classes of the rows.
    pub classes: usize,
    pub open: OpenSet,
    /// What some of the rows suppose.
    pub program: ProgramSet,
    /// What the rows left out suppose, which the caller refused.
    pub refused: ProgramSet,
    /// Tables that end before the slot or start after it.
    pub lacking: usize,
    /// The class of the first of them.
    pub first_lacking: Option<ClassId>,
    /// Classes with an entry that may be of the interface or not.
    pub untied: u32,
    /// Whether the rows are of those classes.
    pub only_untied: bool,
    /// Whether some address on the way to a row, from the class to the slot and
    /// from there to an import, is wrong when its image is loaded somewhere else.
    /// It is not looked for when any table counts.
    pub moves: bool,
}

/// The relocations of each image, read when a slot of it is asked about.
pub(super) struct Moves(Vec<OnceCell<RelocationIndex>>);

impl Moves {
    pub fn new(set: &ImageSet<'_>) -> Self {
        let cells = set.images().iter().map(|_| OnceCell::new());
        // One for each file of a command line.
        Self(cells.collect())
    }

    /// Those of `view`, the image at `image`.
    fn of(
        &self,
        view: &PeView<'_>,
        image: usize,
        budget: &mut Budget,
    ) -> Result<&RelocationIndex, Error> {
        let cell = &self.0[image];
        if let Some(index) = cell.get() {
            return Ok(index);
        }
        budget.reserve(RelocationIndex::reserve_bound(view))?;
        let index = RelocationIndex::build(view, budget)?;
        Ok(cell.get_or_init(|| index))
    }
}

pub(super) struct Lists<'s, 'a> {
    world: &'s ClassWorld<'s, 'a>,
    /// The classes of the modules that were not given, `None` when a quota
    /// ended before any call had one.
    imports: Option<&'s Symbols<'a>>,
    interfaces: &'s Interfaces<'a>,
    lists: Vec<List>,
    rows: Vec<Row<'s, 'a>>,
    /// The quota that left the rest unread.
    stop: Option<Exhaustion>,
    /// The first site whose own text is not paid for. It starts at the first
    /// of all and goes on only as each one is paid for, so a quota that ends
    /// before that leaves every site unpaid.
    unwritten: usize,
    /// The name that each image gives itself, of the images that the quota
    /// got to.
    modules: Vec<Option<&'a [u8]>>,
    /// The place of each of those names among all, one for the equal ones.
    ranks: Vec<u32>,
    /// Modules that the images import Delphi code from and that were not
    /// given, by name.
    pub missing: Vec<&'a [u8]>,
    /// The bytes paid for.
    #[cfg(test)]
    pub paid: u64,
}

impl List {
    /// Whether the table of the call is of no image when the list has none. Its
    /// class is of a module that was not given, or a class of one implements
    /// its interface. No module has a slot at some offsets.
    pub fn is_outside(&self) -> bool {
        match self.tables {
            Tables::Interface(_) => is_interface_slot(self.offset),
            _ => self.open.contains(OpenCause::ClassNotGiven),
        }
    }
}

impl<'s, 'a> Lists<'s, 'a> {
    /// The class of a module that was not given.
    pub fn import(&self, class: SymbolId) -> Option<ClassSymbol<'a>> {
        self.imports.map(|imports| imports.get(class))
    }

    /// The name of an interface and the image that has its type info.
    pub fn interface(&self, interface: InterfaceId) -> Option<(&'a [u8], usize)> {
        let interfaces = self.interfaces.read()?;
        Some((interfaces.name(interface), interfaces.info(interface).image))
    }

    pub fn class(&self, class: ClassId) -> &'s ClassEntry {
        self.world.entry(class)
    }

    /// Where the VMT of `class` is.
    pub fn table(&self, class: ClassId) -> ImageVa {
        self.world.vmt(class)
    }

    /// The class of a module that was not given that `tables` are of or below.
    pub fn outside(&self, tables: Tables) -> Option<ClassSymbol<'a>> {
        match tables {
            Tables::BelowImport(class) | Tables::Import(class) => self.import(class),
            _ => None,
        }
    }

    /// Whether no file is `module`, which one of them imports. It costs
    /// [`Self::search_work`].
    pub fn lacks_module(&self, module: &[u8]) -> bool {
        let module = lower(module).inspect(|_| crate::look());
        let found = |other: &&[u8]| lower(other).cmp(module.clone());
        self.missing.binary_search_by(found).is_ok()
    }

    /// The bytes of `module` that [`Self::lacks_module`] may read.
    pub fn search_work(&self, module: &[u8]) -> u64 {
        search_work(self.missing.len()) * module.len() as u64
    }

    /// The rows of all the lists.
    #[cfg(test)]
    pub fn written(&self) -> usize {
        self.rows.len()
    }

    /// The images whose names the quota got to.
    #[cfg(test)]
    pub fn named_modules(&self) -> usize {
        self.modules.len()
    }

    pub fn rows(&self, list: &List) -> &[Row<'s, 'a>] {
        &self.rows[list.rows.clone()]
    }

    /// The name that the image at `image` gives itself, if it gives one and the
    /// quota got to it.
    pub fn module(&self, image: usize) -> Option<&'a [u8]> {
        self.modules.get(image).copied().flatten()
    }

    /// Where the name of the image at `image` comes among those of all, the
    /// same for the equal ones. An image without a name comes first.
    pub fn rank(&self, image: usize) -> u32 {
        self.ranks.get(image).copied().unwrap_or_default()
    }

    /// Whether `row`, of a list of a call whose tables come after those of
    /// `list`, is in that one too. The classes below an import are those of no
    /// other one, so only a class of the images can repeat them.
    pub fn repeats(&self, list: &List, row: &Row<'_, '_>) -> bool {
        match list.tables {
            Tables::Vmt(class) => row.target.class == class,
            Tables::Below(class) => {
                let line = self.world.descends(row.target.class, class);
                // The list left out what the caller refuses.
                line.is_some_and(|line| line.fact && line.program.is_subset(list.program))
            }
            _ => false,
        }
    }

    /// The quota that left some of the lists unread.
    pub fn stop(&self) -> Option<Exhaustion> {
        self.stop
    }

    /// Whether the text of the site at `at` is not paid for, so that only a
    /// line that says it may be written.
    pub fn is_unpaid(&self, at: usize) -> bool {
        at >= self.unwritten
    }

    /// The lists of the site at `at`, which `facts` describes, or the quota
    /// that left it without them.
    pub fn of<'t>(
        &'t self,
        traced: &'t Trace,
        at: usize,
        facts: &'t Facts,
    ) -> Result<impl Iterator<Item = &'t List> + Clone, Exhaustion> {
        if let Some(stop) = facts.stopped {
            return Err(stop);
        }
        let find = move |(tables, offset)| {
            let key = |list: &List| (list.tables, list.offset);
            let at = self.lists.binary_search_by_key(&(tables, offset), key);
            at.ok().and_then(|at| self.lists.get(at))
        };
        match self.stop {
            Some(stop)
                if self.is_unpaid(at) || keys(traced, facts).any(|key| find(key).is_none()) =>
            {
                Err(stop)
            }
            _ => Ok(keys(traced, facts).filter_map(find)),
        }
    }
}

/// The lists that `facts` needs, each one once. All the alternatives of a call
/// that reads a table have one form, so without a type the form says which
/// tables. The tables of each known class have a list of their own.
fn keys<'t>(
    traced: &'t Trace,
    facts: &'t Facts,
) -> impl Iterator<Item = (Tables, i32)> + Clone + 't {
    let any = match (facts.form, facts.typing) {
        (Form::Object, Typing::Unknown) => Some(Tables::Any),
        (Form::ClassReference, Typing::Unknown) => Some(Tables::AnyVmt),
        _ => None,
    };
    let known = traced.alternatives(facts);
    let known = known.iter().enumerate().filter_map(|(at, one)| {
        let before = known[..at].iter().any(|other| other.tables == one.tables);
        one.tables.filter(|_| !before)
    });
    any.into_iter()
        .chain(known)
        .map(|tables| (tables, facts.offset))
}

/// Reads the lists that the sites of `traced` need. `sites` has the position
/// there of every site asked, repeated as they were and in ascending order.
/// Once a quota runs out, what is left has it as its end.
#[allow(clippy::too_many_arguments)]
pub(super) fn read<'s, 'a>(
    world: &'s ClassWorld<'s, 'a>,
    imports: Option<&'s Symbols<'a>>,
    interfaces: &'s Interfaces<'a>,
    traced: &Trace,
    sites: &[usize],
    accepted: Assumptions,
    moves: &Moves,
    budget: &mut Budget,
) -> Result<Lists<'s, 'a>, Error> {
    let mut lists = Lists::unread(world, imports, interfaces, None);
    if let Err(error) = lists.fill(world, traced, sites, accepted, moves, budget) {
        lists.stop = Some(quota(error)?);
    }
    Ok(lists)
}

impl<'s, 'a> Lists<'s, 'a> {
    /// Those of a run whose quota `stop` ended before any was read or paid for.
    pub(super) fn unread(
        world: &'s ClassWorld<'s, 'a>,
        imports: Option<&'s Symbols<'a>>,
        interfaces: &'s Interfaces<'a>,
        stop: Option<Exhaustion>,
    ) -> Self {
        Self {
            world,
            imports,
            interfaces,
            lists: Vec::new(),
            rows: Vec::new(),
            stop,
            unwritten: 0,
            modules: Vec::new(),
            ranks: Vec::new(),
            missing: Vec::new(),
            #[cfg(test)]
            paid: 0,
        }
    }

    /// Pays for writing `bytes` as many times as `copies`.
    fn pay(&mut self, bytes: u64, copies: usize, budget: &mut Budget) -> Result<(), Error> {
        let bytes = bytes.saturating_mul(copies as u64);
        budget.work(bytes)?;
        #[cfg(test)]
        {
            self.paid += bytes;
        }
        Ok(())
    }

    /// Pays for all that is written of each site but its rows, by the byte and
    /// as many times as the site was asked. All the copies have one answer, so
    /// that no output has two for one site.
    fn pay_for_texts(
        &mut self,
        traced: &Trace,
        sites: &[usize],
        budget: &mut Budget,
    ) -> Result<(), Error> {
        let modules = write::module_bytes(self, budget)?;
        for copies in sites.chunk_by(|one, next| one == next) {
            let at = copies[0];
            // Measured as it is written once paid for.
            self.unwritten = at + 1;
            let paid = write::site_bytes(traced, self, at, budget).and_then(|own| {
                let facts = traced.sites[at].1.facts.as_ref();
                let lists = facts.is_ok_and(|facts| facts.form.reads_table());
                let bytes = own + if lists { modules } else { 0 };
                self.pay(bytes, copies.len(), budget)
            });
            if let Err(error) = paid {
                self.unwritten = at;
                return Err(error);
            }
        }
        Ok(())
    }

    fn fill(
        &mut self,
        world: &'s ClassWorld<'s, 'a>,
        traced: &Trace,
        sites: &[usize],
        accepted: Assumptions,
        moves: &Moves,
        budget: &mut Budget,
    ) -> Result<(), Error> {
        self.name_modules(world, budget)?;
        budget.reserve(write::sorting_memory(KNOWN_ROWS))?;
        self.pay_for_texts(traced, sites, budget)?;
        // A site looks for each of its lists up to five times once a quota
        // left others unread, twice to be counted and three times to be
        // written. A list has one entry for each time that its rows are written.
        let mut wanted: Vec<(Tables, i32)> = Vec::new();
        // Most lists that the text of a site puts together.
        let mut joined = 1;
        for &at in sites {
            let facts = traced.sites[at].1.facts.iter();
            let first = wanted.len();
            for key in facts.flat_map(|facts| keys(traced, facts)) {
                budget.work(1)?;
                budget.push(&mut wanted, key)?;
            }
            joined = joined.max(wanted.len() - first);
        }
        budget.sort(wanted.len())?;
        let looks = 5 * wanted.len() as u64;
        budget.work(looks * search_work(wanted.len()))?;
        sort_by_key(&mut wanted, budget, |&item| item)?;
        let Some(&(last, _)) = wanted.last() else {
            return Ok(());
        };
        let distinct = wanted.chunk_by(|one, next| one == next).count();
        budget.allocate(&mut self.lists, distinct)?;
        let none = InterfaceWorld::default();
        let interfaces = match last {
            Tables::Interface(_) | Tables::Any => self.interfaces.get(world, budget)?,
            _ => &none,
        };
        let mut reader = SlotReader::new(world, interfaces, budget)?;
        let mut names = Names::build(world, budget)?;
        let mut widest = KNOWN_ROWS;
        for wanted in wanted.chunk_by(|one, next| one == next) {
            let (tables, offset) = wanted[0];
            let start = self.rows.len();
            let mut list = List {
                tables,
                offset,
                rows: start..start,
                classes: 0,
                open: OpenSet::CLOSED,
                program: ProgramSet::EMPTY,
                refused: ProgramSet::EMPTY,
                lacking: 0,
                first_lacking: None,
                untied: 0,
                only_untied: false,
                moves: false,
            };
            if tables == Tables::AnyVmt {
                // The register may hold the table of an interface all the same.
                list.open = list.open.with(OpenCause::InterfaceTables);
            }
            if let Tables::Import(_) = tables {
                list.open = list.open.with(OpenCause::ClassNotGiven);
            }
            for receiver in self.receivers(tables).into_iter().flatten() {
                if let Receiver::Untied(_) = receiver {
                    // Without a row that the caller accepts, any of them counts.
                    list.only_untied = list.untied > 0 && self.rows.len() == start;
                    if !list.only_untied {
                        continue;
                    }
                }
                let answer = reader.targets(receiver, offset, budget)?;
                match answer.bound {
                    Bound::Closed => {}
                    Bound::Open(causes) => list.open = list.open.union(causes),
                    Bound::Refused(cause) => {
                        self.rows.truncate(start);
                        self.stop = Some(cause);
                        return Ok(());
                    }
                }
                list.lacking += answer.lacking;
                list.first_lacking = list.first_lacking.or(answer.first_lacking);
                list.untied = list.untied.max(answer.untied);
                for &target in answer.targets {
                    let program = tables.supposed(world, &target);
                    if program.is_subset(accepted.program) {
                        list.program = list.program.union(program);
                    } else {
                        list.refused = list.refused.union(program);
                        continue;
                    }
                    let row = names.row(world, target, budget)?;
                    budget.push(&mut self.rows, row)?;
                }
            }
            self.put_in_order(start, budget)?;
            list.rows.end = self.rows.len();
            list.moves = tables.is_known() && self.moves(&list, moves, budget)?;
            // The text sorts the rows of one site at a time.
            let rows = &self.rows[start..];
            let most = match tables {
                Tables::Any | Tables::AnyVmt => rows.len(),
                _ => rows.len().saturating_mul(joined),
            };
            if most > widest {
                // The memory of a sort does not add up by parts.
                budget.reserve(write::sorting_memory(most) - write::sorting_memory(widest))?;
                widest = most;
            }
            // Paid before the list is ready, so that every row has its price
            // whatever ends the reading of the next ones.
            let (price, classes) = write::list_price(self, &list, most, budget)?;
            list.classes = classes;
            self.pay(price, wanted.len(), budget)?;
            self.lists.push(list);
        }
        Ok(())
    }

    /// Whether an address on the way to the target of some row of `list` does not
    /// follow its image.
    fn moves(&self, list: &List, moves: &Moves, budget: &mut Budget) -> Result<bool, Error> {
        let set = self.world.set();
        let is_exact = matches!(list.tables, Tables::Vmt(_));
        for row in self.rows(list) {
            budget.work(1)?;
            let class = row.target.class;
            // The table of an interface of `of`, and the slot of the VMT.
            let (of, entry, slot) = match row.target.path {
                Path::Vmt => (class, None, Some(list.offset)),
                Path::Virtual { of, entry, slot } => (of, Some(entry), Some(slot)),
                Path::Interface { entry } | Path::Unadjusted { entry } | Path::Stub { entry } => {
                    (class, Some(entry), None)
                }
            };
            let table = entry.map(|entry| ImageVa {
                image: self.table(of).image,
                va: self.class(of).interfaces()[usize::from(entry)].vtable,
            });
            let cells = match entry {
                Some(entry) => {
                    let ImageVa { image, va } = self.table(of);
                    let tables = &set.images()[image];
                    let (view, index) = (tables.view(), tables.classes());
                    let cells = interface_cells(view, index, va, entry.into(), budget)?;
                    cells.map(|cells| cells.map(|va| ImageVa { image, va }))
                }
                None => None,
            };
            let [field, entry] = cells.map_or([None; 2], |cells| cells.map(Some));
            // What a package has for the method of another one jumps through an
            // address too.
            let image = self.table(class).image;
            let code = ImageVa {
                image,
                va: row.target.code,
            };
            let jump = set.import_cell(code, budget)?.map(|_| (code, 2));
            let slots = [
                field.map(|field| (field, 0)),
                entry.map(|entry| (entry, 0)),
                table.map(|table| (table, list.offset)),
                slot.map(|slot| (row.vmt, slot)),
                jump,
            ];
            for (table, offset) in slots.into_iter().flatten() {
                let at = ImageVa {
                    va: Va(table.va.0.wrapping_add_signed(offset.into())),
                    ..table
                };
                let view = set.images()[at.image].view();
                let index = moves.of(view, at.image, budget)?;
                // An image without a table does not say which slot moves, and only an
                // exact class needs its headers to say that it stays.
                if index.required() == Some(false) && !is_exact {
                    continue;
                }
                budget.work(search_work(index.len()))?;
                let rva = view.va_to_rva(at.va);
                if !rva.is_some_and(|rva| index.follows_image(rva.0)) {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    fn receivers(&self, tables: Tables) -> [Option<Receiver<'a>>; 2] {
        let one = match tables {
            Tables::Any => return [Some(Receiver::AnyClass), Some(Receiver::AnyInterface)],
            Tables::AnyVmt => Receiver::AnyClass,
            Tables::Vmt(class) => Receiver::Exactly(class),
            Tables::Below(class) => Receiver::Below(class),
            Tables::BelowImport(class) => {
                let class = self.import(class).map(|class| {
                    Receiver::BelowImport(External {
                        module: class.module,
                        symbol: ImportTarget::Name {
                            hint: 0,
                            name: class.symbol,
                        },
                        why: Unresolved::ModuleMissing,
                    })
                });
                return [class, None];
            }
            Tables::Import(_) => return [None, None],
            Tables::Interface(kind) => {
                let key = InterfaceKey::Type(kind);
                return [Some(Receiver::Interface(key)), Some(Receiver::Untied(key))];
            }
        };
        [Some(one), None]
    }

    /// Orders the rows from `start` on as the Python reference does, by
    /// address, module, class and table, and drops the repeated ones.
    fn put_in_order(&mut self, start: usize, budget: &mut Budget) -> Result<(), Error> {
        let ranks = &self.ranks;
        let place = |row: &Row<'_, '_>| {
            let rank = ranks.get(row.vmt.image).copied().unwrap_or_default();
            (row.target.code, rank)
        };
        // Only the rows of one address and module compare the names of their
        // classes.
        let width = |a: &Row<'_, '_>, b: &Row<'_, '_>| match place(a) == place(b) {
            true => a.class.len().min(b.class.len()) as u64,
            false => 0,
        };
        let rest = |row: &Row<'_, '_>| (path_order(row.target.path), row.vmt);
        sort_paying(&mut self.rows[start..], budget, width, |a, b| {
            let names = || a.class.cmp(b.class).then_with(|| rest(a).cmp(&rest(b)));
            place(a).cmp(&place(b)).then_with(names).is_lt()
        })?;
        budget.work((self.rows.len() - start) as u64)?;
        let mut kept = start;
        for at in start..self.rows.len() {
            let row = self.rows[at];
            let same = kept > start && {
                let last = &self.rows[kept - 1];
                last.target.code == row.target.code
                    && last.vmt == row.vmt
                    && path_order(last.target.path) == path_order(row.target.path)
            };
            if same {
                self.rows[kept - 1].target.bounded &= row.target.bounded;
            } else {
                self.rows[kept] = row;
                kept += 1;
            }
        }
        self.rows.truncate(kept);
        Ok(())
    }

    /// Compares the names of the images once, so that the rows compare a number
    /// for them.
    fn rank_modules(&mut self, budget: &mut Budget) -> Result<(), Error> {
        let modules = &self.modules;
        let shared = |a: &u32, b: &u32| {
            let length = |at: &u32| modules[*at as usize].map_or(0, <[u8]>::len);
            length(a).min(length(b)) as u64
        };
        let mut order: Vec<u32> = Vec::new();
        budget.allocate(&mut order, modules.len())?;
        order.extend(0..modules.len() as u32);
        sort_paying(&mut order, budget, shared, |&a, &b| {
            modules[a as usize] < modules[b as usize]
        })?;
        budget.allocate(&mut self.ranks, modules.len())?;
        self.ranks.resize(modules.len(), 0);
        let mut rank = 0;
        for (at, &image) in order.iter().enumerate() {
            if let Some(before) = at.checked_sub(1).map(|at| order[at]) {
                budget.work(1 + shared(&before, &image))?;
                rank += u32::from(modules[before as usize] != modules[image as usize]);
            }
            self.ranks[image as usize] = rank;
        }
        Ok(())
    }

    fn name_modules(
        &mut self,
        world: &'s ClassWorld<'s, 'a>,
        budget: &mut Budget,
    ) -> Result<(), Error> {
        let images = world.set().images();
        budget.allocate(&mut self.modules, images.len())?;
        for tables in images {
            self.modules.push(tables.exports().module);
            let modules = tables.imports().modules().len();
            let mut delphi: Vec<bool> = Vec::new();
            budget.allocate(&mut delphi, modules)?;
            delphi.resize(modules, false);
            budget.work(tables.imports().slot_records() as u64 + modules as u64)?;
            for (_, import) in tables.imports().entries() {
                // The mangled names of Delphi and C++Builder start so.
                if matches!(import.target, ImportTarget::Name { name, .. } if name.starts_with(b"@"))
                {
                    delphi[import.module_index()] = true;
                }
            }
            for ((name, link), delphi) in tables.modules().zip(delphi) {
                if delphi && link == ModuleLink::Missing {
                    budget.push(&mut self.missing, name)?;
                }
            }
        }
        self.rank_modules(budget)?;
        let shared = |a: &&'a [u8], b: &&'a [u8]| a.len().min(b.len()) as u64;
        sort_paying(&mut self.missing, budget, shared, |a, b| {
            lower(a).lt(lower(b))
        })?;
        // Each one is compared with the one before it.
        let names = self.missing.iter().map(|name| 1 + name.len() as u64);
        budget.work(names.sum())?;
        self.missing.dedup_by(|a, b| a.eq_ignore_ascii_case(b));
        Ok(())
    }
}

fn lower(name: &[u8]) -> impl Iterator<Item = u8> + Clone {
    name.iter().map(u8::to_ascii_lowercase)
}

/// Where a path comes among those that lead to one address from one class.
/// The entry of the interface is not shown, so it does not tell rows apart.
fn path_order(path: Path) -> (u8, Option<(ClassId, i32)>) {
    match path {
        Path::Vmt => (0, None),
        Path::Interface { .. } => (1, None),
        Path::Virtual { of, slot, .. } => (2, Some((of, slot))),
        Path::Unadjusted { .. } => (3, None),
        Path::Stub { .. } => (4, None),
    }
}

/// The names that the images give to code.
struct Names {
    /// For each image, the exported addresses in order, each with the
    /// position of its first name.
    exports: Vec<Vec<(Rva, u32)>>,
}

impl Names {
    fn build(world: &ClassWorld<'_, '_>, budget: &mut Budget) -> Result<Self, Error> {
        let images = world.set().images();
        let mut exports = Vec::new();
        budget.allocate(&mut exports, images.len())?;
        for tables in images {
            let table = tables.exports();
            let names = table.names();
            let mut held: Vec<(Rva, u32)> = Vec::new();
            budget.allocate(&mut held, names.len())?;
            budget.work(names.len() as u64 * (1 + table.ordinal_work()))?;
            budget.sort(names.len())?;
            for (at, name) in names.iter().enumerate() {
                if let Some(ExportTarget::Address(rva)) = table.by_ordinal(name.ordinal) {
                    held.push((rva, at as u32));
                }
            }
            sort_by_key(&mut held, budget, |&item| item)?;
            held.dedup_by_key(|&mut (rva, _)| rva);
            exports.push(held);
        }
        Ok(Self { exports })
    }

    fn row<'s, 'a>(
        &mut self,
        world: &ClassWorld<'s, 'a>,
        target: SlotTarget,
        budget: &mut Budget,
    ) -> Result<Row<'s, 'a>, Error> {
        let vmt = world.vmt(target.class);
        let tables = &world.set().images()[vmt.image];
        let held = &self.exports[vmt.image];
        budget.work(search_work(held.len()) + 1)?;
        let name = tables.view().va_to_rva(target.code).and_then(|rva| {
            let at = held.binary_search_by_key(&rva, |&(rva, _)| rva).ok()?;
            Some(tables.exports().names()[held[at].1 as usize].name)
        });
        Ok(Row {
            target,
            vmt,
            class: &world.entry(target.class).name,
            name,
            import: jump(tables, target.code, budget)?,
        })
    }
}

/// The import that fills the cell of `jmp [cell]`, when the code at `code` is
/// one, as the stubs that a package has for the functions of the others.
fn jump<'a>(
    tables: &ImageTables<'a>,
    code: Va,
    budget: &mut Budget,
) -> Result<Option<(&'a [u8], ImportTarget<'a>)>, Error> {
    let imports = tables.imports();
    budget.work(section_work(tables.view()) + 4 * search_work(imports.slot_records()) + 1)?;
    let raw = match tables
        .view()
        .va_to_rva(code)
        .map(|rva| tables.view().read(rva, 6, budget))
    {
        Some(Ok(raw)) => raw,
        Some(Err(error @ Error::Limit(_))) => return Err(error),
        _ => return Ok(None),
    };
    let &[0xff, 0x25, a, b, c, d] = raw else {
        return Ok(None);
    };
    let cell = Va(u64::from(u32::from_le_bytes([a, b, c, d])));
    let slot = tables.view().va_to_rva(cell);
    Ok(slot
        .and_then(|slot| imports.by_slot(slot))
        .map(|(module, import)| (module, import.target)))
}
