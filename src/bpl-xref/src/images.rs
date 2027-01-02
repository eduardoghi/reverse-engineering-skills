//! The images of one analysis, the one asked about and those given with it.
//!
//! An [`ImageSet`] holds the tables that tie the images to one another, the
//! imports, the exports and the classes of each, all charged to one
//! [`Budget`]. It builds no code index and no flow. An image given twice
//! counts once, and an image is a position in the set, in the order given.
//!
//! An import names a module by the name of its file, which is looked up among
//! the names that the images give themselves in their export directories,
//! without ASCII case. An import that leads to no address of the set says why
//! ([`Unresolved`]), so a missing module is never taken for a missing symbol.
//! What an import leads to supposes that the image given is the one that will
//! be loaded, and the answer carries that supposition
//! ([`Supposition::GivenModules`]). An image that lacks a symbol that another
//! one imports from it cannot be loaded with that one, so the files deny the
//! supposition and the set leaves such an image out ([`Mismatch`]).

use crate::cfg::search_work;
use crate::program::{ProgramSet, Supposing, Supposition};
use crate::rtti::{InterfaceTable, read_u32_at, same_region, section_work};
use crate::symbols::{
    ExportTable, ExportTarget, Forwarder, Import, ImportSlot, ImportTable, ImportTarget, TableState,
};
use crate::{Budget, ClassIndex, Error, PeKind, PeView, Result, Rva, Va};

/// The tables of one image of a set.
pub struct ImageTables<'a> {
    view: &'a PeView<'a>,
    imports: ImportTable<'a>,
    exports: ExportTable<'a>,
    classes: ClassIndex,
    /// One for each of `imports.modules()`.
    links: Vec<ModuleLink>,
}

/// The image of a set that has the name of a module.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ModuleLink {
    /// No image given has it.
    Missing,
    /// The position of the only one.
    Given(usize),
    /// More than one image has it.
    Ambiguous,
}

/// An address of one image of a set.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ImageVa {
    /// The position of the image in the set.
    pub image: usize,
    pub va: Va,
}

/// Why an import leads to no address of the set.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Unresolved<'a> {
    ModuleMissing,
    ModuleAmbiguous,
    /// The complete export table of the module has no address for the symbol.
    /// An image without an entry for it is not in the set ([`Mismatch`]), so
    /// the entry is empty or the image imports from itself.
    NotExported,
    /// The module exports the name more than once and not always at the same
    /// address.
    SymbolAmbiguous,
    /// The module takes the symbol from another one, which is not followed.
    Forwarded(Forwarder<'a>),
    /// The export table of the module is damaged where the symbol should be.
    Unreadable,
}

impl Unresolved<'_> {
    /// What the reason supposes. One read from the image of the module holds
    /// only if that is the image that will be loaded.
    pub fn program(&self) -> ProgramSet {
        match self {
            Unresolved::ModuleMissing | Unresolved::ModuleAmbiguous => ProgramSet::EMPTY,
            Unresolved::NotExported
            | Unresolved::SymbolAmbiguous
            | Unresolved::Forwarded(_)
            | Unresolved::Unreadable => ProgramSet::of(Supposition::GivenModules),
        }
    }
}

/// An import that leads to no address of the set.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct External<'a> {
    pub module: &'a [u8],
    pub symbol: ImportTarget<'a>,
    pub why: Unresolved<'a>,
}

impl External<'_> {
    /// Whether both name one symbol of one module. The loader gives them one
    /// address, whatever the images say of it.
    pub fn same_symbol(&self, other: &External<'_>) -> bool {
        self.module.eq_ignore_ascii_case(other.module)
            && match (self.symbol, other.symbol) {
                (ImportTarget::Name { name, .. }, ImportTarget::Name { name: other, .. }) => {
                    name == other
                }
                (ImportTarget::Ordinal(one), ImportTarget::Ordinal(other)) => one == other,
                _ => false,
            }
    }

    /// Work of comparing it with another one, by its own bytes.
    pub(crate) fn compare_work(&self) -> u64 {
        let symbol = match self.symbol {
            ImportTarget::Name { name, .. } => name.len(),
            ImportTarget::Ordinal(_) => 0,
        };
        (self.module.len() + symbol) as u64 + 2
    }
}

/// What a cell of an image holds once the images are loaded.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CellTarget<'a> {
    /// What the file has in the cell, or the address of the import that fills
    /// it, which supposes that the image given for its module is the right
    /// one.
    Address(Supposing<ImageVa>),
    External(External<'a>),
    /// The cell has no file bytes, an import fills only a part of it or more
    /// than one does, or the import table is damaged and may have lost the one
    /// that fills it.
    Unreadable,
}

/// Two of the images given that Windows does not load together, since `importer`
/// imports from `module` symbols that its complete export table lacks. Both are
/// positions in the images given.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Mismatch<'a> {
    pub module: usize,
    pub importer: usize,
    /// The imports that lead to nothing.
    pub lacking: u32,
    pub first: ImportTarget<'a>,
    /// The one of the two that this does not leave out, if any.
    pub kept: Option<usize>,
}

/// What tells the one of a mismatch that is wrong, the surest first.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Wrong {
    /// The other one, since one of them is the first image.
    NotFirst,
    /// The one that the imports of the first image do not lead to.
    Outside,
    /// Nothing.
    Either,
}

/// The images of one analysis.
pub struct ImageSet<'a> {
    images: Vec<ImageTables<'a>>,
    mismatches: Vec<Mismatch<'a>>,
}

impl<'a> ImageTables<'a> {
    pub fn view(&self) -> &'a PeView<'a> {
        self.view
    }

    pub fn imports(&self) -> &ImportTable<'a> {
        &self.imports
    }

    pub fn exports(&self) -> &ExportTable<'a> {
        &self.exports
    }

    pub fn classes(&self) -> &ClassIndex {
        &self.classes
    }

    /// The modules that the image imports from, one for each import
    /// descriptor, with the image that has the name of each.
    pub fn modules(&self) -> impl Iterator<Item = (&'a [u8], ModuleLink)> + '_ {
        self.imports
            .modules()
            .iter()
            .copied()
            .zip(self.links.iter().copied())
    }

    /// Work of finding what fills one cell besides its bytes. Two searches of
    /// the slots for the import at the cell and two for one that covers each
    /// end of it, the search of the section and at most 6 looks more.
    pub(crate) fn cell_work(&self) -> u64 {
        6 + 6 * search_work(self.imports.slot_records()) + search_work(self.view.sections().len())
    }

    /// What the file has in the dword at `cell`, whose RVA is `rva`, `None`
    /// also when an import may fill a byte of it, since the loader replaces
    /// what the file has in the slot of an import. The caller pays for the
    /// two questions about the slots and for finding the bytes.
    fn own_dword(&self, cell: Va, rva: Rva, budget: &mut Budget) -> Result<Option<u32>> {
        let imports_known = matches!(
            self.imports.status().state(),
            TableState::Absent | TableState::Complete
        );
        let last = Rva(rva.0.saturating_add(3));
        let untouched = [rva, last]
            .iter()
            .all(|&byte| self.imports.slot_at(byte) == ImportSlot::NotImport);
        if !imports_known || !untouched {
            return Ok(None);
        }
        read_u32_at(self.view, cell, budget)
    }

    /// The dword at `cell`, as [`ImageTables::own_dword`] reads it, with its
    /// searches charged.
    pub(crate) fn field(&self, cell: Va, budget: &mut Budget) -> Result<Option<u32>> {
        let slots = search_work(self.imports.slot_records());
        budget.work(4 * slots + section_work(self.view) + 1)?;
        match self.view.va_to_rva(cell) {
            Some(rva) => self.own_dword(cell, rva, budget),
            None => Ok(None),
        }
    }

    /// The code whose address is in the slot of a table at `slot`, `None`
    /// when the file does not say one.
    pub(crate) fn slot_code(&self, slot: Va, budget: &mut Budget) -> Result<Option<Va>> {
        // The section of the code is found twice.
        budget.work(2 * section_work(self.view))?;
        let code = self.field(slot, budget)?;
        Ok(code
            .map(|code| Va(u64::from(code)))
            .filter(|&code| self.view.is_code_extent(code)))
    }

    /// Where the table of the VMT at `vmt` ends, `None` without a known
    /// structure after it in its section. The compilers put one of the class
    /// itself there, so that of another class is a field that points into the
    /// table.
    pub(crate) fn vmt_end(&self, vmt: Va, budget: &mut Budget) -> Result<Option<Va>> {
        budget.work(self.end_work())?;
        let Some(end) = self.end_in_section(vmt, self.classes.vmt_end(vmt)) else {
            return Ok(None);
        };
        let own = self.classes.has_structure(self.view, vmt, end, budget)?;
        Ok(own.then_some(end))
    }

    /// Where the table of methods at `methods` of an entry of `table` ends,
    /// `None` without a known structure after it in its section. The compilers
    /// put there that of another entry or `table` itself.
    pub(crate) fn method_table_end(
        &self,
        table: &InterfaceTable<'_>,
        methods: Va,
        budget: &mut Budget,
    ) -> Result<Option<Va>> {
        budget.work(self.end_work())?;
        let Some(end) = self.end_in_section(methods, self.classes.method_table_end(methods)) else {
            return Ok(None);
        };
        Ok(table.has_structure(end, budget)?.then_some(end))
    }

    /// Work of finding the structure after a table and of asking whether both
    /// are in one section.
    fn end_work(&self) -> u64 {
        search_work(self.classes.mark_count()) + 2 * section_work(self.view)
    }

    /// The structure at `end`, unless another section has it or it is inside a
    /// slot. The table is whole in its own section, whose rest may have
    /// anything, and has only whole slots.
    fn end_in_section(&self, table: Va, end: Option<Va>) -> Option<Va> {
        end.filter(|&end| (end.0 - table.0).is_multiple_of(4) && same_region(self.view, table, end))
    }
}

impl<'a> ImageSet<'a> {
    /// Reads the tables of `views`. An image with the bytes of an earlier one
    /// is left out, and so are those of a [`Mismatch`] but for the first image,
    /// which keeps the position 0.
    ///
    /// The first image is the one asked about, so the other one of a mismatch
    /// with it is wrong. Windows loads what its imports lead to, so of one that
    /// they lead to and another that they do not, the latter is. Between two
    /// others nothing says which one is, and both are left out.
    pub fn build(views: &[&'a PeView<'a>], budget: &mut Budget) -> Result<Self> {
        let mut images = Vec::new();
        // The position of each image in `views`.
        let mut places = Vec::new();
        for (place, &view) in views.iter().enumerate() {
            if view.kind() != PeKind::Pe32 {
                return Err(Error::Malformed("image set requires PE32"));
            }
            if repeated(&images, view, budget)? {
                continue;
            }
            let tables = ImageTables {
                view,
                imports: ImportTable::parse(view, budget)?,
                exports: ExportTable::parse(view, budget)?,
                classes: ClassIndex::discover(view, budget)?,
                links: Vec::new(),
            };
            budget.push(&mut images, tables)?;
            budget.push(&mut places, place)?;
        }
        let mut set = Self {
            images,
            mismatches: Vec::new(),
        };
        set.link(budget)?;
        // A module that two images had may have only one now, whose symbols no
        // import was compared with yet.
        while set.part(&mut places, budget)? {
            set.link(budget)?;
        }
        Ok(set)
    }

    /// Takes from the set the images of its surest mismatches, and says whether
    /// it had any. What is left is compared again, since the images that the
    /// first one leads to may be others then. `places` has the position of each
    /// image in those given.
    fn part(&mut self, places: &mut Vec<usize>, budget: &mut Budget) -> Result<bool> {
        let mut found = Vec::new();
        self.find_mismatches(&mut found, budget)?;
        if found.is_empty() {
            return Ok(false);
        }
        let inside = self.reached(budget)?;
        budget.work(2 * found.len() as u64)?;
        let wrong = |one: &Mismatch<'_>| match (one.module, one.importer) {
            (0, _) | (_, 0) => Wrong::NotFirst,
            (module, importer) if inside[module] != inside[importer] => Wrong::Outside,
            _ => Wrong::Either,
        };
        let surest = found.iter().map(wrong).min();
        let mut denied = Vec::new();
        budget.allocate(&mut denied, self.images.len())?;
        denied.resize(self.images.len(), false);
        for one in found.iter().filter(|one| Some(wrong(one)) == surest) {
            let pair = [one.module, one.importer];
            let kept = match wrong(one) {
                Wrong::NotFirst => Some(0),
                Wrong::Outside => pair.into_iter().find(|&at| inside[at]),
                Wrong::Either => None,
            };
            for at in pair {
                denied[at] |= Some(at) != kept;
            }
            let one = Mismatch {
                module: places[one.module],
                importer: places[one.importer],
                kept: kept.map(|at| places[at]),
                ..*one
            };
            if let ImportTarget::Name { name, .. } = one.first {
                // A report has a copy of the name, whose text grows by doubling and can have
                // four characters for a byte.
                budget.work(name.len() as u64)?;
                budget.reserve(8 * name.len() as u64)?;
            }
            budget.push(&mut self.mismatches, one)?;
        }
        let mut stays = denied.iter().map(|denied| !denied);
        self.images.retain(|_| stays.next() == Some(true));
        let mut stays = denied.iter().map(|denied| !denied);
        places.retain(|_| stays.next() == Some(true));
        Ok(true)
    }

    /// Whether the imports of the first image lead to each image, straight or
    /// through those of others.
    fn reached(&self, budget: &mut Budget) -> Result<Vec<bool>> {
        let count = self.images.len();
        let (mut reached, mut open) = (Vec::new(), Vec::new());
        budget.allocate(&mut reached, count)?;
        budget.allocate(&mut open, count)?;
        reached.extend((0..count).map(|at| at == 0));
        open.push(0);
        while let Some(at) = open.pop() {
            let links = &self.images[at].links;
            budget.work(1 + links.len() as u64)?;
            for link in links {
                if let ModuleLink::Given(to) = *link
                    && !std::mem::replace(&mut reached[to], true)
                {
                    open.push(to);
                }
            }
        }
        Ok(reached)
    }

    fn link(&mut self, budget: &mut Budget) -> Result<()> {
        for at in 0..self.images.len() {
            self.images[at].links = link_modules(&self.images, at, budget)?;
        }
        Ok(())
    }

    /// Adds to `found` each pair of images with imports of one that the other
    /// one lacks, by their positions in the set.
    fn find_mismatches(&self, found: &mut Vec<Mismatch<'a>>, budget: &mut Budget) -> Result<()> {
        for (importer, tables) in self.images.iter().enumerate() {
            let own = found.len();
            for (_, import) in tables.imports.entries() {
                budget.work(1)?;
                let ModuleLink::Given(module) = tables.links[import.module_index()] else {
                    continue;
                };
                if module == importer || !self.lacks(module, import.target, budget)? {
                    continue;
                }
                budget.work((found.len() - own) as u64)?;
                match found[own..].iter_mut().find(|one| one.module == module) {
                    Some(one) => one.lacking += 1,
                    None => {
                        let one = Mismatch {
                            module,
                            importer,
                            lacking: 1,
                            first: import.target,
                            kept: None,
                        };
                        budget.push(found, one)?;
                    }
                }
            }
        }
        Ok(())
    }

    /// Whether the export table of an image has no entry for `target`, which
    /// only a complete one can say. A symbol that it takes from another module
    /// has one, and so has an ordinal between others that is empty, which
    /// nothing says that Windows refuses.
    fn lacks(&self, image: usize, target: ImportTarget<'_>, budget: &mut Budget) -> Result<bool> {
        let exports = &self.images[image].exports;
        if exports.status().state() != TableState::Complete {
            return Ok(false);
        }
        match target {
            ImportTarget::Ordinal(ordinal) => {
                budget.work(exports.ordinal_work())?;
                Ok(exports.by_ordinal(u32::from(ordinal)).is_none())
            }
            ImportTarget::Name { name, .. } => {
                budget.work(search_work(exports.names().len()))?;
                let mut found = false;
                exports.visit_name(name, budget, |_, _| {
                    found = true;
                    Ok(false)
                })?;
                Ok(!found)
            }
        }
    }

    pub fn images(&self) -> &[ImageTables<'a>] {
        &self.images
    }

    /// Why images are not in the set, though they were given.
    pub fn mismatches(&self) -> &[Mismatch<'a>] {
        &self.mismatches
    }

    /// The address that `import`, of the image at `image`, has in the set.
    pub fn resolve_import(
        &self,
        image: usize,
        import: &Import<'a>,
        budget: &mut Budget,
    ) -> Result<std::result::Result<Supposing<ImageVa>, Unresolved<'a>>> {
        let at = match self.images[image].links[import.module_index()] {
            ModuleLink::Missing => return Ok(Err(Unresolved::ModuleMissing)),
            ModuleLink::Ambiguous => return Ok(Err(Unresolved::ModuleAmbiguous)),
            ModuleLink::Given(at) => at,
        };
        let tables = &self.images[at];
        let exports = &tables.exports;
        let mut target = None;
        let mut ambiguous = false;
        match import.target {
            ImportTarget::Ordinal(ordinal) => {
                budget.work(exports.ordinal_work())?;
                target = exports.by_ordinal(u32::from(ordinal));
            }
            ImportTarget::Name { name, .. } => {
                budget.work(search_work(exports.names().len()))?;
                exports.visit_name(name, budget, |entry, budget| {
                    budget.work(exports.ordinal_work())?;
                    let other = exports.by_ordinal(entry.ordinal);
                    ambiguous |= match (target, other) {
                        (None, _) => false,
                        (Some(ExportTarget::Address(one)), Some(ExportTarget::Address(other))) => {
                            one != other
                        }
                        _ => true,
                    };
                    target = other;
                    Ok(!ambiguous)
                })?;
            }
        }
        if ambiguous {
            return Ok(Err(Unresolved::SymbolAmbiguous));
        }
        Ok(match target {
            Some(ExportTarget::Address(rva)) => match tables.view.rva_to_va(rva) {
                Some(va) => Ok(Supposing {
                    fact: ImageVa { image: at, va },
                    program: ProgramSet::of(Supposition::GivenModules),
                }),
                None => Err(Unresolved::Unreadable),
            },
            Some(ExportTarget::Forwarder(forwarder)) => Err(Unresolved::Forwarded(forwarder)),
            Some(ExportTarget::Hole) | None if exports.status().state() == TableState::Complete => {
                Err(Unresolved::NotExported)
            }
            _ => Err(Unresolved::Unreadable),
        })
    }

    /// What the code at `code` jumps to when it is `jmp [cell]` and an import
    /// fills the cell, as the stubs that a package has for the functions of
    /// the others.
    pub fn import_jump(
        &self,
        code: ImageVa,
        budget: &mut Budget,
    ) -> Result<Option<CellTarget<'a>>> {
        match self.import_cell(code, budget)? {
            Some(cell) => self.follow(code.image, cell, budget).map(Some),
            None => Ok(None),
        }
    }

    /// The cell that the code at `code` jumps through when it is `jmp [cell]`
    /// and an import fills it. The address of the cell is 2 bytes into the code.
    pub(crate) fn import_cell(&self, code: ImageVa, budget: &mut Budget) -> Result<Option<Va>> {
        let tables = &self.images[code.image];
        // The section of the code, the slot at the cell and both addresses.
        let slot_work = 2 * search_work(tables.imports.slot_records());
        budget.work(section_work(tables.view) + slot_work + 1)?;
        let jump = tables.view.va_to_rva(code.va);
        let raw = match jump.map(|rva| tables.view.read(rva, 6, budget)) {
            Some(Ok(raw)) => raw,
            Some(Err(error @ Error::Limit(_))) => return Err(error),
            _ => return Ok(None),
        };
        let &[0xff, 0x25, a, b, c, d] = raw else {
            return Ok(None);
        };
        let cell = Va(u64::from(u32::from_le_bytes([a, b, c, d])));
        let slot = tables.view.va_to_rva(cell);
        if slot.is_none_or(|slot| tables.imports.slot_at(slot) == ImportSlot::NotImport) {
            return Ok(None);
        }
        Ok(Some(cell))
    }

    /// Whether the image of `at` exports that address as `name`.
    pub(crate) fn exports_as(&self, at: ImageVa, name: &[u8], budget: &mut Budget) -> Result<bool> {
        let tables = &self.images[at.image];
        let exports = &tables.exports;
        budget.work(search_work(exports.names().len()) + 1)?;
        let rva = tables.view.va_to_rva(at.va);
        let mut found = false;
        exports.visit_name(name, budget, |entry, budget| {
            budget.work(exports.ordinal_work())?;
            let target = exports.by_ordinal(entry.ordinal);
            found = rva.is_some_and(|rva| target == Some(ExportTarget::Address(rva)));
            Ok(!found)
        })?;
        Ok(found)
    }

    /// What the cell at `cell` of the image at `image` holds.
    pub fn follow(&self, image: usize, cell: Va, budget: &mut Budget) -> Result<CellTarget<'a>> {
        let tables = &self.images[image];
        budget.work(tables.cell_work())?;
        let Some(rva) = tables.view.va_to_rva(cell) else {
            return Ok(CellTarget::Unreadable);
        };
        if let Some((module, import)) = tables.imports.by_slot(rva) {
            return Ok(match self.resolve_import(image, import, budget)? {
                Ok(address) => CellTarget::Address(address),
                Err(why) => CellTarget::External(External {
                    module,
                    symbol: import.target,
                    why,
                }),
            });
        }
        Ok(match tables.own_dword(cell, rva, budget)? {
            Some(value) => CellTarget::Address(Supposing {
                fact: ImageVa {
                    image,
                    va: Va(u64::from(value)),
                },
                program: ProgramSet::EMPTY,
            }),
            None => CellTarget::Unreadable,
        })
    }
}

/// Whether the set has the image of `view`. The digests find the candidate
/// and the bytes decide, since two files can be made to share a digest.
fn repeated(images: &[ImageTables<'_>], view: &PeView<'_>, budget: &mut Budget) -> Result<bool> {
    budget.work(images.len() as u64)?;
    let Some(held) = images.iter().find(|held| held.view.id() == view.id()) else {
        return Ok(false);
    };
    budget.work(view.data().len() as u64)?;
    if held.view.data() == view.data() {
        Ok(true)
    } else {
        Err(Error::Malformed("two images share an identity"))
    }
}

/// The image that has the name of each module that the one at `at` imports.
fn link_modules(
    images: &[ImageTables<'_>],
    at: usize,
    budget: &mut Budget,
) -> Result<Vec<ModuleLink>> {
    let modules = images[at].imports.modules();
    let mut links = Vec::new();
    budget.allocate(&mut links, modules.len())?;
    for module in modules {
        let mut link = ModuleLink::Missing;
        for (at, image) in images.iter().enumerate() {
            let own = image.exports.module.unwrap_or_default();
            budget.work(own.len().min(module.len()) as u64 + 1)?;
            if own.eq_ignore_ascii_case(module) {
                link = match link {
                    ModuleLink::Missing => ModuleLink::Given(at),
                    _ => ModuleLink::Ambiguous,
                };
            }
        }
        links.push(link);
    }
    Ok(links)
}

#[cfg(test)]
mod tests;
