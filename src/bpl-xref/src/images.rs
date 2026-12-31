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
//! ([`Supposition::GivenModules`]).

use crate::cfg::search_work;
use crate::program::{ProgramSet, Supposing, Supposition};
use crate::rtti::read_u32_at;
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
    /// The module was given and its complete export table lacks the symbol.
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

/// The images of one analysis.
pub struct ImageSet<'a> {
    images: Vec<ImageTables<'a>>,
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
    fn cell_work(&self) -> u64 {
        6 + 6 * search_work(self.imports.slot_records()) + search_work(self.view.sections().len())
    }

    /// Work of finding the target of one export by its ordinal.
    fn ordinal_work(&self) -> u64 {
        search_work(self.exports.slot_count())
    }
}

impl<'a> ImageSet<'a> {
    /// Reads the tables of `views`. An image with the bytes of an earlier one
    /// is left out, so the first one keeps the position 0.
    pub fn build(views: &[&'a PeView<'a>], budget: &mut Budget) -> Result<Self> {
        let mut images = Vec::new();
        for &view in views {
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
        }
        for at in 0..images.len() {
            images[at].links = link_modules(&images, at, budget)?;
        }
        Ok(Self { images })
    }

    pub fn images(&self) -> &[ImageTables<'a>] {
        &self.images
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
                budget.work(tables.ordinal_work())?;
                target = exports.by_ordinal(u32::from(ordinal));
            }
            ImportTarget::Name { name, .. } => {
                budget.work(search_work(exports.names().len()))?;
                exports.visit_name(name, budget, |entry, budget| {
                    budget.work(tables.ordinal_work())?;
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
        // The loader replaces what the file has in the slot of an import, so
        // a cell is read only when no import can fill a byte of it.
        let imports_known = matches!(
            tables.imports.status().state(),
            TableState::Absent | TableState::Complete
        );
        let last = Rva(rva.0.saturating_add(3));
        let untouched = [rva, last]
            .iter()
            .all(|&byte| tables.imports.slot_at(byte) == ImportSlot::NotImport);
        if !imports_known || !untouched {
            return Ok(CellTarget::Unreadable);
        }
        Ok(match read_u32_at(tables.view, cell, budget)? {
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
