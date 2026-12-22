//! The images of one analysis, the one asked about and those given with it.
//!
//! An [`ImageSet`] holds the tables that tie the images to one another, the
//! imports, the exports and the classes of each, all charged to one
//! [`Budget`]. It builds no code index and no flow. An image given twice
//! counts once, and an image is a position in the set, in the order given.
//!
//! An import names a module by the name of its file, which is looked up among
//! the names that the images give themselves in their export directories,
//! without ASCII case.

use crate::symbols::{ExportTable, ImportTable};
use crate::{Budget, ClassIndex, Error, PeKind, PeView, Result};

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
