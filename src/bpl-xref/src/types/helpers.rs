//! Which classes may be class helpers.
//!
//! The object of a method of a helper is of the class that is helped. A
//! helper is a class that descends from `TClassHelperBase`, which the files
//! show only when the whole line of the class is given. Without it the size
//! of the instance tells. A helper declares no data and descends only from
//! another helper, and no other class descends from one. So each helper has
//! the size of `TClassHelperBase`. A class with another size, as `TObject`
//! itself, is no helper whatever its name and its line, and then none of
//! those above it is one, nor any class below one of those.
//!
//! What one image shows by itself supposes nothing of the others, and giving
//! another one takes nothing from it.

use super::{ClassSymbol, SymbolId, Symbols};
use crate::cfg::search_work;
use crate::classes::{ClassId, ClassLink, ClassWorld};
use crate::program::{ProgramSet, Supposition};
use crate::rtti::{VmtLayout, section_work};
use crate::sorting::sort_by_key;
use crate::symbols::{ExportTarget, ImportTarget};
use crate::{Budget, Result, Va};

/// The class that every helper descends from.
const NAME: &[u8] = b"TClassHelperBase";
const SYMBOL: &[u8] = b"@System@TClassHelperBase@";

const GIVEN: ProgramSet = ProgramSet::of(Supposition::GivenModules);

/// The size of an instance of `TClassHelperBase`.
fn helper_size(layout: VmtLayout) -> u32 {
    match layout {
        VmtLayout::Delphi2To2007 => 20,
        VmtLayout::Delphi2009OrLater => 24,
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Helper {
    /// It is one, under what is supposed.
    Yes(ProgramSet),
    /// It is not one, under what is supposed.
    No(ProgramSet),
    /// Nothing given tells.
    Unsettled,
}

/// The answer for each class of the images and for those that they import.
pub(super) struct Helpers {
    known: Vec<Helper>,
    /// The classes that an image imports as a parent and that one below them
    /// in the same image shows not to be helpers, with the image, in order.
    shown: Vec<(SymbolId, u32)>,
    /// Those that the images together show, in order.
    together: Vec<SymbolId>,
}

/// The line of a class.
#[derive(Clone, Copy)]
struct Line {
    /// The last class of it in its own image, by that image alone.
    own: ClassId,
    /// The class that the last one of a line imports above it.
    above: Option<SymbolId>,
    /// What it supposes that the class is a helper, `None` when it is not
    /// known to be one.
    helper: Option<ProgramSet>,
}

impl Helpers {
    pub(super) fn build(
        classes: &ClassWorld<'_, '_>,
        symbols: &Symbols<'_>,
        budget: &mut Budget,
    ) -> Result<Self> {
        let count = classes.classes().len();
        let lines = lines(classes, symbols, budget)?;
        // Whether some class that ends in each one has the size of no helper,
        // in its own image and in all of them.
        let mut sized = Vec::new();
        budget.allocate(&mut sized, count)?;
        sized.resize(count, [false; 2]);
        for class in classes.classes() {
            budget.work(3)?;
            crate::look();
            if has_data(classes, class, budget)? {
                sized[lines[class.index()].own.index()][0] = true;
                sized[classes.top(class).fact.index()][1] = true;
            }
        }
        let (mut shown, mut together) = (Vec::new(), Vec::new());
        for class in classes.classes() {
            budget.work(2)?;
            crate::look();
            let Some(symbol) = lines[class.index()].above else {
                continue;
            };
            let [own, all] = sized[class.index()];
            if own {
                let image = classes.vmt(class).image as u32;
                budget.push(&mut shown, (symbol, image))?;
            }
            if all {
                budget.push(&mut together, symbol)?;
            }
        }
        budget.sort(shown.len())?;
        sort_by_key(&mut shown, budget, |&item| item)?;
        budget.sort(together.len())?;
        sort_by_key(&mut together, budget, |&item| item)?;
        let mut helpers = Self {
            known: Vec::new(),
            shown,
            together,
        };
        budget.allocate(&mut helpers.known, count)?;
        for class in classes.classes() {
            budget.work(4)?;
            crate::look();
            let line = lines[class.index()];
            let (own, top) = (line.own, classes.top(class).fact);
            let image = classes.vmt(class).image as u32;
            let found = if let Some(program) = line.helper {
                Helper::Yes(program)
            } else if sized[own.index()][0] {
                Helper::No(ProgramSet::EMPTY)
            } else {
                let by_own = match lines[own.index()].above {
                    Some(symbol) => helpers.import(symbol, image, budget)?,
                    None => Helper::Unsettled,
                };
                match by_own {
                    Helper::Unsettled if sized[top.index()][1] => Helper::No(GIVEN),
                    Helper::Unsettled => match lines[top.index()].above {
                        Some(symbol) => helpers.import(symbol, image, budget)?.under(GIVEN),
                        None => Helper::Unsettled,
                    },
                    found => found,
                }
            };
            helpers.known.push(found);
        }
        Ok(helpers)
    }

    pub(super) fn of(&self, class: ClassId) -> Helper {
        self.known[class.index()]
    }

    /// The answer for the class that the image at `from` imports as `symbol`,
    /// by the ones below it.
    pub(super) fn import(
        &self,
        symbol: SymbolId,
        from: u32,
        budget: &mut Budget,
    ) -> Result<Helper> {
        budget.work(search_work(self.shown.len()) + search_work(self.together.len()) + 1)?;
        let own = self.shown.binary_search_by(|other| {
            crate::look();
            other.cmp(&(symbol, from))
        });
        if own.is_ok() {
            return Ok(Helper::No(ProgramSet::EMPTY));
        }
        let all = self.together.binary_search_by(|other| {
            crate::look();
            other.cmp(&symbol)
        });
        Ok(match all {
            Ok(_) => Helper::No(GIVEN),
            Err(_) => Helper::Unsettled,
        })
    }

    /// Whether `symbol` is that of the class that every helper descends from.
    pub(super) fn is_base(symbol: &[u8]) -> bool {
        symbol == SYMBOL
    }
}

impl Helper {
    fn under(self, program: ProgramSet) -> Self {
        match self {
            Helper::No(own) => Helper::No(own.union(program)),
            other => other,
        }
    }
}

/// The line of each class.
fn lines(
    classes: &ClassWorld<'_, '_>,
    symbols: &Symbols<'_>,
    budget: &mut Budget,
) -> Result<Vec<Line>> {
    let count = classes.classes().len();
    let mut lines = Vec::new();
    budget.allocate(&mut lines, count)?;
    lines.extend(classes.classes().map(|own| Line {
        own,
        above: None,
        helper: None,
    }));
    let mut done = Vec::new();
    budget.allocate(&mut done, count)?;
    done.resize(count, false);
    let mut way = Vec::new();
    budget.allocate(&mut way, count)?;
    // Each class goes into `way` once and out of it once.
    budget.work(2 * count as u64)?;
    for class in classes.classes() {
        let mut at = class;
        while !done[at.index()] {
            crate::look();
            done[at.index()] = true;
            way.push(at);
            match classes.own_parent(at, budget)? {
                Some(parent) => at = parent,
                None => break,
            }
        }
        let own = lines[at.index()].own;
        for class in way.drain(..) {
            crate::look();
            lines[class.index()].own = own;
        }
    }
    for &class in classes.in_order() {
        budget.work((NAME.len() + SYMBOL.len()) as u64 + 1)?;
        crate::look();
        let imported = if lines[class.index()].own == class {
            imported_parent(classes, class, symbols, budget)?
        } else {
            None
        };
        lines[class.index()].above = imported;
        // The import of the class above every helper says so by itself.
        let above = match classes.parent(class) {
            Some(ClassLink::Known(parent)) if parent.program.is_empty() => {
                lines[parent.fact.index()].helper
            }
            Some(ClassLink::Known(parent)) => match imported {
                Some(symbol) if symbols.get(symbol).symbol == SYMBOL => Some(ProgramSet::EMPTY),
                _ => lines[parent.fact.index()]
                    .helper
                    .map(|own| own.union(parent.program)),
            },
            Some(ClassLink::External(parent)) => {
                let base =
                    matches!(parent.symbol, ImportTarget::Name { name, .. } if name == SYMBOL);
                base.then_some(ProgramSet::EMPTY)
            }
            Some(ClassLink::Invalid(_)) | None => None,
        };
        let named = above.is_none() && classes.entry(class).name == NAME;
        if above.is_none() && !named || has_data(classes, class, budget)? {
            continue;
        }
        if !named {
            lines[class.index()].helper = above;
        } else if !is_homonym(classes, class, budget)? {
            lines[class.index()].helper = Some(ProgramSet::EMPTY);
        }
    }
    Ok(lines)
}

/// Whether the image of `class`, which has the name of the class above every
/// helper, exports it only as one of another unit.
fn is_homonym(classes: &ClassWorld<'_, '_>, class: ClassId, budget: &mut Budget) -> Result<bool> {
    let vmt = classes.vmt(class);
    let tables = &classes.set().images()[vmt.image];
    let exports = tables.exports();
    let each = exports.ordinal_work() + SYMBOL.len() as u64 + 1;
    budget.work(section_work(tables.view()) + each.saturating_mul(exports.names().len() as u64))?;
    let Some(rva) = tables.view().va_to_rva(vmt.va) else {
        return Ok(false);
    };
    let mut other = false;
    for export in exports.names() {
        crate::look();
        if exports.by_ordinal(export.ordinal) == Some(ExportTarget::Address(rva)) {
            if export.name == SYMBOL {
                return Ok(false);
            }
            other = true;
        }
    }
    Ok(other)
}

/// Whether the file gives `class` a size that no helper has.
fn has_data(classes: &ClassWorld<'_, '_>, class: ClassId, budget: &mut Budget) -> Result<bool> {
    let vmt = classes.vmt(class);
    let tables = &classes.set().images()[vmt.image];
    let offset = i64::from(tables.classes().size_offset());
    let Some(field) = vmt.va.0.checked_add_signed(offset) else {
        return Ok(false);
    };
    let size = tables.field(Va(field), budget)?;
    Ok(size.is_some_and(|size| size != helper_size(tables.classes().layout())))
}

/// The class that the image of `class` imports as its parent, given or not.
fn imported_parent(
    classes: &ClassWorld<'_, '_>,
    class: ClassId,
    symbols: &Symbols<'_>,
    budget: &mut Budget,
) -> Result<Option<SymbolId>> {
    let vmt = classes.vmt(class);
    let tables = &classes.set().images()[vmt.image];
    let offset = i64::from(tables.classes().parent_offset());
    let Some(field) = vmt.va.0.checked_add_signed(offset) else {
        return Ok(None);
    };
    let Some(cell) = tables.field(Va(field), budget)? else {
        return Ok(None);
    };
    budget.work(tables.cell_work())?;
    let slot = tables.view().va_to_rva(Va(u64::from(cell)));
    let Some((module, import)) = slot.and_then(|slot| tables.imports().by_slot(slot)) else {
        return Ok(None);
    };
    match import.target {
        ImportTarget::Name { name, .. } => {
            let symbol = ClassSymbol {
                module,
                symbol: name,
            };
            symbols.find(symbol, budget)
        }
        ImportTarget::Ordinal(_) => Ok(None),
    }
}
