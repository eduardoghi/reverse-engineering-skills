//! The tables that the function writes over what the files declare.

use super::{Alt, JOIN_WORK, ObjectReader, TypeAnswer, Unknown};
use crate::dataflow::{Origin, Part, Reaching, Reader, TableSource, WrittenValue};
use crate::images::ImageVa;
use crate::rtti::VmtLayout;
use crate::types::Class;
use crate::values::Trace;
use crate::{Budget, Result, Va};

impl ObjectReader<'_, '_, '_> {
    /// Whether the function wrote, on every way to `to`, in the first dword of `object`, which has
    /// the address of its table, and what it last wrote there is no table of a class that the
    /// object can be of. What the files declare of the object ended there. A value that comes from
    /// outside of the function can be any table. One that the function makes and is not known is
    /// taken for no such table when the function has none at hand.
    pub(super) fn is_overwritten(
        &self,
        image: usize,
        trace: &Trace,
        to: Reader,
        object: &TypeAnswer,
        budget: &mut Budget,
    ) -> Result<bool> {
        let written = trace.written(to, budget)?;
        let (Some(_), Some((object, _))) = (written.first(), object.hint()) else {
            return Ok(false);
        };
        let alts = object.alts();
        budget.work(alts.len() as u64)?;
        let is_object = |alt: &Alt| matches!(alt, Alt::Instance { .. });
        if alts.is_empty() || !alts.iter().all(is_object) {
            return Ok(false);
        }
        let mut unknown = None;
        for one in written {
            let found = match &one.value {
                &WrittenValue::Address(at) => Some(self.is_table(image, at, alts, budget)?),
                WrittenValue::Register(read) => {
                    match self.has_table(image, trace, read, alts, budget)? {
                        None => return Ok(false),
                        found => found,
                    }
                }
                WrittenValue::Unknown => None,
            };
            match found {
                Some(true) => return Ok(false),
                Some(false) => {}
                None => unknown = unknown.max(Some(one.at)),
            }
        }
        let Some(last) = unknown else {
            return Ok(true);
        };
        for source in trace.sources() {
            budget.work(1)?;
            let table = match *source {
                TableSource::Address(at) => Some(at),
                TableSource::Cell(at) => self.classes().set().images()[image].field(at, budget)?,
                TableSource::Object(at) if at <= last => return Ok(false),
                TableSource::Object(_) => None,
            };
            if let Some(table) = table
                && self.is_table(image, table, alts, budget)?
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether some definition of `read` gives the table of a class that is one of `alts`, `None`
    /// when one that is not known may.
    fn has_table(
        &self,
        image: usize,
        trace: &Trace,
        read: &Reaching,
        alts: &[Alt],
        budget: &mut Budget,
    ) -> Result<Option<bool>> {
        let mut has = Some(false);
        for &site in read.sites() {
            let at = trace.position(site, budget)?;
            // A class reference has the address of the table, as what was read from an object.
            let node = &self.nodes[at];
            if node.reason.is_none()
                && let Some((found, _)) = self.answers.get(node.found).hint()
            {
                budget.work((found.alts().len() * alts.len()) as u64 * JOIN_WORK)?;
                let is_one = |found: &Alt| match *found {
                    Alt::Meta { class, exact } => {
                        alts.iter().any(|alt| self.is_of(class, exact, alt))
                    }
                    _ => false,
                };
                if found.alts().iter().any(is_one) {
                    return Ok(Some(true));
                }
            }
            let table = match trace.origins()[at].1 {
                Origin::Constant {
                    value,
                    part: Part::Full,
                    address: true,
                } => Some(value),
                Origin::Constant { .. } => continue,
                Origin::Cell { at, address: true } => self.fixed(image, at, budget)?,
                _ => None,
            };
            match table {
                Some(table) if self.is_table(image, table, alts, budget)? => return Ok(Some(true)),
                Some(_) => {}
                None if self.is_replaced(at) => {}
                None => has = None,
            }
        }
        Ok(has)
    }

    /// Whether the load at `at` in the list read what the function wrote over the table.
    fn is_replaced(&self, at: usize) -> bool {
        let reason = self.nodes[at]
            .reason
            .map(|reason| self.stopped[reason as usize]);
        reason.is_some_and(|(id, first)| {
            first as usize == at
                && *self.answers.get(id) == TypeAnswer::unknown(Unknown::Overwritten)
        })
    }

    /// Whether the table at `at` is that of a class that is one of `alts`. One with the form of a
    /// class that was not read can be.
    fn is_table(&self, image: usize, at: u32, alts: &[Alt], budget: &mut Budget) -> Result<bool> {
        let va = Va(u64::from(at));
        if let Some(class) = self.classes().find(ImageVa { image, va }, budget)? {
            budget.work(alts.len() as u64 * JOIN_WORK)?;
            return Ok(alts
                .iter()
                .any(|alt| self.is_of(Class::Known(class), true, alt)));
        }
        for layout in [VmtLayout::Delphi2To2007, VmtLayout::Delphi2009OrLater] {
            let own = i64::from(layout.own_offset());
            let Some(own) = va.0.checked_add_signed(own) else {
                continue;
            };
            let own = self.classes().set().images()[image].field(Va(own), budget)?;
            if own == Some(at) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The dword at `at`, when nothing changes it once the image is loaded.
    fn fixed(&self, image: usize, at: Va, budget: &mut Budget) -> Result<Option<u32>> {
        let image = &self.classes().set().images()[image];
        budget.work(image.view().sections().len() as u64)?;
        let rva = image.view().va_to_rva(at);
        let section = rva.and_then(|rva| image.view().section_at(rva));
        if section.is_none_or(|section| section.writable) {
            return Ok(None);
        }
        image.field(at, budget)
    }

    /// Whether an object of the class `one`, or `exact`ly of it, is one of `alt`, or only the files
    /// given say that it is not, or nothing says where the line of its class ends.
    fn is_of(&self, one: Class, exact: bool, alt: &Alt) -> bool {
        let Alt::Instance { class, exact: only } = *alt else {
            return false;
        };
        if one == class {
            return exact || !only;
        }
        match (one, class) {
            (Class::Known(one), Class::Known(class)) if !only => {
                let below = self.classes().descends(one, class);
                below.is_none_or(|below| below.fact || !below.program.is_empty())
            }
            _ => false,
        }
    }
}
