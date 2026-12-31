//! The tables that the function writes over what the files declare.

use super::{Alt, JOIN_WORK, ObjectReader, TypeAnswer};
use crate::classes::ClassId;
use crate::dataflow::{Origin, Part, Reader, WrittenValue};
use crate::images::ImageVa;
use crate::types::Class;
use crate::values::Trace;
use crate::{Budget, Result, Va};

/// The class of something, and whether it is that one exactly.
type Exact = (ClassId, bool);

impl ObjectReader<'_, '_, '_> {
    /// Whether the table that the function last wrote in `object`, on every way to `to`, is that
    /// of a class that the object cannot be of. A table of no known class denies nothing, since
    /// the files can have classes that were not read.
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
        for one in written {
            let read = match &one.value {
                &WrittenValue::Address(at) => {
                    if !self.is_other_table(image, at, object.alts(), budget)? {
                        return Ok(false);
                    }
                    continue;
                }
                WrittenValue::Register(read) => read,
            };
            for &site in read.sites() {
                let at = trace.position(site, budget)?;
                let table = match trace.origins()[at].1 {
                    Origin::Constant {
                        value,
                        part: Part::Full,
                        address: true,
                    } => Some(value),
                    Origin::Cell { at, address: true } => self.fixed(image, at, budget)?,
                    _ => None,
                };
                let Some(table) = table else {
                    return Ok(false);
                };
                if !self.is_other_table(image, table, object.alts(), budget)? {
                    return Ok(false);
                }
            }
            if read.sites().is_empty() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether the table at `at` is that of a class that is none of `alts`, by what the image
    /// itself has.
    fn is_other_table(
        &self,
        image: usize,
        at: u32,
        alts: &[Alt],
        budget: &mut Budget,
    ) -> Result<bool> {
        let vmt = ImageVa {
            image,
            va: Va(u64::from(at)),
        };
        let Some(table) = self.classes().find(vmt, budget)? else {
            return Ok(false);
        };
        budget.work(alts.len() as u64 * JOIN_WORK)?;
        let other = |alt: &Alt| known(alt).is_some_and(|class| self.is_other(table, class));
        Ok(!alts.is_empty() && alts.iter().all(other))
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

    /// Whether an object of exactly the class `one` is not of `class`, which nothing but the
    /// files that have both says.
    fn is_other(&self, one: ClassId, (class, exact): Exact) -> bool {
        if exact {
            return one != class;
        }
        let below = self.classes().descends(one, class);
        below.is_some_and(|below| !below.fact && below.program.is_empty())
    }
}

fn known(alt: &Alt) -> Option<Exact> {
    match *alt {
        Alt::Instance {
            class: Class::Known(class),
            exact,
        } => Some((class, exact)),
        _ => None,
    }
}
