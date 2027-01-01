//! The tables that the function writes over what the files declare.

use super::{Alt, JOIN_WORK, ObjectReader, Role, TypeAnswer, TypeEvidence, Unknown, needed};
use crate::dataflow::{
    DefSite, HypothesisSet, Origin, Part, PlaceBy, ReachedValue, Reaching, Reader, TableSource,
    WrittenValue,
};
use crate::denial::{Contrary, Denial};
use crate::images::ImageVa;
use crate::program::Supposition;
use crate::rtti::VmtLayout;
use crate::types::Class;
use crate::values::Trace;
use crate::{Budget, Result, Va};

/// The values that each of the first two bytes of a table can have, one bit for each. They are
/// those of the tables that the function wrote there and any byte of the numbers that it wrote after
/// them, which can be over any part of it.
#[derive(Default)]
struct Bytes {
    can: [[u64; 4]; 2],
    is_later: bool,
}

impl Bytes {
    fn add(&mut self, at: usize, byte: u8) {
        self.can[at][usize::from(byte >> 6)] |= 1 << (byte & 63);
    }

    fn take(&mut self, table: u32) {
        let [first, second, ..] = table.to_le_bytes();
        self.add(0, first);
        self.add(1, second);
    }

    fn take_any(&mut self, number: u32, size: u8) {
        self.is_later = true;
        for &byte in number.to_le_bytes().iter().take(size.into()) {
            self.add(0, byte);
            self.add(1, byte);
        }
    }

    fn can_be(&self, table: u32) -> bool {
        let has =
            |(can, byte): (&[u64; 4], u8)| can[usize::from(byte >> 6)] & 1 << (byte & 63) != 0;
        self.can.iter().zip(table.to_le_bytes()).all(has)
    }
}

impl ObjectReader<'_, '_, '_> {
    /// What denies the class of `object` when the function wrote, on every way to `to`, in its first
    /// dword, which has the address of its table, and what it last wrote there is no table of a
    /// class that the object can be of. What the files declare of the object ended there. A value
    /// that comes from outside of the function can be any table. One that the function makes and is
    /// not known is taken for no such table when the function has none at hand, and that is not
    /// certain.
    pub(super) fn overwritten(
        &self,
        image: usize,
        trace: &Trace,
        to: Reader,
        object: &TypeAnswer,
        budget: &mut Budget,
    ) -> Result<Option<Denial>> {
        let written = trace.written(to, budget)?;
        let (Some(_), Some((found, _))) = (written.first(), object.hint()) else {
            return Ok(None);
        };
        let denied = |at: Va, number: Option<u32>, rests: HypothesisSet, is_certain: bool| {
            let at = ImageVa { image, va: at };
            let denied = denies(object, rests, at, Contrary::Table(number));
            Ok(Some(denied.only_if(is_certain)))
        };
        let unfollowed = |at: Va, number: Option<u32>| {
            let at = ImageVa { image, va: at };
            let what = Contrary::Unfollowed(number);
            let denied = denies(object, HypothesisSet::EMPTY, at, what);
            Ok(Some(denied.only_if(false)))
        };
        let alts = found.alts();
        budget.work(alts.len() as u64)?;
        let is_object = |alt: &Alt| matches!(alt, Alt::Instance { .. });
        if alts.is_empty() || !alts.iter().all(is_object) {
            return Ok(None);
        }
        let mut unknown = None;
        let mut bytes = Bytes::default();
        // The first of the last writes, and what all of them rest on.
        let mut first = None;
        let mut rests = HypothesisSet::EMPTY;
        let mut is_certain = true;
        for one in written {
            budget.work(1)?;
            if let WrittenValue::Elsewhere(at) = one.value {
                let va = Va(u64::from(at));
                if self
                    .classes()
                    .find(ImageVa { image, va }, budget)?
                    .is_some()
                    && !self.is_table(image, at, alts, budget)?
                {
                    return unfollowed(one.at, Some(at));
                }
                continue;
            }
            let found = match &one.value {
                &WrittenValue::Address(at) => {
                    bytes.take(at);
                    Some(self.is_table(image, at, alts, budget)?)
                }
                &WrittenValue::Number(number) => {
                    bytes.take(number);
                    Some(false)
                }
                &WrittenValue::Later { number, size } => {
                    bytes.take_any(number, size);
                    continue;
                }
                WrittenValue::Register(read) => {
                    // What was written over another table is not told here.
                    for &site in read.sites() {
                        is_certain &= !self.is_replaced(trace.position(site, budget)?);
                    }
                    match self.has_table(image, trace, read, alts, budget)? {
                        None => return Ok(None),
                        found => found,
                    }
                }
                WrittenValue::Unknown => None,
                WrittenValue::Supposed { .. } => continue,
                WrittenValue::Lost | WrittenValue::Elsewhere(_) => {
                    return unfollowed(one.at, None);
                }
            };
            rests = rests.union(one.rests);
            first = first.or(Some(one));
            match found {
                Some(true) => return Ok(None),
                Some(false) => {}
                None => unknown = unknown.max(Some(one.at)),
            }
        }
        let Some(first) = first else {
            return Ok(None);
        };
        let number = number_of(trace, &first.value, budget)?;
        if bytes.is_later {
            return match unknown.is_none() && !self.can_be_made(&bytes, alts, budget)? {
                true => denied(first.at, number, rests, is_certain),
                false => Ok(None),
            };
        }
        let Some(last) = unknown else {
            return denied(first.at, number, rests, is_certain);
        };
        for source in trace.sources() {
            budget.work(1)?;
            let table = match *source {
                TableSource::Address(at) => Some(at),
                TableSource::Cell(at) => self.classes().set().images()[image].field(at, budget)?,
                TableSource::Object(at) if at <= last => return Ok(None),
                TableSource::Object(_) => None,
            };
            if let Some(table) = table
                && self.is_table(image, table, alts, budget)?
            {
                return Ok(None);
            }
        }
        denied(last, None, rests, false)
    }

    /// What denies the class of the load at `at` in the list when it gets from a field the address
    /// of an object of the module that a routine called just before left there, and the table that
    /// the file has in that object is the one of a class that the field cannot have.
    pub(super) fn changed_field(
        &self,
        image: usize,
        trace: &Trace,
        at: usize,
        budget: &mut Budget,
    ) -> Result<Option<Denial>> {
        let to = Reader::Field(trace.origins()[at].0);
        let Some(written) = trace.written(to, budget)?.first() else {
            return Ok(None);
        };
        let WrittenValue::Address(number) = written.value else {
            return Ok(None);
        };
        let object = self.answers.get(self.nodes[at].found);
        let Some((found, _)) = object.hint() else {
            return Ok(None);
        };
        let table = self.dword_at(image, number, budget)?;
        let is_another = self.is_another(image, table, found.alts(), budget)?;
        let va = written.at;
        let denied = || {
            let at = ImageVa { image, va };
            denies(object, written.rests, at, Contrary::Field(number))
        };
        Ok(is_another.then(denied))
    }

    /// What denies `object`, which is what the files declare of the place that `to` reads, when by
    /// some path the code may leave there what that cannot have. That is never certain. For a field
    /// `object` is the type of the field. A table that is not known can be of any class, but a value that comes from
    /// outside is supposed to be of the type of the field. `owner` is what has the place.
    pub(super) fn denied(
        &self,
        image: usize,
        trace: &Trace,
        to: Reader,
        object: &TypeAnswer,
        owner: &TypeAnswer,
        budget: &mut Budget,
    ) -> Result<Option<Denial>> {
        let of = object;
        let reached = trace.reached(to, budget)?;
        let (Some(_), Some((object, _))) = (reached.first(), object.hint()) else {
            return Ok(None);
        };
        let alts = object.alts();
        budget.work(alts.len() as u64)?;
        if alts.is_empty() {
            return Ok(None);
        }
        let is_field = matches!(to, Reader::Field(_));
        // The first one that is found only past a write that may end the path, and whether one of
        // those may leave what denies nothing.
        let (mut past, mut may_hold) = (None, false);
        for one in reached {
            budget.work(1)?;
            // The object of the reader can be this one only when the file has it of that class.
            if let Some(at) = one.fixed {
                let table = self.dword_at(image, at, budget)?;
                let owners = owner.hint().map_or(&[][..], |(owner, _)| owner.alts());
                if self.is_another(image, table, owners, budget)? {
                    continue;
                }
            }
            let is_admitted = match (one.value, is_field) {
                (ReachedValue::Made, _) => false,
                (ReachedValue::Cut, _) => self.is_past_limits,
                (ReachedValue::Unknown, is_field) => is_field,
                // The address of an object is no table.
                (ReachedValue::Object(table), is_field) => {
                    is_field && self.is_table(image, table, alts, budget)?
                }
                (ReachedValue::Number(number), false) => {
                    self.is_table(image, number, alts, budget)?
                }
                (ReachedValue::Number(number), true) => {
                    self.is_held(image, trace, number, alts, budget)?
                }
                (ReachedValue::Defined(site), false) => {
                    self.is_table_of(image, trace, site, alts, budget)?
                }
                (ReachedValue::Defined(site), true) => {
                    self.can_be_held(image, trace, site, alts, budget)?
                }
            };
            if is_admitted {
                may_hold |= one.may_end;
                continue;
            }
            let at = ImageVa { image, va: one.at };
            let what = match is_field {
                true => Contrary::OtherObject,
                false => Contrary::OtherTable,
            };
            let denied = denies(of, HypothesisSet::EMPTY, at, what).only_if(false);
            match one.place {
                PlaceBy::Limit if self.is_past_limits => {}
                PlaceBy::CodePast if self.is_past_limits => past = past.or(Some(denied)),
                _ => return Ok(Some(denied)),
            }
        }
        Ok(past.filter(|_| !may_hold))
    }

    /// Whether what `site` left is certain to be the table of a class that is one of `alts`.
    fn is_table_of(
        &self,
        image: usize,
        trace: &Trace,
        site: DefSite,
        alts: &[Alt],
        budget: &mut Budget,
    ) -> Result<bool> {
        let at = trace.position(site, budget)?;
        if let Origin::Cell { at, address: true } = trace.origins()[at].1
            && let Some(table) = self.fixed(image, at, budget)?
        {
            return self.is_table(image, table, alts, budget);
        }
        let node = &self.nodes[at];
        let Some((found, _)) = self.answers.get(node.found).hint() else {
            return Ok(false);
        };
        let found = found.alts();
        budget.work((found.len() * alts.len()) as u64 * JOIN_WORK)?;
        let is_one = |found: &Alt| match *found {
            Alt::Meta { class, exact } => alts.iter().any(|alt| self.is_of(class, exact, alt)),
            _ => false,
        };
        Ok(node.reason.is_none() && !found.is_empty() && found.iter().all(is_one))
    }

    /// Whether a place that has objects of `alts` can have the address `number`. That is of an
    /// object of the file with the table of one of them, or with one that the function writes there.
    /// An address that no memory can have fails before it is used.
    fn is_held(
        &self,
        image: usize,
        trace: &Trace,
        number: u32,
        alts: &[Alt],
        budget: &mut Budget,
    ) -> Result<bool> {
        const NEVER: u32 = 0x1_0000;
        if number < NEVER || number > NEVER.wrapping_neg() {
            return Ok(true);
        }
        if let Some(table) = self.dword_at(image, number, budget)?
            && table != 0
            && self.is_table(image, table, alts, budget)?
        {
            return Ok(true);
        }
        for &(at, table) in trace.objects() {
            budget.work(1)?;
            let can_be = match (at, table) {
                (Some(at), Some(table)) => {
                    at == number && self.is_table(image, table, alts, budget)?
                }
                _ if !self.is_past_limits => false,
                (None, Some(table)) => self.is_table(image, table, alts, budget)?,
                (at, None) => at == Some(number),
            };
            if can_be {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether a place that has objects of `alts` can have what `site` left. What only a candidate
    /// says of it denies nothing.
    fn can_be_held(
        &self,
        image: usize,
        trace: &Trace,
        site: DefSite,
        alts: &[Alt],
        budget: &mut Budget,
    ) -> Result<bool> {
        let at = trace.position(site, budget)?;
        if let Origin::Constant {
            value,
            part: Part::Full,
            ..
        } = trace.origins()[at].1
        {
            return self.is_held(image, trace, value, alts, budget);
        }
        let node = &self.nodes[at];
        let answer = self.answers.get(node.found);
        if self.is_refused(trace, at, budget)? {
            return Ok(false);
        }
        let TypeEvidence::Proven(_) = answer.evidence() else {
            return Ok(true);
        };
        let (None, Some((found, _))) = (node.reason, answer.hint()) else {
            return Ok(true);
        };
        budget.work((found.alts().len() * alts.len()) as u64 * 2 * JOIN_WORK)?;
        let can_be = |found: &Alt| match *found {
            Alt::Instance { class, exact } => alts.iter().any(|alt| {
                let is_above = || match *alt {
                    Alt::Instance { class: own, .. } => {
                        !exact
                            && self.is_of(
                                own,
                                true,
                                &Alt::Instance {
                                    class,
                                    exact: false,
                                },
                            )
                    }
                    _ => false,
                };
                self.is_of(class, exact, alt) || is_above()
            }),
            Alt::Meta { .. } => false,
            _ => true,
        };
        Ok(found.alts().iter().all(can_be))
    }

    /// Whether the definition at `at` is what a constructor or a cast gives back whose code was read
    /// and does not give the object that it should.
    fn is_refused(&self, trace: &Trace, at: usize, budget: &mut Budget) -> Result<bool> {
        let node = &self.nodes[at];
        let (Some(reason), Some(from)) = (
            node.reason.filter(|_| !matches!(node.role, Role::Other)),
            needed(&trace.origins()[at].1, node.role),
        ) else {
            return Ok(false);
        };
        let (why, own) = self.stopped[reason as usize];
        let is_own =
            own as usize == at && *self.answers.get(why) == TypeAnswer::unknown(Unknown::NoResult);
        // Without a class to make or to ask about, nothing says what it should give.
        Ok(is_own && self.found(trace, from, budget)?.hint().is_some())
    }

    /// What it takes for a routine to change the table of `object` before `to` reads it to the one of
    /// a class that the object cannot have, when `object` does not rest on that. The class stays,
    /// and who has the answer is told that it rests on it.
    pub(super) fn supposed(
        &self,
        image: usize,
        trace: &Trace,
        to: Reader,
        object: &TypeAnswer,
        budget: &mut Budget,
    ) -> Result<HypothesisSet> {
        let mut all = HypothesisSet::EMPTY;
        for one in trace.written(to, budget)? {
            budget.work(1)?;
            let (WrittenValue::Supposed { number, needs }, Some((found, _))) =
                (one.value, object.hint())
            else {
                continue;
            };
            let is_another = match to {
                Reader::Field(_) => {
                    let table = self.dword_at(image, number, budget)?;
                    self.is_another(image, table, found.alts(), budget)?
                }
                _ => {
                    !found.alts().is_empty()
                        && !self.is_table(image, number, found.alts(), budget)?
                }
            };
            if is_another {
                all = all.union(needs);
            }
        }
        Ok(all)
    }

    /// Finds what each load of the list rests on by [`ObjectReader::supposed`] and puts it in their
    /// answers and in those of who needs them.
    pub(super) fn suppose(
        &mut self,
        image: usize,
        trace: &Trace,
        budget: &mut Budget,
    ) -> Result<()> {
        if !trace.writes_any() {
            return Ok(());
        }
        for (at, &(site, origin)) in trace.origins().iter().enumerate() {
            budget.work(1)?;
            let Origin::Load { base, .. } = origin else {
                continue;
            };
            let object = self.found(trace, &base, budget)?;
            let table = self.supposed(image, trace, Reader::Load(site), &object, budget)?;
            let field = *self.answers.get(self.nodes[at].found);
            let field = self.supposed(image, trace, Reader::Field(site), &field, budget)?;
            let needs = table.union(field);
            if !needs.is_empty() {
                budget.push(&mut self.supposed, (at as u32, needs))?;
                budget.push(&mut self.pending, at as u32)?;
                self.nodes[at].pending = true;
            }
        }
        self.settle(image, trace, budget)
    }

    /// What the file has in the dword at `at`.
    pub(super) fn dword_at(
        &self,
        image: usize,
        at: u32,
        budget: &mut Budget,
    ) -> Result<Option<u32>> {
        self.classes().set().images()[image].field(Va(u64::from(at)), budget)
    }

    /// Whether `table` is the one of a class that was read and that is none of `alts`.
    pub(super) fn is_another(
        &self,
        image: usize,
        table: Option<u32>,
        alts: &[Alt],
        budget: &mut Budget,
    ) -> Result<bool> {
        let Some(table) = table.filter(|_| !alts.is_empty()) else {
            return Ok(false);
        };
        let va = Va(u64::from(table));
        let class = self.classes().find(ImageVa { image, va }, budget)?;
        Ok(class.is_some() && !self.is_table(image, table, alts, budget)?)
    }

    /// Whether `bytes` can be the start of the table of a class that is one of `alts`. A module that
    /// is moved keeps the first two bytes of each of its addresses.
    fn can_be_made(&self, bytes: &Bytes, alts: &[Alt], budget: &mut Budget) -> Result<bool> {
        let classes = self.classes();
        budget.work(classes.classes().len() as u64 * (1 + alts.len() as u64 * JOIN_WORK))?;
        Ok(classes.classes().any(|class| {
            let mut alts = alts.iter();
            bytes.can_be(classes.vmt(class).va.0 as u32)
                && alts.any(|alt| self.is_of(Class::Known(class), true, alt))
        }))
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

/// What a write that `rests` on this does against the class of `object` and that an object keeps its
/// table. A class that is only a candidate is no statement that the write could contradict.
fn denies(object: &TypeAnswer, rests: HypothesisSet, at: ImageVa, what: Contrary) -> Denial {
    let basis = object.basis();
    let rests = (basis.values.union(rests), basis.program);
    Denial::new(at, what, Supposition::Declared, rests).only_if(object.missing().is_none())
}

/// The number that `value` is, when one instruction gives it.
fn number_of(trace: &Trace, value: &WrittenValue, budget: &mut Budget) -> Result<Option<u32>> {
    Ok(match value {
        &(WrittenValue::Address(number) | WrittenValue::Number(number)) => Some(number),
        WrittenValue::Register(read) => match read.from.single() {
            Some(site) => match trace.origins()[trace.position(site, budget)?].1 {
                Origin::Constant {
                    value,
                    part: Part::Full,
                    ..
                } => Some(value),
                _ => None,
            },
            None => None,
        },
        _ => None,
    })
}

#[cfg(test)]
mod tests {
    use super::Bytes;

    #[test]
    fn a_number_can_put_any_of_its_bytes_in_any_part_of_a_table() {
        let mut bytes = Bytes::default();
        bytes.take(0x0040_2010);
        assert!(bytes.can_be(0x0041_2010) && !bytes.can_be(0x0040_2011));
        bytes.take_any(0x1234_5678, 2);
        for (table, can) in [
            (0x7878, true),
            (0x2056, true),
            (0x7810, true),
            (0x5634, false),
            (0x1200, false),
            (0x1020, false),
        ] {
            assert_eq!(bytes.can_be(table), can, "{table:#x}");
        }
    }
}
