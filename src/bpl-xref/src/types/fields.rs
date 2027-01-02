//! The class of what a field of an object has.

use super::{Alt, Basis, Class, ConflictSide, EntryReader, Type, TypeAnswer, Unknown};
use crate::cfg::search_work;
use crate::classes::{ClassId, ClassLink, ClassWorld};
use crate::images::ImageVa;
use crate::program::{ProgramSet, Supposition};
use crate::sorting::sort_by_key;
use crate::symbols::TableState;
use crate::{Budget, Result, Va};

/// The published fields of the classes that were asked about, each table read
/// once.
pub(super) struct Fields {
    /// For each class, where its fields are, after its first question.
    known: Vec<Option<Published>>,
    /// The offset, the position in the table and the cell of the class of each
    /// field. Those of a class are in order.
    fields: Vec<(u32, u32, Option<Va>)>,
}

#[derive(Clone, Copy)]
struct Published {
    first: u32,
    count: u32,
    /// Whether the table was read to its end.
    whole: bool,
}

/// A load at or past this offset from `nil` is not known to fail.
pub(super) const NIL_REACH: i32 = 0x1_0000;

impl Fields {
    pub(super) fn new(classes: &ClassWorld<'_, '_>, budget: &mut Budget) -> Result<Self> {
        let count = classes.classes().len();
        budget.work(count as u64)?;
        let mut known = Vec::new();
        budget.allocate(&mut known, count)?;
        known.resize(count, None);
        Ok(Self {
            known,
            fields: Vec::new(),
        })
    }

    /// What an object of `class`, or of one below it unless `exact`, has at
    /// `offset`, which is not that of its VMT.
    pub(super) fn at(
        &mut self,
        entries: &mut EntryReader<'_, '_, '_>,
        (class, exact): (Class, bool),
        offset: u32,
        budget: &mut Budget,
    ) -> Result<TypeAnswer> {
        let Class::Known(class) = class else {
            return Ok(TypeAnswer::unknown(Unknown::NoField));
        };
        let classes = entries.classes();
        if exact && !fits(classes, class, offset, budget)? {
            let object = TypeAnswer::proven(
                Type::of(Alt::Instance {
                    class: Class::Known(class),
                    exact,
                }),
                Basis::FILES,
            );
            return Ok(TypeAnswer::conflict(object.side(), ConflictSide::NotKnown));
        }
        let mut program = ProgramSet::of(Supposition::PublishedField);
        let mut found: Option<TypeAnswer> = None;
        let mut at = class;
        // The whole line, since a file can give one offset to two fields.
        loop {
            let published = self.published(classes, at, budget)?;
            if !published.whole {
                return Ok(TypeAnswer::unknown(Unknown::NoField));
            }
            budget.work(search_work(published.count as usize) + 1)?;
            let first = published.first as usize;
            let fields = &self.fields[first..first + published.count as usize];
            let first = fields.partition_point(|&(place, ..)| {
                crate::look();
                place < offset
            });
            for &(place, _, cell) in &fields[first..] {
                budget.work(1)?;
                crate::look();
                if place != offset {
                    break;
                }
                let field = match cell {
                    Some(cell) => {
                        let image = classes.vmt(at).image;
                        entries.class_at(ImageVa { image, va: cell }, budget)?
                    }
                    None => Err(Unknown::ClassNotRead),
                };
                let field = match field {
                    Ok((class, own)) => {
                        let object = Type::of(Alt::Instance {
                            class,
                            exact: false,
                        });
                        let object = object.join(&Type::NIL).unwrap_or(object);
                        TypeAnswer::proven(object, Basis::on(own.union(program)))
                    }
                    Err(why) => TypeAnswer::unknown(why),
                };
                match found {
                    None => found = Some(field),
                    Some(before)
                        if before.hint().map(|(found, _)| found)
                            == field.hint().map(|(found, _)| found) => {}
                    Some(before) => {
                        return Ok(TypeAnswer::conflict(before.side(), field.side()));
                    }
                }
            }
            match classes.parent(at) {
                Some(ClassLink::Known(parent)) => {
                    at = parent.fact;
                    program = program.union(parent.program);
                }
                // The line goes on where no field can be seen. Those seen are
                // below it, and no class puts a field over one of its parent.
                Some(ClassLink::External(_) | ClassLink::Invalid(_)) | None => break,
            }
        }
        Ok(found.unwrap_or(TypeAnswer::unknown(Unknown::NoField)))
    }

    fn published(
        &mut self,
        classes: &ClassWorld<'_, '_>,
        class: ClassId,
        budget: &mut Budget,
    ) -> Result<Published> {
        if let Some(published) = self.known[class.index()] {
            return Ok(published);
        }
        let ImageVa { image, va } = classes.vmt(class);
        let tables = &classes.set().images()[image];
        let table =
            tables
                .classes()
                .published_fields(tables.view(), tables.imports(), va, budget)?;
        let first = self.fields.len();
        for (at, field) in table.fields.iter().enumerate() {
            let field = (field.offset, at as u32, field.class_cell());
            budget.push(&mut self.fields, field)?;
        }
        budget.sort(table.fields.len())?;
        sort_by_key(&mut self.fields[first..], budget, |&(place, at, _)| {
            (place, at)
        })?;
        let published = Published {
            first: first as u32,
            count: table.fields.len() as u32,
            whole: matches!(
                table.status.state(),
                TableState::Absent | TableState::Complete
            ),
        };
        self.known[class.index()] = Some(published);
        Ok(published)
    }
}

/// Whether the objects of `class` have a dword at `offset`, also when their
/// size cannot be read.
fn fits(
    classes: &ClassWorld<'_, '_>,
    class: ClassId,
    offset: u32,
    budget: &mut Budget,
) -> Result<bool> {
    let ImageVa { image, va } = classes.vmt(class);
    let tables = &classes.set().images()[image];
    let Some(place) =
        va.0.checked_add_signed(i64::from(tables.classes().size_offset()))
    else {
        return Ok(true);
    };
    let size = tables.field(Va(place), budget)?;
    Ok(size.is_none_or(|size| size == 0 || u64::from(offset) + 4 <= u64::from(size)))
}
