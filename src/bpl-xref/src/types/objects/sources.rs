//! What gives the class of a value, on the way back from its definition.

use super::{NOTHING, Node, Objects, Role, UNDECLARED, needed};
use crate::dataflow::{DefSite, Gpr, Origin};
use crate::types::{Basis, MAX_ALTS, TypeAnswer};
use crate::values::{AskedValue, Trace};
use crate::{Budget, Result};

/// How a definition says of what class its value is.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Source {
    /// The routine received it, and declares its class
    /// ([`crate::types::EntryReader::declaration`]) or has callers that say it
    /// ([`crate::types::ObjectReader::passed`]).
    Received,
    /// It is the reference of a class, by the address of its VMT or by the
    /// cell that has it.
    Reference,
    /// It was read from a published field of an object.
    Field,
    /// A constructor gave it, of the class or for the object that it received.
    Constructor,
    /// The cast of `as` gave it, of the class that it received.
    Cast,
}

/// The sources of one definition, the nearest ones first.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Sources {
    /// At most [`MAX_ALTS`].
    pub found: Vec<(DefSite, Source)>,
    /// Whether there are others.
    pub more: bool,
}

/// What a value is when part of it is what the routine received and does not
/// declare.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Handed {
    /// The type of the other parts, with what the whole rests on.
    pub found: TypeAnswer,
    /// The registers that it was received in, each one once.
    pub entries: Vec<Gpr>,
}

impl Objects<'_> {
    /// Splits the value of `asked` into what the routine received undeclared,
    /// unchanged, and the rest. `None` when the rest has no type or when
    /// nothing was received so.
    pub fn handed(
        &self,
        trace: &Trace,
        asked: &AskedValue,
        budget: &mut Budget,
    ) -> Result<Option<Handed>> {
        let mut basis = Basis {
            values: asked.read.values,
            reach: asked.reach,
            program: asked.program,
        };
        let mut found = NOTHING;
        let mut entries = Vec::new();
        let mut reached = Vec::new();
        self.reach(&mut reached, asked.read.sites(), budget)?;
        let mut at = 0;
        while let Some(&site) = reached.get(at) {
            at += 1;
            budget.work(super::JOIN_WORK)?;
            let place = trace.position(site, budget)?;
            let node = &self.nodes[place];
            let Some(reason) = node.reason else {
                found = found.join(*self.answers.get(node.found));
                continue;
            };
            match (site, &trace.origins()[place].1) {
                (DefSite::Entry(reg), Origin::Entry) => {
                    let (why, _) = self.stopped[reason as usize];
                    if self.answers.get(why).evidence() != UNDECLARED {
                        return Ok(None);
                    }
                    budget.push(&mut entries, reg)?;
                }
                (_, Origin::Held { entry, reach }) if !entry.sites().is_empty() => {
                    basis = basis.union(Basis {
                        values: entry.values,
                        reach: *reach,
                        ..Basis::FILES
                    });
                    self.reach(&mut reached, entry.sites(), budget)?;
                }
                _ => return Ok(None),
            }
        }
        if entries.is_empty() || found.hint().is_none() {
            return Ok(None);
        }
        let found = found.under(basis);
        Ok(Some(Handed { found, entries }))
    }

    /// The registers that `asked`, a place in [`Trace::asked`], has no type for
    /// only because the routine does not declare what it received in them.
    /// Empty when it has a type or lacks one for another reason too.
    pub fn undeclared(&self, trace: &Trace, asked: usize, budget: &mut Budget) -> Result<Vec<Gpr>> {
        let mut entries = Vec::new();
        let (UNDECLARED, Ok(value)) = (self.get(asked).evidence(), &trace.asked()[asked]) else {
            return Ok(entries);
        };
        let mut reached = Vec::new();
        self.reach(&mut reached, value.read.sites(), budget)?;
        let mut at = 0;
        while let Some(&site) = reached.get(at) {
            at += 1;
            let place = trace.position(site, budget)?;
            let Node { role, reason, .. } = self.nodes[place];
            // Nothing that has a type leads to one that has none.
            if reason.is_none() {
                continue;
            }
            let origin = &trace.origins()[place].1;
            if let (DefSite::Entry(reg), Origin::Entry) = (site, origin) {
                budget.push(&mut entries, reg)?;
            }
            let read = needed(origin, role).map_or(&[][..], |read| read.sites());
            self.reach(&mut reached, read, budget)?;
        }
        Ok(entries)
    }

    /// Adds to `reached` those of `sites` that it does not have.
    fn reach(
        &self,
        reached: &mut Vec<DefSite>,
        sites: &[DefSite],
        budget: &mut Budget,
    ) -> Result<()> {
        budget.work(1 + (sites.len() * reached.len()) as u64)?;
        for &site in sites {
            if !reached.contains(&site) {
                budget.push(reached, site)?;
            }
        }
        Ok(())
    }

    /// What gives the class of what `site`, a definition of `trace`, leaves,
    /// and the class of what it was found through. A value that is `nil` has
    /// none. Each source leads to a few definitions only and the walk stops at
    /// the first one past the limit, so it does not grow with the function.
    pub fn sources(&self, trace: &Trace, site: DefSite, budget: &mut Budget) -> Result<Sources> {
        let mut sources = Sources::default();
        budget.allocate(&mut sources.found, MAX_ALTS)?;
        let mut reached = Vec::new();
        budget.push(&mut reached, site)?;
        let mut at = 0;
        while let Some(&site) = reached.get(at) {
            at += 1;
            let place = trace.position(site, budget)?;
            let (_, origin) = &trace.origins()[place];
            let Node { role, .. } = self.nodes[place];
            let source = match (origin, role) {
                (Origin::Entry, _) => Some(Source::Received),
                (Origin::Constant { value: 0, .. }, _) => None,
                (Origin::Constant { .. } | Origin::Cell { .. }, _) => Some(Source::Reference),
                (Origin::Load { disp, .. }, _) => (*disp != 0).then_some(Source::Field),
                (Origin::Call { .. }, Role::Constructor(_)) => Some(Source::Constructor),
                (Origin::Call { .. }, Role::AsClass(_)) => Some(Source::Cast),
                (Origin::Held { .. } | Origin::Call { .. } | Origin::Unfollowed(_), _) => None,
            };
            if let Some(source) = source {
                if sources.found.len() == MAX_ALTS {
                    sources.more = true;
                    break;
                }
                sources.found.push((site, source));
            }
            let read = needed(origin, role).map_or(&[][..], |read| read.sites());
            self.reach(&mut reached, read, budget)?;
        }
        Ok(sources)
    }
}
