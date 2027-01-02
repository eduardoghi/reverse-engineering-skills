//! What gives the class of a value, on the way back from its definition.

use super::{Node, Objects, Role, needed};
use crate::dataflow::{DefSite, Origin};
use crate::types::MAX_ALTS;
use crate::values::Trace;
use crate::{Budget, Result};

/// How a definition says of what class its value is.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Source {
    /// The routine received it, and declares its class
    /// ([`crate::types::EntryReader::declaration`]).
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

impl Objects<'_> {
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
            budget.work(1 + (read.len() * reached.len()) as u64)?;
            for &site in read {
                if !reached.contains(&site) {
                    budget.push(&mut reached, site)?;
                }
            }
        }
        Ok(sources)
    }
}
