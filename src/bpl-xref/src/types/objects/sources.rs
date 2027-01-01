//! What gives the class of a value, on the way back from its definition.

use super::{NOTHING, Node, Objects, Role, Through, UNDECLARED, Variable, needed, typing};
use crate::cfg::search_work;
use crate::dataflow::{DefSite, Definitions, GivesBack, Gpr, HypothesisSet, Origin, Unfollowed};
use crate::denial::Denial;
use crate::images::ImageVa;
use crate::types::{Basis, MAX_ALTS, Missing, Type, TypeAnswer, TypeEvidence, Unknown};

use crate::values::{AskedValue, Trace};
use crate::{Budget, Result, Va};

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
    /// It is the object of the constructor that the function is ([`Origin::Created`]).
    Created,
    /// The cast of `as` gave it, of the class that it received.
    Cast,
    /// It was read from the variable whose address is in this cell, by the
    /// calls that use it ([`super::Variable`]).
    Variable(ImageVa),
}

/// The sources of one definition, the nearest ones first.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Sources {
    /// At most [`MAX_ALTS`].
    pub found: Vec<(DefSite, Source)>,
    /// Whether there are others.
    pub more: bool,
    /// The loads from places of the frame on the way to them, each with the
    /// stores that it reads and whether some of it was in another place before.
    pub stored: Vec<(DefSite, Definitions, bool)>,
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
            ..Basis::FILES
        };
        let mut found = NOTHING;
        let mut entries = Vec::new();
        let mut reached = Vec::new();
        let sites = typing(self.created, &asked.read, budget)?;
        self.reach(&mut reached, sites, budget)?;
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
                        changers: trace.changers(site, budget)?,
                        ..Basis::FILES
                    });
                    self.reach(&mut reached, entry.sites(), budget)?;
                }
                (
                    _,
                    &Origin::Stored {
                        ref value,
                        nil,
                        reach,
                        program,
                        ..
                    },
                ) => {
                    basis = basis.union(Basis {
                        values: value.values,
                        reach,
                        program,
                        changers: trace.changers(site, budget)?,
                    });
                    if nil {
                        found = found.join(TypeAnswer::proven(Type::NIL, Basis::FILES));
                    }
                    self.reach(&mut reached, typing(self.created, value, budget)?, budget)?;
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

    /// Whether what the definition at `at` of [`Trace::origins`] leaves can come from the object of
    /// the constructor that the routine is.
    pub fn has_created(&self, at: usize) -> bool {
        self.nodes[at].created
    }

    /// What the body of the constructor that `site`, a definition of `trace`, calls gives back in EAX.
    pub fn gives_eax(
        &self,
        trace: &Trace,
        site: DefSite,
        budget: &mut Budget,
    ) -> Result<GivesBack> {
        let place = trace.position(site, budget)?;
        Ok(match (&trace.origins()[place].1, self.nodes[place].role) {
            (Origin::Call { arguments, .. }, Role::Constructor(_)) => {
                (arguments.as_ref()).map_or(GivesBack::Unknown, |given| given.gives_eax)
            }
            _ => GivesBack::Unknown,
        })
    }

    /// The cell of the first variable whose uses are of more than one class,
    /// among those that leave `asked`, a place in [`Trace::asked`], without a
    /// type.
    pub fn divided(
        &self,
        trace: &Trace,
        asked: usize,
        budget: &mut Budget,
    ) -> Result<Option<ImageVa>> {
        let why = TypeEvidence::Unknown(Unknown::ImportedVariable);
        let (true, Ok(value)) = (self.get(asked).evidence() == why, &trace.asked()[asked]) else {
            return Ok(None);
        };
        for &site in value.read.sites() {
            for (_, source) in self.sources(trace, site, budget)?.found {
                if let Source::Variable(cell) = source
                    && let Some(Variable::Several(..)) = self.variables.get(cell, budget)?
                {
                    return Ok(Some(cell));
                }
            }
        }
        Ok(None)
    }

    /// The variables that `found`, the type of `asked` or of a part of it, comes
    /// from. `asked` is of the routine at `start`, and what its callers were
    /// seen to pass counts too.
    pub fn through(
        &self,
        trace: &Trace,
        start: Va,
        asked: &AskedValue,
        found: &TypeAnswer,
        budget: &mut Budget,
    ) -> Result<Option<Through>> {
        let missing = found.missing();
        if missing.is_none_or(|missing| !missing.contains(Missing::VariableType)) {
            return Ok(None);
        }
        let image = self.image;
        let mut through = None;
        let mut reached = Vec::new();
        self.reach(&mut reached, asked.read.sites(), budget)?;
        let mut at = 0;
        while let Some(&site) = reached.get(at) {
            at += 1;
            let place = trace.position(site, budget)?;
            let origin = &trace.origins()[place].1;
            let one = match (site, origin) {
                (DefSite::Entry(reg), Origin::Entry) => {
                    let code = ImageVa { image, va: start };
                    let passed = self.routines.passed((code, reg), budget)?;
                    passed.and_then(|passed| passed.through)
                }
                (_, &Origin::Cell { at, .. }) => {
                    let cell = ImageVa { image, va: at };
                    match self.variables.get(cell, budget)? {
                        Some(Variable::Of(_)) => Some(Through::of(cell)),
                        _ => None,
                    }
                }
                _ => None,
            };
            through = Through::join(through, one);
            let read = needed(origin, self.nodes[place].role);
            self.reach(
                &mut reached,
                read.map_or(&[][..], |read| read.sites()),
                budget,
            )?;
        }
        Ok(through)
    }

    /// The call whose callee left another value in a place of the frame that the value of `asked`
    /// comes from, with what the place rests on.
    pub fn changed(
        &self,
        trace: &Trace,
        asked: usize,
        budget: &mut Budget,
    ) -> Result<Option<(Va, Option<HypothesisSet>)>> {
        let why = TypeEvidence::Unknown(Unknown::ChangedPlace);
        let (true, Ok(value)) = (self.get(asked).evidence() == why, &trace.asked()[asked]) else {
            return Ok(None);
        };
        let mut reached = Vec::new();
        self.reach(&mut reached, value.read.sites(), budget)?;
        let mut at = 0;
        while let Some(&site) = reached.get(at) {
            at += 1;
            let place = trace.position(site, budget)?;
            let origin = &trace.origins()[place].1;
            if let &Origin::Unfollowed(Unfollowed::Left(call, rests)) = origin {
                return Ok(Some((call, rests)));
            }
            let read = needed(origin, self.nodes[place].role);
            let read = read.map_or(&[][..], |read| read.sites());
            self.reach(&mut reached, read, budget)?;
        }
        Ok(None)
    }

    /// What the code shows against the class of `asked`, a place in [`Trace::asked`], when that is
    /// why it has none. It is certain when every way that gives the value goes through a certain
    /// one. A way that gives `nil` does not count, since a read through it fails.
    pub fn denial(
        &self,
        trace: &Trace,
        asked: usize,
        budget: &mut Budget,
    ) -> Result<Option<Denial>> {
        let why = TypeEvidence::Unknown(Unknown::Overwritten);
        let (true, Ok(value)) = (self.get(asked).evidence() == why, &trace.asked()[asked]) else {
            return Ok(None);
        };
        budget.work(search_work(self.denied_asked.len()))?;
        let by_limit = self.is_by_limit(asked, budget)?;
        let own = self
            .denied_asked
            .binary_search_by_key(&asked, |&(at, _)| at);
        if let Ok(own) = own {
            let denial = self.denied_asked[own].1.under(value.program);
            return Ok(Some(denial.only_by_limit(by_limit)));
        }
        let mut denial: Option<Denial> = None;
        let mut is_every = true;
        let mut reached = Vec::new();
        let sites = typing(self.created, &value.read, budget)?;
        self.reach(&mut reached, sites, budget)?;
        let mut at = 0;
        while let Some(&site) = reached.get(at) {
            at += 1;
            let place = trace.position(site, budget)?;
            let node = &self.nodes[place];
            if let Some(one) = self.denied_at(place) {
                denial = Some(denial.map_or(one, |denial| denial.or(one)));
                continue;
            }
            let origin = &trace.origins()[place].1;
            match needed(origin, node.role) {
                Some(read) => {
                    let sites = typing(self.created, read, budget)?;
                    is_every &= !sites.is_empty();
                    self.reach(&mut reached, sites, budget)?;
                }
                None => is_every &= matches!(origin, Origin::Constant { value: 0, .. }),
            }
        }
        let denial = denial.map(|denial| denial.only_if(is_every).under(value.program));
        Ok(denial.map(|denial| denial.only_by_limit(by_limit)))
    }

    /// Whether only a limit of the search for the writes of the function took the class of `asked`, a
    /// place in [`Trace::asked`].
    pub fn is_by_limit(&self, asked: usize, budget: &mut Budget) -> Result<bool> {
        if self.held.is_empty() {
            return Ok(false);
        }
        budget.work(search_work(self.held.len()))?;
        let why = TypeEvidence::Unknown(Unknown::Overwritten);
        Ok(self.get(asked).evidence() == why && self.held.binary_search(&asked).is_ok())
    }

    /// What denies the definition at `place` itself, and not one that it needs.
    fn denied_at(&self, place: usize) -> Option<Denial> {
        let reason = self.nodes[place].reason? as usize;
        let first = self.stopped.len() - self.denied.len();
        let own = self.stopped[reason].1 as usize == place;
        reason
            .checked_sub(first)
            .filter(|_| own)
            .map(|at| self.denied[at])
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
            if let &Origin::Stored { stores, moved, .. } = origin {
                budget.push(&mut sources.stored, (site, stores, moved))?;
            }
            let source = match (origin, role) {
                (Origin::Entry, _) => Some(Source::Received),
                (Origin::Constant { value: 0, .. }, _) => None,
                (&Origin::Cell { at, .. }, _) => {
                    let image = self.image;
                    let cell = ImageVa { image, va: at };
                    Some(match self.variables.get(cell, budget)? {
                        None | Some(Variable::Unknown) => Source::Reference,
                        Some(_) => Source::Variable(cell),
                    })
                }
                (Origin::Constant { .. }, _) => Some(Source::Reference),
                (Origin::Load { disp, .. }, _) => (*disp != 0).then_some(Source::Field),
                (Origin::Created, _) => Some(Source::Created),
                (Origin::Call { .. }, Role::Constructor(_)) => Some(Source::Constructor),
                (Origin::Call { .. }, Role::AsClass(_)) => Some(Source::Cast),
                (
                    Origin::Held { .. }
                    | Origin::Stored { .. }
                    | Origin::Call { .. }
                    | Origin::Unfollowed(_),
                    _,
                ) => None,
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
