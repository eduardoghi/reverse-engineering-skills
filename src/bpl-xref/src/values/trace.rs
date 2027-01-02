//! Where the objects that a function uses come from.
//!
//! A [`Trace`] is a list for one function, closed over what its answers need. It has the
//! definitions of each register asked and, for each definition, the instruction that made it
//! with the definitions of the registers that this instruction read. Following a value from a
//! field to the object that has it, and from there on, reads the list and not the code.
//!
//! It speaks only of the executions that start at its function. An address that another
//! function also reaches has one trace for each of them.

use super::NotAnalyzed;
use super::definition::{DefEvidence, DefinitionQuery};
use crate::abi::Target;
use crate::cfg::search_work;
use crate::dataflow::{
    DefSite, DegradeCause, HypothesisSet, Origin, Pointed, Reached, Reaching, Reader, TableSource,
    Whole, Written,
};
use crate::locate::Exhaustion;
use crate::program::ProgramSet;
use crate::sorting::sort_by_key;
use crate::{Budget, Error, Result, Va};

/// A register asked at a point, with the hypotheses of reaching it. Who gets to the point has
/// been through the definitions that it uses, so the reads behind them add none.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AskedValue {
    pub read: Reaching,
    pub reach: HypothesisSet,
    /// What the definitions suppose about the program, as in [`DefEvidence::Proven`]. The reads
    /// behind them are of the same flow.
    pub program: ProgramSet,
}

/// Why a function has no list, or a point of it no definitions.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Refusal {
    /// The flow or its final states do not allow facts.
    Degraded(DegradeCause),
    /// A quota stopped the work before the list was closed.
    Incomplete(Exhaustion),
    NotAnalyzed(NotAnalyzed),
}

/// The list of one function.
#[derive(Clone, Debug)]
pub struct Trace {
    function: Va,
    asked: Vec<std::result::Result<AskedValue, Refusal>>,
    given: Vec<Pointed>,
    whole: Whole,
    /// By the definition, in order, with only the loads that have some.
    changers: Vec<(DefSite, Pointed)>,
    /// In order and without repetition.
    origins: Vec<(DefSite, Origin)>,
    /// By what reads there.
    written: Vec<Written>,
    sources: Vec<TableSource>,
    /// By what reads there.
    reached: Vec<Reached>,
    objects: Vec<(Option<u32>, Option<u32>)>,
    is_cut: bool,
}

/// What there is of one function, lent to a [`TraceReader`].
#[derive(Clone, Copy, Debug)]
pub struct Traced<'t> {
    pub function: Va,
    /// The questions about it, in order and without repetition.
    pub queries: &'t [DefinitionQuery],
    /// The list, whose questions are those of `queries`.
    pub list: std::result::Result<&'t Trace, Refusal>,
}

/// Receives the lists, one function at a time.
pub trait TraceReader {
    /// Whether a list follows what the call to `target` receives. Each call that a list needs
    /// asks once, except the one of an [`Origin::Created`].
    fn wants(&mut self, target: Target, budget: &mut Budget) -> Result<bool>;

    /// The hypotheses and the suppositions under which the lists go on through the places of the
    /// frame whose value the dataflow does not know ([`crate::dataflow::Origin::Stored`]).
    /// Without them they end there. The answer is the same for all the lists of a reader.
    fn past(&self) -> Option<(HypothesisSet, ProgramSet)> {
        None
    }

    /// Reads what there is of a function. An error ends the lists.
    fn read(&mut self, traced: Traced<'_>, budget: &mut Budget) -> Result<()>;
}

/// What a list says of the writes of its function.
pub(super) struct Lists<'l> {
    pub written: &'l mut Vec<Written>,
    pub sources: &'l mut Vec<TableSource>,
    pub reached: &'l mut Vec<Reached>,
    pub objects: &'l mut Vec<(Option<u32>, Option<u32>)>,
    pub is_cut: bool,
}

impl Trace {
    /// An empty list, whose memory the next ones use.
    pub(crate) fn empty() -> Self {
        Self {
            function: Va(0),
            asked: Vec::new(),
            given: Vec::new(),
            whole: Whole::default(),
            changers: Vec::new(),
            origins: Vec::new(),
            written: Vec::new(),
            sources: Vec::new(),
            reached: Vec::new(),
            objects: Vec::new(),
            is_cut: false,
        }
    }

    /// Takes the place of the list before with `origins`, one for each definition in it, and
    /// `lists`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn refill(
        &mut self,
        function: Va,
        given: &[Pointed],
        whole: Whole,
        changers: &mut Vec<(DefSite, Pointed)>,
        asked: impl ExactSizeIterator<Item = std::result::Result<AskedValue, Refusal>>,
        origins: &mut Vec<(DefSite, Origin)>,
        lists: Lists<'_>,
        budget: &mut Budget,
    ) -> Result<()> {
        budget.sort(origins.len())?;
        budget.sort(changers.len())?;
        budget.work(asked.len() as u64)?;
        self.function = function;
        self.whole = whole;
        self.asked.clear();
        super::grow(budget, &mut self.asked, asked.len())?;
        self.asked.extend(asked);
        std::mem::swap(&mut self.changers, changers);
        sort_by_key(&mut self.changers, budget, |&(site, _)| site)?;
        self.given.clear();
        super::grow(budget, &mut self.given, given.len())?;
        self.given.extend_from_slice(given);
        std::mem::swap(&mut self.origins, origins);
        sort_by_key(&mut self.origins, budget, |&(site, _)| site)?;
        std::mem::swap(&mut self.written, lists.written);
        std::mem::swap(&mut self.sources, lists.sources);
        std::mem::swap(&mut self.objects, lists.objects);
        self.is_cut = lists.is_cut;
        budget.sort(self.written.len())?;
        sort_by_key(&mut self.written, budget, |one| (one.to, one.at))?;
        std::mem::swap(&mut self.reached, lists.reached);
        budget.sort(self.reached.len())?;
        sort_by_key(&mut self.reached, budget, |one| (one.to, one.at))?;
        Ok(())
    }

    /// The list of `origins`, in any order, which have to give once each definition that one of
    /// them reads or that was asked.
    #[cfg(test)]
    pub(crate) fn new(
        function: Va,
        asked: Vec<AskedValue>,
        mut origins: Vec<(DefSite, Origin)>,
        budget: &mut Budget,
    ) -> Result<Self> {
        let mut trace = Self::empty();
        trace.refill(
            function,
            &[],
            Whole::default(),
            &mut Vec::new(),
            asked.into_iter().map(Ok),
            &mut origins,
            Lists {
                written: &mut Vec::new(),
                sources: &mut Vec::new(),
                reached: &mut Vec::new(),
                objects: &mut Vec::new(),
                is_cut: false,
            },
            budget,
        )?;
        trace.check(budget)?;
        Ok(trace)
    }

    /// The list, with the point asked at `at` refused.
    #[cfg(test)]
    pub(crate) fn refusing(mut self, at: usize, why: Refusal) -> Self {
        self.asked[at] = Err(why);
        self
    }

    /// Whether every definition that is read is in the list, once.
    #[cfg(test)]
    pub(crate) fn check(&self, budget: &mut Budget) -> Result<()> {
        let origins = self.origins.iter().map(|(site, _)| site);
        if !origins.is_sorted_by(|one, two| one < two) {
            return Err(Error::Malformed("a definition with two origins"));
        }
        let mut reads: Vec<Reaching> = self
            .asked
            .iter()
            .flatten()
            .map(|asked| asked.read)
            .collect();
        for (_, origin) in &self.origins {
            match origin {
                Origin::Load { base, .. }
                | Origin::Held { entry: base, .. }
                | Origin::Stored { value: base, .. } => reads.push(*base),
                Origin::Call {
                    arguments: Some(arguments),
                    ..
                } => reads.extend([arguments.eax, arguments.edx]),
                _ => {}
            }
        }
        for site in reads.iter().flat_map(|read| read.from.sites()) {
            self.position(*site, budget)?;
        }
        Ok(())
    }

    pub fn function(&self) -> Va {
        self.function
    }

    /// What the function does that no definition says. A write in the table of a class is seen only
    /// when the session watches them.
    pub(crate) fn whole(&self) -> Whole {
        self.whole
    }

    /// The registers asked, in the order of the questions.
    pub fn asked(&self) -> &[std::result::Result<AskedValue, Refusal>] {
        &self.asked
    }

    /// The arguments whose address the callee receives, for the question at `at` right before a
    /// call.
    pub(crate) fn given(&self, at: usize) -> Pointed {
        self.given.get(at).copied().unwrap_or_default()
    }

    /// The addresses that deny what `site`, a load, finds when a caller gives one of them.
    pub(crate) fn changers(&self, site: DefSite, budget: &mut Budget) -> Result<Pointed> {
        if self.changers.is_empty() {
            return Ok(Pointed::NONE);
        }
        budget.work(search_work(self.changers.len()) + 1)?;
        let at = self.changers.binary_search_by_key(&site, |&(of, _)| of);
        Ok(at.map_or(Pointed::NONE, |at| self.changers[at].1))
    }

    /// Every definition that an answer can need, in order.
    pub fn origins(&self) -> &[(DefSite, Origin)] {
        &self.origins
    }

    /// Whether the function has writes that [`Trace::written`] gives.
    pub(crate) fn writes_any(&self) -> bool {
        !self.written.is_empty()
    }

    /// The last tables written in the object that `to` reads, none unless every way to `to` has
    /// one.
    pub(crate) fn written(&self, to: Reader, budget: &mut Budget) -> Result<&[Written]> {
        if self.written.is_empty() {
            return Ok(&[]);
        }
        budget.work(2 * search_work(self.written.len()))?;
        let first = self.written.partition_point(|one| {
            crate::look();
            one.to < to
        });
        let count = self.written[first..].partition_point(|one| {
            crate::look();
            one.to == to
        });
        Ok(&self.written[first..first + count])
    }

    /// Whether [`Trace::reached`] gives something for some reader.
    pub(crate) fn reaches_any(&self) -> bool {
        !self.reached.is_empty()
    }

    /// Whether a limit of the search for the writes says part of [`Trace::reached`] or of
    /// [`Trace::objects`].
    pub(crate) fn is_cut(&self) -> bool {
        self.is_cut
    }

    /// What some path may leave in the place that `to` reads, in the order of the instructions.
    pub(crate) fn reached(&self, to: Reader, budget: &mut Budget) -> Result<&[Reached]> {
        if self.reached.is_empty() {
            return Ok(&[]);
        }
        budget.work(2 * search_work(self.reached.len()))?;
        let first = self.reached.partition_point(|one| {
            crate::look();
            one.to < to
        });
        let count = self.reached[first..].partition_point(|one| {
            crate::look();
            one.to == to
        });
        Ok(&self.reached[first..first + count])
    }

    /// The tables that the function writes at fixed addresses, after the address, when
    /// [`Trace::reached`] has an address put in a field. A limit that ended the search for one of the
    /// two leaves `None`.
    pub(crate) fn objects(&self) -> &[(Option<u32>, Option<u32>)] {
        &self.objects
    }

    /// Where a table that was written and is not known can come from.
    pub(crate) fn sources(&self) -> &[TableSource] {
        &self.sources
    }

    /// The place of `site` in [`Trace::origins`].
    pub(crate) fn position(&self, site: DefSite, budget: &mut Budget) -> Result<usize> {
        budget.work(search_work(self.origins.len()) + 1)?;
        self.origins
            .binary_search_by(|(origin, _)| {
                crate::look();
                origin.cmp(&site)
            })
            .map_err(|_| Error::Malformed("a definition without an origin"))
    }
}

impl DefEvidence {
    /// Why there is no list, `None` for a proof.
    pub(super) fn refusal(self) -> Option<Refusal> {
        match self {
            DefEvidence::Proven { .. } => None,
            DefEvidence::Degraded(cause) => Some(Refusal::Degraded(cause)),
            DefEvidence::Incomplete(cause) => Some(Refusal::Incomplete(cause)),
            DefEvidence::NotAnalyzed(cause) => Some(Refusal::NotAnalyzed(cause)),
        }
    }
}
