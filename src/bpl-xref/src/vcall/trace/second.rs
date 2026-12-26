//! The calls whose class only the callers of their function can say, asked
//! again when every call already has its answer.
//!
//! What this spends, no first answer needed. A quota that ends here leaves
//! those as they are ([`Outcome::Unread`]).

use super::{Asked, Trace, Traced, Tracer, Turn};
use crate::analysis::{Analysis, AnalysisError};
use crate::callers::{CLOSED, Param};
use crate::cfg::search_work;
use crate::classes::ClassWorld;
use crate::locate::Exhaustion;
use crate::types::ObjectReader;
use crate::vcall::passed::{self, Needs, Said};
use crate::vcall::{VcallOptions, analysis_quota};
use crate::{Budget, Error, Va};

/// What came of asking a call again.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::vcall) enum Outcome {
    /// Not asked yet, or cut by the quota that ended the rest.
    Waiting,
    /// The callers say nothing of the class.
    Same,
    /// They do, and the second trace has the answer.
    Better,
    /// A quota that stops only this one ended before that.
    Unread(Exhaustion),
}

/// The calls asked again.
#[derive(Default)]
pub(in crate::vcall) struct Second {
    /// Only those with [`Outcome::Better`] have an answer here.
    pub trace: Trace,
    /// The position in the first trace of each site of this one, in ascending
    /// order, with what came of it.
    sites: Vec<(usize, Outcome)>,
    /// The quota that ended the questions.
    pub stop: Option<Exhaustion>,
}

impl Second {
    /// The one of a run whose quota `cause` ended before the callers.
    pub fn stopped(cause: Exhaustion) -> Self {
        Self {
            stop: Some(cause),
            ..Self::default()
        }
    }

    /// What came of the site at `at` of the first trace, one that only the
    /// callers may say the class of, and its position here.
    pub fn outcome(&self, at: usize) -> (usize, Outcome) {
        let found = self.sites.binary_search_by_key(&at, |&(first, _)| first);
        let (here, outcome) = match found {
            Ok(here) => (here, self.sites[here].1),
            Err(_) => (0, Outcome::Waiting),
        };
        match (outcome, self.stop) {
            (Outcome::Waiting, Some(cause)) => (here, Outcome::Unread(cause)),
            (Outcome::Waiting, None) => (here, Outcome::Same),
            _ => (here, outcome),
        }
    }

    /// The positions here of the sites with a better answer, one for each of
    /// `sites`, positions in the first trace in ascending order.
    pub fn better(&self, sites: &[usize], budget: &mut Budget) -> Result<Vec<usize>, Error> {
        let mut better = Vec::new();
        budget.work(sites.len() as u64 * search_work(self.sites.len()))?;
        for &at in sites {
            if let (here, Outcome::Better) = self.outcome(at) {
                budget.push(&mut better, here)?;
            }
        }
        Ok(better)
    }
}

/// Asks the callers for the calls of `first` that need them, in the order in
/// which those were asked.
pub(in crate::vcall) fn ask<'w, 's, 'a>(
    analysis: &mut Analysis<'a, '_>,
    classes: &'w ClassWorld<'s, 'a>,
    objects: &mut ObjectReader<'w, 's, 'a>,
    first: &Trace,
    options: &VcallOptions,
) -> Result<Second, AnalysisError> {
    let mut second = Second::default();
    if let Err(error) = second.fill(analysis, classes, objects, first, options) {
        second.stop = Some(analysis_quota(error)?);
    }
    Ok(second)
}

/// Whether a call of `trace` needs its callers and `options` let them say it.
pub(in crate::vcall) fn is_wanted(trace: &Trace, options: &VcallOptions) -> bool {
    let mut facts = trace.sites.iter().filter_map(|(_, one)| one.facts.as_ref());
    CLOSED.is_subset(options.accepted.program) && facts.any(|facts| facts.undeclared)
}

impl Second {
    fn fill<'w, 's, 'a>(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        classes: &'w ClassWorld<'s, 'a>,
        objects: &mut ObjectReader<'w, 's, 'a>,
        first: &Trace,
        options: &VcallOptions,
    ) -> Result<(), AnalysisError> {
        let budget = analysis.budget();
        budget.work(first.sites.len() as u64)?;
        let undeclared = |at: usize| {
            let facts = first.sites[at].1.facts.as_ref();
            facts.is_some_and(|facts| facts.undeclared)
        };
        let unanswered = Traced {
            text: (0, 0),
            facts: None,
        };
        for at in (0..first.sites.len()).filter(|&at| undeclared(at)) {
            budget.push(&mut self.sites, (at, Outcome::Waiting))?;
            budget.push(&mut self.trace.sites, (first.sites[at].0, unanswered))?;
        }
        let mut turns: Vec<Turn> = Vec::new();
        budget.work(first.turns.len() as u64 * search_work(self.sites.len()))?;
        budget.allocate(&mut turns, self.sites.len())?;
        turns.extend(first.turns.iter().filter_map(|&turn| {
            let at = self.sites.binary_search_by_key(&turn.at, |&(at, _)| at);
            at.ok().map(|at| Turn { at, ..turn })
        }));
        let trace = std::mem::take(&mut self.trace);
        let mut tracer = Tracer::new(analysis, trace, classes, Some(objects), options)?;
        let mut rest = &turns[..];
        let mut done = Ok(());
        while !rest.is_empty() && self.stop.is_none() && done.is_ok() {
            let functions = rest.chunk_by(|one, next| one.start == next.start);
            let count = functions.take(options.lot.max(1)).map(<[Turn]>::len).sum();
            let (lot, others) = rest.split_at(count);
            rest = others;
            done = self.lot(&mut tracer, analysis, first, lot);
        }
        self.trace = tracer.trace;
        done
    }

    /// Asks the callers for the sites of `lot`. A site that this does not get to
    /// is left waiting.
    fn lot<'a>(
        &mut self,
        tracer: &mut Tracer<'_, '_, '_, 'a>,
        analysis: &mut Analysis<'a, '_>,
        first: &Trace,
        lot: &[Turn],
    ) -> Result<(), AnalysisError> {
        let mut asked: Vec<Asked> = Vec::new();
        analysis.budget().allocate(&mut asked, lot.len())?;
        for &Turn { at, .. } in lot {
            let facts = first.sites[self.sites[at].0].1.facts;
            let Some(function) = facts.and_then(|facts| facts.function) else {
                continue;
            };
            match analysis.may_know_callers(function.start)? {
                Ok(true) => {}
                Ok(false) => {
                    self.sites[at].1 = Outcome::Same;
                    continue;
                }
                Err(cause) if cause.spent() => {
                    self.stop = Some(cause);
                    return Ok(());
                }
                Err(cause) => {
                    self.sites[at].1 = Outcome::Unread(cause);
                    continue;
                }
            }
            let site = tracer.trace.sites[at].0;
            if let Ok((text, call)) = tracer.read(site, analysis.budget())? {
                asked.push(Asked {
                    at,
                    site,
                    text: tracer.trace.push_text(&text, analysis.budget())?,
                    call,
                    function: function.start,
                    gap: function.gap,
                });
            }
        }
        let Some(objects) = tracer.objects.as_deref_mut() else {
            return Err(Error::Malformed("callers without the types").into());
        };
        analysis.budget().sort(asked.len())?;
        asked.sort_unstable_by_key(|one| (one.function, one.site));
        let queries = asked
            .iter()
            .map(|one| (one.function, one.site, one.call.base));
        let needs = passed::needs(analysis, objects, queries)?;
        let mut wanted: Vec<(Va, Param)> = Vec::new();
        for (one, needs) in asked.iter().zip(&needs) {
            let Needs::Callers(params) = needs else {
                continue;
            };
            for param in params.iter() {
                let pair = (one.function, param);
                analysis.budget().push(&mut wanted, pair)?;
            }
        }
        if let Some(cause) = passed::read(analysis, objects, &wanted)? {
            self.stop = Some(cause);
            return Ok(());
        }
        let mut better: Vec<Asked> = Vec::new();
        analysis.budget().allocate(&mut better, asked.len())?;
        for (one, needs) in asked.iter().zip(&needs) {
            let said = match *needs {
                Needs::Callers(params) => {
                    passed::say(objects, one.function, params, analysis.budget())?
                }
                Needs::Nothing => Said::Type,
                Needs::Stopped(cause) => Said::Stopped(cause),
            };
            match said {
                Said::Type => better.push(*one),
                Said::Nothing => self.sites[one.at].1 = Outcome::Same,
                Said::Stopped(cause) if cause.spent() => {
                    self.stop = Some(cause);
                    return Ok(());
                }
                Said::Stopped(cause) => self.sites[one.at].1 = Outcome::Unread(cause),
            }
        }
        let stop = tracer.answer(analysis, &mut better)?;
        for one in &better {
            let Some(facts) = tracer.trace.sites[one.at].1.facts else {
                continue;
            };
            self.sites[one.at].1 = match facts.stopped {
                Some(cause) if cause.spent() => Outcome::Waiting,
                Some(cause) => Outcome::Unread(cause),
                None if facts.typing == super::Typing::Unknown => Outcome::Same,
                None => Outcome::Better,
            };
        }
        self.stop = stop;
        Ok(())
    }
}
