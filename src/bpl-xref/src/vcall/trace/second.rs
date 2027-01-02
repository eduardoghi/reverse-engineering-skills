//! The calls whose class or interface only something that no first answer reads
//! can say, as the callers of their function ([`Open`]), asked again when every
//! call already has its answer.
//!
//! What this spends, no first answer needed. A quota that ends here leaves
//! those as they are ([`Outcome::Unread`]). What needs the type info of an
//! interface has a pass of its own after all the others, and what needs the
//! object of a constructor has another one after that ([`LAST`]), so neither
//! takes anything from what comes before it.

use super::{Asked, CALLED, Open, Trace, Traced, Tracer, Turn};
use crate::analysis::{Analysis, AnalysisError};
use crate::callers::{CLOSED, Param};
use crate::cfg::search_work;
use crate::classes::ClassWorld;
use crate::images::ImageVa;
use crate::locate::Exhaustion;
use crate::program::{ProgramSet, Supposition};
use crate::sorting::sort_by_key;
use crate::types::ObjectReader;
use crate::vcall::passed::{self, Needs, Said};
use crate::vcall::write::step_bytes;
use crate::vcall::{Assumptions, VcallOptions, analysis_quota};
use crate::{Budget, Error, Va};

// The searches for the answer of a call, to be compared with what is paid.
#[cfg(test)]
thread_local! {
    pub(in crate::vcall) static SEARCHED: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[inline]
pub(in crate::vcall) fn searched() {
    #[cfg(test)]
    SEARCHED.with(|searched| searched.set(searched.get() + 1));
}

/// What came of asking a call again.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::vcall) enum Outcome {
    /// Not asked yet, or cut by the quota that ended the rest.
    Waiting,
    /// Only the pass of this one of [`LAST`] can say.
    Later(Open),
    /// Nothing says the class.
    Same,
    /// Nothing does, and this piece of the text of the second trace says why.
    Told((u32, u32)),
    /// Something does, and the second trace has the answer.
    Better,
    /// A quota that stops only this one ended before that.
    Unread(Exhaustion),
}

/// What has a pass of its own after that of the others, in the order of the
/// passes.
pub(in crate::vcall) const LAST: [Open; 2] = [Open::Interface, Open::Created];

/// Which calls to ask again.
#[derive(Clone, Copy)]
pub(in crate::vcall) enum Pass<'p> {
    /// Those that something not in [`LAST`] can say.
    Others,
    /// Those that only this one of [`LAST`] can say, by the first trace or by the
    /// pass of the others.
    Last(Open, Option<&'p Second>),
}

impl Pass<'_> {
    fn takes(self, trace: &Trace, at: usize) -> bool {
        let open = trace.sites[at].1.facts.ok().and_then(|facts| facts.open);
        match (open, self) {
            (None, _) => false,
            (Some(open), Pass::Others) => !LAST.contains(&open),
            (Some(open), Pass::Last(last, _)) if LAST.contains(&open) => open == last,
            (_, Pass::Last(last, before)) => {
                before.is_some_and(|before| before.outcome(at).1 == Outcome::Later(last))
            }
        }
    }

    /// Whether there is any in `trace`.
    pub fn is_wanted(self, trace: &Trace) -> bool {
        match self {
            Pass::Last(last, Some(before)) if before.later[last as usize] => true,
            Pass::Last(last, _) => trace.open.contains(&Some(last)),
            Pass::Others => trace.open.iter().flatten().any(|open| !LAST.contains(open)),
        }
    }
}

/// The calls asked again.
#[derive(Default)]
pub(in crate::vcall) struct Second {
    /// Only those with [`Outcome::Better`] have an answer here.
    pub trace: Trace,
    /// The position in the first trace of each site of this one, in ascending
    /// order, with what came of it.
    sites: Vec<(usize, Outcome)>,
    /// Whether one of them is [`Outcome::Later`], by [`Open`].
    later: [bool; Open::COUNT],
    /// The quota that ended the questions.
    pub stop: Option<Exhaustion>,
}

impl Second {
    /// The one of a run whose quota `cause` ended before this.
    pub fn stopped(cause: Exhaustion) -> Self {
        Self {
            stop: Some(cause),
            ..Self::default()
        }
    }

    /// The position in the first trace of the site at `here` of this one.
    pub fn first(&self, here: usize) -> usize {
        self.sites[here].0
    }

    /// What came of the site at `at` of the first trace, one that is [`Open`],
    /// and its position here.
    pub fn outcome(&self, at: usize) -> (usize, Outcome) {
        searched();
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
    /// `sites`, positions in the first trace in ascending order. Pays for the
    /// steps of [`Outcome::Told`], each one as many times as it is there, and for
    /// the searches of each site here, to be counted and to be written.
    pub fn better(&self, sites: &[usize], budget: &mut Budget) -> Result<Vec<usize>, Error> {
        let mut better = Vec::new();
        budget.work(3 * sites.len() as u64 * search_work(self.sites.len()))?;
        for &at in sites {
            match self.outcome(at) {
                (here, Outcome::Better) => budget.push(&mut better, here)?,
                (_, Outcome::Told(step)) => {
                    let bytes = step_bytes(self.trace.text(step), budget)?;
                    budget.work(bytes)?;
                }
                _ => {}
            }
        }
        Ok(better)
    }
}

/// Asks again the calls of `first` that `pass` takes, in the order in which
/// those were asked. `objects` reads the variables.
pub(in crate::vcall) fn ask<'w, 's, 'a>(
    analysis: &mut Analysis<'a, '_>,
    classes: &'w ClassWorld<'s, 'a>,
    objects: &mut ObjectReader<'w, 's, 'a>,
    first: &Trace,
    pass: Pass<'_>,
    options: &VcallOptions,
) -> Result<Second, AnalysisError> {
    let mut second = Second::default();
    if let Err(error) = second.fill(analysis, classes, objects, first, pass, options) {
        second.stop = Some(analysis_quota(error)?);
    }
    Ok(second)
}

/// Whether `options` accept what every class that `open` gives rests on. What
/// they refuse is not read, so a quota never shows in an answer because of it.
pub(in crate::vcall) fn may_read(open: Open, options: &VcallOptions) -> bool {
    let declared = ProgramSet::of(Supposition::Declared);
    let needed = match open {
        Open::Callers => CLOSED,
        Open::Variable | Open::Interface => declared,
        Open::Created => declared.union(ProgramSet::of(Supposition::PlainNewInstance)),
        Open::Place => ProgramSet::of(Supposition::PrivateLocals),
    };
    needed.is_subset(options.accepted.program)
}

/// What stands for the callers of `function` when nothing can come of them,
/// `None` when they have to be read.
fn without_callers(
    analysis: &mut Analysis<'_, '_>,
    function: Va,
    options: &VcallOptions,
) -> Result<Option<Needs>, AnalysisError> {
    if !may_read(Open::Callers, options) {
        return Ok(Some(Needs::NONE));
    }
    Ok(match analysis.may_know_callers(function)? {
        Ok(true) => None,
        Ok(false) => Some(Needs::NONE),
        Err(cause) => Some(Needs::Stopped(cause)),
    })
}

impl Second {
    fn fill<'w, 's, 'a>(
        &mut self,
        analysis: &mut Analysis<'a, '_>,
        classes: &'w ClassWorld<'s, 'a>,
        objects: &mut ObjectReader<'w, 's, 'a>,
        first: &Trace,
        pass: Pass<'_>,
        options: &VcallOptions,
    ) -> Result<(), AnalysisError> {
        let budget = analysis.budget();
        let search = match pass {
            Pass::Last(_, Some(before)) => search_work(before.sites.len()),
            Pass::Last(_, None) | Pass::Others => 0,
        };
        budget.work(first.sites.len() as u64 * (1 + search))?;
        let unanswered = Traced {
            text: (0, 0),
            facts: Err(None),
        };
        for at in (0..first.sites.len()).filter(|&at| pass.takes(first, at)) {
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

    /// Asks again for the sites of `lot`. A site that this does not get to is left
    /// waiting.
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
            let Some(function) = facts.ok().and_then(|facts| facts.function) else {
                continue;
            };
            // One that only the callers can say needs no list when they cannot
            // be known.
            if facts.is_ok_and(|facts| facts.open == Some(Open::Callers)) {
                match without_callers(analysis, function.start, tracer.options)? {
                    None => {}
                    Some(Needs::Stopped(cause)) if cause.spent() => {
                        self.stop = Some(cause);
                        return Ok(());
                    }
                    Some(Needs::Stopped(cause)) => {
                        self.sites[at].1 = Outcome::Unread(cause);
                        continue;
                    }
                    Some(_) => {
                        self.sites[at].1 = Outcome::Same;
                        continue;
                    }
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
                    again: facts.is_ok_and(|facts| CALLED.is_subset(facts.assumed)),
                });
            }
        }
        let Some(objects) = tracer.objects.as_deref_mut() else {
            return Err(Error::Malformed("callers without the types").into());
        };
        analysis.budget().sort(asked.len())?;
        sort_by_key(&mut asked, analysis.budget(), |one| {
            (one.function, one.site)
        })?;
        let queries = asked
            .iter()
            .map(|one| (one.function, one.site, one.call.base));
        let mut needs = passed::needs(analysis, objects, queries)?;
        for (one, needs) in asked.iter().zip(&mut needs) {
            // Another one was looked at above.
            let facts = first.sites[self.sites[one.at].0].1.facts;
            let through = facts.is_ok_and(|facts| facts.open != Some(Open::Callers));
            if let Needs::Callers(params) = needs
                && through
                && params.iter().next().is_some()
                && let Some(other) = without_callers(analysis, one.function, tracer.options)?
            {
                *needs = other;
            }
        }
        let mut wanted: Vec<(Va, Option<Param>)> = Vec::new();
        for (one, needs) in asked.iter().zip(&needs) {
            let Needs::Callers(params) = needs else {
                continue;
            };
            for param in params.iter() {
                let pair = (one.function, Some(param));
                analysis.budget().push(&mut wanted, pair)?;
            }
        }
        if let Some(cause) = passed::read(analysis, objects, &wanted)? {
            self.stop = Some(cause);
            return Ok(());
        }
        let mut better: Vec<Asked> = Vec::new();
        analysis.budget().allocate(&mut better, asked.len())?;
        let mut divided: Vec<(usize, ImageVa)> = Vec::new();
        for (one, needs) in asked.iter().zip(&needs) {
            let said = match *needs {
                Needs::Callers(params) => {
                    passed::say(objects, one.function, params, analysis.budget())?
                }
                Needs::Nothing => Said::Type,
                Needs::Divided(cell) => {
                    analysis.budget().push(&mut divided, (one.at, cell))?;
                    continue;
                }
                Needs::Interface(why) => {
                    let budget = analysis.budget();
                    let code = passed::code(one.function);
                    let name = objects.declaration(code, budget)?;
                    let name = super::declared(None, name.name, name.others, budget)?;
                    let trace = &mut tracer.trace;
                    let (start, _) =
                        trace.push_text("the function receives an interface", budget)?;
                    trace.push_text(&name, budget)?;
                    let (_, end) = trace.push_text(why, budget)?;
                    self.sites[one.at].1 = Outcome::Told((start, end));
                    continue;
                }
                Needs::Left(call, rests) => {
                    let assumed = Assumptions {
                        values: rests.unwrap_or(crate::dataflow::HypothesisSet::EMPTY),
                        ..Assumptions::default()
                    };
                    let under = match assumed.is_empty() {
                        true => String::new(),
                        false => format!("under {}, ", super::joined(assumed.names())),
                    };
                    let what = match rests {
                        Some(_) => "may have left another value in the frame, where the object was",
                        None => {
                            "writes at a place of the frame that is not known, and may have \
                             changed where the object was"
                        }
                    };
                    let text = format!("{under}the call at 0x{:08x} {what}", call.0);
                    let text = tracer.trace.push_text(&text, analysis.budget())?;
                    self.sites[one.at].1 = Outcome::Told(text);
                    continue;
                }
                Needs::Denied(denial) => {
                    tracer.trace.deny(one, denial, analysis.budget())?;
                    Said::Nothing
                }
                Needs::Later(open) => Said::Later(open),
                Needs::Stopped(cause) => Said::Stopped(cause),
            };
            match said {
                Said::Type => better.push(*one),
                Said::Nothing => self.sites[one.at].1 = Outcome::Same,
                Said::Later(open) => {
                    self.sites[one.at].1 = Outcome::Later(open);
                    self.later[open as usize] = true;
                }
                Said::Stopped(cause) if cause.spent() => {
                    self.stop = Some(cause);
                    return Ok(());
                }
                Said::Stopped(cause) => self.sites[one.at].1 = Outcome::Unread(cause),
            }
        }
        for (at, cell) in divided {
            let budget = analysis.budget();
            self.sites[at].1 = match tracer.uses(cell, true, super::Others::No, budget)? {
                Some(text) => Outcome::Told(tracer.trace.push_text(&text, budget)?),
                None => Outcome::Same,
            };
        }
        let stop = tracer.answer(analysis, &mut better)?;
        for one in &better {
            let Ok(facts) = tracer.trace.sites[one.at].1.facts else {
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
