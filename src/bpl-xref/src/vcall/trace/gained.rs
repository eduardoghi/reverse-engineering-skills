//! The calls that the first examination gave no owner, asked by the second one
//! when every other call has its answer.
//!
//! Every answer here supposes [`CALLED`]. A call that a quota keeps from being
//! examined whole is incomplete, since it may have an owner.

use super::second::searched;
use super::{CALLED, Trace, Traced, Tracer, Turn, decoder};
use crate::analysis::{Analysis, AnalysisError, Attribution, Claims};
use crate::cfg::search_work;
use crate::claim::{AddressClaim, OwnerClaim, Reclaimable, Stop};
use crate::classes::ClassWorld;
use crate::locate::Exhaustion;
use crate::types::ObjectReader;
use crate::vcall::{VcallOptions, analysis_quota, unless_spent};
use crate::{Budget, Error, Va};

/// The calls that the second examination gave an owner, or that a quota cut.
pub(in crate::vcall) struct Gained {
    /// Their positions in the first trace, in ascending order.
    pub sites: Vec<usize>,
    pub trace: Trace,
}

/// The claim of a call that the first examination gave no owner.
#[derive(Clone, Copy)]
enum Waiting {
    Unowned,
    /// Unowned as well, and this fixed limit cut a flow that could have the call.
    Limited(Exhaustion),
    Cut(Exhaustion),
    Owner(AddressClaim),
}

/// What the first examination says of all of them.
const NO_OWNER: OwnerClaim = OwnerClaim::NotRecovered {
    nearest: None,
    limit: None,
    examined: 0,
    stop: Stop::Span,
};

impl Reclaimable for Waiting {
    fn owner(&self) -> OwnerClaim {
        match *self {
            Waiting::Unowned | Waiting::Limited(_) => NO_OWNER,
            Waiting::Cut(cause) => NO_OWNER.cut(cause),
            Waiting::Owner(claim) => claim.owner,
        }
    }

    fn cut(self, cause: Exhaustion) -> Self {
        Waiting::Cut(cause)
    }

    fn uncovered(&self) -> bool {
        matches!(self, Waiting::Unowned | Waiting::Limited(_))
    }

    fn read(self, _: bool, _: Option<Exhaustion>, cut: Option<Exhaustion>) -> Self {
        match (self, cut) {
            (Waiting::Unowned, Some(cause)) => Waiting::Limited(cause),
            _ => self,
        }
    }
}

/// The position in `sites`, those of a [`Gained`], of the one at `at` of the
/// first trace.
pub(in crate::vcall) fn find(sites: &[usize], at: usize) -> Option<usize> {
    searched();
    sites.binary_search(&at).ok()
}

/// The positions in `first` of the calls without an owner.
fn unowned(first: &Trace) -> impl Iterator<Item = usize> {
    (0..first.sites.len()).filter(|&at| first.is_unowned(at))
}

/// Whether `options` accept what the second examination supposes.
pub(in crate::vcall) fn is_accepted(options: &VcallOptions) -> bool {
    CALLED.is_subset(options.accepted)
}

/// Makes the second examination of the calls of `first` without an owner,
/// and traces those that it gives an owner. `None` when none of them changes.
/// `first` takes the limit of those that stay without one.
/// With `stop`, a quota that ended before this, none is examined.
pub(in crate::vcall) fn ask<'t, 'w: 't, 's, 'a>(
    analysis: &mut Analysis<'a, '_>,
    classes: &'w ClassWorld<'s, 'a>,
    objects: impl FnOnce(&mut Budget) -> Result<&'t mut ObjectReader<'w, 's, 'a>, Error>,
    first: &mut Trace,
    options: &VcallOptions,
    mut stop: Option<Exhaustion>,
) -> Result<Option<Gained>, AnalysisError> {
    // Saying that the quota ended takes work and memory of its own.
    let mut own = Budget::default();
    if stop.is_none() {
        let paid = analysis.budget().work(first.sites.len() as u64);
        unless_spent(&mut stop, paid)?;
    }
    let count = unowned(first).count();
    if count == 0 {
        return Ok(None);
    }
    let mut keys: Vec<Va> = Vec::new();
    let mut claims = Claims {
        claims: Vec::new(),
        attribution: Attribution::default(),
        uncovered: count as u64,
    };
    claims.attribution.owners.not_recovered = count as u64;
    claims.attribution.sites.unverified = count as u64;
    room(analysis, &mut own, &mut keys, count, &mut stop)?;
    room(analysis, &mut own, &mut claims.claims, count, &mut stop)?;
    keys.extend(unowned(first).map(|at| first.sites[at].0));
    claims.claims.resize(count, Waiting::Unowned);
    let keep = |_: &mut Budget, _: &[(Va, u32)], _: Waiting| Ok(());
    if let Err(error) = analysis.reclaim(&keys, &mut claims, Waiting::Owner, stop, keep) {
        let cause = analysis_quota(error)?;
        stop.get_or_insert(cause);
        claims.claims.fill(Waiting::Cut(cause));
    }
    let mut asked = claims.claims.iter();
    for at in 0..first.sites.len() {
        if first.is_unowned(at)
            && let Some(&Waiting::Limited(cause)) = asked.next()
            && let facts @ Err(None) = &mut first.sites[at].1.facts
        {
            *facts = Err(Some(cause));
        }
    }
    let changed = |claim: &&Waiting| !claim.uncovered();
    let count = claims.claims.iter().filter(changed).count();
    if count == 0 {
        return Ok(None);
    }

    let mut trace = Trace::default();
    let mut sites: Vec<usize> = Vec::new();
    let mut owners: Vec<AddressClaim> = Vec::new();
    room(analysis, &mut own, &mut sites, count, &mut stop)?;
    room(analysis, &mut own, &mut owners, count, &mut stop)?;
    room(analysis, &mut own, &mut trace.sites, count, &mut stop)?;
    let unanswered = Traced {
        text: (0, 0),
        facts: Err(None),
    };
    for ((at, &site), claim) in unowned(first).zip(&keys).zip(&claims.claims) {
        let owner = match *claim {
            Waiting::Unowned | Waiting::Limited(_) => continue,
            Waiting::Cut(cause) => AddressClaim::not_analyzed(cause),
            Waiting::Owner(claim) => claim,
        };
        sites.push(at);
        owners.push(owner);
        trace.sites.push((site, unanswered));
    }
    let turns = match stop {
        None => turns(first, &sites, analysis.budget()),
        Some(_) => Ok(Vec::new()),
    };
    let turns = unless_spent(&mut stop, turns)?.unwrap_or_default();
    let objects = match stop {
        None => {
            let objects = objects(analysis.budget());
            unless_spent(&mut stop, objects)?
        }
        Some(_) => None,
    };
    let decoder = match unless_spent(&mut stop, decoder(analysis.image(), analysis.budget()))? {
        Some(decoder) => decoder,
        None => decoder(analysis.image(), &mut own)?,
    };
    let mut tracer = Tracer {
        trace,
        classes,
        objects,
        options,
        decoder,
        relocations: Vec::new(),
    };
    let mut rest = &turns[..];
    while !rest.is_empty() {
        let functions = rest.chunk_by(|one, next| one.start == next.start);
        let count = functions.take(options.lot.max(1)).map(<[Turn]>::len).sum();
        let (lot, others) = rest.split_at(count);
        tracer.lot(analysis, lot, Some(&owners), &mut stop)?;
        rest = others;
    }
    // Without turns no site has an answer yet.
    if let Some(cause) = stop.filter(|_| turns.is_empty()) {
        for (at, owner) in owners.iter().enumerate() {
            let site = tracer.trace.sites[at].0;
            let cause = owner.refusal.unwrap_or(cause);
            let answer = tracer.unasked(analysis, site, cause, true);
            tracer.trace.put(at, answer);
        }
    }
    let mut trace = tracer.trace;
    trace.turns = turns;
    trace.stop = stop;
    Ok(Some(Gained { sites, trace }))
}

/// Gives `into` room for `count`, from `own` when a quota ends or ended.
fn room<T>(
    analysis: &mut Analysis<'_, '_>,
    own: &mut Budget,
    into: &mut Vec<T>,
    count: usize,
    stop: &mut Option<Exhaustion>,
) -> Result<(), Error> {
    if stop.is_none() {
        let room = analysis.budget().allocate(into, count);
        unless_spent(stop, room)?;
    }
    match stop {
        None => Ok(()),
        Some(_) => own.allocate(into, count),
    }
}

/// The turns of `sites`, positions in `first`, in the order in which it asked
/// them.
fn turns(first: &Trace, sites: &[usize], budget: &mut Budget) -> Result<Vec<Turn>, Error> {
    let mut turns: Vec<Turn> = Vec::new();
    budget.work(first.turns.len() as u64 * search_work(sites.len()))?;
    budget.allocate(&mut turns, sites.len())?;
    turns.extend(first.turns.iter().filter_map(|&turn| {
        let at = sites.binary_search(&turn.at).ok()?;
        Some(Turn { at, ..turn })
    }));
    Ok(turns)
}
