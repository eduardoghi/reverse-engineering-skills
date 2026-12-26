//! The second pass of `case`, which answers again over the extended flows
//! ([`crate::cfg::FlowOptions::EXTENDED`]) the sites without a map and then the
//! ones whose map was read from the bytes.

use super::{
    CaseEvidence, CaseMap, CaseOutcome, FromBytes, Hold, Sites, Unchecked, cut, flow_map,
    parent_error,
};
use crate::analysis::{Analysis, AnalysisError, Flows};
use crate::cfg::{CfgBudget, CfgError, FlowCache, WorkKind, search_work, sort_work};
use crate::claim::{
    AddressClaim, JumpClaim, JumpSite, OwnerClaim, SiteClaim, SiteDoubt, budget_cause,
};
use crate::locate::{Exhaustion, MAX_CANDIDATES};
use crate::sites::parent_exhaustion;
use crate::sorting::{sort_by_key, sort_moving_by_key};
use crate::{Budget, Va};

/// Steps for each site that this pass answers, outside of its claim and its
/// flows. It is picked, turned into a jump and placed, and the candidates of
/// its claim are read once to list its starts and once to count them.
const SITE_WORK: u64 = 3 + 2 * MAX_CANDIDATES as u64;

/// The turns of this pass, in their order. The maps come after every site
/// without one, so that they take nothing from it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Turn {
    /// The sites without a map.
    NoMap,
    /// The ones whose map was read from the bytes.
    FromBytes,
}

/// The turn that answers a site with `claim` and `outcome`. An examined
/// candidate refused a table for its bound, and the site has no map or only the
/// one of its bytes. An extension changes none of the other answers, which come
/// from the bytes or from a flow that is exact or that no bound weakens, and a
/// map that a quota already kept from an answer stays.
pub(super) fn turn(claim: &AddressClaim, outcome: &Option<CaseOutcome>) -> Option<Turn> {
    // One of the flows that disagree about a site is exact, so its extension is
    // itself and the extended ones disagree too.
    let conflict = matches!(
        claim.site,
        SiteClaim::Unverified(SiteDoubt::Conflict { .. })
    );
    if conflict || !claim.extendable {
        return None;
    }
    match outcome.as_ref()? {
        CaseOutcome::Map(map) => match map.evidence {
            CaseEvidence::Unanchored {
                why: FromBytes::Cut { .. },
            } => None,
            CaseEvidence::Unanchored { .. } => Some(Turn::FromBytes),
            _ => None,
        },
        outcome => outcome.lacks_a_map().then_some(Turn::NoMap),
    }
}

/// The positions, among the sites of the call, of the ones that each turn
/// answers, in the order of `order`. A parent that cannot pay for the lists
/// cuts them all.
pub(super) fn picked(
    budget: &mut Budget,
    claims: &[AddressClaim],
    order: &[usize],
    distinct: &mut [Option<CaseOutcome>],
    unchecked: &mut Unchecked,
) -> Result<[(Turn, Vec<u32>); 2], AnalysisError> {
    let none = || [Turn::NoMap, Turn::FromBytes].map(|turn| (turn, Vec::new()));
    let mut turns = none();
    // One pass counts them and another one lists them.
    let paid = budget.work(2 * order.len() as u64).and_then(|()| {
        let mut counts = [0; 2];
        for (&at, outcome) in order.iter().zip(&*distinct) {
            if let Some(turn) = turn(&claims[at], outcome) {
                counts[turn as usize] += 1;
            }
        }
        let mut lists = turns.iter_mut().zip(counts);
        lists.try_for_each(|((_, positions), count)| budget.allocate(positions, count))
    });
    if let Err(error) = paid {
        let cause = parent_exhaustion(&error).ok_or(AnalysisError::Index(error))?;
        for (&at, outcome) in order.iter().zip(distinct) {
            if turn(&claims[at], outcome).is_some() {
                cut(outcome, cause, unchecked);
            }
        }
        return Ok(none());
    }
    for (&at, outcome) in order.iter().zip(&*distinct) {
        if let Some(turn) = turn(&claims[at], outcome) {
            // The claims were asked for sites that fit in this type.
            turns[turn as usize].1.push(at as u32);
        }
    }
    Ok(turns)
}

/// The quota behind an error of this pass, `None` for any other failure.
fn quota_of(error: &AnalysisError) -> Option<Exhaustion> {
    match error {
        AnalysisError::Index(error) => parent_exhaustion(error),
        AnalysisError::Flow(CfgError::Exhausted(resource)) => Some(Exhaustion::Cfg(*resource)),
        AnalysisError::Flow(_) => None,
    }
}

/// What [`super::answer_sites`] does for the sites at `positions`, over the
/// extended flows. A site gets a map or the quota that stopped the work, and
/// nothing when no exact flow gives it a map. `pending` holds, for each map
/// whose arithmetic a flow gives, where its reading begins.
pub(super) fn answer_sites(
    analysis: &mut Analysis<'_, '_>,
    asked: &Sites<'_>,
    positions: impl Iterator<Item = usize>,
    pending: &mut Vec<(Va, Hold, usize)>,
    distinct: &mut [Option<CaseOutcome>],
) -> Result<(), AnalysisError> {
    let mut picked: Vec<usize> = Vec::new();
    let room = analysis.budget().allocate(&mut picked, asked.order.len());
    if let Err(error) = room {
        let cause = parent_exhaustion(&error).ok_or(AnalysisError::Index(error))?;
        for position in positions {
            distinct[position] = Some(CaseOutcome::NotAnalyzed(cause));
        }
        return Ok(());
    }
    picked.extend(positions);
    match answers(analysis, asked, &picked) {
        Ok(answers) => {
            for answer in answers {
                let since = answer.since;
                pending.extend(since.map(|since| (since, Hold::Exact, answer.position)));
                distinct[answer.position] = Some(answer.outcome);
            }
        }
        Err(error) => {
            let cause = quota_of(&error).ok_or(error)?;
            for position in picked {
                distinct[position] = Some(CaseOutcome::NotAnalyzed(cause));
            }
        }
    }
    Ok(())
}

/// The answer of the site at `position` of the order.
struct Answer {
    position: usize,
    outcome: CaseOutcome,
    /// Where the reading of the arithmetic of the map begins, when a flow
    /// gives it.
    since: Option<Va>,
}

/// The map of the jump at `jump` in the extended flow of `start`.
struct Reading {
    jump: usize,
    start: Va,
    map: CaseMap,
    /// The one of [`Answer`].
    since: Option<Va>,
}

/// The starts whose exact flows reach the jump of `claim`, none when a quota
/// stopped or weakened the claim or when the flows disagree about the site.
fn starts_of(claim: &AddressClaim<JumpClaim>) -> impl Iterator<Item = Va> {
    let read = claim.refusal.or(claim.weakened).is_none() && claim.site.site.is_confirmed();
    let starts = claim.site.exact.into_iter().flatten();
    starts.filter(move |_| read)
}

/// The answers of the sites at the positions in `picked` that have one
/// ([`answer_sites`]).
fn answers(
    analysis: &mut Analysis<'_, '_>,
    asked: &Sites<'_>,
    picked: &[usize],
) -> Result<Vec<Answer>, AnalysisError> {
    let &Sites { sites, order, .. } = asked;
    let budget = analysis.budget();
    budget.work((picked.len() as u64).saturating_mul(SITE_WORK))?;
    let mut jumps: Vec<JumpSite> = Vec::new();
    budget.allocate(&mut jumps, picked.len())?;
    let site = |&position: &usize| JumpSite(sites[order[position]]);
    jumps.extend(picked.iter().map(site));
    let claims = analysis.jump_claims(&jumps)?.claims;
    let budget = analysis.budget();
    // Every start that reaches a jump, with the place of the jump.
    let mut pending: Vec<(Va, usize)> = Vec::new();
    budget.allocate(&mut pending, claims.len() * MAX_CANDIDATES)?;
    for (jump, claim) in claims.iter().enumerate() {
        pending.extend(starts_of(claim).map(|start| (start, jump)));
    }
    let mut readings: Vec<Reading> = Vec::new();
    budget.allocate(&mut readings, pending.len())?;
    let mut group: Vec<Reading> = Vec::new();
    budget.allocate(&mut group, MAX_CANDIDATES)?;
    let mut answers: Vec<Answer> = Vec::new();
    budget.allocate(&mut answers, claims.len())?;
    let read = analysis.with_flows(|flows, cache, cfg| {
        let quota = match read_starts(flows, cache, cfg, &jumps, &mut pending, &mut readings) {
            Ok(quota) => quota,
            Err(CfgError::Exhausted(resource)) => Some(Exhaustion::Cfg(resource)),
            Err(error) => return Err(error),
        };
        let mut readings = readings.into_iter().peekable();
        for (jump, claim) in claims.iter().enumerate() {
            while let Some(reading) = readings.next_if(|reading| reading.jump == jump) {
                group.push(reading);
            }
            let starts = starts_of(claim).count();
            let map = if starts == 0 {
                claim.refusal.or(claim.weakened).map(Err)
            } else if group.len() < starts {
                // Some flow has no reading, because of a quota.
                quota.map(Err)
            } else {
                owner_map(claim, &mut group).map(Ok)
            };
            group.clear();
            let (outcome, since) = match map {
                Some(Ok(reading)) => (CaseOutcome::Map(reading.map), reading.since),
                Some(Err(cause)) => (CaseOutcome::NotAnalyzed(cause), None),
                None => continue,
            };
            answers.push(Answer {
                position: picked[jump],
                outcome,
                since,
            });
        }
        Ok(())
    })?;
    read.map_err(AnalysisError::Flow)?;
    Ok(answers)
}

/// Reads the table of each jump of `pending` in the extended flow of each of
/// its starts, one flow at a time, and orders the readings by jump and start.
/// Returns the first quota that weakened a flow built again.
fn read_starts(
    flows: &Flows<'_, '_>,
    cache: &mut FlowCache,
    cfg: &mut CfgBudget<'_>,
    jumps: &[JumpSite],
    pending: &mut [(Va, usize)],
    readings: &mut Vec<Reading>,
) -> Result<Option<Exhaustion>, CfgError> {
    // The comparisons of the readings are paid with these ones, so that no
    // quota of work leaves the ones already read out of order.
    cfg.charge_work(sort_work(pending.len()).saturating_mul(2), WorkKind::Query)?;
    sort_by_key(pending, cfg.parent_mut(), |&item| item).map_err(|error| parent_error(&error))?;
    let read = read_flows(flows, cache, cfg, jumps, pending, readings);
    sort_moving_by_key(readings, cfg.parent_mut(), |of| (of.jump, of.start))
        .map_err(|error| parent_error(&error))?;
    read
}

/// The readings of [`read_starts`], in the order of `pending`.
fn read_flows(
    flows: &Flows<'_, '_>,
    cache: &mut FlowCache,
    cfg: &mut CfgBudget<'_>,
    jumps: &[JumpSite],
    pending: &[(Va, usize)],
    readings: &mut Vec<Reading>,
) -> Result<Option<Exhaustion>, CfgError> {
    let base = flows.image.image_base().0;
    let mut quota = None;
    for group in pending.chunk_by(|first, second| first.0 == second.0) {
        let start = group[0].0;
        let (flow, _) = flows.get_extended(cache, cfg, start)?;
        // The claims read a flow that is exact. Built again under a spent
        // quota it may not be.
        if let Some(cause) = budget_cause(flow.status, flow.overlap_resolution) {
            quota.get_or_insert(cause);
            continue;
        }
        let work = (group.len() as u64)
            .saturating_mul(search_work(flow.jump_tables.len()))
            .saturating_add(flow.exhaustive_work());
        cfg.charge_work(work, WorkKind::Query)?;
        let unfollowed = flow.unfollowed();
        for &(_, jump) in group {
            let site = jumps[jump].0;
            let rva = (site.0 - base) as u32;
            let tables = &flow.jump_tables;
            let Ok(at) = tables.binary_search_by_key(&rva, |table| table.site_rva) else {
                continue;
            };
            let evidence = CaseEvidence::Flow { start };
            let (map, since) = flow_map(flows.image, flow, cfg, site, tables[at], evidence)?;
            readings.push(Reading {
                jump,
                start,
                map: CaseMap { unfollowed, ..map },
                since,
            });
        }
    }
    Ok(quota)
}

/// The map of a site from its readings, one from each start whose exact flow
/// reaches it, or `None` to keep the answer that it has. The claim decides as
/// in the first pass, and a conflict of owners stays one. It takes the reading
/// from `readings`.
fn owner_map(claim: &AddressClaim<JumpClaim>, readings: &mut Vec<Reading>) -> Option<Reading> {
    let (owner, evidence) = match claim.owner {
        OwnerClaim::Exclusive { start, .. } => (start, CaseEvidence::Flow { start }),
        OwnerClaim::Reached { start, gap, .. } => {
            (start, CaseEvidence::NotExclusive { start, gap })
        }
        _ => return None,
    };
    let at = readings.iter().position(|of| of.start == owner)?;
    let own = readings.swap_remove(at);
    Some(Reading {
        map: CaseMap {
            evidence,
            ..own.map
        },
        ..own
    })
}

#[cfg(test)]
mod tests;
