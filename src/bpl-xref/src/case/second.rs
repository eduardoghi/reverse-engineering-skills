//! The second pass of `case`, which answers again over the extended flows
//! ([`crate::cfg::FlowOptions::EXTENDED`]) the sites without a map and then the
//! ones whose map was read from the bytes.

use super::ways::Place;
use super::{
    Arithmetic, CaseEvidence, CaseMap, CaseOutcome, CaseRegion, FromBytes, Hold, Sites, Slot,
    StartValues, Unchecked, competitor, cut, flow_map, parent_error, read_slots,
};
use crate::analysis::{Analysis, AnalysisError, Flows};
use crate::cfg::{
    CfgBudget, CfgError, FlowCache, JumpTable, RegionBound, WorkKind, search_work, sort_work,
};
use crate::claim::{
    AddressClaim, Gap, JumpClaim, JumpSite, OwnerClaim, SiteClaim, SiteDoubt, budget_cause,
};
use crate::locate::{Exhaustion, MAX_CANDIDATES};
use crate::sites::parent_exhaustion;
use crate::sorting::{sort_by_key, sort_held, sort_moving_by_key};
use crate::{Budget, PeView, Va};

/// Steps for each site that this pass answers, outside of its claim and its
/// flows. It is picked, turned into a jump and placed, the candidates of its
/// claim are read once to list its starts and once to count them, and each of
/// the two starts that its first claim may name is looked for among the ones of
/// its map.
const SITE_WORK: u64 = 3 + 4 * MAX_CANDIDATES as u64;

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
/// extended flows. A site gets a map or the quota that stopped the work, or the
/// limit that refused an extension ([`AddressClaim::limit`]). When
/// no exact flow gives it a map it gets nothing, or, if its map was read from
/// the bytes and names no flow, what the ones that hold the jump say
/// ([`without_a_map`]). `pending` holds, for each map whose arithmetic a flow
/// gives, where its reading begins.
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
    let &Sites {
        sites,
        claims: first,
        order,
        turn,
    } = asked;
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
            } else if group.iter().any(|of| of.map.region.is_some()) {
                match united(cfg, claim, &mut group) {
                    Ok(reading) => reading.map(Ok),
                    Err(CfgError::Exhausted(resource)) => Some(Err(Exhaustion::Cfg(resource))),
                    Err(error) => return Err(error),
                }
            } else {
                owner_map(claim, &mut group).map(Ok)
            };
            // A flow that came to a limit could give the map under a higher one.
            let map = map.or_else(|| claim.limit.map(Err));
            let owner = || &first[order[picked[jump]]].owner;
            let without = match (&map, turn) {
                // A map that already names the flows that give none keeps them.
                (None, Some(Turn::FromBytes))
                    if matches!(owner(), OwnerClaim::NotRecovered { .. }) =>
                {
                    without_a_map(claim, [group.first(), group.get(1)])
                }
                _ => None,
            };
            group.clear();
            let (outcome, since) = match map {
                Some(Ok(mut reading)) => {
                    keep_holder(&mut reading.map, owner());
                    (CaseOutcome::Map(reading.map), reading.since)
                }
                Some(Err(cause)) => (CaseOutcome::NotAnalyzed(cause), None),
                None => match without {
                    Some(outcome) => (outcome, None),
                    None => continue,
                },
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

/// What the extended flows that hold the jump of `claim` answer when none gives
/// it a map. Nothing when no flow holds it, as when only a refused extension
/// does. `readings` are the first two of the flows that read it.
fn without_a_map(
    claim: &AddressClaim<JumpClaim>,
    readings: [Option<&Reading>; 2],
) -> Option<CaseOutcome> {
    let (first, second) = match (readings, claim.site.site, claim.owner) {
        ([Some(first), Some(second)], _, _) => (first.start, second.start),
        // The two flows read these bytes in different ways.
        (_, SiteClaim::Unverified(SiteDoubt::Conflict { first, second }), _)
        | ([Some(_), None], _, OwnerClaim::Conflict { first, second, .. }) => (first, second),
        // The strongest flow that holds it does not read it.
        (_, _, owner) => {
            let (start, _) = owner.holders()[0]?;
            return Some(CaseOutcome::NotHeld { start });
        }
    };
    Some(CaseOutcome::OwnersDisagree { first, second })
}

/// Keeps in the evidence of `map` a start that `owner`, of the first claim of
/// the site, names as holding the jump and that is none of the starts of the
/// map. The claim that gives the map may not name it. A start that was looked at
/// only because no other one held the jump is not examined when an extension
/// holds it, and of several weak flows the claim names one. The evidence has
/// room for one start, so it keeps the one at the lowest address.
fn keep_holder(map: &mut CaseMap, owner: &OwnerClaim) {
    let of_the_map = |other: Va| match map.evidence {
        CaseEvidence::Flow { start } | CaseEvidence::NotExclusive { start, .. } => start == other,
        _ => false,
    } || map.starts.iter().any(|of| of.start == other);
    let holders = owner.holders().into_iter().flatten();
    let Some((other, exact)) = holders.filter(|&(other, _)| !of_the_map(other)).min() else {
        return;
    };
    let doubt = |named: Option<Gap>| match named {
        Some(gap) if competitor(gap) == Some(other) => gap,
        _ if exact => Gap::ExactCover { other },
        _ => Gap::WeakCover { other },
    };
    map.evidence = match map.evidence {
        CaseEvidence::Flow { start } => CaseEvidence::NotExclusive {
            start,
            gap: doubt(None),
        },
        CaseEvidence::NotExclusive { start, gap } => CaseEvidence::NotExclusive {
            start,
            gap: doubt(Some(gap)),
        },
        CaseEvidence::United { gap } => CaseEvidence::United {
            gap: Some(doubt(gap)),
        },
        evidence => evidence,
    };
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
        let (flow, bounds) = flows.get_extended(cache, cfg, start)?;
        // The claims read a flow that is exact. Built again under a spent
        // quota it may not be.
        if let Some(cause) = budget_cause(flow.status, flow.overlap_resolution) {
            quota.get_or_insert(cause);
            continue;
        }
        let searches = search_work(flow.jump_tables.len()) + search_work(bounds.len());
        let work = (group.len() as u64)
            .saturating_mul(searches)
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
            let (map, since) = match bounds.binary_search_by_key(&rva, |bound| bound.site_rva) {
                Ok(of) => {
                    let map =
                        region_map(flows.image, cfg, site, tables[at], &bounds[of], evidence)?;
                    (map, None)
                }
                Err(_) => {
                    let of = flow_map(flows.image, flow, cfg, site, tables[at], evidence)?;
                    let place = Place::extended(Vec::new());
                    (CaseMap { place, ..of.0 }, of.1)
                }
            };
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

/// The map of a table that a region of an exact flow bounds. Its values are
/// the ones of the index of the jump, and the flow holds every target.
fn region_map(
    image: &PeView<'_>,
    cfg: &mut CfgBudget<'_>,
    site: Va,
    table: JumpTable,
    bound: &RegionBound,
    evidence: CaseEvidence,
) -> Result<CaseMap, CfgError> {
    let va = |rva: u32| Va(image.image_base().0 + u64::from(rva));
    let mut slots = read_slots(image, cfg, va(table.table_rva), None, table.bound)?;
    for slot in &mut slots {
        slot.value = slot.value.wrapping_add(bound.low as u32);
    }
    let mut region = CaseRegion {
        exits: Vec::new(),
        more_exits: bound.more_exits,
    };
    cfg.parent_mut()
        .allocate(&mut region.exits, bound.exits.len())
        .map_err(|error| parent_error(&error))?;
    let exits = bound.exits.iter().filter(|&&exit| exit != 0);
    region.exits.extend(exits.map(|&exit| va(exit)));
    let mut parts = Vec::new();
    cfg.parent_mut()
        .allocate(&mut parts, bound.stretch.len())
        .map_err(|error| parent_error(&error))?;
    parts.extend_from_slice(&bound.stretch);
    Ok(CaseMap {
        site,
        selector: table.selector,
        bound: table.bound,
        default: None,
        table: va(table.table_rva),
        index_table: None,
        chain: site,
        arithmetic: Arithmetic::Steps {
            steps: Vec::new(),
            checked: true,
        },
        label_offset: None,
        slots,
        evidence,
        unfollowed: None,
        region: Some(region),
        starts: Vec::new(),
        ways: super::Ways::Unproven,
        place: Place::extended(parts),
    })
}

/// The selector values of a map, the first and the last one.
fn values_of(map: &CaseMap) -> (i32, i32) {
    let value = |slot: Option<&Slot>| slot.map_or(0, |slot| slot.value as i32);
    (value(map.slots.first()), value(map.slots.last()))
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

/// [`owner_map`] when some of the readings has a region, whose bound is only
/// the one of its start. Then every start counts, however weak its evidence,
/// and a weak flow that reaches the jump is a doubt. The readings are in
/// ascending order of their starts.
///
/// The entry of a value is at the same address in all the readings, since the
/// jump gives the base, so readings with different values have no conflict and
/// the map has the values of all. A reading through an index table has the
/// values of another selector, and is united with none.
fn united(
    cfg: &mut CfgBudget<'_>,
    claim: &AddressClaim<JumpClaim>,
    readings: &mut Vec<Reading>,
) -> Result<Option<Reading>, CfgError> {
    let weak = claim.site.weak;
    let doubted = |start: Va, other: Va| CaseEvidence::NotExclusive {
        start,
        gap: Gap::WeakCover { other },
    };
    let several = CaseEvidence::United {
        gap: (weak.or(claim.site.contested)).map(|other| Gap::WeakCover { other }),
    };
    let (owner, evidence) = match (claim.owner, weak) {
        (OwnerClaim::Exclusive { start, .. }, None) => (start, CaseEvidence::Flow { start }),
        (
            OwnerClaim::Reached {
                start,
                gap: gap @ Gap::StrongerCovers { .. },
                ..
            },
            _,
        )
        | (OwnerClaim::Reached { start, gap, .. }, None) => {
            (start, CaseEvidence::NotExclusive { start, gap })
        }
        (OwnerClaim::Exclusive { start, .. } | OwnerClaim::Reached { start, .. }, Some(other)) => {
            (start, doubted(start, other))
        }
        (OwnerClaim::Conflict { first, .. }, Some(other)) if readings.len() == 1 => {
            (first, doubted(first, other))
        }
        (OwnerClaim::Conflict { first, .. }, _) if readings.len() > 1 => (first, several),
        _ => return Ok(None),
    };
    let Some(at) = readings.iter().position(|of| of.start == owner) else {
        return Ok(None);
    };
    let mut starts: Vec<StartValues> = Vec::new();
    if readings.len() > 1 {
        cfg.parent_mut()
            .allocate(&mut starts, readings.len())
            .map_err(|error| parent_error(&error))?;
        starts.extend(readings.iter().map(|of| {
            let (low, last) = values_of(&of.map);
            StartValues {
                start: of.start,
                low,
                last,
                unfollowed: of.map.unfollowed,
            }
        }));
    }
    let own = &readings[at].map;
    let same =
        |map: &CaseMap| values_of(map) == values_of(own) && map.index_table == own.index_table;
    if evidence != several && readings.iter().all(|of| same(&of.map)) {
        let own = readings.swap_remove(at);
        return Ok(Some(Reading {
            map: CaseMap {
                evidence,
                starts,
                ..own.map
            },
            ..own
        }));
    }
    if readings.iter().any(|of| of.map.index_table.is_some()) {
        return Ok(None);
    }
    let count = readings.iter().map(|of| of.map.slots.len()).sum();
    let exits = 3 * readings.len();
    // One pass copies the entries, one drops the repeated ones and one numbers
    // the ones that stay. The first two go over the exits too.
    let work = sort_work(count)
        .saturating_add(sort_work(exits))
        .saturating_add((count as u64).saturating_mul(3))
        .saturating_add(2 * exits as u64);
    cfg.charge_work(work, WorkKind::Query)?;
    let parent = cfg.parent_mut();
    let mut slots: Vec<Slot> = Vec::new();
    let mut region = CaseRegion::default();
    parent
        .allocate(&mut slots, count)
        .and_then(|()| parent.allocate(&mut region.exits, exits))
        .map_err(|error| parent_error(&error))?;
    let mut selector = own.selector;
    for of in readings.iter() {
        slots.extend_from_slice(&of.map.slots);
        region.exits.extend(of.map.default);
        if let Some(paths) = &of.map.region {
            region.exits.extend_from_slice(&paths.exits);
            region.more_exits |= paths.more_exits;
            selector = of.map.selector;
        }
    }
    sort_by_key(&mut slots, parent, |slot| slot.value as i32)
        .map_err(|error| parent_error(&error))?;
    slots.dedup_by_key(|slot| slot.value);
    let low = slots.first().map_or(0, |slot| slot.value);
    for slot in &mut slots {
        slot.entry = slot.value.wrapping_sub(low);
    }
    // Three exits for each of the starts are few enough to need no room.
    sort_held(&mut region.exits);
    region.exits.dedup();
    region.more_exits |= region.exits.len() > 2;
    region.exits.truncate(2);
    // The table with the lowest value starts first.
    let table = readings.iter().map(|of| of.map.table).min();
    let own = readings.swap_remove(at);
    let map = CaseMap {
        selector,
        bound: slots.len() as u32,
        default: None,
        table: table.unwrap_or(own.map.table),
        chain: own.map.site,
        arithmetic: Arithmetic::Steps {
            steps: Vec::new(),
            checked: true,
        },
        label_offset: None,
        slots,
        evidence: several,
        unfollowed: None,
        region: Some(region),
        starts,
        ..own.map
    };
    Ok(Some(Reading {
        map,
        since: None,
        ..own
    }))
}

#[cfg(test)]
mod tests;
