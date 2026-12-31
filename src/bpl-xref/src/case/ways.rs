//! What a map supposes of the rest of the program, and what the image shows
//! against it.
//!
//! A flow proves its bound for the executions that enter at its start and go by
//! its paths. Code from elsewhere may go in between the tests and the jump and
//! bring another value. So the image is searched for who does it, and a map
//! says what it supposes about the ways in that a search does not see. This is
//! the last work of the command, so that it takes nothing from an answer.

use super::{CaseEvidence, CaseMap, CaseOutcome, parent_error};
use crate::analysis::{Analysis, AnalysisError};
use crate::callers::{Doubt, FlowPlaces, WayIn, WayKind};
use crate::cfg::{
    CfgBudget, CfgError, CfgResource, QuotaKind, RedecodeKind, WorkKind, search_work,
};
use crate::claim::{FlowDoubt, flow_doubt};
use crate::locate::Exhaustion;
use crate::program::{ProgramSet, Supposition};
use crate::sites::parent_exhaustion;
use crate::sorting::sort_moving_by_key;
use crate::{Budget, PeView, Va};
use std::ops::Range;

/// What a map may suppose of the program.
pub const SUPPOSED: ProgramSet =
    ProgramSet::of(Supposition::KnownAddresses).union(ProgramSet::of(Supposition::IndexedOwners));

/// What is known of the ways into the code between the tests of a map and its
/// jump that are not in its flows.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub enum Ways {
    /// No exact flow gives the map, whose evidence says so.
    #[default]
    Unproven,
    /// The image shows none. There is none in the program if `program` holds.
    /// `refused` is what the caller of the query does not accept of it.
    Supposed {
        stretch: Vec<Range<Va>>,
        program: ProgramSet,
        refused: ProgramSet,
    },
    /// The image shows this one.
    Shown(WayIn),
    /// A quota or a limit ended before the image was searched.
    NotSearched {
        stretch: Vec<Range<Va>>,
        cause: Exhaustion,
    },
}

/// Where the code between the tests of a map and its jump is.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct Place {
    /// Whether the extended flow of the start gives the table.
    extended: bool,
    /// As in [`crate::cfg::RegionBound::stretch`]. Without any, the code goes from the
    /// comparison or the mask to the jump.
    parts: Vec<(u32, u32)>,
}

impl Place {
    pub(super) fn extended(parts: Vec<(u32, u32)>) -> Self {
        Self {
            extended: true,
            parts,
        }
    }
}

/// The maps whose search a quota or a limit stopped, and the first one that did.
pub(super) type Unsearched = Option<(u64, Exhaustion)>;

/// Counts in `unsearched` one more map, that `cause` stopped.
fn count(unsearched: &mut Unsearched, cause: Exhaustion) {
    unsearched.get_or_insert((0, cause)).0 += 1;
}

/// Searches the image for the ways into each map of `distinct` that an exact
/// flow gives, and says in it what was found. A map whose bound comes from every
/// path loses it when the image shows a way in or when what it supposes is not in
/// `accepted`. Once a quota whose count only grows stops one search the others are
/// not made, and what was found before it stands. A limit of one flow leaves open
/// only the maps that need that flow.
///
/// A map of a flow that is not exact supposes more than this, and its evidence says so.
/// It is searched after the others and only for the branches that a quota or a limit
/// left open ([`left_open`]). `cut` gives [`crate::claim::AddressClaim::cut`] of the jump
/// of each one, by its position.
pub(super) fn search(
    analysis: &mut Analysis<'_, '_>,
    distinct: &mut [Option<CaseOutcome>],
    accepted: ProgramSet,
    cut: impl Fn(usize) -> Option<Exhaustion>,
) -> Result<Unsearched, AnalysisError> {
    let mut ended = None;
    let mut unsearched: Unsearched = None;
    let mut read = Read::default();
    for outcome in &mut *distinct {
        let Some(CaseOutcome::Map(map)) = outcome else {
            continue;
        };
        let Some(owner) = owner(map) else {
            continue;
        };
        let mut stretch = Vec::new();
        let (ways, stopped) = match ended {
            Some(_) => (None, ended),
            None => ways_of(analysis, &mut read, map, owner, accepted, &mut stretch)?,
        };
        ended = stopped.filter(|cause| cause.kind() == QuotaKind::Cumulative);
        map.ways = match (ways, stopped) {
            (Some(ways), _) => ways,
            (None, Some(cause)) => {
                count(&mut unsearched, cause);
                if let (Some((_, first)), Some(cause)) = (&mut unsearched, ended) {
                    *first = cause;
                }
                Ways::NotSearched { stretch, cause }
            }
            (None, None) => unreachable!("a search ends with an answer or by a quota"),
        };
        let lost = match &map.ways {
            Ways::Shown(_) => true,
            Ways::Supposed { refused, .. } => !refused.is_empty(),
            Ways::Unproven | Ways::NotSearched { .. } => false,
        };
        if lost && map.region.is_some() {
            *outcome = Some(CaseOutcome::Entered {
                start: owner,
                ways: std::mem::take(&mut map.ways),
            });
        }
    }
    for (at, outcome) in distinct.iter_mut().enumerate() {
        let Some(CaseOutcome::Map(map)) = outcome else {
            continue;
        };
        // The answer already tells a limit of its own flow.
        let CaseEvidence::PartialFlow {
            start, limit: None, ..
        } = map.evidence
        else {
            continue;
        };
        let mut stretch = Vec::new();
        let open = match ended {
            Some(_) => ended,
            None => left_open(analysis, &mut read, map, (start, cut(at)), &mut stretch)?,
        };
        if let Some(cause) = open {
            ended = ended.or(open.filter(|cause| cause.kind() == QuotaKind::Cumulative));
            count(&mut unsearched, cause);
            map.ways = Ways::NotSearched { stretch, cause };
        }
    }
    Ok(unsearched)
}

/// The quota or the limit that left open whether a branch goes into the code between the
/// tests of `map` and its jump, past what bounds it. `start` is the one of its flow, which
/// is not exact. Only the bytes of a branch to that code count, since a flow that was cut
/// short with none of them may still lead anywhere. A branch that is certain with no limit
/// is not told, for the map proves nothing of who else gets to its jump.
///
/// `cut` is the limit of a flow near the jump, which past it may have the jump too. That flow
/// may go in by a relocated dword with an address there, or have as code the bytes of a
/// branch that are inside another instruction, and then nothing else tells the limit. A
/// `call` is no such branch, since a flow does not follow it.
fn left_open(
    analysis: &mut Analysis<'_, '_>,
    read: &mut Read,
    map: &CaseMap,
    (start, cut): (Va, Option<Exhaustion>),
    stretch: &mut Vec<Range<Va>>,
) -> Result<Option<Exhaustion>, AnalysisError> {
    if let Err(error) = stretch_of(analysis, map, stretch) {
        return quota(error).map(Some);
    }
    // Most maps have none, and a flow that is not exact is built again to be read.
    match analysis.is_branched_into(stretch)? {
        Ok(true) => {}
        Ok(false) if cut.is_none() => return Ok(None),
        Ok(false) => {}
        Err(cause) => return Ok(Some(cause)),
    }
    let mut found = Vec::new();
    if let Err(error) = places_of(analysis, read, map, start, false) {
        return quota(error).map(Some);
    }
    if let Err(cause) = analysis.ways_in_session(&read.places, stretch, true, &mut found)? {
        return Ok(Some(cause));
    }
    let ranges = (found.len() as u64).saturating_mul(stretch.len() as u64);
    if let Err(error) = analysis.budget().work(ranges) {
        return quota(error.into()).map(Some);
    }
    let goes_in = |way: &WayIn| {
        let within = |from| stretch.iter().any(|range| range.contains(&from));
        way.at == way.into && !way.from.is_some_and(within)
    };
    let left = |way: &WayIn| match way.kind {
        WayKind::Pointed => cut,
        WayKind::Jumped if way.doubt == Some(Doubt::Inside) => way.cut.or(cut),
        WayKind::Called | WayKind::Jumped => way.cut,
        WayKind::Named | WayKind::Loader | WayKind::Started => None,
    };
    Ok((found.iter().filter(|way| goes_in(way))).find_map(left))
}

/// The start whose exact flow gives the map, the first one when there are
/// several.
fn owner(map: &CaseMap) -> Option<Va> {
    match map.evidence {
        CaseEvidence::Flow { start } | CaseEvidence::NotExclusive { start, .. } => Some(start),
        CaseEvidence::United { .. } => map.starts.first().map(|of| of.start),
        CaseEvidence::PartialFlow { .. } | CaseEvidence::Unanchored { .. } => None,
    }
}

/// The flow whose places were read last, by its start and whether it is the
/// extended one. Sites that follow each other are often in one function.
#[derive(Default)]
struct Read {
    of: Option<(Va, bool)>,
    places: FlowPlaces,
}

/// `error` as the quota behind it, or itself.
fn quota(error: AnalysisError) -> Result<Exhaustion, AnalysisError> {
    match error {
        AnalysisError::Index(error) => parent_exhaustion(&error).ok_or(AnalysisError::Index(error)),
        AnalysisError::Flow(CfgError::Exhausted(resource)) => Ok(Exhaustion::Cfg(resource)),
        error => Err(error),
    }
}

/// What is known of the ways into `map`, `None` when a quota ended before, and
/// the quota that ended. Leaves in `stretch` the code to search, which a quota
/// may cut short.
fn ways_of(
    analysis: &mut Analysis<'_, '_>,
    read: &mut Read,
    map: &CaseMap,
    owner: Va,
    accepted: ProgramSet,
    stretch: &mut Vec<Range<Va>>,
) -> Result<(Option<Ways>, Option<Exhaustion>), AnalysisError> {
    let mut found = Vec::new();
    let mut stopped = None;
    let mut unknown = false;
    let mut others: Vec<FlowPlaces> = Vec::new();
    let one = [owner];
    let count = map.starts.len().max(1);
    let start = |at: usize| map.starts.get(at).map_or(one[0], |of| of.start);
    for at in 0..count {
        let first = stretch.len();
        let placed = if map.starts.is_empty() {
            place(analysis, read, map, owner, stretch)
        } else {
            place_of_start(analysis, read, map, start(at), stretch)
        };
        if let Err(error) = placed {
            stopped = Some(quota(error)?);
            break;
        }
        let base = analysis.image().image_base().0;
        let mut before = found.len();
        let part = &stretch[first..];
        let cut = match analysis.ways_in_session(&read.places, part, false, &mut found)? {
            Ok(searched) => {
                unknown |= searched.unguarded > 0 || !searched.tables;
                searched.cut
            }
            Err(cause) => {
                // Nothing tells yet whether these jumps are of another start.
                let mut at = 0;
                found.retain(|way| {
                    at += 1;
                    at <= before || count == 1 || !of_a_start(way)
                });
                stopped = Some(cause);
                break;
            }
        };
        // Every instruction of the stretch is of the flow of a start of the map. So the
        // bytes of a jump there are an edge of that flow or are inside one of them, and
        // who runs those went into the stretch before, which the search looks for.
        let ranges = (found.len() as u64).saturating_mul(stretch.len() as u64);
        if let Err(error) = analysis.budget().work(2 * ranges) {
            stopped = Some(quota(error.into())?);
            break;
        }
        let counts = |way: &WayIn| {
            let jump = way.kind == WayKind::Jumped || way.doubt == Some(Doubt::Inside);
            let within = |from| stretch.iter().any(|range| range.contains(&from));
            way.confirmed || !jump || !way.from.is_some_and(within)
        };
        before = found[..before].iter().filter(|way| counts(way)).count();
        found.retain(counts);
        // The flow of another start of the map may go in, and its values are in
        // the map.
        for other in (0..count).filter(|&other| other != at) {
            if !found[before..].iter().any(of_a_start) {
                break;
            }
            let placed = place_of_start(analysis, read, map, start(other), &mut Vec::new());
            if let Err(error) = placed {
                found.truncate(before);
                stopped = Some(quota(error)?);
                break;
            }
            let rva = |va: Va| (va.0 - base) as u32;
            let mut kept = before;
            for next in before..found.len() {
                let way: WayIn = found[next];
                let edge = way.kind == WayKind::Jumped
                    && way
                        .from
                        .is_some_and(|from| read.places.goes(rva(from), rva(way.at)));
                // Its own search has the ways into its instructions.
                let mut runs = false;
                if way.at != way.into {
                    match analysis.starts_at(&read.places, way.at)? {
                        Ok(starts) => runs = starts,
                        Err(cause) => {
                            found.truncate(before);
                            stopped = Some(cause);
                            break;
                        }
                    }
                }
                if !edge && !runs {
                    found[kept] = way;
                    kept += 1;
                }
            }
            if stopped.is_some() {
                break;
            }
            found.truncate(kept);
        }
        if stopped.is_none() {
            if count > 1 && others.is_empty() {
                stopped = places_of_starts(analysis, read, map, &mut others)?;
            }
            if stopped.is_none() {
                let own = match count > 1 {
                    true => &others,
                    false => std::slice::from_ref(&read.places),
                };
                let part = &stretch[first..];
                let asked = analysis.shown_in_session(own, part, &mut found, before)?;
                stopped = asked.err();
            }
        }
        // One that is certain, and of no start of the map, needs nothing else.
        if !found.iter().any(|way| way.confirmed) {
            let left = || found[before..].iter().find_map(|way| way.cut);
            stopped = stopped.or(cut).or_else(left);
        }
        if stopped.is_some() {
            break;
        }
    }
    // What is certain stands whatever a quota left out.
    if let Some(way) = found.iter().find(|way| way.confirmed) {
        return Ok((Some(Ways::Shown(*way)), stopped));
    }
    if stopped.is_some() {
        return Ok((None, stopped));
    }
    let mut program = ProgramSet::of(Supposition::KnownAddresses);
    if unknown || !found.is_empty() {
        program = SUPPOSED;
    }
    if let Err(error) = merge(stretch, analysis.budget()) {
        return Ok((None, Some(quota(error.into())?)));
    }
    let refused = program.without(accepted);
    let ways = Ways::Supposed {
        stretch: std::mem::take(stretch),
        program,
        refused,
    };
    Ok((Some(ways), None))
}

/// Reads into `all` the places of the flow of each start of `map`, since who comes from any of
/// them brings a value that the map has. Gives the quota that stopped it.
fn places_of_starts(
    analysis: &mut Analysis<'_, '_>,
    read: &mut Read,
    map: &CaseMap,
    all: &mut Vec<FlowPlaces>,
) -> Result<Option<Exhaustion>, AnalysisError> {
    if let Err(error) = analysis.budget().allocate(all, map.starts.len()) {
        return quota(error.into()).map(Some);
    }
    for of in &map.starts {
        if let Err(error) = place_of_start(analysis, read, map, of.start, &mut Vec::new()) {
            return quota(error).map(Some);
        }
        all.push(std::mem::take(&mut read.places));
        read.of = None;
    }
    Ok(None)
}

/// Whether another start of the map may have `way` as its own, by an edge of its
/// flow or by code of it that runs into the part.
fn of_a_start(way: &WayIn) -> bool {
    way.kind == WayKind::Jumped || way.at != way.into
}

/// Puts the ranges in order, the ones that meet as one.
fn merge(stretch: &mut Vec<Range<Va>>, budget: &mut Budget) -> crate::Result<()> {
    if stretch.len() < 2 {
        return Ok(());
    }
    budget.sort(stretch.len())?;
    sort_moving_by_key(stretch, budget, |range| (range.start, range.end))?;
    stretch.dedup_by(|next, last| {
        let meets = next.start <= last.end;
        if meets {
            last.end = last.end.max(next.end);
        }
        meets
    });
    Ok(())
}

/// The code between the comparison or the mask of `map` and its jump, for a
/// flow that has no region there. Any value may get to the comparison, and past
/// its first byte it is another instruction.
fn chain(
    image: &PeView<'_>,
    cfg: &mut CfgBudget<'_>,
    chain: Va,
    site: Va,
) -> Result<Range<Va>, CfgError> {
    let jump = cfg.decode_one(image, site, RedecodeKind::Semantic)?;
    let len = jump.map_or(1, |jump| u64::from(jump.len));
    Ok(Va(chain.0 + 1)..Va(site.0 + len))
}

/// Adds the parts of a region to `stretch`.
fn region(
    image: &PeView<'_>,
    cfg: &mut CfgBudget<'_>,
    parts: &[(u32, u32)],
    stretch: &mut Vec<Range<Va>>,
) -> Result<(), CfgError> {
    let va = |rva: u32| Va(image.image_base().0 + u64::from(rva));
    for &(from, to) in parts {
        push(cfg, stretch, va(from)..va(to))?;
    }
    Ok(())
}

fn push(
    cfg: &mut CfgBudget<'_>,
    stretch: &mut Vec<Range<Va>>,
    range: Range<Va>,
) -> Result<(), CfgError> {
    let pushed = cfg.parent_mut().push(stretch, range);
    pushed.map_err(|error| parent_error(&error))
}

/// The quota under which a flow that was built again gives less than it gave to the map.
fn spent(doubt: FlowDoubt) -> CfgError {
    CfgError::Exhausted(match doubt {
        FlowDoubt::Budget(cause) => cause,
        FlowDoubt::Weak(_) => CfgResource::ParentWork,
    })
}

/// Adds to `stretch` the code between the tests and the jump of `map`, which has
/// one start.
fn stretch_of(
    analysis: &mut Analysis<'_, '_>,
    map: &CaseMap,
    stretch: &mut Vec<Range<Va>>,
) -> Result<(), AnalysisError> {
    let parts = &map.place.parts;
    let image = analysis.image();
    let found = analysis.with_session(|cfg| {
        if parts.is_empty() {
            let range = chain(image, cfg, map.chain, map.site)?;
            push(cfg, stretch, range)
        } else {
            region(image, cfg, parts, stretch)
        }
    });
    found.map_err(AnalysisError::Flow)
}

/// [`stretch_of`], and reads the places of the exact flow of `map`.
fn place(
    analysis: &mut Analysis<'_, '_>,
    read: &mut Read,
    map: &CaseMap,
    start: Va,
    stretch: &mut Vec<Range<Va>>,
) -> Result<(), AnalysisError> {
    stretch_of(analysis, map, stretch)?;
    places_of(analysis, read, map, start, true)
}

/// Reads the places of the flow of `start`, which gives `map`, unless they are the last
/// ones that were read. A quota under which it gives less than it gave to the map stops
/// this, as when it is no longer `exact`.
fn places_of(
    analysis: &mut Analysis<'_, '_>,
    read: &mut Read,
    map: &CaseMap,
    start: Va,
    exact: bool,
) -> Result<(), AnalysisError> {
    let extended = map.place.extended;
    if read.of == Some((start, extended)) {
        return Ok(());
    }
    let image = analysis.image();
    read.of = None;
    let placed = analysis.with_flows(|flows, cache, cfg| {
        let flow = if extended {
            flows.get_extended(cache, cfg, start)?.0
        } else {
            flows.get(cache, cfg, start)?
        };
        cfg.charge_work(flow.unresolved.len() as u64 + 1, WorkKind::Query)?;
        let of_the_map = |doubt: &FlowDoubt| exact || matches!(doubt, FlowDoubt::Budget(_));
        if let Some(doubt) = flow_doubt(flow).filter(of_the_map) {
            return Err(spent(doubt));
        }
        let places = read.places.read(image, flow, cfg.parent_mut());
        places.map_err(|error| parent_error(&error))
    })?;
    placed.map_err(AnalysisError::Flow)?;
    read.of = Some((start, extended));
    Ok(())
}

/// [`place`] for one of the starts of a map that has several, which comes from
/// their extended flows.
fn place_of_start(
    analysis: &mut Analysis<'_, '_>,
    read: &mut Read,
    map: &CaseMap,
    start: Va,
    stretch: &mut Vec<Range<Va>>,
) -> Result<(), AnalysisError> {
    let (site, image) = (map.site, analysis.image());
    read.of = None;
    let placed = analysis.with_flows(|flows, cache, cfg| {
        let base = image.image_base().0;
        let rva = (site.0 - base) as u32;
        let (flow, bounds) = flows.get_extended(cache, cfg, start)?;
        let searches = search_work(flow.jump_tables.len()) + search_work(bounds.len());
        let doubt = flow.unresolved.len() as u64 + 1;
        cfg.charge_work(searches + doubt, WorkKind::Query)?;
        let tables = &flow.jump_tables;
        let table = tables.binary_search_by_key(&rva, |table| table.site_rva);
        if let Some(doubt) = flow_doubt(flow) {
            return Err(spent(doubt));
        }
        let at = table.map_err(|_| CfgError::Exhausted(CfgResource::ParentWork))?;
        if let Ok(of) = bounds.binary_search_by_key(&rva, |bound| bound.site_rva) {
            region(image, cfg, &bounds[of].stretch, stretch)?;
        } else {
            let compare = Va(base + u64::from(tables[at].chain_rva));
            let range = chain(image, cfg, compare, site)?;
            push(cfg, stretch, range)?;
        }
        let places = read.places.read(image, flow, cfg.parent_mut());
        places.map_err(|error| parent_error(&error))
    })?;
    placed.map_err(AnalysisError::Flow)?;
    read.of = Some((start, true));
    Ok(())
}
