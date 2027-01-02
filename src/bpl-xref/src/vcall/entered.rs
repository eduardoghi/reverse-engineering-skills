//! Whether the file shows a way to a call past the start of its function.
//!
//! The registers of a call are read from the start of the function that its
//! answer names, and the answer is about every execution of the call. So the
//! code around the function is looked at for each answer that names targets
//! ([`Analysis::entries_to`]), once for each function. An answer without
//! targets states nothing of the register, and none is looked for.
//!
//! That is the last thing of a run. A quota that ends there leaves the answer
//! as it is, under `indexed-owners`, and the answer names the quota.
//!
//! [`Analysis::entries_to`]: crate::analysis::Analysis::entries_to

use super::{Answer, Solved, unless_spent};
use crate::analysis::{Analysis, AnalysisError};
use crate::callers::{Entry, WayIn, WayKind};
use crate::cfg::search_work;
use crate::locate::Exhaustion;
use crate::sorting::sort_by_key;
use crate::{Budget, Error, Va};

/// More bytes than an answer takes to say what was found, in either format.
const SAID: u64 = 256;

/// The work to find an answer again and to see its level, but for the searches
/// and for its alternatives, each one compared with the others. It has at most
/// 17 lists, put in order by insertion.
const LEVEL: u64 = 17 * 18 / 2;

#[cfg(test)]
thread_local! {
    static SKIPPED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// While it lives nothing is looked for in its thread, so that a test sees what
/// a quota leaves of the rest of a run, or what that costs.
#[cfg(test)]
pub(super) struct Skipped(());

#[cfg(test)]
impl Skipped {
    pub(super) fn new() -> Self {
        SKIPPED.set(true);
        Self(())
    }
}

#[cfg(test)]
impl Drop for Skipped {
    fn drop(&mut self) {
        SKIPPED.set(false);
    }
}

/// Keeps what the search needs of the flow of `function`, which has an answer
/// with targets, while the cache has it.
pub(super) fn keep(analysis: &mut Analysis<'_, '_>, function: Va) -> Result<(), AnalysisError> {
    #[cfg(test)]
    if SKIPPED.get() {
        return Ok(());
    }
    analysis.keep_map(function)
}

/// Pays for the order of the lists of each answer, found again.
fn order_lists(solved: &Solved<'_, '_>, budget: &mut Budget) -> Result<(), Error> {
    for at in 0..solved.traced.sites.len() {
        let place = solved.found(at);
        let facts = place.traced.sites[place.at].1.facts.iter();
        let known = facts.map(|facts| place.traced.alternatives(facts).len());
        let known: usize = known.sum();
        budget.work((known * (known + 1) / 2) as u64)?;
    }
    Ok(())
}

/// Pays for seeing twice the level of each answer of `solved`, with what the code shows against it.
pub(super) fn pay_for_levels(solved: &Solved<'_, '_>, budget: &mut Budget) -> Result<(), Error> {
    let sites = solved.traced.sites.len();
    let each = 2 * LEVEL + 10 * search_work(sites) + solved.denied.search_work();
    budget.work(sites as u64 * each)?;
    order_lists(solved, budget)?;
    order_lists(solved, budget)
}

/// What the file shows for each site of the first trace of `solved`, `None` for
/// the ones without targets. Each site was asked as many times as `ascending`
/// has it.
pub(super) fn ask(
    analysis: &mut Analysis<'_, '_>,
    solved: &Solved<'_, '_>,
    ascending: &[usize],
) -> Result<Vec<Option<Entry>>, AnalysisError> {
    let sites = &solved.traced.sites;
    let mut entries = Vec::new();
    #[cfg(test)]
    if SKIPPED.get() {
        return Ok(entries);
    }
    let mut asked: Vec<(Va, usize)> = Vec::new();
    let mut calls: Vec<Va> = Vec::new();
    let mut found: Vec<Entry> = Vec::new();
    let mut stop = None;
    let mut ready = |budget: &mut Budget| {
        // Each one is found here and again below.
        let each = LEVEL + 10 * search_work(sites.len());
        budget.work(sites.len() as u64 * each + ascending.len() as u64 * SAID)?;
        order_lists(solved, budget)?;
        budget.sort(sites.len())?;
        budget.allocate(&mut entries, sites.len())?;
        budget.allocate(&mut calls, sites.len())?;
        budget.allocate(&mut found, sites.len())?;
        budget.allocate(&mut asked, sites.len())
    };
    if unless_spent(&mut stop, ready(analysis.budget()))?.is_none() {
        // Saying that the quota ended takes work of its own, which the sites
        // bound.
        ready(&mut Budget::default())?;
    }
    for at in 0..sites.len() {
        let place = solved.found(at);
        let facts = place.traced.sites[place.at].1.facts.as_ref().ok();
        let level = facts.map(|facts| Answer::of(&place, facts).level);
        let function = facts.and_then(|facts| facts.function);
        let start = function.filter(|_| level.is_some_and(|level| level.has_targets()));
        entries.push(None);
        asked.extend(start.map(|function| (function.start, at)));
    }
    let order = |&one: &(Va, usize)| one;
    if stop.is_none() {
        unless_spent(&mut stop, sort_by_key(&mut asked, analysis.budget(), order))?;
    }
    if stop.is_some() {
        sort_by_key(&mut asked, &mut Budget::default(), order)?;
    }
    for lot in asked.chunk_by(|one, other| one.0 == other.0) {
        if stop.is_none() {
            found.clear();
            calls.clear();
            calls.extend(lot.iter().map(|&(_, at)| sites[at].0));
            analysis.entries_to(lot[0].0, &calls, &mut found)?;
        }
        for (count, &(_, at)) in lot.iter().enumerate() {
            let entry = match stop {
                Some(cause) => Entry::Unread(cause),
                None => found[count],
            };
            entries[at] = Some(entry);
        }
        let spent = found.iter().find_map(|entry| match entry {
            Entry::Unread(cause) if cause.spent() => Some(*cause),
            _ => None,
        });
        stop = stop.or(spent);
    }
    Ok(entries)
}

/// The quota that kept `entry` from being known.
pub(super) fn unread(entry: Option<Entry>) -> Option<Exhaustion> {
    match entry {
        Some(Entry::Unread(cause)) => Some(cause),
        _ => None,
    }
}

/// The step that tells of a certain way, one more of the answer.
pub(super) fn step(entry: Option<Entry>) -> Option<String> {
    let Some(Entry::Open(way)) = entry else {
        return None;
    };
    let WayIn {
        at,
        into,
        kind,
        from,
        ..
    } = way;
    let from = from.map_or(0, |from| from.0);
    let who = match kind {
        WayKind::Named => "the image names".to_owned(),
        WayKind::Loader => "the loader calls".to_owned(),
        WayKind::Pointed => format!("the address at 0x{from:08x} is that of"),
        WayKind::Called => format!("the call at 0x{from:08x} goes to"),
        WayKind::Jumped => format!("the branch at 0x{from:08x} goes to"),
        WayKind::Started => "a function starts at".to_owned(),
    };
    let to = match at == into {
        true => format!("0x{:08x}", at.0),
        false => format!("0x{:08x}, which runs into 0x{:08x}", at.0, into.0),
    };
    Some(format!(
        "{who} {to}, past the start of the function and on a path to this call"
    ))
}
