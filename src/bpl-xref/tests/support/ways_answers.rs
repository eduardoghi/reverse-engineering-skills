use bpl_xref::case::{CaseOutcome, Ways};

/// `outcome` as if its other ways in had been searched for, like in `whole`. That
/// is the last work, and a quota that stops it leaves the map as it was.
pub fn as_searched(outcome: &CaseOutcome, whole: &CaseOutcome) -> CaseOutcome {
    let mut outcome = outcome.clone();
    if let (CaseOutcome::Map(map), CaseOutcome::Map(whole)) = (&mut outcome, whole)
        && matches!(map.ways, Ways::NotSearched { .. })
    {
        map.ways = whole.ways.clone();
    }
    outcome
}
