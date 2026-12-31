//! What every examined start says about one address.
//!
//! An [`OwnerClaim`](super::OwnerClaim) names the strongest start that holds
//! an address. Whoever needs every execution that passes there, such as the
//! callers of a function, asks [`HolderQuery`], whose answer keeps the
//! reading of each start apart, by the same rules of exactness and exclusion.

use super::{
    AddressClaim, ClaimQuery, Evidence, Says, SiteAxis, SiteLevel, budget_cause, decide, exact,
    excludes,
};
use crate::Va;
use crate::locate::{Coverage, Exhaustion, MAX_CANDIDATES, Place};

/// Asks for the [`Holders`] of an address.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) struct HolderQuery(pub Va);

/// How the flow of one start reads an address.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Reading {
    /// The flow is exact and holds the address.
    Exact(Coverage),
    /// The flow holds the address, or knows of code there that it does not
    /// follow, without a proof. An exception stub and code after a call that
    /// does not return are read so in an exact flow too.
    Loose,
    /// The flow does not hold the address and no path of it is left open.
    Absent,
    /// The flow does not hold the address, and it may miss a path that does.
    Unsettled,
    /// A quota refused the flow.
    Refused(Exhaustion),
}

/// The reading of the flow of `start`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Holder {
    pub start: Va,
    pub reading: Reading,
    /// The quota or the fixed limit of a flow that weakened this one, which could be
    /// exact and say something else without it.
    pub weakened: Option<Exhaustion>,
    /// Something in the code keeps the flow from being exact as well, whatever the
    /// fixed limit in `weakened` is.
    pub besides: bool,
}

/// The readings of the starts that a claim of the address examines, the
/// nearest first. It has room for those of the first examination alone, since
/// the second one adds as many again.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Holders {
    list: [Option<Holder>; MAX_CANDIDATES],
    /// No instruction starts at the address, under the rule of omission of
    /// the claims.
    pub omitted: bool,
    /// The claim of the address denies or disputes that an instruction starts
    /// there ([`SiteAxis::denies`]).
    denied: bool,
    /// All that the claim of the address says of its site is that no
    /// candidate holds it ([`SiteAxis::uncovered`]).
    uncovered: bool,
    /// The quota that refused the address before any reading.
    pub refused: Option<Exhaustion>,
}

impl Holders {
    const NONE: Holders = Holders {
        list: [None; MAX_CANDIDATES],
        omitted: false,
        denied: false,
        uncovered: false,
        refused: None,
    };

    pub fn iter(&self) -> impl Iterator<Item = Holder> + '_ {
        self.list.iter().flatten().copied()
    }
}

impl SiteAxis for Holders {
    fn refused(cause: Exhaustion) -> Self {
        Self {
            refused: Some(cause),
            ..Self::NONE
        }
    }

    fn outside(_: Place) -> Self {
        Self::NONE
    }

    fn level(&self) -> SiteLevel {
        let starts =
            |holder: Holder| matches!(holder.reading, Reading::Exact(Coverage::Start { .. }));
        if self.refused.is_some() {
            SiteLevel::NotAnalyzed
        } else if self.omitted {
            SiteLevel::Omitted
        } else if self.iter().any(starts) {
            SiteLevel::Confirmed { by_stub: false }
        } else {
            SiteLevel::Unverified
        }
    }

    fn denies(&self) -> bool {
        self.denied
    }

    fn uncovered(&self) -> bool {
        self.uncovered
    }

    fn unread(&self) -> Option<Exhaustion> {
        self.refused
    }
}

impl ClaimQuery for HolderQuery {
    type Site = Holders;

    fn va(&self) -> Va {
        self.0
    }

    fn decide(&self, evidence: &Evidence<'_>) -> AddressClaim<Holders> {
        let claim = decide(evidence, None);
        let mut site = Holders {
            omitted: claim.site.is_omitted(),
            denied: claim.site.denies(),
            uncovered: claim.site.uncovered(),
            refused: evidence.refused,
            ..Holders::NONE
        };
        for (slot, candidate) in site.list.iter_mut().zip(evidence.candidates) {
            let reading = match candidate.says {
                Says::Covered(coverage) if exact(candidate) => Reading::Exact(coverage),
                Says::Covered(_) | Says::Unreached | Says::Stub { .. } => Reading::Loose,
                Says::NotCovered if excludes(candidate) => Reading::Absent,
                Says::NotCovered => Reading::Unsettled,
                Says::Exhausted(resource) => Reading::Refused(Exhaustion::Cfg(resource)),
            };
            let via = &candidate.via;
            *slot = Some(Holder {
                start: candidate.start.va,
                reading,
                weakened: budget_cause(via.status, via.overlap_resolution)
                    .or(candidate.cut.map(Exhaustion::Cfg)),
                besides: candidate.besides,
            });
        }
        AddressClaim {
            owner: claim.owner,
            site,
            refusal: claim.refusal,
            weakened: claim.weakened,
            extendable: claim.extendable,
            limit: claim.limit,
            cut: claim.cut,
        }
    }
}
