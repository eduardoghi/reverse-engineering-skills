//! Text of the owner axis of a claim, the line that says which function holds
//! a reference site.
//!
//! An exclusive owner keeps the line of the Python reference,
//! `function 0x...`. Every weaker level has a line of its own, so the output
//! never states more than the claim. An owner whose exact flow reaches the
//! site without proven exclusivity is `reached from`, an owner linked only
//! by the stub of an exception frame says so, and only weak flows give
//! `probably`. Without a covering flow the structural line of the reference
//! (`nearest prologue`) remains, and a quota gives `owner not determined`.

use crate::Va;
use crate::claim::{Link, OwnerClaim, Weakness};

/// What the owner line of a site is.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum OwnerText {
    /// A line of its own.
    Line(OwnerLine),
    /// The nearest prologue, not checked to reach the site, as the Python
    /// reference says when no flow holds it.
    NearestPrologue,
    /// A quota stopped the work, and the nearest prologue follows.
    NotDetermined,
}

/// An owner line that names a start.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum OwnerLine {
    Exclusive { start: Va, link: Link },
    Reached { start: Va, link: Link },
    Conflict { first: Va, second: Va },
    Probable { start: Va, weakness: Weakness },
}

/// The line that `claim` allows.
pub(crate) fn owner_text(claim: &OwnerClaim) -> OwnerText {
    match *claim {
        OwnerClaim::Exclusive { start, link, .. } => {
            OwnerText::Line(OwnerLine::Exclusive { start, link })
        }
        OwnerClaim::Reached { start, link, .. } => {
            OwnerText::Line(OwnerLine::Reached { start, link })
        }
        OwnerClaim::Conflict { first, second, .. } => {
            OwnerText::Line(OwnerLine::Conflict { first, second })
        }
        OwnerClaim::Probable {
            start, weakness, ..
        } => OwnerText::Line(OwnerLine::Probable { start, weakness }),
        OwnerClaim::NotRecovered { .. } | OwnerClaim::NotCode(_) => OwnerText::NearestPrologue,
        OwnerClaim::NotAnalyzed { .. } => OwnerText::NotDetermined,
    }
}

/// The text of a quota that stopped the work for the owner.
pub(crate) const NOT_DETERMINED: &str = "owner not determined (work budget)";

impl OwnerLine {
    /// Upper bound of the length of the line, for the budget.
    pub(crate) const CAPACITY: usize = 80;

    pub(crate) fn render(self) -> String {
        match self {
            Self::Exclusive {
                start,
                link: Link::Flow,
            } => format!("function 0x{:08x}", start.0),
            Self::Exclusive {
                start,
                link: Link::FrameStub { .. },
            } => format!(
                "function 0x{:08x}, in the stub of its exception frame",
                start.0
            ),
            Self::Reached {
                start,
                link: Link::Flow,
            } => format!("reached from 0x{:08x}, not proven exclusive", start.0),
            Self::Reached {
                start,
                link: Link::FrameStub { .. },
            } => format!(
                "in the exception frame stub of 0x{:08x}, not proven exclusive",
                start.0
            ),
            Self::Conflict { first, second } => format!(
                "function 0x{:08x} or 0x{:08x} (candidates disagree)",
                first.0, second.0
            ),
            Self::Probable { start, weakness } => {
                let flow = match weakness {
                    Weakness::Greedy => "greedy flow",
                    Weakness::Partial { .. } => "partial flow",
                    Weakness::OpenPath { .. } => "flow with an open path",
                    Weakness::Unreliable { .. } => "unreliable flow",
                };
                format!("probably 0x{:08x} ({flow}, not verified)", start.0)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cfg::FlowStatus;

    #[test]
    fn every_line_fits_its_capacity() {
        let start = Va(0xffff_ffff);
        let stub = Link::FrameStub { handler: start };
        let lines = [
            OwnerLine::Exclusive {
                start,
                link: Link::Flow,
            },
            OwnerLine::Exclusive { start, link: stub },
            OwnerLine::Reached {
                start,
                link: Link::Flow,
            },
            OwnerLine::Reached { start, link: stub },
            OwnerLine::Conflict {
                first: start,
                second: start,
            },
            OwnerLine::Probable {
                start,
                weakness: Weakness::OpenPath { edge: None },
            },
            OwnerLine::Probable {
                start,
                weakness: Weakness::Unreliable {
                    status: FlowStatus::Complete,
                },
            },
        ];
        for line in lines {
            assert!(line.render().len() <= OwnerLine::CAPACITY, "{line:?}");
        }
    }

    /// The exact line of every level, so that a weaker level can never read
    /// as `function 0x...`.
    #[test]
    fn every_level_has_its_own_line() {
        use crate::cfg::{PartialReason, UnresolvedReason};
        use crate::claim::{Exclusion, Gap, Stop};
        use crate::locate::{Exhaustion, Place, Strength};

        let start = Va(0x401000);
        let other = Va(0x401200);
        let handler = Va(0x401080);
        let strength = Strength::of(crate::code_index::StartEvidence::empty());
        let gap = Gap::Window { farthest: other };
        let line = |claim: OwnerClaim| match owner_text(&claim) {
            OwnerText::Line(line) => line.render(),
            text => panic!("{claim:?} gives {text:?}"),
        };
        for by in [Exclusion::Window, Exclusion::OnDemand] {
            let exclusive = |link| OwnerClaim::Exclusive {
                start,
                strength,
                link,
                by,
            };
            assert_eq!(line(exclusive(Link::Flow)), "function 0x00401000");
            assert_eq!(
                line(exclusive(Link::FrameStub { handler })),
                "function 0x00401000, in the stub of its exception frame"
            );
        }
        let reached = |link| OwnerClaim::Reached {
            start,
            strength,
            link,
            gap,
        };
        assert_eq!(
            line(reached(Link::Flow)),
            "reached from 0x00401000, not proven exclusive"
        );
        assert_eq!(
            line(reached(Link::FrameStub { handler })),
            "in the exception frame stub of 0x00401000, not proven exclusive"
        );
        for reached in 0..=2 {
            assert_eq!(
                line(OwnerClaim::Conflict {
                    first: start,
                    second: other,
                    reached,
                }),
                "function 0x00401000 or 0x00401200 (candidates disagree)"
            );
        }
        for (weakness, flow) in [
            (Weakness::Greedy, "greedy flow"),
            (
                Weakness::Partial {
                    status: FlowStatus::Partial(PartialReason::InvalidInstruction),
                },
                "partial flow",
            ),
            (
                Weakness::OpenPath {
                    edge: Some(UnresolvedReason::Indirect),
                },
                "flow with an open path",
            ),
            (Weakness::OpenPath { edge: None }, "flow with an open path"),
            (
                Weakness::Unreliable {
                    status: FlowStatus::Complete,
                },
                "unreliable flow",
            ),
        ] {
            assert_eq!(
                line(OwnerClaim::Probable {
                    start,
                    weakness,
                    examined: 4,
                    stop: Stop::Window,
                }),
                format!("probably 0x00401000 ({flow}, not verified)")
            );
        }
        // No line names a start without exact evidence.
        let cause = Exhaustion::BatchFlows;
        assert_eq!(
            owner_text(&OwnerClaim::NotAnalyzed {
                cause,
                covered_by: Some(start),
            }),
            OwnerText::NotDetermined
        );
        assert_eq!(
            owner_text(&OwnerClaim::NotRecovered {
                nearest: Some(start),
                examined: 1,
                stop: Stop::Span,
            }),
            OwnerText::NearestPrologue
        );
        assert_eq!(
            owner_text(&OwnerClaim::NotCode(Place::OutsideImage)),
            OwnerText::NearestPrologue
        );
    }
}
