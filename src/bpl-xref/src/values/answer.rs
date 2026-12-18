//! What a value query answers, and the one policy that reads it.

use crate::claim::Weakness;
use crate::dataflow::{DegradeCause, Gpr, HypothesisSet, Kind};
use crate::locate::Exhaustion;

/// A value of a register.
#[non_exhaustive]
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Value {
    Const(u32),
    /// The value that `reg` had at the entry of the function plus `delta`.
    /// For `ESP` that is an address of the frame.
    Entry {
        reg: Gpr,
        delta: i32,
    },
    /// The bits of `mask` are those of `value`, the others are unknown.
    Bits {
        mask: u32,
        value: u32,
    },
    Top(TopCause),
}

/// What the analysis knows of a value it cannot name.
#[non_exhaustive]
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum TopCause {
    /// Any value but an address of the frame.
    NotFrame,
    /// Any value.
    Any,
}

impl Value {
    /// The value of a reached point, `None` for the bottom of the domain.
    pub(crate) fn of(kind: Kind) -> Option<Value> {
        Some(match kind {
            Kind::Bot => return None,
            Kind::Const(value) => Value::Const(value),
            Kind::Entry { reg, delta } => Value::Entry { reg, delta },
            Kind::Bits { mask, value } => Value::Bits { mask, value },
            Kind::Top => Value::Top(TopCause::NotFrame),
            Kind::TopF => Value::Top(TopCause::Any),
        })
    }
}

/// How far an answer may be trusted.
#[non_exhaustive]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Evidence {
    /// The flow is exact and the dataflow reached the point. The value holds
    /// under `hypotheses` (none for a value the code alone proves,
    /// `RtlMeasured` for a measure of the RTL, `AbiBodyUnderAbi` for a body
    /// read under the convention, `AbiAssumed` for the convention alone).
    /// `reach` holds `Returns` when the point is reached only if a call
    /// returns, which the value itself does not depend on.
    Proven {
        hypotheses: HypothesisSet,
        reach: HypothesisSet,
    },
    /// The flow or its final states do not allow facts.
    Degraded(DegradeCause),
    /// A quota stopped the flow, the effects of its calls, the analysis or
    /// the query.
    Incomplete(Exhaustion),
    NotAnalyzed(NotAnalyzed),
}

/// Why a query has no answer from the analysis.
#[non_exhaustive]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NotAnalyzed {
    /// No flow starts at the function.
    InvalidStart,
    /// No instruction of the flow covers the point.
    NotInFlow,
    /// The point lies inside an instruction of the flow.
    InsideInstruction,
    /// `After` an instruction that does not go on to the next one alone.
    OnBranch,
    /// The dataflow reaches no execution of the point.
    Unreached,
    /// The location is not a general register.
    InvalidRegister,
}

/// The answer to one query. The value is read only through
/// [`ValueAnswer::assert`] and [`ValueAnswer::hint`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ValueAnswer {
    value: Option<Value>,
    evidence: Evidence,
}

impl ValueAnswer {
    pub(crate) fn proven(value: Value, hypotheses: HypothesisSet, reach: HypothesisSet) -> Self {
        Self {
            value: Some(value),
            evidence: Evidence::Proven { hypotheses, reach },
        }
    }

    /// An answer without a value.
    pub(crate) fn without(evidence: Evidence) -> Self {
        debug_assert!(!matches!(evidence, Evidence::Proven { .. }));
        Self {
            value: None,
            evidence,
        }
    }

    pub fn evidence(&self) -> Evidence {
        self.evidence
    }

    /// The value, only when it is `Proven`. This is what a consumer may
    /// state.
    pub fn assert(&self) -> Option<&Value> {
        match self.evidence {
            Evidence::Proven { .. } => self.value.as_ref(),
            _ => None,
        }
    }

    /// Any value the answer has, with its evidence, for a consumer that
    /// reports a guess as one. A degraded flow carries no value yet, so only
    /// a `Proven` answer has one.
    pub fn hint(&self) -> Option<(&Value, Evidence)> {
        self.value.as_ref().map(|value| (value, self.evidence))
    }

    /// The weakness of the flow, for a degraded answer of a weak flow.
    pub fn weakness(&self) -> Option<Weakness> {
        match self.evidence {
            Evidence::Degraded(DegradeCause::Flow(weakness)) => Some(weakness),
            _ => None,
        }
    }
}
