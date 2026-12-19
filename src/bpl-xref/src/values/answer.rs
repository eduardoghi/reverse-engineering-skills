//! What a value query answers, and the one policy that reads it.

use crate::Va;
use crate::claim::Weakness;
use crate::dataflow::{self, DegradeCause, Gpr, HypothesisSet, Kind, OriginKind};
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
    /// The dword at `offset` bytes above the entry stack pointer, as the
    /// function received it, plus `delta`. Offset 0 is the return address,
    /// the arguments on the stack follow.
    Arg {
        offset: i32,
        delta: i32,
    },
    /// One of two to four values.
    OneOf(Atoms),
    /// The bits of `mask` are those of `value`, the others are unknown.
    Bits {
        mask: u32,
        value: u32,
    },
    Top(TopCause),
}

/// One value of [`Value::OneOf`]. None is an address of the frame.
#[non_exhaustive]
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Atom {
    Const(u32),
    Entry {
        reg: Gpr,
        delta: i32,
    },
    Arg {
        offset: i32,
        delta: i32,
    },
    /// Some value that the instruction at `site` loaded.
    Load {
        site: Va,
    },
    /// Some value that the call at `site` gave.
    CallResult {
        site: Va,
    },
}

/// Two to four atoms, in a fixed order.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Atoms {
    atoms: [Atom; dataflow::SET_ATOMS],
    len: u8,
}

impl Atoms {
    pub fn as_slice(&self) -> &[Atom] {
        &self.atoms[..usize::from(self.len)]
    }
}

/// What the analysis knows of a value it cannot name.
#[non_exhaustive]
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum TopCause {
    /// Any value but an address of the frame.
    NotFrame,
    /// Any value.
    Any,
    /// Some value that the instruction at `site` loaded from memory that no
    /// stack position holds. `frame` when it may be an address of the
    /// frame, because one escaped before the load.
    Load { site: Va, frame: bool },
    /// Some value that the call at `site` left in the register, a result or
    /// a destroyed one. `frame` when it may be an address of the frame,
    /// because the callee received one.
    CallResult { site: Va, frame: bool },
}

impl Value {
    /// The value of a reached point, `None` for the bottom of the domain.
    /// `atoms` are those of a set, and `base` the image base of the sites.
    pub(crate) fn of(kind: Kind, atoms: &[dataflow::Value], base: u64) -> Option<Value> {
        let site = |rva: u32| Va(base + u64::from(rva));
        Some(match kind {
            Kind::Bot => return None,
            Kind::Const(value) => Value::Const(value),
            Kind::Entry { reg, delta } => Value::Entry { reg, delta },
            Kind::Arg { offset, delta } => Value::Arg { offset, delta },
            Kind::Origin {
                site: rva,
                kind,
                frame,
            } => Value::Top(match kind {
                OriginKind::Load => TopCause::Load {
                    site: site(rva),
                    frame,
                },
                OriginKind::CallResult => TopCause::CallResult {
                    site: site(rva),
                    frame,
                },
            }),
            Kind::Set(_) => {
                let mut out = [Atom::Const(0); dataflow::SET_ATOMS];
                let mut len = 0;
                for (slot, atom) in out.iter_mut().zip(atoms) {
                    *slot = match atom.kind() {
                        Kind::Const(value) => Atom::Const(value),
                        Kind::Entry { reg, delta } => Atom::Entry { reg, delta },
                        Kind::Arg { offset, delta } => Atom::Arg { offset, delta },
                        Kind::Origin {
                            site: rva,
                            kind: OriginKind::Load,
                            ..
                        } => Atom::Load { site: site(rva) },
                        Kind::Origin {
                            site: rva,
                            kind: OriginKind::CallResult,
                            ..
                        } => Atom::CallResult { site: site(rva) },
                        _ => return Some(Value::Top(TopCause::NotFrame)),
                    };
                    len += 1;
                }
                if len < 2 {
                    return Some(Value::Top(TopCause::NotFrame));
                }
                Value::OneOf(Atoms {
                    atoms: out,
                    len: len as u8,
                })
            }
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
    /// A value of the analysis under `hypotheses`. Any value (`Top(Any)`)
    /// rests on none, whatever the dataflow forgot to reach it.
    pub(crate) fn proven(value: Value, hypotheses: HypothesisSet, reach: HypothesisSet) -> Self {
        let hypotheses = match value {
            Value::Top(TopCause::Any) => HypothesisSet::EMPTY,
            _ => hypotheses,
        };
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
