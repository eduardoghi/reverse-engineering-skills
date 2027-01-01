//! What a value query answers, and the one policy that reads it.

use crate::Va;
use crate::claim::Weakness;
use crate::dataflow::{self, DegradeCause, ESP, Gpr, HypothesisSet, Kind, OriginKind};
use crate::locate::Exhaustion;
use crate::program::ProgramSet;

/// A value at a point.
#[non_exhaustive]
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Value {
    Const(u32),
    /// A number that lands at an address the image classifies, without a
    /// name. It says where the number lands, not that the code uses it as an
    /// address.
    Symbol(Symbol),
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
    /// An address of the frame, `frame` bytes from EBP at the point and
    /// `entry` bytes from the entry stack pointer. It replaces
    /// `Entry { reg: ESP, delta: entry }` where the dataflow proves EBP an
    /// address of the frame under hypotheses that the answer already lists.
    FrameAddr {
        frame: i32,
        entry: i32,
    },
    /// One of two to four values.
    Set(Atoms),
    /// Some value that the instruction at `site` loaded from memory that no
    /// stack position holds, never an address of the frame. It names where
    /// the value comes from, not which one it is, since two answers with the
    /// same site may see two executions of it.
    LoadOf {
        site: Va,
    },
    /// Some value that the call at `site` left in its result register
    /// `reg`, never an address of the frame. Provenance only, as `LoadOf`.
    CallResult {
        site: Va,
        reg: Gpr,
    },
    /// The bits of `mask` are those of `value`, the others are unknown.
    Bits {
        mask: u32,
        value: u32,
    },
    Top(TopCause),
}

/// An address of the image, by where it lands.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Symbol {
    pub va: Va,
    pub kind: SymbolKind,
}

/// Where an address lands in the image.
#[non_exhaustive]
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum SymbolKind {
    /// The start of one import slot that no other slot overlaps.
    Import,
    /// The address of an export.
    Export,
    /// Elsewhere in an executable section.
    Code,
    /// Elsewhere in a section that is not executable.
    Data,
}

/// One value of [`Value::Set`]. None is an address of the frame.
#[non_exhaustive]
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Atom {
    Const(u32),
    /// As [`Value::Symbol`], with its fields inline so that an atom keeps
    /// the size of the others.
    Symbol {
        va: Va,
        kind: SymbolKind,
    },
    Entry {
        reg: Gpr,
        delta: i32,
    },
    Arg {
        offset: i32,
        delta: i32,
    },
    /// Some value that the instruction at `site` loaded.
    LoadOf {
        site: Va,
    },
    /// Some value that the call at `site` left in its result register.
    CallResult {
        site: Va,
        reg: Gpr,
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
    /// Any value but an address of the frame, unless the code copied one in
    /// parts, as through the flags (README, Local dataflow).
    NotFrame,
    /// Any value.
    Any,
    /// Some value that the instruction at `site` loaded, which may be an
    /// address of the frame because one escaped before the load. The memory
    /// it reads may be a stack position, since its address may be one of the
    /// frame too. `frame` is always true, since a load that gives no address
    /// of the frame is a `LoadOf`.
    Load { site: Va, frame: bool },
    /// Some value that the call at `site` left, which may be an address of
    /// the frame (`frame`), or which the effect of the call does not tie to
    /// one result register.
    CallResult { site: Va, frame: bool },
}

/// What the presentation of a value reads besides the state, the image that
/// classifies a number and the result register of each call.
pub(crate) trait Resolve {
    /// The image base of the sites.
    fn base(&self) -> u64;
    /// Most work of one `symbol`.
    fn symbol_work(&self) -> u64;
    /// Most work of one `result`.
    fn result_work(&self) -> u64;
    /// Where `value` lands in the image, if it does.
    fn symbol(&self, value: u32) -> Option<Symbol>;
    /// The one result register of the call at RVA `site`.
    fn result(&self, site: u32) -> Option<Gpr>;
}

/// Work of presenting `value`, whose set has `atoms`. One unit, and per
/// value or atom the classification of a number for a constant and the
/// search of the result register for the result of a call that is no frame
/// address, the only ones [`present`] asks of `resolve`.
pub(crate) fn present_work(
    value: dataflow::Value,
    atoms: &[dataflow::Value],
    resolve: &impl Resolve,
) -> u64 {
    let asked = |value: dataflow::Value| match value.kind() {
        Kind::Const(_) => resolve.symbol_work(),
        Kind::Origin {
            kind: OriginKind::CallResult,
            frame: false,
            ..
        } => resolve.result_work(),
        _ => 0,
    };
    let atoms: u64 = match value.kind() {
        Kind::Set(_) => atoms.iter().map(|&atom| asked(atom)).sum(),
        _ => asked(value),
    };
    1 + atoms
}

/// The public value of `value`, whose set has `atoms`, at a point where EBP
/// holds `ebp`, and its hypotheses, those of the value and `extra`, which a
/// frame position adds for EBP. `None` for the bottom of the domain. A frame
/// address is a `FrameAddr` only when the hypotheses of EBP are among those
/// of the answer, so the frame coordinate never weakens it. An `Origin` that
/// may be a frame address, or a call whose result register is not one, is a
/// `Top` with its site. A set with an atom that has no public form is
/// `Top(NotFrame)`, since a set never holds a frame address.
pub(crate) fn present(
    value: dataflow::Value,
    atoms: &[dataflow::Value],
    ebp: dataflow::Value,
    extra: HypothesisSet,
    resolve: &impl Resolve,
) -> Option<(Value, HypothesisSet)> {
    let hypotheses = value.hypotheses().union(extra);
    let site = |rva: u32| Va(resolve.base() + u64::from(rva));
    let number = |c: u32| resolve.symbol(c);
    let found = match value.kind() {
        Kind::Bot => return None,
        Kind::Const(c) => number(c).map_or(Value::Const(c), Value::Symbol),
        Kind::Entry { reg: ESP, delta } => match ebp.kind() {
            Kind::Entry {
                reg: ESP,
                delta: at,
            } if ebp.hypotheses().is_subset(hypotheses) => Value::FrameAddr {
                frame: delta.wrapping_sub(at),
                entry: delta,
            },
            _ => Value::Entry { reg: ESP, delta },
        },
        Kind::Entry { reg, delta } => Value::Entry { reg, delta },
        Kind::Arg { offset, delta } => Value::Arg { offset, delta },
        Kind::Origin {
            site: rva,
            kind: OriginKind::Load,
            frame: false,
        } => Value::LoadOf { site: site(rva) },
        Kind::Origin {
            site: rva,
            kind: OriginKind::Load,
            frame: true,
        } => Value::Top(TopCause::Load {
            site: site(rva),
            frame: true,
        }),
        Kind::Origin {
            site: rva,
            kind: OriginKind::CallResult,
            frame,
        } => match (!frame).then(|| resolve.result(rva)).flatten() {
            Some(reg) => Value::CallResult {
                site: site(rva),
                reg,
            },
            None => Value::Top(TopCause::CallResult {
                site: site(rva),
                frame,
            }),
        },
        Kind::Set(_) => {
            let mut out = [Atom::Const(0); dataflow::SET_ATOMS];
            let mut len = 0;
            for (slot, atom) in out.iter_mut().zip(atoms) {
                *slot = match atom.kind() {
                    Kind::Const(c) => number(c).map_or(Atom::Const(c), |symbol| Atom::Symbol {
                        va: symbol.va,
                        kind: symbol.kind,
                    }),
                    Kind::Entry { reg, delta } if reg != ESP => Atom::Entry { reg, delta },
                    Kind::Arg { offset, delta } => Atom::Arg { offset, delta },
                    Kind::Origin {
                        site: rva,
                        kind: OriginKind::Load,
                        frame: false,
                    } => Atom::LoadOf { site: site(rva) },
                    Kind::Origin {
                        site: rva,
                        kind: OriginKind::CallResult,
                        frame: false,
                    } => match resolve.result(rva) {
                        Some(reg) => Atom::CallResult {
                            site: site(rva),
                            reg,
                        },
                        None => return Some((Value::Top(TopCause::NotFrame), hypotheses)),
                    },
                    _ => return Some((Value::Top(TopCause::NotFrame), hypotheses)),
                };
                len += 1;
            }
            if len < 2 {
                Value::Top(TopCause::NotFrame)
            } else {
                Value::Set(Atoms {
                    atoms: out,
                    len: len as u8,
                })
            }
        }
        Kind::Bits { mask, value } => Value::Bits { mask, value },
        Kind::Top => Value::Top(TopCause::NotFrame),
        Kind::Byte | Kind::TopF => Value::Top(TopCause::Any),
    };
    Some((found, hypotheses))
}

/// How far an answer may be trusted.
#[non_exhaustive]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Evidence {
    /// The flow is exact and the dataflow reached the point. The value holds
    /// under `hypotheses` (none for a value the code alone proves,
    /// `RtlMeasured` for a measure of the RTL, `AbiBodyUnderAbi` for a body
    /// read under the convention, `AbiAssumed` for the convention alone,
    /// `NoAlias` for an incoming argument kept across a store through a
    /// pointer, `EbpHandler` for the frame pointer of a handler), those
    /// of EBP included for a position of the frame. For the calls crossed
    /// they give every kind of evidence that the value rests on, and not
    /// which calls those are. That identity is left out on purpose, so the
    /// answer keeps its size. `reach` holds `Returns` when the point is
    /// reached only if a call returns, which the value itself does not
    /// depend on.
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
    /// `AfterCall` an instruction that is not a call.
    NotCall,
    /// A position of the frame where the dataflow does not prove that EBP
    /// holds an address of the frame.
    NoFrame,
    /// The dataflow reaches no execution of the point.
    Unreached,
    /// The location is not a general register or a part of one.
    InvalidRegister,
}

/// The answer to one query. The value is read only through
/// [`ValueAnswer::assert`], [`ValueAnswer::assert_under`] and
/// [`ValueAnswer::hint`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ValueAnswer {
    value: Option<Value>,
    evidence: Evidence,
    program: ProgramSet,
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
            program: ProgramSet::EMPTY,
        }
    }

    /// The answer, when all of it, its evidence included, supposes `program`.
    pub(crate) fn supposing(self, program: ProgramSet) -> Self {
        Self { program, ..self }
    }

    /// An answer without a value.
    pub(crate) fn without(evidence: Evidence) -> Self {
        debug_assert!(!matches!(evidence, Evidence::Proven { .. }));
        Self {
            value: None,
            evidence,
            program: ProgramSet::EMPTY,
        }
    }

    pub fn evidence(&self) -> Evidence {
        self.evidence
    }

    /// What the value and its evidence suppose about the program.
    pub fn program(&self) -> ProgramSet {
        self.program
    }

    /// The value, only when it is `Proven` and supposes nothing about the
    /// program. This is what a consumer may state.
    pub fn assert(&self) -> Option<&Value> {
        self.assert_under(ProgramSet::EMPTY)
    }

    /// The value, only when it is `Proven` and supposes nothing besides
    /// `program`. A consumer that accepts a supposition says it with what it
    /// states.
    pub fn assert_under(&self, program: ProgramSet) -> Option<&Value> {
        match self.evidence {
            Evidence::Proven { .. } if self.program.is_subset(program) => self.value.as_ref(),
            _ => None,
        }
    }

    /// Any value the answer has, with its evidence and what both suppose
    /// about the program, for a consumer that reports a guess as one. A
    /// degraded flow carries no value yet, so only a `Proven` answer has one.
    pub fn hint(&self) -> Option<(&Value, Evidence, ProgramSet)> {
        let value = self.value.as_ref()?;
        Some((value, self.evidence, self.program))
    }

    /// The weakness of the flow, for a degraded answer of a weak flow.
    pub fn weakness(&self) -> Option<Weakness> {
        match self.evidence {
            Evidence::Degraded(DegradeCause::Flow(weakness)) => Some(weakness),
            _ => None,
        }
    }
}
