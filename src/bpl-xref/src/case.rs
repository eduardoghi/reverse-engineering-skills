//! The `case` command, the value to target map of a Pascal `case` jump.
//!
//! A site is the address of a `jmp dword [reg*4 + table]`. Which flow
//! answers for it is the decision of the claim policy ([`crate::claim`]),
//! asked once for every site through [`Analysis::claims`]. The map is the
//! jump table that the flow of the start the claim names recognized
//! (`Flow::jump_tables`), with the bound chain that the recognizer proved
//! to dominate the jump within that flow, read again from the image.
//!
//! The evidence of a map is one of three kinds, and the output never states
//! more than it.
//!
//! - Structural ([`CaseEvidence::Flow`]). The owner is exclusive and holds
//!   the site with an exact flow (complete, exact overlap resolution,
//!   reliable and with every path followed). The map is printed as the
//!   Python reference prints it, without a qualifier.
//! - Reached ([`CaseEvidence::NotExclusive`]). The owner reaches the site
//!   with an exact flow, but the claim did not prove it exclusive, so
//!   another start may reach the jump, possibly past the bound. The line
//!   `evidence: reached from 0x..., not proven exclusive (...)` gives the
//!   gap of the claim, whether it is evidence against the owner or only a
//!   start that was not examined.
//! - A weak flow ([`CaseEvidence::PartialFlow`]). Only a partial, greedy,
//!   unreliable flow or one with a path left open holds the site. The map is
//!   the one that flow recognized, and the line `evidence: flow is partial`
//!   says why it proves nothing alone.
//! - Unanchored ([`CaseEvidence::Unanchored`]). No recovered flow covers the
//!   site. Straight runs decoded from 1 to 0x40 bytes before
//!   the jump are read with the rules of the bound chain. The nearest run
//!   that finds a bound gives the map, as in the Python reference, only when
//!   no other run finds another bound or refuses the same comparison, and
//!   when its tables pass the checks of a table site. A mask gives no map,
//!   since a run does not show whether every value may reach it. A run cannot
//!   see a jump into the chain either, so the bound is never more than read
//!   from the bytes, and no label is derived.
//!
//! An exact flow does not follow the code after an interrupt, a trap or a far
//! jump, the handler of an exception frame that it does not recognize, nor
//! another function that it jumps to, and that code may come back to the table
//! jump with a value past the bound. The map then says so in one more line
//! `evidence:` ([`CaseMap::unfollowed`]). A map without it may still have other
//! ways in.
//!
//! A refused table (`NoBound`, `AmbiguousBound`, `Truncated`,
//! `TargetInvalid` and the other reasons of the recognizer) prints its reason
//! and no target, `NoBound` with the line of the Python reference. A weak
//! flow proves no refusal either, so its refusal keeps the line
//! `evidence: flow is partial`. Two owners of the same strength print
//! `owners disagree`, since the claim does not resolve a conflict. An
//! address outside code has its own line.
//!
//! The budget never decides an answer. When a quota stopped the work for a
//! site, refused one of its candidates or weakened the flow of one
//! ([`AddressClaim::weakened`]), the site is `not analyzed (work budget)`,
//! so a smaller budget only turns answers into that line.
//!
//! The arithmetic on the selector right before the comparison is listed as
//! the Python reference lists it. In a flow it is read from the block of the
//! comparison, so it dominates the comparison, and it is unknown when the
//! comparison is reached from elsewhere with arithmetic before it. When the
//! steps are all `add reg, imm` on the 32-bit selector, right after a load
//! of the selector in the same block, the Pascal labels are derived as
//! `slot - imm` and printed with the slot in parentheses.

use std::io::{self, Write};

use crate::analysis::{Analysis, AnalysisError, Flows};
use crate::cfg::{
    CfgBudget, CfgError, CfgResource, Flow, FlowFailure, FlowStatus, JumpTable, OverlapResolution,
    PartialReason, RedecodeKind, RunBound, Unfollowed, UnresolvedEdge, UnresolvedReason, Visit,
    WorkKind, run_bound, run_table, search_work, table_form,
};
use crate::claim::{AddressClaim, Gap, OwnerClaim, SiteClaim, SiteDoubt, Weakness, budget_cause};
use crate::code_index::sort_bound;
use crate::dataflow::DegradeCause;
use crate::locate::{Coverage, Exhaustion, Place, Symbol};
use crate::strings::{budgeted_sort, safe_bytes};
use crate::x86::{Instruction, Mnemonic, OperandKind, Register, format_instruction};
use crate::{Error, ImportTarget, PeView, Rva, Va};

/// Bytes before the jump where the unanchored runs start, as the Python
/// reference reads them.
pub const WINDOW: u32 = 0x40;
/// Reading one value of a map, its index byte and its table entry.
const SLOT_WORK: u64 = 4;
/// Reading one instruction of an unanchored run, in each pass over the run.
const RUN_STEP_WORK: u64 = 1;
/// Mnemonics whose step on the selector the listing shows, with the
/// operand forms of the Python reference.
const STEPS: [Mnemonic; 5] = [
    Mnemonic::Add,
    Mnemonic::Sub,
    Mnemonic::And,
    Mnemonic::Shr,
    Mnemonic::Shl,
];

/// How the map of a jump is known.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CaseEvidence {
    /// A table of the exact flow of `start`, the exclusive owner of the site.
    Flow { start: Va },
    /// A table of the exact flow of `start`, which reaches the site without
    /// being proven exclusive. `gap` is why, so another start may reach the
    /// jump too, maybe without the bound.
    NotExclusive { start: Va, gap: Gap },
    /// A table of the weak flow of `start`, which proves nothing alone.
    PartialFlow { start: Va, weakness: Weakness },
    /// Read from the bytes before the jump, which no recovered flow covers.
    /// `nearest` is the nearest candidate start, not checked to reach it.
    Unanchored { nearest: Option<Va> },
}

/// Why the arithmetic before the comparison is unknown.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnknownArithmetic {
    /// The comparison starts a block that a fallthrough with arithmetic on
    /// the selector also enters, so that arithmetic does not dominate it.
    BranchTarget,
    /// The unanchored runs read different steps, or none decodes anything
    /// before the comparison.
    RunsDisagree,
}

/// The selector arithmetic before the bound.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Arithmetic {
    /// The steps right before the comparison, in program order, as text
    /// (`add eax, -0x22`), empty when there is none. `checked` is false when
    /// they were read from unanchored bytes.
    Steps {
        steps: Vec<String>,
        checked: bool,
    },
    Unknown(UnknownArithmetic),
    /// A mask bounds the selector, which has no comparison and no default.
    /// `mask` is its text (`and ebx, 3`).
    Mask {
        mask: String,
    },
}

/// One selector value of a map.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Slot {
    /// Value of the selector after the arithmetic, the slot of the listing.
    pub value: u32,
    /// Entry of the address table, the value itself or its index byte.
    pub entry: u32,
    pub target: Va,
    /// The flow keeps the target as unresolved, outside its span.
    pub outside_span: bool,
}

/// The value to target map of one jump.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CaseMap {
    pub site: Va,
    pub selector: Register,
    /// Selector values `0..bound` reach the table.
    pub bound: u32,
    /// Target of the bound check, `None` for a mask bound.
    pub default: Option<Va>,
    pub table: Va,
    pub index_table: Option<Va>,
    /// The comparison or the mask that bounds the selector.
    pub chain: Va,
    pub arithmetic: Arithmetic,
    /// Sum of the `add reg, imm` steps on the 32-bit selector, when they are
    /// all the arithmetic between a load of the selector and the comparison
    /// in one block of the flow, so the Pascal label of a value is
    /// `value - offset`.
    pub label_offset: Option<i32>,
    pub slots: Vec<Slot>,
    pub evidence: CaseEvidence,
    /// What the exact flow of the evidence does not follow. `None` for the
    /// other kinds of evidence, which already prove nothing alone.
    pub unfollowed: Option<Unfollowed>,
}

/// The answer for one site.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CaseOutcome {
    Map(CaseMap),
    /// No jump decodes at the address.
    NoJump,
    /// A jump that is not `jmp dword [reg*4 + table]` decodes there, as text.
    NotThroughTable {
        jump: String,
    },
    /// The flow of `start` recognizes no table at the jump. `weakness` is
    /// why that flow proves nothing alone, `None` when it is exact.
    Refused {
        reason: UnresolvedReason,
        start: Va,
        weakness: Option<Weakness>,
    },
    /// No recovered flow covers the jump, and the bytes before it hold no
    /// bound evidence.
    NoBound,
    /// The flow of `start` holds the address inside the instruction or the
    /// table data at `at`.
    Inside {
        start: Va,
        at: Va,
        data: bool,
    },
    /// Two flows read different instructions there.
    SitesDisagree {
        first: Va,
        second: Va,
    },
    /// The flow of `start` holds the address without an instruction start
    /// or a table record there.
    NotHeld {
        start: Va,
    },
    /// Two candidates of the same strength hold the address.
    OwnersDisagree {
        first: Va,
        second: Va,
    },
    /// No recovered flow covers the address, and the unanchored runs give no
    /// map.
    NotRecovered {
        nearest: Option<Va>,
    },
    /// A quota stopped the work for the address, refused a candidate or
    /// weakened the flow of one ([`AddressClaim::weakened`]), so a larger
    /// budget could give another answer.
    NotAnalyzed(Exhaustion),
    /// The address is in no executable code with file bytes.
    NotCode(Place),
}

/// Answers for the sites of one query, in their order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CaseReport {
    pub outcomes: Vec<CaseOutcome>,
    /// Distinct sites, and those that a quota stopped.
    pub distinct: u64,
    pub not_analyzed: u64,
    /// Where a quota stopped the work and which. The claims stop first, in
    /// ascending order, then the reading of the sites, in the order of
    /// [`case_maps`].
    pub stopped_at: Option<(Va, Exhaustion)>,
}

/// The maps of `sites`, in their order. The claims of the distinct sites
/// are asked together. The sites are then read in ascending order, and the
/// ones that a flow answers are answered grouped by the start of that flow,
/// in ascending order, so that each flow is fetched once for all its sites.
/// The answers depend on the set of sites and the budget, not on their
/// order. After a quota stops one site, every site still to answer is not
/// analyzed.
pub fn case_maps(
    analysis: &mut Analysis<'_, '_>,
    sites: &[Va],
) -> Result<CaseReport, AnalysisError> {
    let claims = analysis.claims(sites)?;
    let budget = analysis.budget();
    let mut order: Vec<usize> = Vec::new();
    budget.allocate(&mut order, sites.len())?;
    budget.sort(sites.len())?;
    order.extend(0..sites.len());
    order.sort_by_key(|&at| sites[at]);
    order.dedup_by_key(|at| sites[*at]);
    let mut distinct: Vec<Option<CaseOutcome>> = Vec::new();
    budget.allocate(&mut distinct, order.len())?;
    distinct.resize(order.len(), None);
    // Sites that a flow answers, as (start, hold, position in `order`).
    let mut pending: Vec<(Va, Hold, usize)> = Vec::new();
    budget.allocate(&mut pending, order.len())?;
    budget.sort(order.len())?;
    let mut stopped_at = claims
        .attribution
        .first_refusal
        .map(|refusal| (refusal.site, refusal.cause));
    let answered = analysis.with_flows(|flows, cache, cfg| {
        let mut stop: Option<Exhaustion> = None;
        let mut halt = |stop: &mut Option<Exhaustion>, site: Va, resource: CfgResource| {
            let cause = Exhaustion::Cfg(resource);
            *stop = Some(cause);
            stopped_at.get_or_insert((site, cause));
            cause
        };
        for (position, &at) in order.iter().enumerate() {
            let (site, claim) = (sites[at], &claims.claims[at]);
            distinct[position] = Some(match stop {
                Some(cause) => stopped(flows.image, site, claim, cause),
                None => match prepare(flows, cfg, site, claim) {
                    Ok(Prepared::Done(outcome)) => outcome,
                    Ok(Prepared::Flow { start, hold }) => {
                        pending.push((start, hold, position));
                        continue;
                    }
                    Err(CfgError::Exhausted(resource)) => {
                        let cause = halt(&mut stop, site, resource);
                        stopped(flows.image, site, claim, cause)
                    }
                    Err(error) => return Err(error),
                },
            });
        }
        pending.sort_by_key(|&(start, _, position)| (start, position));
        for group in pending.chunk_by(|first, second| first.0 == second.0) {
            let start = group[0].0;
            let flow = match stop {
                Some(_) => None,
                None => match flows.get(cache, cfg, start) {
                    Ok(flow) => Some(flow),
                    Err(CfgError::Exhausted(resource)) => {
                        halt(&mut stop, sites[order[group[0].2]], resource);
                        None
                    }
                    Err(error) => return Err(error),
                },
            };
            // Asked once for all the sites of the flow. A weak flow has a line
            // of its own.
            let unfollowed = match flow {
                Some(flow) if group.iter().any(|site| !matches!(site.1, Hold::Weak(_))) => {
                    match cfg.charge_work(flow.exhaustive_work(), WorkKind::Query) {
                        Ok(()) => flow.unfollowed(),
                        Err(error) => match CfgError::from(error) {
                            CfgError::Exhausted(resource) => {
                                halt(&mut stop, sites[order[group[0].2]], resource);
                                None
                            }
                            error => return Err(error),
                        },
                    }
                }
                _ => None,
            };
            for &(_, hold, position) in group {
                let (site, claim) = (sites[order[position]], &claims.claims[order[position]]);
                let outcome = match (stop, flow) {
                    (None, Some(flow)) => {
                        match with_flow(flows.image, flow, cfg, site, start, hold, claim) {
                            Ok(CaseOutcome::Map(map)) if !matches!(hold, Hold::Weak(_)) => {
                                Some(CaseOutcome::Map(CaseMap { unfollowed, ..map }))
                            }
                            Ok(outcome) => Some(outcome),
                            Err(CfgError::Exhausted(resource)) => {
                                halt(&mut stop, site, resource);
                                None
                            }
                            Err(error) => return Err(error),
                        }
                    }
                    _ => None,
                };
                distinct[position] = Some(outcome.unwrap_or_else(|| {
                    stopped(
                        flows.image,
                        site,
                        claim,
                        stop.expect("a quota stopped the work"),
                    )
                }));
            }
        }
        Ok(())
    })?;
    answered.map_err(AnalysisError::Flow)?;
    let mut not_analyzed = 0;
    for (&at, outcome) in order.iter().zip(&distinct) {
        if let Some(CaseOutcome::NotAnalyzed(cause)) = *outcome {
            not_analyzed += 1;
            stopped_at.get_or_insert((sites[at], cause));
        }
    }
    let mut outcomes = Vec::new();
    analysis.budget().allocate(&mut outcomes, sites.len())?;
    for &site in sites {
        let at = order.partition_point(|&at| sites[at] < site);
        outcomes.push(
            distinct[at]
                .clone()
                .expect("every distinct site is answered"),
        );
    }
    Ok(CaseReport {
        outcomes,
        distinct: order.len() as u64,
        not_analyzed,
        stopped_at,
    })
}

/// The answer of a site after a quota stopped the work, from its claim
/// alone.
fn stopped(image: &PeView<'_>, site: Va, claim: &AddressClaim, cause: Exhaustion) -> CaseOutcome {
    match claim.owner {
        OwnerClaim::NotCode(place) => not_code(image, site, place),
        _ => CaseOutcome::NotAnalyzed(cause),
    }
}

/// The answer for an address outside file-backed code. Where its bytes
/// cannot start a jump, it is the line of the Python reference, which decodes
/// them wherever they are. Otherwise the address is placed and nothing is
/// decoded, since only executable code holds instructions.
fn not_code(image: &PeView<'_>, site: Va, place: Place) -> CaseOutcome {
    let bytes = image
        .va_to_rva(site)
        .and_then(|rva| image.tail(rva).ok())
        .unwrap_or(&[]);
    let may_jump = match bytes {
        [0xe9..=0xeb, ..] => true,
        [0xff, modrm, ..] => matches!((modrm >> 3) & 7, 4 | 5),
        // Prefixes, which may come before a jump.
        [
            0x26 | 0x2e | 0x36 | 0x3e | 0x64 | 0x65 | 0x66 | 0x67 | 0xf0 | 0xf2 | 0xf3,
            ..,
        ] => true,
        _ => false,
    };
    if may_jump {
        CaseOutcome::NotCode(place)
    } else {
        CaseOutcome::NoJump
    }
}

/// How the owner that answers a site holds it.
#[derive(Clone, Copy)]
enum Hold {
    /// With an exact flow, as the exclusive owner.
    Exact,
    /// With an exact flow, not proven exclusive for the reason `gap`.
    NotExclusive(Gap),
    /// With a weak flow only.
    Weak(Weakness),
}

/// What a site needs to be answered.
enum Prepared {
    Done(CaseOutcome),
    /// The flow of `start` answers.
    Flow {
        start: Va,
        hold: Hold,
    },
}

/// Whether `jump` is a far `jmp`, which the Python reference (Capstone)
/// calls `ljmp` and answers with `no jump at`.
fn is_far(jump: &Instruction) -> bool {
    jump.operands().iter().any(|operand| match operand.kind {
        OperandKind::FarBranch { .. } => true,
        OperandKind::Memory(memory) => memory.size.size() == 6,
        _ => false,
    })
}

/// The answer of a site that its claim and its bytes give, or the flow
/// that answers it.
fn prepare(
    flows: &Flows<'_, '_>,
    cfg: &mut CfgBudget<'_>,
    site: Va,
    claim: &AddressClaim,
) -> Result<Prepared, CfgError> {
    use Prepared::Done;
    match claim.owner {
        OwnerClaim::NotCode(place) => return Ok(Done(not_code(flows.image, site, place))),
        OwnerClaim::NotAnalyzed { cause, .. } => return Ok(Done(CaseOutcome::NotAnalyzed(cause))),
        _ => {}
    }
    // Every answer below depends on what the candidates say. When a quota
    // refused one of them or weakened its flow, a larger budget could make
    // it say something else, so the budget would decide the answer.
    if let Some(cause) = claim.refusal.or(claim.weakened) {
        return Ok(Done(CaseOutcome::NotAnalyzed(cause)));
    }
    // A flow that holds the address inside an instruction or table data
    // never runs what its bytes decode to. It may only be the nearest flow,
    // and the line says which flow it is.
    let inside = match claim.site {
        SiteClaim::Unverified(SiteDoubt::ProbablyInside { by, within, .. }) => match within {
            Coverage::Inside { start, .. } => Some((by, start, false)),
            Coverage::Data { start, .. } => Some((by, start, true)),
            Coverage::Start { .. } => None,
        },
        _ => None,
    };
    if let Some((by, at, data)) = inside {
        return Ok(Done(CaseOutcome::Inside {
            start: by,
            at,
            data,
        }));
    }
    match claim.site {
        SiteClaim::InsideInstruction { start: at, by, .. } => {
            return Ok(Done(CaseOutcome::Inside {
                start: by,
                at,
                data: false,
            }));
        }
        SiteClaim::InsideData { start: at, by, .. } => {
            return Ok(Done(CaseOutcome::Inside {
                start: by,
                at,
                data: true,
            }));
        }
        _ => {}
    }
    // What decodes at the site is a fact about its bytes, whatever flow
    // holds it, and gives the texts of the Python reference.
    let image = flows.image;
    let Some(jump) = cfg.decode_one(image, site, RedecodeKind::Semantic)? else {
        return Ok(Done(CaseOutcome::NoJump));
    };
    if jump.mnemonic != Mnemonic::Jmp {
        return Ok(Done(CaseOutcome::NoJump));
    }
    if table_form(&jump).is_none() {
        // Only an exact flow that starts an instruction here shows that the
        // bytes are code. Elsewhere a far jump, which is never a table jump,
        // is not presented as an instruction, and the line is the Python one.
        if is_far(&jump) && !claim.site.is_confirmed() {
            return Ok(Done(CaseOutcome::NoJump));
        }
        return Ok(Done(CaseOutcome::NotThroughTable {
            jump: format_instruction(&jump),
        }));
    }
    let (start, hold) = match claim.owner {
        OwnerClaim::Exclusive { start, .. } => (start, Hold::Exact),
        // A map states its bound, which holds only if no other start reaches
        // the jump. Whatever the gap, a start not excluded may, so the map
        // says that the owner is not proven exclusive, and why.
        OwnerClaim::Reached { start, gap, .. } => (start, Hold::NotExclusive(gap)),
        OwnerClaim::Probable {
            start, weakness, ..
        } => (start, Hold::Weak(weakness)),
        // The claim does not resolve a conflict, and neither does a reading
        // of the bytes, which cannot see the entry of either flow.
        OwnerClaim::Conflict { first, second, .. } => {
            return Ok(Done(CaseOutcome::OwnersDisagree { first, second }));
        }
        OwnerClaim::NotRecovered { nearest, .. } => {
            let evidence = CaseEvidence::Unanchored { nearest };
            return Ok(Done(match unanchored(image, cfg, site, evidence)? {
                Unanchored::Map(map) => CaseOutcome::Map(map),
                Unanchored::NoBound => CaseOutcome::NoBound,
                Unanchored::Unsettled => CaseOutcome::NotRecovered { nearest },
            }));
        }
        OwnerClaim::NotCode(_) | OwnerClaim::NotAnalyzed { .. } => unreachable!(),
    };
    Ok(Prepared::Flow { start, hold })
}

/// The answer of a site from the flow of `start` that its claim names.
fn with_flow(
    image: &PeView<'_>,
    flow: &Flow,
    cfg: &mut CfgBudget<'_>,
    site: Va,
    start: Va,
    hold: Hold,
    claim: &AddressClaim,
) -> Result<CaseOutcome, CfgError> {
    // The claim saw no flow that the budget weakened. Built again under a
    // spent quota this one may be, and then nothing is analyzed.
    if let Some(cause) = budget_cause(flow.status, flow.overlap_resolution) {
        return Ok(CaseOutcome::NotAnalyzed(cause));
    }
    let exact =
        flow.status == FlowStatus::Complete && flow.overlap_resolution == OverlapResolution::Exact;
    if !exact && !matches!(hold, Hold::Weak(_)) {
        return Err(CfgError::Internal(
            "the flow of an exact claim is not exact when built again",
        ));
    }
    from_flow(image, flow, cfg, site, start, hold, claim)
}

/// The answer that the flow of `start` gives for the jump at `site`.
fn from_flow(
    image: &PeView<'_>,
    flow: &Flow,
    cfg: &mut CfgBudget<'_>,
    site: Va,
    start: Va,
    hold: Hold,
    claim: &AddressClaim,
) -> Result<CaseOutcome, CfgError> {
    let base = image.image_base().0;
    let rva = (site.0 - base) as u32;
    if let Ok(at) = flow
        .jump_tables
        .binary_search_by_key(&rva, |table| table.site_rva)
    {
        let evidence = match hold {
            Hold::Exact => CaseEvidence::Flow { start },
            Hold::NotExclusive(gap) => CaseEvidence::NotExclusive { start, gap },
            Hold::Weak(weakness) => CaseEvidence::PartialFlow { start, weakness },
        };
        return flow_map(image, flow, cfg, site, flow.jump_tables[at], evidence)
            .map(CaseOutcome::Map);
    }
    if let Some(edge) = flow
        .unresolved
        .iter()
        .find(|edge| edge.site_rva == rva && is_table_refusal(edge.reason))
    {
        // The refusal of an exact flow holds whoever else reaches the jump.
        // A weak flow proves no refusal, so it keeps its weakness.
        return Ok(CaseOutcome::Refused {
            reason: edge.reason,
            start,
            weakness: match hold {
                Hold::Weak(weakness) => Some(weakness),
                Hold::Exact | Hold::NotExclusive(_) => None,
            },
        });
    }
    // The flow does not start an instruction at the jump. The site axis of
    // the claim says where it holds the address.
    Ok(match claim.site {
        SiteClaim::InsideInstruction { start: at, by, .. } => CaseOutcome::Inside {
            start: by,
            at,
            data: false,
        },
        SiteClaim::InsideData { start: at, by, .. } => CaseOutcome::Inside {
            start: by,
            at,
            data: true,
        },
        SiteClaim::Unverified(SiteDoubt::ProbablyInside { by, within, .. }) => match within {
            Coverage::Inside { start: at, .. } => CaseOutcome::Inside {
                start: by,
                at,
                data: false,
            },
            Coverage::Data { start: at, .. } => CaseOutcome::Inside {
                start: by,
                at,
                data: true,
            },
            Coverage::Start { .. } => CaseOutcome::NotHeld { start },
        },
        SiteClaim::Unverified(SiteDoubt::Conflict { first, second }) => {
            CaseOutcome::SitesDisagree { first, second }
        }
        _ => CaseOutcome::NotHeld { start },
    })
}

fn is_table_refusal(reason: UnresolvedReason) -> bool {
    matches!(
        reason,
        UnresolvedReason::JumpTableNoBound
            | UnresolvedReason::JumpTableAmbiguousBound
            | UnresolvedReason::JumpTableUnbacked
            | UnresolvedReason::JumpTableTruncated
            | UnresolvedReason::JumpTableUnrelocated
            | UnresolvedReason::JumpTableTargetInvalid
            | UnresolvedReason::JumpTableTooLarge
            | UnresolvedReason::JumpTableOverlap
            | UnresolvedReason::StructureUnsettled
    )
}

/// The map of a table of `flow`, with the arithmetic read from the block of
/// its bound chain.
fn flow_map(
    image: &PeView<'_>,
    flow: &Flow,
    cfg: &mut CfgBudget<'_>,
    site: Va,
    table: JumpTable,
    evidence: CaseEvidence,
) -> Result<CaseMap, CfgError> {
    let base = image.image_base().0;
    let va = |rva: u32| Va(base + u64::from(rva));
    let chain = va(table.chain_rva);
    let (arithmetic, label_offset) = if table.default_rva == 0 {
        let mask = chain_text(image, flow, cfg, chain)?;
        (Arithmetic::Mask { mask }, None)
    } else {
        flow_arithmetic(image, flow, cfg, chain, table.selector)?
    };
    let index_table = (table.index_table_rva != 0).then(|| va(table.index_table_rva));
    let mut slots = read_slots(image, cfg, va(table.table_rva), index_table, table.bound)?;
    let outside = targets_outside(flow, cfg, table.site_rva)?;
    if !outside.is_empty() {
        let searches = (slots.len() as u64).saturating_mul(search_work(outside.len()));
        cfg.charge_work(searches, WorkKind::Query)?;
        for slot in &mut slots {
            let target = (slot.target.0 - base) as u32;
            slot.outside_span = outside.binary_search(&target).is_ok();
        }
    }
    Ok(CaseMap {
        site,
        selector: table.selector,
        bound: table.bound,
        default: (table.default_rva != 0).then(|| va(table.default_rva)),
        table: va(table.table_rva),
        index_table,
        chain,
        arithmetic,
        label_offset,
        slots,
        evidence,
        unfollowed: None,
    })
}

/// Targets of the table at `site` that lie outside the span of `flow`, sorted.
/// The passes over the references of the flow and the sort are charged before.
fn targets_outside(flow: &Flow, cfg: &mut CfgBudget<'_>, site: u32) -> Result<Vec<u32>, CfgError> {
    cfg.charge_work(flow.unresolved.len() as u64, WorkKind::Query)?;
    let of_site = || {
        flow.unresolved
            .iter()
            .filter(|edge| edge.site_rva == site && edge.reason == UnresolvedReason::OutsideSpan)
            .filter_map(UnresolvedEdge::target)
    };
    let mut targets = Vec::new();
    let count = of_site().count();
    if count == 0 {
        return Ok(targets);
    }
    let units = sort_bound(count).map_err(|error| parent_error(&error))?;
    let work = units.saturating_add(flow.unresolved.len() as u64);
    cfg.charge_work(work, WorkKind::Query)?;
    cfg.parent_mut()
        .allocate(&mut targets, count)
        .map_err(|error| parent_error(&error))?;
    targets.extend(of_site());
    budgeted_sort(&mut targets, cfg.parent_mut(), |_, _| 0, u32::cmp)
        .map_err(|error| parent_error(&error))?;
    Ok(targets)
}

/// The value, entry and target of every selector value `0..bound`, read from
/// the image. The tables were checked by the recognizer or by `run_table`.
fn read_slots(
    image: &PeView<'_>,
    cfg: &mut CfgBudget<'_>,
    table: Va,
    index_table: Option<Va>,
    bound: u32,
) -> Result<Vec<Slot>, CfgError> {
    cfg.charge_work(u64::from(bound).saturating_mul(SLOT_WORK), WorkKind::Query)?;
    let mut slots = Vec::new();
    cfg.parent_mut()
        .allocate(&mut slots, bound as usize)
        .map_err(|error| parent_error(&error))?;
    let bytes = |va: Va, len: u32| {
        image
            .va_to_rva(va)
            .and_then(|rva| image.tail(rva).ok())
            .and_then(|tail| tail.get(..len as usize))
            .ok_or(CfgError::Internal("a checked table is not in the file"))
    };
    let indexes = match index_table {
        Some(index) => Some(bytes(index, bound)?),
        None => None,
    };
    for value in 0..bound {
        let entry = indexes.map_or(value, |indexes| u32::from(indexes[value as usize]));
        let raw = bytes(Va(table.0 + 4 * u64::from(entry)), 4)?;
        let target = u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]);
        slots.push(Slot {
            value,
            entry,
            target: Va(u64::from(target)),
            outside_span: false,
        });
    }
    Ok(slots)
}

fn parent_error(error: &Error) -> CfgError {
    CfgError::Exhausted(match error {
        Error::Limit("work") => CfgResource::ParentWork,
        _ => CfgResource::ParentMemory,
    })
}

/// Text of the instruction at `chain` in `flow`.
fn chain_text(
    image: &PeView<'_>,
    flow: &Flow,
    cfg: &mut CfgBudget<'_>,
    chain: Va,
) -> Result<String, CfgError> {
    let mut text = None;
    block_instructions(image, flow, cfg, chain, |instruction| {
        if instruction.address == chain {
            text = Some(format_instruction(instruction));
            Visit::Stop
        } else {
            Visit::Continue
        }
    })?;
    text.ok_or(CfgError::Internal("the bound chain is not in its block"))
}

/// Visits the instructions of the block of `flow` that holds `va`.
fn block_instructions(
    image: &PeView<'_>,
    flow: &Flow,
    cfg: &mut CfgBudget<'_>,
    va: Va,
    visit: impl FnMut(&Instruction) -> Visit,
) -> Result<(), CfgError> {
    let base = image.image_base().0;
    let Some(block) = flow.block_at(Rva((va.0 - base) as u32)) else {
        return Err(CfgError::Internal("an address of the flow is in no block"));
    };
    let block = *block;
    cfg.visit_block(image, flow, &block, RedecodeKind::Semantic, visit)?;
    Ok(())
}

/// Whether `instruction` is a step on `selector` that the listing shows,
/// by the textual rule of the Python reference.
fn step_on(instruction: &Instruction, selector: &str) -> Option<String> {
    let text = format_instruction(instruction);
    let operands = text.split_once(' ').map_or("", |(_, operands)| operands);
    let listed = if STEPS.contains(&instruction.mnemonic) {
        operands
            .strip_prefix(selector)
            .is_some_and(|rest| rest.starts_with(','))
    } else {
        matches!(instruction.mnemonic, Mnemonic::Inc | Mnemonic::Dec) && operands == selector
    };
    listed.then_some(text)
}

/// The immediate of `add selector, imm` on a 32-bit selector.
fn label_step(instruction: &Instruction, selector: Register) -> Option<u32> {
    if instruction.mnemonic != Mnemonic::Add || !selector.is_gpr32() {
        return None;
    }
    match instruction.operands() {
        [first, second] => match (first.kind, second.kind) {
            (OperandKind::Register(register), OperandKind::Immediate { value, .. })
                if register == selector =>
            {
                Some(value)
            }
            _ => None,
        },
        _ => None,
    }
}

/// Whether `instruction` loads all of the 32-bit `selector`, so that the
/// steps after it start from the loaded value.
fn loads(instruction: &Instruction, selector: Register) -> bool {
    matches!(
        instruction.mnemonic,
        Mnemonic::Mov | Mnemonic::Movzx | Mnemonic::Movsx | Mnemonic::Lea
    ) && selector.is_gpr32()
        && matches!(
            instruction.operands().first().map(|operand| operand.kind),
            Some(OperandKind::Register(register)) if register == selector
        )
}

/// Steps right before the comparison at `chain`, within its block, and the
/// label offset they give. The offset is known when the steps are all
/// `add selector, imm` right after a load of the selector in the same block.
fn flow_arithmetic(
    image: &PeView<'_>,
    flow: &Flow,
    cfg: &mut CfgBudget<'_>,
    chain: Va,
    selector: Register,
) -> Result<(Arithmetic, Option<i32>), CfgError> {
    let name = crate::x86::register_name(selector);
    // The steps since the last instruction of the block that is not one, as
    // text and `add` immediate, and whether that instruction loads the
    // selector. `None` while the walk is still at the block start.
    let mut steps: Vec<(String, Option<u32>)> = Vec::new();
    let mut loaded: Option<bool> = None;
    let mut found = false;
    block_instructions(image, flow, cfg, chain, |instruction| {
        if instruction.address == chain {
            found = true;
            return Visit::Stop;
        }
        match step_on(instruction, &name) {
            Some(text) => steps.push((text, label_step(instruction, selector))),
            None => {
                steps.clear();
                loaded = Some(loads(instruction, selector));
            }
        }
        Visit::Continue
    })?;
    if !found {
        return Err(CfgError::Internal("the bound chain is not in its block"));
    }
    // Every instruction from the block start to the comparison is a step, so
    // the steps may go on in a block that falls into this one.
    if loaded.is_none() && falls_into_with_step(image, flow, cfg, chain, &name)? {
        return Ok((Arithmetic::Unknown(UnknownArithmetic::BranchTarget), None));
    }
    let label_offset = match loaded {
        Some(true) if !steps.is_empty() => steps
            .iter()
            .try_fold(0u32, |sum, (_, add)| add.map(|add| sum.wrapping_add(add)))
            .map(|sum| sum as i32),
        _ => None,
    };
    Ok((
        Arithmetic::Steps {
            steps: steps.into_iter().map(|(text, _)| text).collect(),
            checked: true,
        },
        label_offset,
    ))
}

/// Whether the block of `flow` that ends where the block of `chain` starts
/// falls through into it with a step on the selector as its last instruction.
fn falls_into_with_step(
    image: &PeView<'_>,
    flow: &Flow,
    cfg: &mut CfgBudget<'_>,
    chain: Va,
    selector: &str,
) -> Result<bool, CfgError> {
    let base = image.image_base().0;
    let Some(block) = flow.block_at(Rva((chain.0 - base) as u32)) else {
        return Ok(false);
    };
    let start = block.start_rva;
    let Some(previous) = start.checked_sub(1).and_then(|rva| flow.block_at(Rva(rva))) else {
        return Ok(false);
    };
    if previous.start_rva + u32::from(previous.len) != start {
        return Ok(false);
    }
    let mut last: Option<Instruction> = None;
    let previous = *previous;
    cfg.visit_block(
        image,
        flow,
        &previous,
        RedecodeKind::Semantic,
        |instruction| {
            last = Some(*instruction);
            Visit::Continue
        },
    )?;
    Ok(last.is_some_and(|instruction| {
        instruction.flow == crate::x86::FlowControl::Next
            && step_on(&instruction, selector).is_some()
    }))
}

/// One straight run that ends with the jump, and what it reads.
struct Run {
    instructions: Vec<Instruction>,
    bound: Result<RunBound, UnresolvedReason>,
}

/// What the bytes before a jump that no recovered flow covers give.
enum Unanchored {
    Map(CaseMap),
    /// No run finds bound evidence before the jump.
    NoBound,
    /// The runs disagree, or refuse the bound or the table they find.
    Unsettled,
}

/// The map read from the bytes before `site`, which no recovered flow
/// covers.
fn unanchored(
    image: &PeView<'_>,
    cfg: &mut CfgBudget<'_>,
    site: Va,
    evidence: CaseEvidence,
) -> Result<Unanchored, CfgError> {
    let runs = decode_runs(image, cfg, site)?;
    let key = |run: &Run| {
        run.bound.as_ref().ok().map(|bound| {
            (
                run.instructions[bound.chain].address,
                bound.count,
                bound.default_va,
                bound.index,
                bound.selector,
            )
        })
    };
    // The nearest run that finds a bound gives it, as in the Python
    // reference. A run that finds a mask or a bound from another comparison,
    // or that decodes the same comparison and refuses it, makes the reading
    // ambiguous. So does a refused comparison that ends with the bytes of the
    // found one, which may then be its constant. A run that reads those bytes
    // in any other way and refuses says nothing of the comparison.
    let Some((found, bound)) = runs
        .iter()
        .find_map(|run| Some((run, *run.bound.as_ref().ok()?)))
    else {
        let none = runs
            .iter()
            .all(|run| run.bound == Err(UnresolvedReason::JumpTableNoBound));
        return Ok(if none {
            Unanchored::NoBound
        } else {
            Unanchored::Unsettled
        });
    };
    let Some(default_va) = bound.default_va else {
        return Ok(Unanchored::Unsettled);
    };
    let chain = found.instructions[bound.chain].address;
    let end = |instruction: &Instruction| instruction.address.0 + u64::from(instruction.len);
    let chain_end = end(&found.instructions[bound.chain]);
    for run in &runs {
        let agrees = match &run.bound {
            Ok(_) => key(run) == key(found),
            Err(UnresolvedReason::JumpTableNoBound) => true,
            Err(_) => {
                let steps = (run.instructions.len() as u64).saturating_mul(RUN_STEP_WORK);
                cfg.charge_work(steps, WorkKind::Query)?;
                !run.instructions.iter().any(|instruction| {
                    instruction.mnemonic == Mnemonic::Cmp
                        && instruction.address <= chain
                        && end(instruction) == chain_end
                })
            }
        };
        if !agrees {
            return Ok(Unanchored::Unsettled);
        }
    }
    let relocations = cfg.take_relocations(image)?;
    let checked = run_table(
        image,
        &relocations,
        &found.instructions,
        &bound,
        cfg.parent_mut(),
    );
    cfg.return_relocations(relocations);
    let table = match checked.map_err(|error| parent_error(&error))? {
        Ok(table) => table,
        Err(_) => return Ok(Unanchored::Unsettled),
    };
    // The steps are known, as in the Python reference, only when every run
    // that decodes something before the comparison reads the same.
    let name = crate::x86::register_name(bound.selector);
    let mut read: Option<Vec<String>> = None;
    let mut agree = true;
    for run in runs.iter().filter(|run| key(run) == key(found)) {
        let Ok(bound) = run.bound else { continue };
        if bound.chain == 0 {
            continue;
        }
        let mut steps: Vec<String> = run.instructions[..bound.chain]
            .iter()
            .rev()
            .map_while(|instruction| step_on(instruction, &name))
            .collect();
        steps.reverse();
        match &read {
            None => read = Some(steps),
            Some(other) if *other != steps => agree = false,
            Some(_) => {}
        }
    }
    let arithmetic = match read {
        Some(steps) if agree => Arithmetic::Steps {
            steps,
            checked: false,
        },
        _ => Arithmetic::Unknown(UnknownArithmetic::RunsDisagree),
    };
    let base = image.image_base().0;
    let va = |rva: u32| Va(base + u64::from(rva));
    let index_table = (table.index_rva != 0).then(|| va(table.index_rva));
    let slots = read_slots(image, cfg, va(table.table_rva), index_table, bound.count)?;
    Ok(Unanchored::Map(CaseMap {
        site,
        selector: bound.selector,
        bound: bound.count,
        default: Some(Va(u64::from(default_va))),
        table: va(table.table_rva),
        index_table,
        chain,
        arithmetic,
        label_offset: None,
        slots,
        evidence,
        unfollowed: None,
    }))
}

/// The straight runs that start 1 to `WINDOW` bytes before `site` and
/// decode an instruction at `site`, nearest first. Each address is decoded
/// once, and the work of every decode is charged before it.
fn decode_runs(
    image: &PeView<'_>,
    cfg: &mut CfgBudget<'_>,
    site: Va,
) -> Result<Vec<Run>, CfgError> {
    let slots = WINDOW as usize + 1;
    // The decoding at each distance before the site, filled on demand.
    let mut decoded: Vec<Option<Option<Instruction>>> = Vec::new();
    cfg.parent_mut()
        .allocate(&mut decoded, slots)
        .map_err(|error| parent_error(&error))?;
    decoded.resize(slots, None);
    let mut runs = Vec::new();
    for back in 1..=u64::from(WINDOW) {
        let Some(start) = site.0.checked_sub(back) else {
            break;
        };
        let mut instructions: Vec<Instruction> = Vec::new();
        let mut at = start;
        let ends_at_site = loop {
            cfg.charge_work(RUN_STEP_WORK, WorkKind::Query)?;
            let distance = (site.0 - at) as usize;
            if decoded[distance].is_none() {
                decoded[distance] = Some(cfg.decode_one(image, Va(at), RedecodeKind::Semantic)?);
            }
            let Some(instruction) = decoded[distance].unwrap() else {
                break false;
            };
            if instructions.len() == instructions.capacity() {
                let next = (instructions.capacity() * 2).max(8);
                cfg.parent_mut()
                    .allocate(&mut instructions, next)
                    .map_err(|error| parent_error(&error))?;
            }
            instructions.push(instruction);
            if at == site.0 {
                break true;
            }
            at += u64::from(instruction.len);
            if at > site.0 {
                break false;
            }
        };
        if ends_at_site {
            // The walk back from the jump reads each instruction once.
            let steps = (instructions.len() as u64).saturating_mul(RUN_STEP_WORK);
            cfg.charge_work(steps, WorkKind::Query)?;
            let bound = run_bound(&instructions);
            if runs.len() == runs.capacity() {
                let next = (runs.capacity() * 2).max(8);
                cfg.parent_mut()
                    .allocate(&mut runs, next)
                    .map_err(|error| parent_error(&error))?;
            }
            runs.push(Run {
                instructions,
                bound,
            });
        }
    }
    Ok(runs)
}

/// The line of the Python reference when no bound is found.
const NO_BOUND: &str = "no cmp and ja bounding the selector right before the jump";

/// Text of a refusal reason of the recognizer.
pub fn refusal_text(reason: UnresolvedReason) -> &'static str {
    match reason {
        UnresolvedReason::JumpTableNoBound => NO_BOUND,
        UnresolvedReason::JumpTableAmbiguousBound => {
            "a bound check exists, but it is not proven to bound the selector at the jump"
        }
        UnresolvedReason::JumpTableUnbacked => {
            "the table is not in file bytes of the jump's section"
        }
        UnresolvedReason::JumpTableTruncated => "the table extends past the file bytes",
        UnresolvedReason::JumpTableUnrelocated => "the table or an entry has no relocation",
        UnresolvedReason::JumpTableTargetInvalid => {
            "an entry points outside code, inside an instruction or inside table data"
        }
        UnresolvedReason::JumpTableTooLarge => "the bound exceeds 4096 entries",
        UnresolvedReason::JumpTableOverlap => "the table overlaps code or another table",
        UnresolvedReason::StructureUnsettled => "the recovery rounds did not settle the table",
        _ => "not a jump table",
    }
}

/// Why a weak flow proves nothing alone.
pub fn weakness_text(weakness: Weakness) -> String {
    let status = |status: FlowStatus| match status {
        FlowStatus::Complete => "complete but unreliable".to_owned(),
        FlowStatus::Partial(PartialReason::Resource(resource)) => format!("quota {resource:?}"),
        FlowStatus::Partial(PartialReason::InvalidInstruction) => "invalid instruction".to_owned(),
        FlowStatus::Partial(PartialReason::StructuralConflict) => "structural conflict".to_owned(),
        FlowStatus::Partial(PartialReason::UnresolvedTarget) => "unresolved target".to_owned(),
        FlowStatus::Partial(PartialReason::CacheThrash) => "cache thrash".to_owned(),
        FlowStatus::Failed(FlowFailure::ImageMismatch) => "failed, image mismatch".to_owned(),
        FlowStatus::Failed(FlowFailure::InvalidStart) => "failed, invalid start".to_owned(),
        FlowStatus::Failed(FlowFailure::Internal) => "failed".to_owned(),
    };
    match weakness {
        Weakness::Greedy => "greedy overlap fallback".to_owned(),
        Weakness::Partial { status: flow } => status(flow),
        Weakness::OpenPath { edge: Some(edge) } => format!("path left open at {edge:?}"),
        Weakness::OpenPath { edge: None } => "path left open".to_owned(),
        Weakness::Unreliable { status: flow } => format!("unreliable, {}", status(flow)),
    }
}

/// Why the dataflow states nothing of a flow.
pub fn degrade_text(cause: DegradeCause) -> String {
    match cause {
        DegradeCause::Flow(weakness) => weakness_text(weakness),
        DegradeCause::Profile => "built without exception frames or jump tables".to_owned(),
        DegradeCause::FrameOrphans => {
            "it links or unlinks an exception frame that it does not hold, as a class constructor does"
                .to_owned()
        }
        DegradeCause::Traps => "it has a trap, and what runs after it is not known".to_owned(),
        DegradeCause::StackConflict => {
            "two of its paths leave different stack pointers".to_owned()
        }
    }
}

/// Why the start whose exact flow reaches a site is not proven exclusive.
pub fn gap_text(gap: Gap) -> String {
    let at = |va: Va| format!("0x{:08x}", va.0);
    match gap {
        Gap::StrongerCovers { other } => {
            format!("the stronger start {} holds it with a weak flow", at(other))
        }
        Gap::WeakCover { other } => format!("the weak flow of {} holds it", at(other)),
        Gap::NotExhaustive { competitor } => format!(
            "the flow of {} does not hold it but is not exhaustive",
            at(competitor)
        ),
        Gap::Unexplored { other } => format!(
            "the flow of {} knows of code here that it does not explore",
            at(other)
        ),
        Gap::UnsettledCompetitor { competitor, .. } => {
            format!("the flow of {} is not settled", at(competitor))
        }
        Gap::CompetitorNotAnalyzed { competitor, .. } => {
            format!("a quota stopped the flow of {}", at(competitor))
        }
        Gap::Window { farthest } => format!("the search left out starts before {}", at(farthest)),
        Gap::TableEnd { table } => format!("the table at {} may end before it", at(table)),
    }
}

/// Name of the quota that stopped the work.
pub fn exhaustion_text(cause: Exhaustion) -> String {
    match cause {
        Exhaustion::Cfg(resource) => format!("{resource:?}"),
        Exhaustion::BatchFlows => "BatchFlows".to_owned(),
    }
}

/// Prints the answer for each site, `(argument, address)`, in order, as the
/// Python reference prints it where it states the same. Lines for an
/// address that has no map start with the argument as given.
pub fn run_case<W: Write>(
    out: &mut W,
    analysis: &mut Analysis<'_, '_>,
    sites: &[(String, Va)],
) -> Result<CaseReport, CaseError> {
    let mut vas = Vec::new();
    analysis.budget().allocate(&mut vas, sites.len())?;
    vas.extend(sites.iter().map(|(_, va)| *va));
    let report = case_maps(analysis, &vas)?;
    for ((argument, _), outcome) in sites.iter().zip(&report.outcomes) {
        write_outcome(out, analysis, argument, outcome)?;
    }
    Ok(report)
}

#[derive(Debug)]
pub enum CaseError {
    Analysis(AnalysisError),
    Io(io::Error),
}

impl From<AnalysisError> for CaseError {
    fn from(error: AnalysisError) -> Self {
        Self::Analysis(error)
    }
}

impl From<Error> for CaseError {
    fn from(error: Error) -> Self {
        Self::Analysis(AnalysisError::Index(error))
    }
}

impl From<io::Error> for CaseError {
    fn from(error: io::Error) -> Self {
        Self::Io(error)
    }
}

impl std::fmt::Display for CaseError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Analysis(error) => error.fmt(f),
            Self::Io(error) => error.fmt(f),
        }
    }
}

impl std::error::Error for CaseError {}

fn unfollowed_text(unfollowed: Unfollowed) -> String {
    match unfollowed {
        Unfollowed::Trap => "the code after an interrupt or a trap".to_owned(),
        Unfollowed::Frame => {
            "the handler of an exception frame that it does not recognize".to_owned()
        }
        Unfollowed::Reference(reason) => format!("the code after a jump ({reason:?})"),
        Unfollowed::OtherFunction => "the other function that it jumps to".to_owned(),
    }
}

fn section_name(name: &[u8; 8]) -> String {
    let end = name
        .iter()
        .position(|&byte| byte == 0)
        .unwrap_or(name.len());
    safe_bytes(&name[..end])
}

fn write_outcome<W: Write>(
    out: &mut W,
    analysis: &mut Analysis<'_, '_>,
    argument: &str,
    outcome: &CaseOutcome,
) -> Result<(), CaseError> {
    let site = |va: Va| format!("0x{:08x}", va.0);
    match outcome {
        CaseOutcome::Map(map) => write_map(out, analysis, map)?,
        CaseOutcome::NoJump => {
            let va = parse_site(argument).unwrap_or_default();
            writeln!(out, "{argument}: no jump at 0x{va:08x}")?;
        }
        CaseOutcome::NotThroughTable { jump } => {
            writeln!(out, "{argument}: not a jump through a table: {jump}")?;
        }
        CaseOutcome::NoBound => writeln!(out, "{argument}: {NO_BOUND}")?,
        CaseOutcome::Refused {
            reason,
            start,
            weakness,
        } => {
            if *reason == UnresolvedReason::JumpTableNoBound {
                writeln!(out, "{argument}: {NO_BOUND}")?;
            } else {
                writeln!(
                    out,
                    "{argument}: jump table refused: {}",
                    refusal_text(*reason)
                )?;
            }
            if let Some(weakness) = weakness {
                writeln!(
                    out,
                    "    evidence: flow is partial ({}), from the flow of {}",
                    weakness_text(*weakness),
                    site(*start)
                )?;
            }
        }
        CaseOutcome::Inside { start, at, data } => {
            let what = if *data {
                "table data"
            } else {
                "the instruction"
            };
            writeln!(
                out,
                "{argument}: no instruction starts here, it lies inside {what} at {} of the flow of {}",
                site(*at),
                site(*start)
            )?;
        }
        CaseOutcome::SitesDisagree { first, second } => {
            writeln!(
                out,
                "{argument}: flows disagree on the instruction here ({} or {})",
                site(*first),
                site(*second)
            )?;
        }
        CaseOutcome::NotHeld { start } => {
            writeln!(
                out,
                "{argument}: the flow of {} starts no instruction here",
                site(*start)
            )?;
        }
        CaseOutcome::OwnersDisagree { first, second } => {
            writeln!(
                out,
                "{argument}: owners disagree ({} or {})",
                site(*first),
                site(*second)
            )?;
        }
        CaseOutcome::NotRecovered { nearest } => match nearest {
            Some(nearest) => writeln!(
                out,
                "{argument}: no recovered code covers this address (nearest start {})",
                site(*nearest)
            )?,
            None => writeln!(out, "{argument}: no recovered code covers this address")?,
        },
        CaseOutcome::NotAnalyzed(_) => {
            writeln!(out, "{argument}: not analyzed (work budget)")?;
        }
        CaseOutcome::NotCode(place) => match place {
            Place::Data { name, .. } | Place::KnownData { name, .. } | Place::Code { name, .. } => {
                writeln!(out, "{argument}: in section {}", section_name(name))?;
            }
            Place::Headers => writeln!(out, "{argument}: in the PE headers")?,
            Place::OutsideImage | Place::Unmapped => {
                let va = parse_site(argument).unwrap_or_default();
                writeln!(out, "{argument}: no jump at 0x{va:08x}")?;
            }
        },
    }
    Ok(())
}

fn write_map<W: Write>(
    out: &mut W,
    analysis: &mut Analysis<'_, '_>,
    map: &CaseMap,
) -> Result<(), CaseError> {
    let last = map.bound - 1;
    let selector = crate::x86::register_name(map.selector);
    write!(
        out,
        "0x{:08x} case on {selector} (0..{last}), jump table 0x{:08x}",
        map.site.0, map.table.0
    )?;
    if let Some(index) = map.index_table {
        write!(out, ", byte table 0x{:08x}", index.0)?;
    }
    writeln!(out)?;
    match map.evidence {
        CaseEvidence::Flow { .. } => {}
        CaseEvidence::PartialFlow { start, weakness } => writeln!(
            out,
            "    evidence: flow is partial ({}), from the flow of 0x{:08x}",
            weakness_text(weakness),
            start.0
        )?,
        CaseEvidence::NotExclusive { start, gap } => writeln!(
            out,
            "    evidence: reached from 0x{:08x}, not proven exclusive ({})",
            start.0,
            gap_text(gap)
        )?,
        CaseEvidence::Unanchored { nearest } => {
            write!(
                out,
                "    evidence: unanchored, read from the bytes before the jump, since no recovered code covers it"
            )?;
            match nearest {
                Some(nearest) => writeln!(out, " (nearest start 0x{:08x})", nearest.0)?,
                None => writeln!(out)?,
            }
        }
    }
    if let (
        Some(unfollowed),
        CaseEvidence::Flow { start } | CaseEvidence::NotExclusive { start, .. },
    ) = (map.unfollowed, map.evidence)
    {
        writeln!(
            out,
            "    evidence: the flow of 0x{:08x} does not follow {}, which may reach the jump with other values",
            start.0,
            unfollowed_text(unfollowed)
        )?;
    }
    match &map.arithmetic {
        Arithmetic::Mask { mask } => {
            writeln!(out, "    selector bounded by {mask}, without a default")?;
        }
        Arithmetic::Unknown(UnknownArithmetic::RunsDisagree) => writeln!(
            out,
            "    the arithmetic on the selector before the cmp is unknown, since the function start or flow \
             is unverified and the byte windows don't agree"
        )?,
        Arithmetic::Unknown(UnknownArithmetic::BranchTarget) => writeln!(
            out,
            "    the arithmetic on the selector before the cmp is unknown, since other paths reach the cmp"
        )?,
        Arithmetic::Steps { steps, checked } => {
            if !steps.is_empty() {
                write!(out, "    selector after {}", steps.join("; "))?;
                if !checked {
                    write!(
                        out,
                        " (read from the bytes, since the function start or flow is unverified)"
                    )?;
                }
                writeln!(out)?;
            }
        }
    }
    if let Some(offset) = map.label_offset {
        writeln!(
            out,
            "    labels derived as slot {} {}, slot in parentheses",
            if offset > 0 { '-' } else { '+' },
            i64::from(offset).unsigned_abs()
        )?;
    }
    // Values grouped by target, in the order of their first value.
    let mut groups: Vec<(Va, bool, Vec<u32>)> = Vec::new();
    for slot in &map.slots {
        match groups
            .iter_mut()
            .find(|(target, _, _)| *target == slot.target)
        {
            Some((_, _, values)) => values.push(slot.value),
            None => groups.push((slot.target, slot.outside_span, vec![slot.value])),
        }
    }
    analysis.budget().work(map.slots.len() as u64)?;
    for (target, outside_span, values) in &groups {
        let values: Vec<String> = values
            .iter()
            .map(|&value| match map.label_offset {
                Some(offset) => {
                    let label = (value as i32).wrapping_sub(offset);
                    format!("{label} ({value})")
                }
                None => value.to_string(),
            })
            .collect();
        write!(out, "    {} -> 0x{:08x}", values.join(", "), target.0)?;
        if let Some(name) = target_name(analysis, *target)? {
            write!(out, " {name}")?;
        }
        if *outside_span {
            write!(out, " (outside the flow span)")?;
        }
        if Some(*target) == map.default {
            write!(out, " (default)")?;
        }
        writeln!(out)?;
    }
    if let Some(default) = map.default {
        writeln!(out, "    above {last} -> 0x{:08x} (default)", default.0)?;
    }
    Ok(())
}

/// Export or import name of a target, as the Python reference names a call
/// target.
fn target_name(analysis: &mut Analysis<'_, '_>, target: Va) -> Result<Option<String>, Error> {
    Ok(match analysis.call_target_name(target)? {
        Some(Symbol::Export(export)) => Some(safe_bytes(export.name)),
        Some(Symbol::ImportThunk { target, .. }) => Some(match target {
            ImportTarget::Name { name, .. } => safe_bytes(name),
            ImportTarget::Ordinal(ordinal) => format!("ord{ordinal}"),
        }),
        _ => None,
    })
}

/// A site address as the Python reference reads it with `int(text, 16)`,
/// blanks around it, an optional sign and `0x`, and hex digits with single
/// underscores between them. A negative value is no address and is not
/// accepted, where the Python reference prints it as `0x-0000040`. Minus
/// zero is address zero.
pub fn parse_site(text: &str) -> Option<u64> {
    let text = text.trim();
    let (negative, text) = match text.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, text.strip_prefix('+').unwrap_or(text)),
    };
    let digits = text
        .strip_prefix("0x")
        .or_else(|| text.strip_prefix("0X"))
        .map_or(text, |rest| rest.strip_prefix('_').unwrap_or(rest));
    if digits.is_empty()
        || digits.starts_with('_')
        || digits.ends_with('_')
        || digits.contains("__")
        || !digits.chars().all(|c| c.is_ascii_hexdigit() || c == '_')
    {
        return None;
    }
    let value = u64::from_str_radix(&digits.replace('_', ""), 16).ok()?;
    (!negative || value == 0).then_some(value)
}
