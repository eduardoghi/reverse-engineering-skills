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
//! - Unanchored ([`CaseEvidence::Unanchored`]). No flow gives the map, and the
//!   line says why ([`FromBytes`]). Straight runs decoded from 1 to 0x40 bytes before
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
//! The budget never turns one answer into another. When a quota stopped the
//! work for a site, refused one of its candidates or weakened the flow of one
//! ([`AddressClaim::weakened`]), the site is `not analyzed (work budget)`,
//! so a smaller budget only turns answers into that line, or the arithmetic of
//! a map into unknown.
//!
//! A limit that no budget changes ([`crate::claim::is_fixed`]) is told too. A
//! site that nothing gives a map, after the limit ended the search for a bound
//! or the flow of a start near the site, is `not analyzed` with its name. A map
//! and a refusal that no bound would change stay, and [`CaseReport::cut_short`]
//! or [`CaseReport::unchecked`] counts the ones that the limit leaves in doubt. A
//! limit that ended the search for another jump of the flow counts for a map of it,
//! and not for a jump that the flow holds without a bound.
//!
//! The arithmetic on the selector right before the comparison is listed as
//! the Python reference lists it. In a flow it is read from the block of the
//! comparison, so it dominates the comparison, and it is unknown when the
//! comparison is reached from elsewhere with arithmetic before it. When the
//! steps are all `add reg, imm` on the 32-bit selector, right after a load
//! of the selector in the same block, the Pascal labels are derived as
//! `slot - imm` and printed with the slot in parentheses.
//!
//! The image states where a function starts only for an export of a function
//! and a published method, and only the exact flow of such a start is taken
//! as it reads. An export of the `Unknown` kind may point at data, and any
//! other start (a VMT slot, a prologue, a call target) may point into an
//! instruction, so the block of its flow may read bytes of an operand as
//! arithmetic. The reading of such a flow, and of a partial flow, is listed
//! only when a decoding of the bytes before it reaches it and none runs over
//! it ([`resynchronizes`]), with the qualifier of a reading from the bytes.
//! Otherwise the arithmetic is unknown, without labels, and the line shows
//! what the flow reads. A mask takes the qualifier without a check.
//!
//! The check runs after every map of the query is read, so it takes nothing
//! from any map. It is charged to the parent alone, since it reads bytes and
//! builds no flow, and it runs after the text of the maps is paid. A reading
//! that the parent cannot pay to check is unknown, without labels, a mask
//! whose start it cannot look up takes the qualifier, and
//! [`CaseReport::unchecked`] counts both.
//!
//! The sites that no function owns are answered again with the second
//! examination of their claims ([`crate::locate`]) after every first map is
//! read, paid and checked, so that it takes nothing from them. A new answer
//! takes the place of the first one only when its text is paid and its reading
//! is checked, and only a map takes the place of a map or of an answer that a
//! quota stopped. When a quota keeps a site with a start left out from any of
//! that, a map stays and [`CaseReport::unchecked`] counts it, and an answer
//! that found no map says that the site was not analyzed, since a flow could
//! find one. What the bytes alone say of the site stays. A map from the flow
//! of a start that only a call or a jump gives carries a line that says so.
//!
//! After both examinations of every site, one whose claim read a flow with a
//! table refused for its bound is answered again over the extended flows
//! ([`crate::cfg::FlowOptions::EXTENDED`]), first the sites without a map and
//! then the ones whose map was read from the bytes. In these flows the bound may
//! come from every path into the jump, and then it is one of the start whose flow
//! proves it. So that answer reads every start whose exact flow reaches the jump,
//! and says when a weak flow or a refused extension reaches it too. When the
//! starts give different values, the map has the values of all of them
//! ([`CaseEvidence::United`]). Only a map of this second pass takes the place of
//! an answer, paid and checked as the ones of the second examination, and it
//! keeps as a doubt a start that the answer named and that is none of its own. A
//! map read from the bytes that stays and names no flow says which extended ones
//! hold the jump without giving a map. A quota that keeps a site from this pass
//! says that the site was not analyzed, since a larger budget could give the
//! map. A map read from the bytes stays then, and [`CaseReport::unchecked`]
//! counts it.

use std::io::{self, Write};

use crate::analysis::{Analysis, AnalysisError, Flows, unowned_claims};
use crate::callers::{WayIn, WayKind};
use crate::cfg::{
    BasicBlock, CfgBudget, CfgError, CfgResource, DECODE_WORK, Edge, Flow, FlowFailure, FlowStatus,
    JumpTable, MAX_BLOCK_INSTRUCTIONS, OverlapResolution, PartialReason, RedecodeKind, RunBound,
    Unfollowed, UnresolvedEdge, UnresolvedReason, Visit, WorkKind, run_bound, run_table,
    search_work, table_form,
};
use crate::claim::{
    AddressClaim, Gap, OwnerClaim, SiteClaim, SiteDoubt, Weakness, budget_cause, is_fixed,
};
use crate::code_index::{CodeIndex, sort_bound};
use crate::dataflow::{DegradeCause, Hypothesis};
use crate::locate::{Coverage, Exhaustion, Place};
use crate::program::{ProgramSet, Supposition};
use crate::sites::parent_exhaustion;
use crate::sorting::{sort_by_key, sort_moving_by_key};
use crate::strings::{budgeted_sort, counted_sort, counted_sort_bound, safe_bytes};
use crate::x86::{
    DecodeError, Decoder, Instruction, Mnemonic, OperandKind, Register, format_instruction,
};
use crate::{Budget, Counters, Error, PeView, Rva, Va};

mod second;
mod ways;

pub use ways::{SUPPOSED, Ways};

/// Bytes before the jump where the unanchored runs start, as the Python
/// reference reads them.
pub const WINDOW: u32 = 0x40;
/// Bytes between a reading and the decodings that must reach it, when the
/// image does not state the start of the flow.
const SYNC_WINDOW: u32 = 0x20;
/// Length of the longest x86 instruction.
const LONGEST_INSTRUCTION: u32 = 15;
/// Distances before a reading that [`resynchronizes`] looks at.
const SPAN: usize = (SYNC_WINDOW + LONGEST_INSTRUCTION) as usize;
/// The most that [`resynchronizes`] charges, one decode at each distance.
const CHECK_WORK: u64 = (SPAN as u64 - 1) * DECODE_WORK;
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
    PartialFlow {
        start: Va,
        weakness: Weakness,
        /// The first limit that no budget changes ([`is_fixed`]) that ended a part
        /// of the flow. What it left out may reach the jump by another way.
        limit: Option<Exhaustion>,
    },
    /// Read from the bytes before the jump, for no flow gives the map. `why`
    /// is the reason.
    Unanchored { why: FromBytes },
    /// Tables of the exact flows of several starts ([`CaseMap::starts`]), which
    /// share the strongest evidence for the site or give it different values.
    /// The map has the values of all of them. `gap` is what another start
    /// that holds the site too leaves open.
    United { gap: Option<Gap> },
}

/// Why a map read from the bytes does not come from the flow of a function.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FromBytes {
    /// No owner was found for the jump. `nearest` is the nearest candidate
    /// start, not checked to reach it.
    Uncovered { nearest: Option<Va> },
    /// The quota or the limit `cause` kept the flow of a function from
    /// answering, so that nothing says that none covers the jump.
    Cut {
        cause: Exhaustion,
        nearest: Option<Va>,
    },
    /// The flow of `start` covers the jump and gives no map there. `refusal`
    /// is why, when it refused the table, and `limit` is the limit that cut
    /// that flow short, which leaves the refusal unproven.
    NoMap {
        start: Va,
        refusal: Option<UnresolvedReason>,
        limit: Option<Exhaustion>,
    },
    /// The flows of two starts cover the jump, and nothing says which one owns
    /// it.
    Disagree { first: Va, second: Va },
}

/// Why a map read from the bytes does not come from the flow that `answer`
/// is of. `None` when `answer` names no flow.
fn without_map(answer: &CaseOutcome) -> Option<FromBytes> {
    match *answer {
        CaseOutcome::Refused {
            reason,
            start,
            weakness,
        } => Some(FromBytes::NoMap {
            start,
            refusal: Some(reason),
            limit: weakness.and_then(limit_behind).or(limit_of(reason)),
        }),
        CaseOutcome::NotHeld { start } | CaseOutcome::Inside { start, .. } => {
            Some(FromBytes::NoMap {
                start,
                refusal: None,
                limit: None,
            })
        }
        CaseOutcome::OwnersDisagree { first, second }
        | CaseOutcome::SitesDisagree { first, second } => {
            Some(FromBytes::Disagree { first, second })
        }
        CaseOutcome::Map(_)
        | CaseOutcome::NoJump
        | CaseOutcome::NotThroughTable { .. }
        | CaseOutcome::Entered { .. }
        | CaseOutcome::NoBound
        | CaseOutcome::NotRecovered { .. }
        | CaseOutcome::NotAnalyzed(_)
        | CaseOutcome::NotCode(_) => None,
    }
}

/// The selector values `low..=last` that reach the jump from `start`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StartValues {
    pub start: Va,
    pub low: i32,
    pub last: i32,
    /// What the flow of `start` does not follow.
    pub unfollowed: Option<Unfollowed>,
}

/// Why the arithmetic before the comparison is unknown.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnknownArithmetic {
    /// The comparison starts a block that a fallthrough with arithmetic on
    /// the selector also enters, so that arithmetic does not dominate it.
    BranchTarget,
    /// The bytes do not settle where the instructions before the comparison
    /// start. The unanchored runs read different steps or none decodes
    /// anything before the comparison, or, in a flow whose start the image
    /// does not state, a decoding of the bytes before the reading runs over
    /// it, or none reaches it.
    RunsDisagree,
    /// A quota of the parent ended before the reading of a flow was checked
    /// against its start.
    NotChecked(Exhaustion),
    /// A limit split the block of the comparison among the steps, which go on in
    /// the block before it.
    Cut(Exhaustion),
}

/// The selector arithmetic before the bound.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Arithmetic {
    /// The steps right before the comparison, in program order, as text
    /// (`add eax, -0x22`), empty when there is none. `checked` is false when
    /// they were read from unanchored bytes, from a partial flow or from a flow
    /// whose start the image does not state.
    Steps {
        steps: Vec<String>,
        checked: bool,
    },
    Unknown(UnknownArithmetic),
    /// The steps that a flow reads when its start is not taken as it reads and
    /// the check of the bytes refused them or could not be paid, `cause`. They
    /// give no labels.
    Unconfirmed {
        cause: UnknownArithmetic,
        read: Vec<String>,
    },
    /// A mask bounds the selector, which has no comparison and no default.
    /// `mask` is its text (`and ebx, 3`), and `checked` is false as in
    /// [`Arithmetic::Steps`].
    Mask {
        mask: String,
        checked: bool,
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
    /// other kinds of evidence, of which a weak flow proves nothing alone and
    /// a united one says it of each start.
    pub unfollowed: Option<Unfollowed>,
    /// Set when the bound comes from every path into the jump, in place of a
    /// comparison or a mask. `bound` is then the number of values, and the
    /// values of `slots` are signed.
    pub region: Option<CaseRegion>,
    /// Every start whose exact flow reaches the jump, in ascending order, when
    /// there is more than one and the bound of some comes from a region.
    pub starts: Vec<StartValues>,
    /// Who else may bring the jump a value that the map does not have.
    pub ways: Ways,
    /// Where such a value would come in. Nothing for a map of several `starts`,
    /// which each have another place.
    place: ways::Place,
}

/// Where the paths of the values that do not reach the table go.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct CaseRegion {
    /// The two lowest addresses.
    pub exits: Vec<Va>,
    pub more_exits: bool,
}

/// The answer for one site.
#[derive(Clone, Debug, Eq, PartialEq)]
// Almost every answer is a map, so a box would only add an allocation to each.
#[allow(clippy::large_enum_variant)]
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
    /// Every path of the flow of `start` gives the values of a table, and the
    /// bound does not stand in the program. `ways` is why, one that the image
    /// shows or what is not accepted.
    Entered {
        start: Va,
        ways: Ways,
    },
    /// No owner was found for the jump, and the bytes before it hold no bound
    /// evidence.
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
    /// No owner was found for the address, and the unanchored runs give no
    /// map.
    NotRecovered {
        nearest: Option<Va>,
    },
    /// A quota stopped the work for the address, refused a candidate or
    /// weakened the flow of one ([`AddressClaim::weakened`]), so a larger
    /// budget could give another answer. Or a limit that no budget changes
    /// ([`is_fixed`]) ended the search for the bound of a table or the flow of a
    /// start near the address.
    NotAnalyzed(Exhaustion),
    /// The address is in no executable code with file bytes.
    NotCode(Place),
}

impl CaseOutcome {
    /// Whether the answer only says that the flows read for the site give no
    /// map of the jump there, so that another flow could give one. None does
    /// where two flows disagree on the instruction, since one of them is exact.
    fn lacks_a_map(&self) -> bool {
        matches!(
            self,
            Self::Refused { .. }
                | Self::NoBound
                | Self::NotHeld { .. }
                | Self::OwnersDisagree { .. }
                | Self::NotRecovered { .. }
        ) || self.at_a_limit()
    }

    /// Whether only a limit of the search for a bound kept the site from a map.
    /// Another flow may still answer, as after a refusal.
    fn at_a_limit(&self) -> bool {
        matches!(self, Self::NotAnalyzed(cause) if is_fixed(*cause))
    }

    /// Whether the answer rests on no flow giving a map there, so that a flow that
    /// a limit cut short leaves it open. A map that already says what kept a flow
    /// from answering stays.
    fn cut_by_a_limit(&self) -> bool {
        match self {
            Self::Map(map) => matches!(
                map.evidence,
                CaseEvidence::Unanchored {
                    why: FromBytes::Uncovered { .. } | FromBytes::NoMap { limit: None, .. }
                }
            ),
            _ => self.lacks_a_map() && !self.at_a_limit() && !self.stands_at_a_limit(),
        }
    }

    /// Whether the refusal of the table stays when a limit cut short a flow that
    /// could reach the site. No bound would change it, or its line has the limit
    /// of its own flow.
    fn stands_at_a_limit(&self) -> bool {
        match *self {
            Self::Refused {
                reason, weakness, ..
            } => !reason.lacks_bound() || weakness.and_then(limit_behind).is_some(),
            _ => false,
        }
    }
}

/// The limit that refuses a table with `reason`.
fn limit_of(reason: UnresolvedReason) -> Option<Exhaustion> {
    reason.limit().map(Exhaustion::Cfg)
}

/// The limit that ended a weak flow. The ones of its references, the span among
/// them, only left out other ways into a jump that it holds, which give no bound
/// to one without it.
fn limit_behind(weakness: Weakness) -> Option<Exhaustion> {
    let span = Exhaustion::Cfg(CfgResource::Span);
    weakness.limit().filter(|&limit| limit != span)
}

/// The first limit that no budget changes that ended `flow` or a reference of it. The
/// caller pays for the references.
fn limit_in(flow: &Flow) -> Option<Exhaustion> {
    flow.first_limit().map(Exhaustion::Cfg)
}

/// Answers for the sites of one query. A site asked more than once has one
/// answer.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CaseReport {
    /// Those of the distinct sites, by address.
    answers: Vec<Option<CaseOutcome>>,
    /// The place in `answers` of each site asked.
    places: Vec<usize>,
    /// Distinct sites, and those that a quota or a limit stopped.
    pub distinct: u64,
    pub not_analyzed: u64,
    /// Where a quota stopped the work and which. The claims stop first, in
    /// ascending order, then the reading of the sites, in the order of
    /// [`case_maps`]. When only what answers sites again stopped, it is the
    /// first of the sites that it left without an answer, in ascending order.
    /// A parent that cannot pay the check of a reading is not one of them.
    pub stopped_at: Option<(Va, Exhaustion)>,
    /// Distinct sites whose map has less than it would have, because a quota
    /// left the check of its reading unmade or kept the site from being
    /// answered again, and the quota of the first.
    pub unchecked: u64,
    pub unchecked_cause: Option<Exhaustion>,
    /// Distinct sites whose map or refusal comes from a flow that a limit cut
    /// short, so it is not proven, or whose table a limit refused, with the
    /// first of them. A site keeps counting when a map read from the bytes
    /// answers it.
    pub cut_short: u64,
    pub cut_short_at: Option<(Va, Exhaustion)>,
    /// Distinct sites with a map whose ways in were not searched for in the
    /// image, and the quota or the limit that stopped it.
    pub unsearched: u64,
    pub unsearched_cause: Option<Exhaustion>,
}

/// What a query of maps does and accepts.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CaseOptions {
    /// Whether the second pass answers again the sites without a map of a flow.
    pub again: bool,
    /// What the maps may suppose of the program, of [`SUPPOSED`].
    pub accepted: ProgramSet,
}

impl Default for CaseOptions {
    fn default() -> Self {
        Self {
            again: true,
            accepted: ProgramSet::ALL,
        }
    }
}

impl CaseReport {
    /// The answer of each site asked, in their order.
    pub fn outcomes(&self) -> impl ExactSizeIterator<Item = &CaseOutcome> {
        self.places.iter().map(|&place| {
            self.answers[place]
                .as_ref()
                .expect("every distinct site is answered")
        })
    }
}

/// The sites of a command, their claims, and the positions of the distinct
/// ones in ascending order of address.
struct Sites<'s> {
    sites: &'s [Va],
    claims: &'s [AddressClaim],
    order: &'s [usize],
    /// The turn of the second pass that answers them over the extended flows
    /// ([`second`]), `None` for an answer over the common ones.
    turn: Option<second::Turn>,
}

/// Answers the sites at `positions` of the order into `distinct`. After a
/// quota stops one of them, the ones still to answer are not analyzed, and
/// `stopped_at` keeps the first site that a quota stopped. `pending` is room
/// for the sites that a flow answers, and holds where the reading of each map
/// begins when it returns.
fn answer_sites(
    analysis: &mut Analysis<'_, '_>,
    asked: &Sites<'_>,
    positions: impl Iterator<Item = usize>,
    pending: &mut Vec<(Va, Hold, usize)>,
    distinct: &mut [Option<CaseOutcome>],
    stopped_at: &mut Option<(Va, Exhaustion)>,
) -> Result<(), AnalysisError> {
    let &Sites {
        sites,
        claims,
        order,
        turn,
    } = asked;
    if turn.is_some() {
        return second::answer_sites(analysis, asked, positions, pending, distinct);
    }
    let answered = analysis.with_flows(|flows, cache, cfg| {
        let mut stop: Option<Exhaustion> = None;
        let mut halt = |stop: &mut Option<Exhaustion>, site: Va, resource: CfgResource| {
            let cause = Exhaustion::Cfg(resource);
            *stop = Some(cause);
            stopped_at.get_or_insert((site, cause));
            cause
        };
        for position in positions {
            let at = order[position];
            let (site, claim) = (sites[at], &claims[at]);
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
        let sorted = sort_moving_by_key(pending, cfg.parent_mut(), |&(start, _, position)| {
            (start, position)
        });
        if let (Err(error), [(_, _, first), ..]) = (sorted, &pending[..]) {
            halt(&mut stop, sites[order[*first]], parent_resource(&error));
        }
        for group in pending.chunk_by_mut(|first, second| first.0 == second.0) {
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
            // So is the limit of a weak one.
            let limit = match flow {
                Some(flow) if group.iter().any(|site| matches!(site.1, Hold::Weak(_))) => {
                    match cfg.charge_work(flow.unresolved.len() as u64, WorkKind::Query) {
                        Ok(()) => limit_in(flow),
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
            for entry in group {
                let (_, hold, position) = *entry;
                let (site, claim) = (sites[order[position]], &claims[order[position]]);
                let outcome = match (stop, flow) {
                    (None, Some(flow)) => {
                        match with_flow(flows, flow, cfg, site, hold, claim, limit) {
                            Ok((outcome, since)) => {
                                if let Some(since) = since {
                                    entry.0 = since;
                                }
                                Some(match outcome {
                                    CaseOutcome::Map(map) if !matches!(hold, Hold::Weak(_)) => {
                                        CaseOutcome::Map(CaseMap { unfollowed, ..map })
                                    }
                                    outcome => outcome,
                                })
                            }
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
    answered.map_err(AnalysisError::Flow)
}

/// Writes the answer of the site at a position of the command, or counts what
/// writing it charges, from the budget given. The quota when there is no room
/// for it.
type Text<'t, 'a, 'b> = dyn FnMut(&mut Analysis<'a, 'b>, usize, &CaseOutcome, &mut Budget) -> Result<(), Exhaustion>
    + 't;

/// Maps that have less than they could, and the quota of the first.
type Unchecked = Option<(u64, Exhaustion)>;

/// What a quota or a limit that keeps a site from being answered again does to
/// its answer. A map states something, so it stays and is counted, and one that no
/// owner was found for names the quota instead. An answer that found no map in
/// the flows gives way, since the flow of another start or an extended one could
/// give it. The others are facts of the bytes at the site or of an exact flow
/// that holds it, which no other flow denies, so they stay.
fn cut(outcome: &mut Option<CaseOutcome>, cause: Exhaustion, unchecked: &mut Unchecked) {
    match outcome {
        Some(CaseOutcome::Map(map)) => {
            if let CaseEvidence::Unanchored { why } = &mut map.evidence {
                match why {
                    FromBytes::Uncovered { nearest } => {
                        *why = FromBytes::Cut {
                            cause,
                            nearest: *nearest,
                        };
                    }
                    // Its line has the limit, and the count of the ones that a
                    // limit cut short has the site.
                    FromBytes::NoMap { limit, .. } if is_fixed(cause) => {
                        limit.get_or_insert(cause);
                        return;
                    }
                    _ => {}
                }
            }
            unchecked.get_or_insert((0, cause)).0 += 1;
        }
        Some(other) if other.lacks_a_map() => *other = CaseOutcome::NotAnalyzed(cause),
        _ => {}
    }
}

/// Answers again, from the claims that `asked` holds now or over the extended
/// flows, the sites at the positions in `changed`, which come by their address
/// as those of the order do, after their first answers are read, paid and
/// checked. A new answer takes the place of the first one only when its text is
/// paid and its reading is checked, and only a map takes the place of a map or
/// of an answer that a quota stopped. A map that stays when the flow of a
/// function now covers its jump without giving one says so ([`without_map`]),
/// once its new text is paid. When a quota keeps a site from that, [`cut`] says
/// what happens to its first answer. What each new text charges is added to
/// `used`.
fn answer_again<'a, 'b>(
    analysis: &mut Analysis<'a, 'b>,
    asked: &Sites<'_>,
    changed: &[u32],
    distinct: &mut [Option<CaseOutcome>],
    text: &mut Text<'_, 'a, 'b>,
    used: &mut Counters,
    unchecked: &mut Unchecked,
) -> Result<(), AnalysisError> {
    if changed.is_empty() {
        return Ok(());
    }
    let &Sites { sites, order, .. } = asked;
    let budget = analysis.budget();
    let mut pending: Vec<(Va, Hold, usize)> = Vec::new();
    let mut again: Vec<Option<CaseOutcome>> = Vec::new();
    // The sites of each position of the order.
    let mut counts: Vec<usize> = Vec::new();
    let paid = budget
        .sort(changed.len())
        .and_then(|()| budget.sort(sites.len()))
        // Two walks of the positions, and a pass for the new answers.
        .and_then(|()| budget.work(3 * order.len() as u64 + 2 * changed.len() as u64))
        .and_then(|()| budget.allocate(&mut pending, changed.len()))
        .and_then(|()| budget.allocate(&mut again, order.len()))
        .and_then(|()| budget.allocate(&mut counts, order.len()));
    // Both lists are in ascending order of the sites, so one walk of the two
    // finds the positions. A site asked twice is twice in `changed`.
    let positions = || {
        let mut rest = changed.iter().map(|&at| sites[at as usize]).peekable();
        (0..order.len()).filter(move |&position| {
            let site = sites[order[position]];
            while rest.next_if(|&other| other < site).is_some() {}
            rest.peek() == Some(&site)
        })
    };
    if let Err(error) = paid {
        let cause = parent_exhaustion(&error).ok_or(AnalysisError::Index(error))?;
        for position in positions() {
            cut(&mut distinct[position], cause, unchecked);
        }
        return Ok(());
    }
    again.resize(order.len(), None);
    counts.resize(order.len(), 0);
    for &site in sites {
        counts[order.partition_point(|&at| sites[at] < site)] += 1;
    }
    let mut stopped_at = None;
    answer_sites(
        analysis,
        asked,
        positions(),
        &mut pending,
        &mut again,
        &mut stopped_at,
    )?;
    // The text of each new answer is paid before it takes the place of the
    // first one.
    let mut pay = |analysis: &mut Analysis<'a, 'b>, position: usize, outcome: &CaseOutcome| {
        let paid = pay_copies(analysis, counts[position], |analysis, budget| {
            text(analysis, order[position], outcome, budget)
        })?;
        used.add(paid);
        Ok::<(), Exhaustion>(())
    };
    for position in positions() {
        // The bytes may give a map to a site that a quota stopped, which an
        // answer without one would not replace.
        if matches!(distinct[position], Some(CaseOutcome::NotAnalyzed(cause)) if !is_fixed(cause))
            && !matches!(again[position], Some(CaseOutcome::Map(_)))
        {
            again[position] = None;
            continue;
        }
        if let (Some(CaseOutcome::Map(map)), Some(new)) =
            (&mut distinct[position], &again[position])
            && !matches!(new, CaseOutcome::Map(_) | CaseOutcome::NotAnalyzed(_))
        {
            let why = without_map(new);
            again[position] = None;
            if let (Some(why), CaseEvidence::Unanchored { why: first }) = (why, map.evidence) {
                map.evidence = CaseEvidence::Unanchored { why };
                let paid = pay(
                    analysis,
                    position,
                    distinct[position].as_ref().expect("the first answer"),
                );
                if let Err(cause) = paid {
                    if let Some(CaseOutcome::Map(map)) = &mut distinct[position] {
                        map.evidence = CaseEvidence::Unanchored { why: first };
                    }
                    cut(&mut distinct[position], cause, unchecked);
                }
            }
            continue;
        }
        if let Some(CaseOutcome::NotAnalyzed(cause)) = again[position] {
            let first = distinct[position].as_ref();
            if !(is_fixed(cause) && first.is_some_and(CaseOutcome::stands_at_a_limit)) {
                cut(&mut distinct[position], cause, unchecked);
            }
            again[position] = None;
            continue;
        }
        let paid = again[position]
            .as_ref()
            .map(|outcome| pay(analysis, position, outcome));
        match paid {
            Some(Ok(())) => {}
            Some(Err(cause)) => {
                cut(&mut distinct[position], cause, unchecked);
                again[position] = None;
            }
            None => {}
        }
    }
    // A new map whose reading the parent cannot check leaves the first answer.
    let checked = analysis.with_flows(|flows, _, cfg| {
        let mut decoder = reading_decoder(flows, cfg);
        for &(since, _, position) in &pending {
            let Some(CaseOutcome::Map(map)) = &mut again[position] else {
                continue;
            };
            if let Some(cause) = check_reading(flows, cfg, &mut decoder, since, map, 0)? {
                again[position] = None;
                cut(&mut distinct[position], cause, unchecked);
            }
        }
        Ok(())
    })?;
    checked.map_err(AnalysisError::Flow)?;
    for (outcome, new) in distinct.iter_mut().zip(again) {
        if new.is_some() {
            *outcome = new;
        }
    }
    Ok(())
}

/// Charges `copies` of the text that `write` writes, the same for each time a
/// site was asked, and gives what they cost. One copy is written, and a second
/// one when there are more, which is what each of the others costs, since what
/// is built once is built by the first one. So no more than two copies are
/// written however often the site was asked, and what they take is charged
/// whether or not all of them fit.
fn pay_copies<'a, 'b>(
    analysis: &mut Analysis<'a, 'b>,
    copies: usize,
    mut write: impl FnMut(&mut Analysis<'a, 'b>, &mut Budget) -> Result<(), Exhaustion>,
) -> Result<Counters, Exhaustion> {
    let cause = |error: Error| {
        parent_exhaustion(&error).unwrap_or(Exhaustion::Cfg(CfgResource::ParentWork))
    };
    let mut trial = analysis.budget().trial();
    let mut written = write(analysis, &mut trial);
    let first = trial.used();
    if written.is_ok() && copies > 1 {
        written = write(analysis, &mut trial);
    }
    analysis.budget().charge_trial(&trial).map_err(cause)?;
    written?;
    let mut paid = trial.used();
    let rest = copies.saturating_sub(2) as u64;
    if rest > 0 {
        let work = paid.work - first.work;
        let memory = paid.memory_bytes - first.memory_bytes;
        let budget = analysis.budget();
        let fit = |left: u64, each: u64| left.checked_div(each).unwrap_or(u64::MAX);
        let fit_work = fit(budget.remaining_work(), work);
        let fit_memory = fit(budget.remaining_memory(), memory);
        if fit_work.min(fit_memory) < rest {
            return Err(Exhaustion::Cfg(if fit_memory < fit_work {
                CfgResource::ParentMemory
            } else {
                CfgResource::ParentWork
            }));
        }
        // What fits is at most what is left, so neither product overflows.
        let (work, memory) = (rest * work, rest * memory);
        budget
            .work(work)
            .and_then(|()| budget.reserve(memory))
            .map_err(cause)?;
        paid.work += work;
        paid.memory_bytes += memory;
    }
    Ok(paid)
}

/// The maps of `sites`, in their order. The claims of the distinct sites
/// are asked together. The sites are then read in ascending order, and the
/// ones that a flow answers are answered grouped by the start of that flow,
/// in ascending order, so that each flow is fetched once for all its sites.
/// The answers depend on the set of sites and the budget, not on their
/// order. After a quota stops one site, every site still to answer is not
/// analyzed. The readings of the maps are checked once all sites are
/// answered ([`check_readings`]). The sites that no function owns are then
/// answered again, with the second examination of their claims, and last the
/// ones that the second pass asks for.
///
/// A caller asks every site in one call, so that what answers one again never
/// spends what the first answer of another needs. Across calls it may.
pub fn case_maps(
    analysis: &mut Analysis<'_, '_>,
    sites: &[Va],
) -> Result<CaseReport, AnalysisError> {
    // Nothing is written from it, so there is no text to pay.
    Ok(answers(analysis, sites, &mut |_, _, _, _| Ok(()))?.0)
}

/// [`case_maps`] with `options`.
pub fn case_maps_with(
    analysis: &mut Analysis<'_, '_>,
    sites: &[Va],
    options: CaseOptions,
) -> Result<CaseReport, AnalysisError> {
    Ok(answers_of(analysis, sites, options, &mut |_, _, _, _| Ok(()))?.0)
}

/// [`case_maps`] with what writes each answer. The text of the first answers
/// is counted and paid before the check of their readings and the second
/// examination, so that neither takes anything from it, and then the text of
/// each new answer. Without room for the first text, there is no second
/// examination nor second pass, so [`cut`] changes the answers of the sites
/// that they are for, and the check leaves every reading unchecked. Gives what
/// was paid, `None` when nothing was.
pub(crate) fn answers<'a, 'b>(
    analysis: &mut Analysis<'a, 'b>,
    sites: &[Va],
    text: &mut Text<'_, 'a, 'b>,
) -> Result<(CaseReport, Option<Counters>), AnalysisError> {
    answers_of(analysis, sites, CaseOptions::default(), text)
}

/// [`answers`] with `options`.
fn answers_of<'a, 'b>(
    analysis: &mut Analysis<'a, 'b>,
    sites: &[Va],
    options: CaseOptions,
    text: &mut Text<'_, 'a, 'b>,
) -> Result<(CaseReport, Option<Counters>), AnalysisError> {
    let CaseOptions { again, accepted } = options;
    let mut claims = analysis.first_claims(sites)?;
    let budget = analysis.budget();
    let mut order: Vec<usize> = Vec::new();
    budget.allocate(&mut order, sites.len())?;
    budget.sort(sites.len())?;
    order.extend(0..sites.len());
    sort_by_key(&mut order, budget, |&at| sites[at])?;
    // One pass drops the repeated ones and gives each site its place.
    let mut places: Vec<usize> = Vec::new();
    budget.allocate(&mut places, sites.len())?;
    places.resize(sites.len(), 0);
    budget.work(sites.len() as u64)?;
    let mut kept = 0;
    for next in 0..order.len() {
        let at = order[next];
        if kept == 0 || sites[order[kept - 1]] != sites[at] {
            order[kept] = at;
            kept += 1;
        }
        places[at] = kept - 1;
    }
    order.truncate(kept);
    let mut distinct: Vec<Option<CaseOutcome>> = Vec::new();
    budget.allocate(&mut distinct, order.len())?;
    distinct.resize(order.len(), None);
    // Sites that a flow answers, as (start, hold, position in `order`). Once
    // a map is read from a flow, its entry holds where the reading begins in
    // place of the start, which the evidence of the map keeps.
    let mut pending: Vec<(Va, Hold, usize)> = Vec::new();
    budget.allocate(&mut pending, order.len())?;
    budget.sort(order.len())?;
    let mut stopped_at = claims
        .attribution
        .first_refusal
        .map(|refusal| (refusal.site, refusal.cause));
    answer_sites(
        analysis,
        &Sites {
            sites,
            claims: &claims.claims,
            order: &order,
            turn: None,
        },
        0..order.len(),
        &mut pending,
        &mut distinct,
        &mut stopped_at,
    )?;
    let mut trial = analysis.budget().trial();
    let written = places.iter().enumerate().try_for_each(|(at, &place)| {
        distinct[place]
            .as_ref()
            .map_or(Ok(()), |outcome| text(analysis, at, outcome, &mut trial))
    });
    let mut paid = None;
    if written.is_ok() {
        analysis.budget().charge_trial(&trial)?;
        paid = Some(trial.used());
    }
    // Work that the check leaves for the printing of the maps, which is
    // everything when their text does not fit.
    let reserved = if paid.is_some() { 0 } else { u64::MAX };
    let checked = analysis.with_flows(|flows, _, cfg| {
        check_readings(flows, cfg, &pending, &mut distinct, reserved)
    })?;
    let mut unchecked = checked.map_err(AnalysisError::Flow)?;
    if let Some(used) = &mut paid
        && unowned_claims(&claims) > 0
    {
        let changed =
            analysis.reclaim(sites, &mut claims, |claim| claim, None, |_, _, _| Ok(()))?;
        let asked = Sites {
            sites,
            claims: &claims.claims,
            order: &order,
            turn: None,
        };
        answer_again(
            analysis,
            &asked,
            &changed,
            &mut distinct,
            text,
            used,
            &mut unchecked,
        )?;
        // The sites that a quota kept from the second examination.
        for (outcome, &at) in distinct.iter_mut().zip(&order) {
            if let OwnerClaim::NotAnalyzed { cause, .. } = claims.claims[at].owner {
                cut(outcome, cause, &mut unchecked);
            }
        }
    }
    if let Some(used) = paid.as_mut().filter(|_| again) {
        let picked = second::picked(
            analysis.budget(),
            &claims.claims,
            &order,
            &mut distinct,
            &mut unchecked,
        )?;
        for (turn, positions) in picked {
            let asked = Sites {
                sites,
                claims: &claims.claims,
                order: &order,
                turn: Some(turn),
            };
            answer_again(
                analysis,
                &asked,
                &positions,
                &mut distinct,
                text,
                used,
                &mut unchecked,
            )?;
        }
    }
    // A limit that no budget changes that cut short a flow near the site. A
    // higher one could show that the flow reaches it.
    for (outcome, &at) in distinct.iter_mut().zip(&order) {
        if !outcome.as_ref().is_some_and(CaseOutcome::cut_by_a_limit) {
            continue;
        }
        let claim = &claims.claims[at];
        let alone = matches!(claim.owner, OwnerClaim::NotRecovered { examined: 0, .. });
        let limit = match claim.limit {
            None if alone => match analysis.past_every_span(sites[at]) {
                Ok(past) => past.then_some(Exhaustion::Cfg(CfgResource::Span)),
                Err(error) => Some(parent_exhaustion(&error).ok_or(error)?),
            },
            limit => limit,
        };
        if let Some(cause) = limit {
            cut(outcome, cause, &mut unchecked);
        }
    }
    // Without room for that text there is no second examination nor second
    // pass, and the part that still prints may not deny that code covers an
    // address that none looked at again, nor a map that the pass could give.
    if let Err(cause) = written {
        for (outcome, &at) in distinct.iter_mut().zip(&order) {
            let claim = &claims.claims[at];
            if matches!(claim.owner, OwnerClaim::NotRecovered { .. })
                || again && second::turn(claim, outcome).is_some()
            {
                cut(outcome, cause, &mut unchecked);
            }
        }
    }
    // The lines that it adds or takes cost nothing to write.
    let unsearched = ways::search(analysis, &mut distinct, accepted, |at| {
        claims.claims[order[at]].cut
    })?;
    let mut not_analyzed = 0;
    let mut cut_short = 0;
    let mut cut_short_at = None;
    for (&at, outcome) in order.iter().zip(&distinct) {
        let limit = match outcome {
            Some(CaseOutcome::NotAnalyzed(cause)) => {
                not_analyzed += 1;
                stopped_at.get_or_insert((sites[at], *cause));
                None
            }
            Some(CaseOutcome::Refused {
                reason, weakness, ..
            }) => weakness.and_then(limit_behind).or(limit_of(*reason)),
            Some(CaseOutcome::Map(map)) => match map.evidence {
                CaseEvidence::Unanchored {
                    why: FromBytes::NoMap { limit, .. },
                } => limit,
                CaseEvidence::PartialFlow { limit, .. } => limit,
                _ => None,
            }
            .or(match map.arithmetic {
                Arithmetic::Unknown(UnknownArithmetic::Cut(limit)) => Some(limit),
                _ => None,
            }),
            _ => None,
        };
        if let Some(cause) = limit {
            cut_short += 1;
            cut_short_at.get_or_insert((sites[at], cause));
        }
    }
    let report = CaseReport {
        answers: distinct,
        places,
        distinct: order.len() as u64,
        not_analyzed,
        stopped_at,
        unchecked: unchecked.map_or(0, |(count, _)| count),
        unchecked_cause: unchecked.map(|(_, cause)| cause),
        cut_short,
        cut_short_at,
        unsearched: unsearched.map_or(0, |(count, _)| count),
        unsearched_cause: unsearched.map(|(_, cause)| cause),
    };
    Ok((report, paid))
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
#[allow(clippy::large_enum_variant)]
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
            let why = FromBytes::Uncovered { nearest };
            let evidence = CaseEvidence::Unanchored { why };
            return Ok(Done(match unanchored(image, cfg, site, evidence)? {
                Unanchored::Map(map) => CaseOutcome::Map(*map),
                Unanchored::NoBound => CaseOutcome::NoBound,
                Unanchored::Unsettled => CaseOutcome::NotRecovered { nearest },
                Unanchored::AtALimit(limit) => CaseOutcome::NotAnalyzed(Exhaustion::Cfg(limit)),
            }));
        }
        OwnerClaim::NotCode(_) | OwnerClaim::NotAnalyzed { .. } => unreachable!(),
    };
    Ok(Prepared::Flow { start, hold })
}

/// The answer of a site from the flow that its claim names, and where the reading of
/// its arithmetic begins, for a map that has one. `limit` is the one in a weak flow.
fn with_flow(
    flows: &Flows<'_, '_>,
    flow: &Flow,
    cfg: &mut CfgBudget<'_>,
    site: Va,
    hold: Hold,
    claim: &AddressClaim,
    limit: Option<Exhaustion>,
) -> Result<(CaseOutcome, Option<Va>), CfgError> {
    // The claim saw no flow that the budget weakened. Built again under a
    // spent quota this one may be, and then nothing is analyzed.
    if let Some(cause) = budget_cause(flow.status, flow.overlap_resolution) {
        return Ok((CaseOutcome::NotAnalyzed(cause), None));
    }
    let exact =
        flow.status == FlowStatus::Complete && flow.overlap_resolution == OverlapResolution::Exact;
    if !exact && !matches!(hold, Hold::Weak(_)) {
        return Err(CfgError::Internal(
            "the flow of an exact claim is not exact when built again",
        ));
    }
    from_flow(flows, flow, cfg, site, hold, claim, limit)
}

/// The answer that `flow` gives for the jump at `site`, as [`with_flow`] returns it.
fn from_flow(
    flows: &Flows<'_, '_>,
    flow: &Flow,
    cfg: &mut CfgBudget<'_>,
    site: Va,
    hold: Hold,
    claim: &AddressClaim,
    limit: Option<Exhaustion>,
) -> Result<(CaseOutcome, Option<Va>), CfgError> {
    let (image, start) = (flows.image, flow.key.start);
    let base = image.image_base().0;
    let rva = (site.0 - base) as u32;
    if let Ok(at) = flow
        .jump_tables
        .binary_search_by_key(&rva, |table| table.site_rva)
    {
        let evidence = match hold {
            Hold::Exact => CaseEvidence::Flow { start },
            Hold::NotExclusive(gap) => CaseEvidence::NotExclusive { start, gap },
            Hold::Weak(weakness) => CaseEvidence::PartialFlow {
                start,
                weakness,
                limit,
            },
        };
        return flow_map(image, flow, cfg, site, flow.jump_tables[at], evidence)
            .map(|(map, since)| (CaseOutcome::Map(map), since));
    }
    if let Some(edge) = flow
        .unresolved
        .iter()
        .find(|edge| edge.site_rva == rva && is_table_refusal(edge.reason))
    {
        // The refusal of an exact flow holds whoever else reaches the jump.
        // A weak flow proves no refusal, so it keeps its weakness.
        let refused = CaseOutcome::Refused {
            reason: edge.reason,
            start,
            weakness: match hold {
                Hold::Weak(weakness) => Some(weakness),
                Hold::Exact | Hold::NotExclusive(_) => None,
            },
        };
        return Ok((refused, None));
    }
    // The flow does not start an instruction at the jump. The site axis of
    // the claim says where it holds the address.
    let held = match claim.site {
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
    };
    Ok((held, None))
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
/// its bound chain, and where that reading begins. The reading is listed as
/// checked until [`check_readings`] settles it.
fn flow_map(
    image: &PeView<'_>,
    flow: &Flow,
    cfg: &mut CfgBudget<'_>,
    site: Va,
    table: JumpTable,
    evidence: CaseEvidence,
) -> Result<(CaseMap, Option<Va>), CfgError> {
    let base = image.image_base().0;
    let va = |rva: u32| Va(base + u64::from(rva));
    let chain = va(table.chain_rva);
    let (arithmetic, label_offset, since) = if table.default_rva == 0 {
        let mask = chain_text(image, flow, cfg, chain)?;
        let checked = true;
        (Arithmetic::Mask { mask, checked }, None, None)
    } else {
        let reading = flow_arithmetic(image, flow, cfg, chain, table.selector)?;
        (
            reading.arithmetic,
            reading.label_offset,
            Some(reading.since),
        )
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
    let map = CaseMap {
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
        region: None,
        starts: Vec::new(),
        ways: Ways::Unproven,
        place: ways::Place::default(),
    };
    Ok((map, since))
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
    CfgError::Exhausted(parent_resource(error))
}

/// The quota of the parent behind `error`.
fn parent_resource(error: &Error) -> CfgResource {
    match error {
        Error::Limit("work") => CfgResource::ParentWork,
        _ => CfgResource::ParentMemory,
    }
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

/// What the block of a comparison reads before it.
struct Reading {
    arithmetic: Arithmetic,
    label_offset: Option<i32>,
    /// First instruction that the reading rests on, the one before the steps
    /// when the walk saw it, and otherwise the first step or the comparison.
    since: Va,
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
) -> Result<Reading, CfgError> {
    let name = crate::x86::register_name(selector);
    // The steps since the last instruction of the block that is not one, as
    // text and `add` immediate, and whether that instruction loads the
    // selector. `None` while the walk is still at the block start.
    let mut steps: Vec<(String, Option<u32>)> = Vec::new();
    let mut loaded: Option<bool> = None;
    let mut found = false;
    let mut since: Option<Va> = None;
    block_instructions(image, flow, cfg, chain, |instruction| {
        since.get_or_insert(instruction.address);
        if instruction.address == chain {
            found = true;
            return Visit::Stop;
        }
        match step_on(instruction, &name) {
            Some(text) => steps.push((text, label_step(instruction, selector))),
            None => {
                steps.clear();
                loaded = Some(loads(instruction, selector));
                since = Some(instruction.address);
            }
        }
        Visit::Continue
    })?;
    if !found {
        return Err(CfgError::Internal("the bound chain is not in its block"));
    }
    // Every instruction from the block start to the comparison is a step, so
    // the steps may go on in a block that falls into this one.
    if loaded.is_none()
        && let Some(before) = falls_into(image, flow, cfg, chain)?
    {
        let split = is_split(image, flow, cfg, chain)?;
        if step_on(&before, &name).is_some() {
            let limit = Exhaustion::Cfg(CfgResource::BlockInstructions);
            return Ok(Reading {
                arithmetic: Arithmetic::Unknown(if split {
                    UnknownArithmetic::Cut(limit)
                } else {
                    UnknownArithmetic::BranchTarget
                }),
                label_offset: None,
                since: chain,
            });
        }
        // Only that one runs before the steps.
        if split {
            loaded = Some(loads(&before, selector));
            since = Some(before.address);
        }
    }
    let label_offset = match loaded {
        Some(true) if !steps.is_empty() => steps
            .iter()
            .try_fold(0u32, |sum, (_, add)| add.map(|add| sum.wrapping_add(add)))
            .map(|sum| sum as i32),
        _ => None,
    };
    Ok(Reading {
        arithmetic: Arithmetic::Steps {
            steps: steps.into_iter().map(|(text, _)| text).collect(),
            checked: true,
        },
        label_offset,
        since: since.unwrap_or(chain),
    })
}

/// Settles the arithmetic of every map that a flow gave, in the order of
/// `pending`, whose entries hold where each reading begins. `printing` is the
/// parent work left aside for printing the maps. The check draws on the
/// parent alone, so the session quotas neither stop it nor count it. Returns
/// how many maps a quota left unchecked and the quota of the first.
fn check_readings(
    flows: &Flows<'_, '_>,
    cfg: &mut CfgBudget<'_>,
    pending: &[(Va, Hold, usize)],
    distinct: &mut [Option<CaseOutcome>],
    printing: u64,
) -> Result<Option<(u64, Exhaustion)>, CfgError> {
    let mut decoder = reading_decoder(flows, cfg);
    let mut unchecked: Option<(u64, Exhaustion)> = None;
    for &(since, _, position) in pending {
        let Some(CaseOutcome::Map(map)) = &mut distinct[position] else {
            continue;
        };
        if let Some(cause) = check_reading(flows, cfg, &mut decoder, since, map, printing)? {
            unchecked.get_or_insert((0, cause)).0 += 1;
        }
    }
    Ok(unchecked)
}

/// The decoder of the check, or why the parent cannot hold one.
fn reading_decoder<'i>(
    flows: &Flows<'i, '_>,
    cfg: &mut CfgBudget<'_>,
) -> Result<Decoder<'i>, Exhaustion> {
    Decoder::new(flows.image, cfg.parent_mut()).map_err(|error| match error {
        DecodeError::Budget(error) => Exhaustion::Cfg(parent_resource(&error)),
        // Only a 32-bit x86 image has flows, so no map needs the decoder.
        _ => Exhaustion::Cfg(CfgResource::ParentMemory),
    })
}

/// Settles the arithmetic of `map`, whose reading begins at `since`, as
/// [`check_readings`] does. Gives the quota when it left the map with less
/// than the check could give it.
fn check_reading<'i>(
    flows: &Flows<'i, '_>,
    cfg: &mut CfgBudget<'_>,
    decoder: &mut Result<Decoder<'i>, Exhaustion>,
    since: Va,
    map: &mut CaseMap,
    printing: u64,
) -> Result<Option<Exhaustion>, CfgError> {
    let lookup = u64::from((flows.index.starts().len().max(1) as u64).ilog2() + 1);
    let work = Exhaustion::Cfg(CfgResource::ParentWork);
    let (start, exact) = match map.evidence {
        CaseEvidence::Flow { start } | CaseEvidence::NotExclusive { start, .. } => (start, true),
        CaseEvidence::PartialFlow { start, .. } => (start, false),
        // Already read from unanchored bytes, or without a reading.
        CaseEvidence::Unanchored { .. } | CaseEvidence::United { .. } => return Ok(None),
    };
    let parent = cfg.parent_mut();
    // `None` when the parent cannot pay the lookup of the start.
    let stated = if parent.remaining_work() < printing.saturating_add(lookup) {
        None
    } else {
        parent.work(lookup).map_err(|error| parent_error(&error))?;
        Some(exact && is_stated_start(flows.index, start))
    };
    if stated == Some(true) {
        return Ok(None);
    }
    let (steps, checked) = match &mut map.arithmetic {
        Arithmetic::Steps { steps, checked } => (steps, checked),
        Arithmetic::Mask { checked, .. } => {
            *checked = false;
            // The lookup may have found that the image states the start.
            return Ok((stated.is_none() && exact).then_some(work));
        }
        Arithmetic::Unknown(_) | Arithmetic::Unconfirmed { .. } => return Ok(None),
    };
    let paid = stated.is_some()
        && cfg.parent_mut().remaining_work() >= printing.saturating_add(CHECK_WORK);
    let cause = match decoder {
        _ if !paid => UnknownArithmetic::NotChecked(work),
        Err(cause) => UnknownArithmetic::NotChecked(*cause),
        Ok(decoder) => {
            if resynchronizes(flows.image, cfg, decoder, since)? {
                *checked = false;
                return Ok(None);
            }
            UnknownArithmetic::RunsDisagree
        }
    };
    let read = std::mem::take(steps);
    map.arithmetic = Arithmetic::Unconfirmed { cause, read };
    map.label_offset = None;
    Ok(match cause {
        UnknownArithmetic::NotChecked(cause) => Some(cause),
        _ => None,
    })
}

/// Whether the image states that a function starts at `start`, as an export
/// of a function or a published method does. Any other evidence of a start,
/// whatever finds it, leaves the reading of its flow to be checked.
fn is_stated_start(index: &CodeIndex<'_>, start: Va) -> bool {
    index
        .start(start)
        .is_some_and(|start| start.evidence.is_metadata())
}

/// Where a straight decoding ends with respect to an address.
#[derive(Clone, Copy, Eq, PartialEq)]
enum Meets {
    /// An instruction of it starts there.
    Reaches,
    /// One of its instructions runs over it.
    Passes,
    /// It meets bytes that decode as nothing first.
    Stops,
}

/// Whether the straight decodings from the bytes before `at` put the start of
/// an instruction there. The decodings begin at the 15 offsets that end
/// [`SYNC_WINDOW`] bytes before `at`, the offsets before its section apart.
/// None of them may run over `at`, and one must reach it. A decoding that
/// meets invalid bytes counts for nothing, since code never runs through
/// them.
///
/// Code that runs into `at` through those bytes starts an instruction at one
/// of the offsets, since no instruction is longer, and the decoding from
/// there is that code, so it then reaches `at` or runs over it as the code
/// does. Data among the bytes, such as a literal or a table, breaks the
/// argument, so the agreement is evidence and not proof.
fn resynchronizes<'i>(
    image: &'i PeView<'i>,
    cfg: &mut CfgBudget<'_>,
    decoder: &mut Decoder<'i>,
    at: Va,
) -> Result<bool, CfgError> {
    let base = image.image_base().0;
    let first = image
        .section_at(Rva((at.0 - base) as u32))
        .map_or(at.0, |section| base + u64::from(section.rva.0));
    let farthest = (at.0 - first).min(SPAN as u64 - 1) as usize;
    // Where the decoding from each distance before `at` ends.
    let mut meets = [Meets::Stops; SPAN];
    meets[0] = Meets::Reaches;
    for distance in 1..=farthest {
        let va = Va(at.0 - distance as u64);
        cfg.parent_mut()
            .work(DECODE_WORK)
            .map_err(|error| parent_error(&error))?;
        let mut allowance = crate::Budget::new(crate::Limits {
            file_bytes: 0,
            read_bytes: 0,
            memory_bytes: 0,
            work: DECODE_WORK,
        });
        if let Ok(instruction) = decoder.decode(va, &mut allowance) {
            meets[distance] = distance
                .checked_sub(usize::from(instruction.len))
                .map_or(Meets::Passes, |rest| meets[rest]);
        }
    }
    let window = &meets[farthest.min(SYNC_WINDOW as usize)..=farthest];
    Ok(window.contains(&Meets::Reaches) && !window.contains(&Meets::Passes))
}

/// The block of `flow` that ends where the block of `chain` starts, and that one.
fn meeting(image: &PeView<'_>, flow: &Flow, chain: Va) -> Option<(BasicBlock, BasicBlock)> {
    let rva = (chain.0 - image.image_base().0) as u32;
    let block = *flow.block_at(Rva(rva))?;
    let previous = *flow.block_at(Rva(block.start_rva.checked_sub(1)?))?;
    (previous.start_rva + u32::from(previous.len) == block.start_rva).then_some((previous, block))
}

/// The instruction that falls through into the block of `chain`, from the block
/// of `flow` that ends where it starts.
fn falls_into(
    image: &PeView<'_>,
    flow: &Flow,
    cfg: &mut CfgBudget<'_>,
    chain: Va,
) -> Result<Option<Instruction>, CfgError> {
    let Some((previous, _)) = meeting(image, flow, chain) else {
        return Ok(None);
    };
    let mut last: Option<Instruction> = None;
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
    Ok(last.filter(|instruction| instruction.flow == crate::x86::FlowControl::Next))
}

/// Whether the block of `chain` starts there only because the one before it has as
/// many instructions as a block may have.
fn is_split(
    image: &PeView<'_>,
    flow: &Flow,
    cfg: &mut CfgBudget<'_>,
    chain: Va,
) -> Result<bool, CfgError> {
    let full =
        |of: &(BasicBlock, BasicBlock)| u32::from(of.0.instruction_count) >= MAX_BLOCK_INSTRUCTIONS;
    let Some((_, block)) = meeting(image, flow, chain).filter(full) else {
        return Ok(false);
    };
    cfg.charge_work(flow.edges.len() as u64, WorkKind::Query)?;
    let into = |edge: &&Edge| edge.target_rva == block.start_rva;
    Ok(flow.edges.iter().filter(into).count() == 1)
}

/// One straight run that ends with the jump, and what it reads.
struct Run {
    instructions: Vec<Instruction>,
    bound: Result<RunBound, UnresolvedReason>,
    /// The limit that kept a bound from it.
    limit: Option<CfgResource>,
}

/// What the bytes before a jump without an owner give.
enum Unanchored {
    Map(Box<CaseMap>),
    /// No run finds bound evidence before the jump.
    NoBound,
    /// The runs disagree, or refuse the bound or the table they find.
    Unsettled,
    /// None finds a bound, one of them for this limit.
    AtALimit(CfgResource),
}

/// The map read from the bytes before `site`, for which no owner was found.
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
        if let Some(limit) = runs.iter().find_map(|run| run.limit) {
            return Ok(Unanchored::AtALimit(limit));
        }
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
        // One text for each instruction before the comparison.
        let texts = (bound.chain as u64).saturating_mul(RUN_STEP_WORK);
        cfg.charge_work(texts, WorkKind::Query)?;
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
    Ok(Unanchored::Map(Box::new(CaseMap {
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
        region: None,
        starts: Vec::new(),
        ways: Ways::Unproven,
        place: ways::Place::default(),
    })))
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
            let mut limit = None;
            let bound = run_bound(&instructions, &mut limit);
            if runs.len() == runs.capacity() {
                let next = (runs.capacity() * 2).max(8);
                cfg.parent_mut()
                    .allocate(&mut runs, next)
                    .map_err(|error| parent_error(&error))?;
            }
            runs.push(Run {
                instructions,
                bound,
                limit,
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
        DegradeCause::FrameLinkedByCall => {
            "a routine that it calls may return with an exception frame that it links, return to another address or write in any place of the stack"
                .to_owned()
        }
        DegradeCause::Traps => "it has a trap, and what runs after it is not known".to_owned(),
        DegradeCause::FarBranch => {
            "it goes to another code segment, and what runs there is not known".to_owned()
        }
        DegradeCause::StackConflict => {
            "two of its paths leave different stack pointers".to_owned()
        }
        DegradeCause::ReturnsElsewhere => {
            "it or a routine that it calls may return to another address than the one after the call"
                .to_owned()
        }
        DegradeCause::ReturnKept => {
            "it or a routine that it calls keeps the address that it returns to where other code may take it"
                .to_owned()
        }
        DegradeCause::FrameLost => {
            "it calculates with an address of its stack or takes one back from a variable, so its writes may reach any place there"
                .to_owned()
        }
        DegradeCause::CalledByRegister => {
            "it calls a routine by an address that it puts in a register, and that routine is not read"
                .to_owned()
        }
        DegradeCause::HandlerReplaced(hypotheses) => {
            let text = "it writes another handler over the one of an exception frame that it links";
            let names = hypotheses.iter().map(Hypothesis::as_str);
            match names.collect::<Vec<_>>().join(", ") {
                names if names.is_empty() => text.to_owned(),
                names => format!("under {names}, {text}"),
            }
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
        Gap::ExactCover { other } => format!("the flow of {} holds it too", at(other)),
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

/// Name of the quota or the limit that stopped the work.
pub fn exhaustion_text(cause: Exhaustion) -> String {
    match cause {
        Exhaustion::Cfg(resource) => format!("{resource:?}"),
        Exhaustion::BatchFlows => "BatchFlows".to_owned(),
    }
}

/// [`exhaustion_text`] after what it is, a limit when no budget changes it.
pub fn exhaustion_kind_text(cause: Exhaustion) -> String {
    let kind = if is_fixed(cause) { "limit" } else { "budget" };
    format!("{kind} {}", exhaustion_text(cause))
}

/// Prints the answer for each site, `(argument, address)`, in order, as the
/// Python reference prints it where it states the same. Lines for an
/// address that has no map start with the argument as given.
pub fn run_case<W: Write>(
    out: &mut W,
    analysis: &mut Analysis<'_, '_>,
    sites: &[(String, Va)],
) -> Result<CaseReport, CaseError> {
    run_case_with(out, analysis, sites, CaseOptions::default())
}

/// [`run_case`] with `options`.
pub fn run_case_with<W: Write>(
    out: &mut W,
    analysis: &mut Analysis<'_, '_>,
    sites: &[(String, Va)],
    options: CaseOptions,
) -> Result<CaseReport, CaseError> {
    let mut vas = Vec::new();
    analysis.budget().allocate(&mut vas, sites.len())?;
    vas.extend(sites.iter().map(|(_, va)| *va));
    let (report, paid) = answers_of(
        analysis,
        &vas,
        options,
        &mut |analysis, at, outcome, budget| {
            write_outcome(&mut io::sink(), analysis, budget, &sites[at].0, outcome).map_err(
                |error| {
                    let quota = match &error {
                        CaseError::Analysis(AnalysisError::Index(error)) => {
                            parent_exhaustion(error)
                        }
                        _ => None,
                    };
                    // Any other error comes back when the text is written.
                    quota.unwrap_or(Exhaustion::Cfg(CfgResource::ParentWork))
                },
            )
        },
    )?;
    // Text that was not paid ahead is written from what is left, and then
    // charged.
    let mut budget = paid.map_or_else(|| analysis.budget().trial(), Budget::of);
    let mut written = Ok(());
    for ((argument, _), outcome) in sites.iter().zip(report.outcomes()) {
        written =
            written.and_then(|()| write_outcome(out, analysis, &mut budget, argument, outcome));
    }
    // Text that was not paid ahead is charged whether or not all of it fit.
    if paid.is_none() {
        analysis.budget().charge_trial(&budget)?;
    }
    written?;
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
    budget: &mut Budget,
    argument: &str,
    outcome: &CaseOutcome,
) -> Result<(), CaseError> {
    let site = |va: Va| format!("0x{:08x}", va.0);
    match outcome {
        CaseOutcome::Map(map) => write_map(out, analysis, budget, map)?,
        CaseOutcome::NoJump => {
            let va = parse_site(argument).unwrap_or_default();
            writeln!(out, "{argument}: no jump at 0x{va:08x}")?;
        }
        CaseOutcome::NotThroughTable { jump } => {
            writeln!(out, "{argument}: not a jump through a table: {jump}")?;
        }
        CaseOutcome::NoBound => writeln!(out, "{argument}: {NO_BOUND}")?,
        CaseOutcome::Entered { start, ways } => {
            write!(
                out,
                "{argument}: jump table refused: the bound of the paths of the flow of {} ",
                site(*start)
            )?;
            match ways {
                Ways::Shown(way) => writeln!(
                    out,
                    "is not the one of the program, since {}, between the tests and the jump",
                    way_text(way)
                )?,
                Ways::Supposed { refused, .. } => {
                    writeln!(out, "assumes {} in the program", names_of(*refused))?
                }
                Ways::Unproven | Ways::NotSearched { .. } => writeln!(out, "is not proven")?,
            }
        }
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
                write_called_starts(out, analysis, [*start])?;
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
            write_called_starts(out, analysis, [*start])?;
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
            write_called_starts(out, analysis, [*start])?;
        }
        CaseOutcome::OwnersDisagree { first, second } => {
            writeln!(
                out,
                "{argument}: owners disagree ({} or {})",
                site(*first),
                site(*second)
            )?;
            write_called_starts(out, analysis, [*first, *second])?;
        }
        CaseOutcome::NotRecovered { nearest } => match nearest {
            Some(nearest) => writeln!(
                out,
                "{argument}: no owner was found for this address (nearest start {})",
                site(*nearest)
            )?,
            None => writeln!(out, "{argument}: no owner was found for this address")?,
        },
        CaseOutcome::NotAnalyzed(cause) if is_fixed(*cause) => {
            let limit = exhaustion_kind_text(*cause);
            writeln!(out, "{argument}: not analyzed ({limit})")?;
        }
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

/// Says of each of the cited `starts` that needs its caller that only a call
/// or a jump gives it.
fn write_called_starts<W: Write>(
    out: &mut W,
    analysis: &mut Analysis<'_, '_>,
    starts: impl IntoIterator<Item = Va>,
) -> Result<(), CaseError> {
    for start in starts {
        if analysis
            .code_index()?
            .start(start)
            .is_some_and(|start| start.needs_its_caller())
        {
            writeln!(
                out,
                "    evidence: only a call or a jump says that a function starts at 0x{:08x}",
                start.0
            )?;
        }
    }
    Ok(())
}

/// The start of the competitor whose flow `gap` speaks of.
fn competitor(gap: Gap) -> Option<Va> {
    match gap {
        Gap::StrongerCovers { other }
        | Gap::WeakCover { other }
        | Gap::ExactCover { other }
        | Gap::Unexplored { other } => Some(other),
        Gap::NotExhaustive { competitor }
        | Gap::UnsettledCompetitor { competitor, .. }
        | Gap::CompetitorNotAnalyzed { competitor, .. } => Some(competitor),
        Gap::Window { .. } | Gap::TableEnd { .. } => None,
    }
}

/// The qualifier of a reading that rests on bytes whose start the image does not state.
const FROM_THE_BYTES: &str =
    " (read from the bytes, since the function start or flow is unverified)";

/// Why the arithmetic of a map is unknown.
fn unknown_text(cause: UnknownArithmetic) -> String {
    match cause {
        UnknownArithmetic::RunsDisagree => {
            "the function start or flow is unverified and the byte windows don't agree".to_owned()
        }
        UnknownArithmetic::NotChecked(quota) => format!(
            "the budget {} ended before it was checked",
            exhaustion_text(quota)
        ),
        UnknownArithmetic::BranchTarget => "other paths reach the cmp".to_owned(),
        UnknownArithmetic::Cut(limit) => format!(
            "the {} split the block of the cmp",
            exhaustion_kind_text(limit)
        ),
    }
}

/// The positions of `slots`, each with that of the first slot of the same
/// target, in ascending order. So the values of a target are together, and the
/// targets are in the order of their first value. Charges [`grouping_work`]
/// whatever the order of the slots, as a map is written once to count what its
/// text costs and once more with no more than that.
fn by_target(slots: &[Slot], budget: &mut Budget) -> Result<Vec<(u64, u32)>, Error> {
    budget.work(grouping_work(slots.len())?)?;
    let mut order = Vec::new();
    budget.allocate(&mut order, slots.len())?;
    order.extend((0u32..).zip(slots).map(|(at, slot)| (slot.target.0, at)));
    counted_sort(&mut order);
    let mut group = None;
    for (key, at) in &mut order {
        let first = match group {
            Some((target, first)) if target == *key => first,
            _ => u64::from(*at),
        };
        group = Some((*key, first));
        *key = first;
    }
    counted_sort(&mut order);
    Ok(order)
}

/// The work of [`by_target`] on `slots` slots, with the most comparisons that its
/// two sorts make.
fn grouping_work(slots: usize) -> Result<u64, Error> {
    let sort = counted_sort_bound(slots)?;
    Ok((2 * slots as u64).saturating_add(sort.saturating_mul(2)))
}

fn write_map<W: Write>(
    out: &mut W,
    analysis: &mut Analysis<'_, '_>,
    budget: &mut Budget,
    map: &CaseMap,
) -> Result<(), CaseError> {
    let last = map.bound - 1;
    let selector = crate::x86::register_name(map.selector);
    let values = match map.region {
        Some(_) => value_runs(&map.slots),
        None => format!("0..{last}"),
    };
    write!(
        out,
        "0x{:08x} case on {selector} ({values}), jump table 0x{:08x}",
        map.site.0, map.table.0
    )?;
    if let Some(index) = map.index_table {
        write!(out, ", byte table 0x{:08x}", index.0)?;
    }
    writeln!(out)?;
    match map.evidence {
        CaseEvidence::Flow { .. } => {}
        CaseEvidence::PartialFlow {
            start,
            weakness,
            limit,
        } => {
            write!(
                out,
                "    evidence: flow is partial ({}",
                weakness_text(weakness)
            )?;
            // The weakness may already be that limit.
            if let Some(limit) = limit.filter(|&limit| weakness.limit() != Some(limit)) {
                write!(out, ", {}", exhaustion_kind_text(limit))?;
            }
            writeln!(out, "), from the flow of 0x{:08x}", start.0)?;
        }
        CaseEvidence::NotExclusive { start, gap } => writeln!(
            out,
            "    evidence: reached from 0x{:08x}, not proven exclusive ({})",
            start.0,
            gap_text(gap)
        )?,
        CaseEvidence::Unanchored { why } => {
            write!(
                out,
                "    evidence: unanchored, read from the bytes before the jump, since "
            )?;
            let nearest = match why {
                FromBytes::Uncovered { nearest } => {
                    write!(out, "no owner was found for it")?;
                    nearest
                }
                FromBytes::Cut { cause, nearest } => {
                    write!(
                        out,
                        "the {} ended before the flow of a function could answer",
                        exhaustion_kind_text(cause)
                    )?;
                    nearest
                }
                FromBytes::NoMap {
                    start,
                    refusal,
                    limit,
                } => {
                    write!(out, "the flow of 0x{:08x} gives no map there", start.0)?;
                    if let Some(reason) = refusal {
                        write!(out, " ({})", refusal_text(reason))?;
                    }
                    if let Some(cause) = limit {
                        write!(out, " ({})", exhaustion_kind_text(cause))?;
                    }
                    None
                }
                FromBytes::Disagree { first, second } => {
                    write!(
                        out,
                        "the flows of 0x{:08x} and 0x{:08x} both hold it",
                        first.0, second.0
                    )?;
                    None
                }
            };
            match nearest {
                Some(nearest) => writeln!(out, " (nearest start 0x{:08x})", nearest.0)?,
                None => writeln!(out)?,
            }
        }
        CaseEvidence::United { gap } => {
            let starts: Vec<String> = map
                .starts
                .iter()
                .map(|of| format!("0x{:08x} ({}..{})", of.start.0, of.low, of.last))
                .collect();
            write!(
                out,
                "    evidence: reached from {}, not proven exclusive",
                starts.join(" and ")
            )?;
            match gap {
                Some(gap) => writeln!(out, " ({})", gap_text(gap))?,
                None => writeln!(out)?,
            }
        }
    }
    let cited = match map.evidence {
        CaseEvidence::Flow { start } | CaseEvidence::PartialFlow { start, .. } => {
            [Some(start), None]
        }
        CaseEvidence::NotExclusive { start, gap } => [Some(start), competitor(gap)],
        CaseEvidence::Unanchored { why } => match why {
            FromBytes::Uncovered { .. } | FromBytes::Cut { .. } => [None, None],
            FromBytes::NoMap { start, .. } => [Some(start), None],
            FromBytes::Disagree { first, second } => [Some(first), Some(second)],
        },
        // No start that needs its caller is one of several.
        CaseEvidence::United { gap } => [gap.and_then(competitor), None],
    };
    write_called_starts(out, analysis, cited.into_iter().flatten())?;
    let owner = match map.evidence {
        CaseEvidence::Flow { start } | CaseEvidence::NotExclusive { start, .. } => Some(start),
        CaseEvidence::PartialFlow { .. }
        | CaseEvidence::Unanchored { .. }
        | CaseEvidence::United { .. } => None,
    };
    // The owner is one of the starts, when the map has them.
    let doubts: Vec<(Va, Unfollowed)> = if map.starts.is_empty() {
        owner.zip(map.unfollowed).into_iter().collect()
    } else {
        let starts = map.starts.iter();
        starts
            .filter_map(|of| Some((of.start, of.unfollowed?)))
            .collect()
    };
    for (start, unfollowed) in doubts {
        writeln!(
            out,
            "    evidence: the flow of 0x{:08x} does not follow {}, which may reach the jump with other values",
            start.0,
            unfollowed_text(unfollowed)
        )?;
    }
    write_ways(out, map, owner)?;
    if map.region.is_some() {
        write!(
            out,
            "    bound from every path into the jump in the flow of "
        )?;
        match owner {
            Some(start) => writeln!(out, "0x{:08x}", start.0)?,
            None => writeln!(out, "each start")?,
        }
    }
    match &map.arithmetic {
        Arithmetic::Mask { mask, checked } => {
            write!(out, "    selector bounded by {mask}, without a default")?;
            if !checked {
                write!(out, "{FROM_THE_BYTES}")?;
            }
            writeln!(out)?;
        }
        Arithmetic::Unknown(cause) => writeln!(
            out,
            "    the arithmetic on the selector before the cmp is unknown, since {}",
            unknown_text(*cause)
        )?,
        Arithmetic::Unconfirmed { cause, read } => {
            write!(
                out,
                "    the arithmetic on the selector before the cmp is unknown, since {} (the flow reads ",
                unknown_text(*cause)
            )?;
            if read.is_empty() {
                writeln!(out, "none)")?;
            } else {
                writeln!(out, "{})", read.join("; "))?;
            }
        }
        Arithmetic::Steps { steps, checked } => {
            if !steps.is_empty() {
                write!(out, "    selector after {}", steps.join("; "))?;
                if !checked {
                    write!(out, "{FROM_THE_BYTES}")?;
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
    let order = by_target(&map.slots, budget)?;
    for group in order.chunk_by(|one, next| one.0 == next.0) {
        let first = &map.slots[group[0].1 as usize];
        let name = target_name(analysis, budget, first.target)?;
        for (at, &(_, slot)) in group.iter().enumerate() {
            let value = map.slots[slot as usize].value;
            write!(out, "{}", if at == 0 { "    " } else { ", " })?;
            match map.label_offset {
                Some(offset) => write!(out, "{} ({value})", (value as i32).wrapping_sub(offset))?,
                None if map.region.is_some() => write!(out, "{}", value as i32)?,
                None => write!(out, "{value}")?,
            }
        }
        write!(out, " -> 0x{:08x}", first.target.0)?;
        if let Some(name) = name {
            write!(out, " {name}")?;
        }
        if first.outside_span {
            write!(out, " (outside the flow span)")?;
        }
        if Some(first.target) == map.default {
            write!(out, " (default)")?;
        }
        writeln!(out)?;
    }
    if let Some(default) = map.default {
        writeln!(out, "    above {last} -> 0x{:08x} (default)", default.0)?;
    }
    if let Some(region) = &map.region
        && !region.exits.is_empty()
    {
        let mut exits: Vec<String> = region
            .exits
            .iter()
            .map(|exit| format!("0x{:08x}", exit.0))
            .collect();
        if region.more_exits {
            exits.push("elsewhere".to_owned());
        }
        writeln!(out, "    other values -> {}", exits.join(" or "))?;
    }
    Ok(())
}

fn names_of(program: ProgramSet) -> String {
    let names: Vec<_> = program.iter().map(Supposition::as_str).collect();
    names.join(", ")
}

/// What the image shows, as the start of a sentence about where it goes in.
fn way_text(way: &WayIn) -> String {
    let at = way.at.0;
    let from = way.from.map_or(0, |from| from.0);
    let mut text = match way.kind {
        WayKind::Named => format!("the image names 0x{at:08x}"),
        WayKind::Loader => format!("the loader calls 0x{at:08x}"),
        WayKind::Pointed => format!("0x{from:08x} holds the address 0x{at:08x}"),
        WayKind::Called => format!("the call at 0x{from:08x} goes to 0x{at:08x}"),
        WayKind::Jumped => format!("the jump at 0x{from:08x} goes to 0x{at:08x}"),
        WayKind::Started => format!("a function starts at 0x{at:08x}"),
    };
    if way.into != way.at {
        text.push_str(&format!(", which runs into 0x{:08x}", way.into.0));
    }
    text
}

/// Writes what the values of `map` suppose of the program, or what is against
/// it. `owner` is the start whose flow gives the map, `None` for several.
fn write_ways<W: Write>(out: &mut W, map: &CaseMap, owner: Option<Va>) -> io::Result<()> {
    // The last byte of each range, as the values of a map have the last one.
    let ranges = |stretch: &[std::ops::Range<Va>]| {
        let ranges: Vec<String> = stretch
            .iter()
            .map(|range| format!("0x{:08x}..0x{:08x}", range.start.0, range.end.0 - 1))
            .collect();
        ranges.join(" or ")
    };
    match &map.ways {
        Ways::Unproven => Ok(()),
        Ways::Supposed {
            stretch,
            program,
            refused,
        } if refused.is_empty() => {
            write!(out, "    no other value comes by the paths of the flow of ")?;
            match owner {
                Some(start) => write!(out, "0x{:08x}", start.0)?,
                None => write!(out, "each start")?,
            }
            writeln!(
                out,
                "; for the program this assumes {} (nothing else goes into {})",
                names_of(*program),
                ranges(stretch)
            )
        }
        Ways::Supposed {
            stretch, refused, ..
        } => writeln!(
            out,
            "    evidence: without {} code may go into {}, between the test and the jump, with other values",
            names_of(*refused),
            ranges(stretch)
        ),
        Ways::Shown(way) => writeln!(
            out,
            "    evidence: {}, between the test and the jump, which may reach the jump with other values",
            way_text(way)
        ),
        Ways::NotSearched { stretch, cause } => {
            write!(
                out,
                "    evidence: the {} ended before the image was searched for other ways into ",
                exhaustion_kind_text(*cause)
            )?;
            if stretch.is_empty() {
                write!(out, "the code between the test and the jump")?;
            } else {
                write!(out, "{}", ranges(stretch))?;
            }
            writeln!(out, ", which may reach the jump with other values")
        }
    }
}

/// The runs of consecutive values of `slots`, signed and in order.
fn value_runs(slots: &[Slot]) -> String {
    slots
        .chunk_by(|first, second| second.value == first.value.wrapping_add(1))
        .map(|run| {
            let value = |slot: &Slot| slot.value as i32;
            format!("{}..{}", value(&run[0]), value(&run[run.len() - 1]))
        })
        .collect::<Vec<_>>()
        .join(", ")
}

/// Export or import name of a target, as the Python reference names a call
/// target.
fn target_name(
    analysis: &mut Analysis<'_, '_>,
    budget: &mut Budget,
    target: Va,
) -> Result<Option<String>, Error> {
    analysis.call_target_text_on(target, budget, |ordinal| Some(format!("ord{ordinal}")))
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

#[cfg(test)]
#[allow(clippy::duplicate_mod)]
#[path = "../tests/support/locate_images.rs"]
mod locate_images;

#[cfg(test)]
mod tests {
    use super::locate_images::{BASE, Pe};
    use super::*;
    use crate::Limits;
    use crate::cfg::CfgLimits;

    #[test]
    fn the_check_of_a_reading_is_bounded_and_charged_to_the_parent_alone() {
        let data = Pe::new().build();
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut decoder = Decoder::new(&view, &mut budget).unwrap();
        let mut cfg = CfgBudget::new(&mut budget, CfgLimits::default());
        // The decodings stay in the section, so a reading near its start has
        // fewer, and no reading has more, however far into the section it is.
        let all = SPAN as u64 - 1;
        for (rva, decodes) in [(0x1003, 3), (0x1100, all), (0x2800, all)] {
            let before = cfg.parent_used_work();
            let at = Va(BASE + rva);
            assert!(resynchronizes(&view, &mut cfg, &mut decoder, at).unwrap());
            assert_eq!(cfg.parent_used_work() - before, decodes * DECODE_WORK);
        }
        assert_eq!(all * DECODE_WORK, CHECK_WORK);
        assert_eq!((cfg.session_work(), cfg.redecode_work()), (0, 0));
    }

    /// The printing work left aside in [`check_one`].
    const PRINTING: u64 = 1000;

    /// A function at 0x1100, exported as `name`, that jumps through a table
    /// on a selector that it adds -0x22 to and compares, or, when `mask` is
    /// set, that it copies and masks. When `open` is set, the first target is a
    /// `jmp edx`, which leaves the flow partial. Returns the image and the RVA
    /// of the jump.
    fn switch(name: &str, mask: bool, open: bool) -> (Vec<u8>, u32) {
        let mut pe = Pe::new();
        pe.export(name, 0x1100);
        // push ebp; mov ebp, esp
        pe.code(0x1100, &[0x55, 0x8b, 0xec]);
        let (site, targets) = if mask {
            // mov eax, ecx; nop; and eax, 3
            pe.code(0x1103, &[0x8b, 0xc1, 0x90, 0x83, 0xe0, 0x03]);
            (0x1109, &[0x1150, 0x1160, 0x1150, 0x1160][..])
        } else {
            // movzx eax, byte [ebp+8]; add eax, -0x22; cmp eax, 2; ja 0x1170
            pe.code(
                0x1103,
                &[
                    0x0f, 0xb6, 0x45, 0x08, 0x83, 0xc0, 0xde, 0x83, 0xf8, 0x02, 0x77, 0x61,
                ],
            );
            (0x110f, &[0x1150, 0x1160, 0x1150][..])
        };
        pe.code(site, &[0xff, 0x24, 0x85]);
        pe.pointer(site + 3, 0x1140);
        for (k, &target) in targets.iter().enumerate() {
            pe.pointer(0x1140 + 4 * k as u32, target);
        }
        for target in [0x1150, 0x1160, 0x1170] {
            pe.code(target, &[0x5d, 0xc3]);
        }
        if open {
            pe.code(0x1150, &[0xff, 0xe2]);
        }
        (pe.build(), site)
    }

    /// What a site costs each time that it is asked again, besides the order of
    /// the sites, to the unit, so that nothing of it is read or kept without its
    /// charge.
    #[cfg(target_pointer_width = "64")]
    #[test]
    fn a_repeated_site_pays_for_its_place() {
        let (data, site) = switch("Dispatch", false, false);
        let used = |copies: usize| {
            let mut budget = Budget::default();
            let view = PeView::parse(&data, &mut budget).unwrap();
            let mut analysis = Analysis::new(&view, &mut budget);
            let at = Va(BASE + u64::from(site));
            let report = case_maps(&mut analysis, &vec![at; copies]).unwrap();
            assert_eq!((report.outcomes().len(), report.answers.len()), (copies, 1));
            let mut sorted = Budget::default();
            sorted.sort(copies).unwrap();
            let used = analysis.budget().used();
            (used.work - sorted.used().work, used.memory_bytes)
        };
        let [few, many] = [1_000, 3_000].map(used);
        assert_eq!([many.0 - few.0, many.1 - few.1], [31 * 2_000, 132 * 2_000]);
    }

    /// The second examination charges a site each time that it was asked, twice
    /// for the list that [`Analysis::reclaim`] asks through and twice for the
    /// new answers of [`answer_again`], beside its sorts.
    #[test]
    fn a_repeated_site_pays_for_its_second_examination() {
        let mut pe = Pe::new();
        let jump = called_switch(&mut pe, 0x1100);
        let data = pe.build();
        let used = |copies: usize| {
            let mut budget = Budget::default();
            let view = PeView::parse(&data, &mut budget).unwrap();
            let mut analysis = Analysis::new(&view, &mut budget);
            let at = Va(BASE + u64::from(jump));
            let report = case_maps(&mut analysis, &vec![at; copies]).unwrap();
            assert!(matches!(
                report.outcomes().next(),
                Some(CaseOutcome::Map(_))
            ));
            let mut sorted = Budget::default();
            sorted.sort(copies).unwrap();
            // The sorts of one entry for each time that the site was asked.
            analysis.budget().used().work - 6 * sorted.used().work
        };
        assert_eq!(used(3_000) - used(1_000), 77 * 2_000);
    }

    /// The check of the map of [`switch`], with `work` units of parent work
    /// left, given the work of the lookup of a start, and `memory` bytes of
    /// parent memory left. Returns the map, what the check returns, the work
    /// that it charged and the lookup.
    fn check_one(
        case: (&str, bool, bool),
        work: impl Fn(u64) -> u64,
        memory: u64,
    ) -> (CaseMap, Option<(u64, Exhaustion)>, u64, u64) {
        let (mut maps, unchecked, charged, lookup) = check_many(case, 1, work, memory);
        (maps.remove(0), unchecked, charged, lookup)
    }

    /// The same, for `times` readings of that map.
    fn check_many(
        (name, mask, open): (&str, bool, bool),
        times: usize,
        work: impl Fn(u64) -> u64,
        memory: u64,
    ) -> (Vec<CaseMap>, Option<(u64, Exhaustion)>, u64, u64) {
        let (data, site) = switch(name, mask, open);
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        let at = Va(BASE + u64::from(site));
        let report = case_maps(&mut analysis, &[at]).unwrap();
        let mut distinct = vec![report.answers[0].clone(); times];
        let pending: Vec<_> = (0..times)
            .map(|position| (Va(BASE + 0x1100), Hold::Exact, position))
            .collect();
        let (unchecked, charged, lookup) = analysis
            .with_flows(|flows, _, cfg| {
                let lookup = u64::from((flows.index.starts().len().max(1) as u64).ilog2() + 1);
                let parent = cfg.parent_mut();
                parent.work(parent.remaining_work() - work(lookup)).unwrap();
                let spare = parent.remaining_memory().saturating_sub(memory);
                parent.reserve(spare).unwrap();
                let before = cfg.parent_used_work();
                let unchecked =
                    check_readings(flows, cfg, &pending, &mut distinct, PRINTING).unwrap();
                (unchecked, cfg.parent_used_work() - before, lookup)
            })
            .unwrap();
        let maps = distinct.into_iter().map(|outcome| match outcome {
            Some(CaseOutcome::Map(map)) => map,
            outcome => panic!("no map: {outcome:?}"),
        });
        (maps.collect(), unchecked, charged, lookup)
    }

    fn checked(map: &CaseMap) -> bool {
        matches!(
            map.arithmetic,
            Arithmetic::Steps { checked: true, .. } | Arithmetic::Mask { checked: true, .. }
        )
    }

    const WORK: Exhaustion = Exhaustion::Cfg(CfgResource::ParentWork);
    const NAME: &str = "@Unit@Dispatch$qqrv";

    /// When the text of the maps does not fit, there is nothing to keep for it,
    /// and no reading of a map is checked.
    #[test]
    fn a_text_that_does_not_fit_leaves_every_reading_unchecked() {
        let (data, site) = switch("Dispatch", false, false);
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        let at = Va(BASE + u64::from(site));
        let cause = Exhaustion::Cfg(CfgResource::ParentWork);
        let (report, paid) = answers(&mut analysis, &[at], &mut |_, _, _, _| Err(cause)).unwrap();
        assert!(paid.is_none());
        assert_eq!(report.unchecked, 1);
    }

    #[test]
    fn the_search_of_a_stated_start_is_charged() {
        let (map, unchecked, charged, lookup) =
            check_one((NAME, false, false), |_| 100_000, u64::MAX);
        assert!(lookup > 0 && checked(&map));
        assert_eq!((unchecked, charged), (None, lookup));
    }

    #[test]
    fn no_search_is_paid_out_of_the_work_of_printing() {
        let short = |lookup| PRINTING + lookup - 1;
        let (map, unchecked, charged, _) = check_one((NAME, false, false), short, u64::MAX);
        let cause = UnknownArithmetic::NotChecked(WORK);
        assert!(
            matches!(map.arithmetic, Arithmetic::Unconfirmed { cause: c, .. } if c == cause),
            "{:?}",
            map.arithmetic
        );
        assert_eq!((unchecked, charged), (Some((1, WORK)), 0));
        let enough = |lookup| PRINTING + lookup;
        let (map, unchecked, charged, lookup) = check_one((NAME, false, false), enough, u64::MAX);
        assert!(checked(&map));
        assert_eq!((unchecked, charged), (None, lookup));
        // The mask of a start that the image states takes the qualifier only
        // when the lookup cannot be paid.
        let (map, unchecked, ..) = check_one((NAME, true, false), short, u64::MAX);
        assert!(!checked(&map));
        assert_eq!(unchecked, Some((1, WORK)));
        let (map, unchecked, ..) = check_one((NAME, true, false), enough, u64::MAX);
        assert!(checked(&map));
        assert_eq!(unchecked, None);
        // The mask of another start, and that of a partial flow, take it
        // whatever the budget.
        let (map, unchecked, ..) = check_one(("Dispatch", true, false), |_| 100_000, u64::MAX);
        assert!(!checked(&map));
        assert_eq!(unchecked, None);
        let (map, unchecked, ..) = check_one((NAME, true, true), short, u64::MAX);
        assert!(matches!(map.evidence, CaseEvidence::PartialFlow { .. }));
        assert!(!checked(&map));
        assert_eq!(unchecked, None);
    }

    #[test]
    fn a_decoder_that_memory_cannot_hold_leaves_the_reading_unchecked() {
        let memory = Decoder::factory_bytes() as u64 - 1;
        let (map, unchecked, ..) = check_one(("Dispatch", false, false), |_| 100_000, memory);
        let quota = Exhaustion::Cfg(CfgResource::ParentMemory);
        let cause = UnknownArithmetic::NotChecked(quota);
        assert!(
            matches!(map.arithmetic, Arithmetic::Unconfirmed { cause: c, .. } if c == cause),
            "{:?}",
            map.arithmetic
        );
        assert_eq!((unchecked, map.label_offset), (Some((1, quota)), None));
        assert_eq!(
            unknown_text(cause),
            "the budget ParentMemory ended before it was checked"
        );
        let (map, unchecked, ..) = check_one(("Dispatch", false, false), |_| 100_000, memory + 1);
        assert!(!checked(&map));
        assert_eq!(unchecked, None);
    }

    /// The report has one quota for all of them. Work that is short counts
    /// before a decoder that memory cannot hold.
    #[test]
    fn the_quota_of_the_first_unchecked_reading_is_the_one_told() {
        let memory = Decoder::factory_bytes() as u64 - 1;
        let case = ("Dispatch", false, false);
        // Enough for the first reading and not for the second.
        let one = |lookup| PRINTING + lookup + CHECK_WORK;
        let (maps, unchecked, ..) = check_many(case, 2, one, memory);
        let causes = maps.iter().map(|map| match map.arithmetic {
            Arithmetic::Unconfirmed { cause, .. } => cause,
            _ => panic!("{:?}", map.arithmetic),
        });
        let short = Exhaustion::Cfg(CfgResource::ParentMemory);
        let each = [short, WORK].map(UnknownArithmetic::NotChecked);
        assert_eq!(causes.collect::<Vec<_>>(), each);
        assert_eq!(unchecked, Some((2, short)));
        let none = |lookup| PRINTING + lookup + CHECK_WORK - 1;
        let (_, unchecked, ..) = check_many(case, 1, none, memory);
        assert_eq!(unchecked, Some((1, WORK)));
    }

    /// The line of a map that stays says which flows give none, and of each
    /// start that only a call gives.
    #[test]
    fn a_kept_map_prints_the_flows_that_give_none() {
        let mut pe = Pe::new();
        let caller = 0x1400;
        let mut body = vec![0x55, 0x8b, 0xec];
        for start in [0x1204, 0x1304] {
            // Text, then push ebp; mov ebp, esp; pop ebp; ret.
            pe.code(start - 4, b"\x03ABC")
                .code(start, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
            let next = caller + body.len() as u32 + 5;
            body.push(0xe8);
            body.extend_from_slice(&start.wrapping_sub(next).to_le_bytes());
        }
        body.extend_from_slice(&[0x5d, 0xc3]);
        pe.code(caller, &body);
        pe.export("@Unit@Caller$qqrv", caller);
        let data = pe.build();
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        let (first, second) = (Va(0x40_1204), Va(0x40_1304));
        let called = |start: Va| {
            format!(
                "    evidence: only a call or a jump says that a function starts at 0x{:08x}\n",
                start.0
            )
        };
        let since = "    evidence: unanchored, read from the bytes before the jump, since ";
        for (why, lines) in [
            (
                FromBytes::Disagree { first, second },
                format!(
                    "{since}the flows of 0x00401204 and 0x00401304 both hold it\n{}{}",
                    called(first),
                    called(second)
                ),
            ),
            (
                FromBytes::NoMap {
                    start: second,
                    refusal: None,
                    limit: None,
                },
                format!(
                    "{since}the flow of 0x00401304 gives no map there\n{}",
                    called(second)
                ),
            ),
        ] {
            let outcome = CaseOutcome::Map(CaseMap {
                site: Va(0x40_100f),
                selector: Register::EAX,
                bound: 1,
                default: None,
                table: Va(0x40_1040),
                index_table: None,
                chain: Va(0x40_1000),
                arithmetic: Arithmetic::Steps {
                    steps: Vec::new(),
                    checked: true,
                },
                label_offset: None,
                slots: Vec::new(),
                evidence: CaseEvidence::Unanchored { why },
                starts: Vec::new(),
                ways: Ways::Unproven,
                place: ways::Place::default(),
                region: None,
                unfollowed: None,
            });
            let mut out = Vec::new();
            let mut text = Budget::default();
            write_outcome(&mut out, &mut analysis, &mut text, "site", &outcome).unwrap();
            let out = String::from_utf8(out).unwrap();
            assert!(out.ends_with(&lines), "{out}");
        }
    }

    #[test]
    fn a_kept_map_names_the_flows_of_the_answer_that_gives_none() {
        let (start, first, second) = (Va(0x40_1000), Va(0x40_1100), Va(0x40_1200));
        let reason = UnresolvedReason::JumpTableAmbiguousBound;
        let refused = CaseOutcome::Refused {
            reason,
            start,
            weakness: None,
        };
        let inside = CaseOutcome::Inside {
            start,
            at: first,
            data: false,
        };
        let no_map = |refusal| {
            Some(FromBytes::NoMap {
                start,
                refusal,
                limit: None,
            })
        };
        assert_eq!(without_map(&refused), no_map(Some(reason)));
        let cut_short = CaseOutcome::Refused {
            reason,
            start,
            weakness: Some(Weakness::Greedy),
        };
        assert_eq!(
            without_map(&cut_short),
            Some(FromBytes::NoMap {
                start,
                refusal: Some(reason),
                limit: Some(Exhaustion::Cfg(CfgResource::FlowWork)),
            })
        );
        assert_eq!(without_map(&CaseOutcome::NotHeld { start }), no_map(None));
        assert_eq!(without_map(&inside), no_map(None));
        let two = Some(FromBytes::Disagree { first, second });
        for answer in [
            CaseOutcome::OwnersDisagree { first, second },
            CaseOutcome::SitesDisagree { first, second },
        ] {
            assert_eq!(without_map(&answer), two);
        }
        let nearest = None;
        assert_eq!(without_map(&CaseOutcome::NotRecovered { nearest }), None);
        assert_eq!(without_map(&CaseOutcome::NoBound), None);
    }

    /// A function at `start` that only a call tells of, with a switch whose
    /// bound is out of the reach of the bytes before the jump. So only the
    /// second examination gives a map. Returns the jump.
    fn called_switch(pe: &mut Pe, start: u32) -> u32 {
        pe.code(start - 11, b"\x0aABCDEFGHIJ");
        pe.code(start + 0x80, &[0xe8, 0x7b, 0xff, 0xff, 0xff, 0xc3]);
        pe.code(start, &[0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08]);
        // cmp eax, 2; ja default; 70 bytes of nop; jmp through the table.
        pe.code(start + 6, &[0x83, 0xf8, 0x02, 0x77, 0x65]);
        pe.code(start + 11, &[0x0f, 0x1f, 0x80, 0, 0, 0, 0].repeat(10));
        let jump = start + 81;
        pe.code(jump, &[0xff, 0x24, 0x85]);
        pe.pointer(jump + 3, start + 0x90);
        for (entry, target) in (0..).zip([start + 0xa0, start + 0xb0, start + 0xa0]) {
            pe.pointer(start + 0x90 + 4 * entry, target);
        }
        for target in [start + 0xa0, start + 0xb0, start + 0x70] {
            pe.code(target, &[0x5d, 0xc3]);
        }
        jump
    }

    /// Text that no longer fits when it is printed is charged as far as it was
    /// written.
    #[test]
    fn text_that_does_not_fit_when_printed_is_charged() {
        const COPIES: usize = 1000;
        let mut pe = Pe::new();
        let jump = exported_switch(&mut pe, 0x1100);
        let data = pe.build();
        let va = Va(BASE + u64::from(jump));
        let sites = vec![(format!("{:x}", va.0), va); COPIES];
        let run = |work: u64| {
            let mut budget = Budget::new(crate::Limits {
                work,
                ..Budget::default().limits()
            });
            let view = PeView::parse(&data, &mut budget).unwrap();
            let mut analysis = Analysis::new(&view, &mut budget);
            let failed = run_case(&mut std::io::sink(), &mut analysis, &sites).is_err();
            (failed, analysis.budget().used().work)
        };
        let (failed, all) = run(Budget::default().limits().work);
        assert!(!failed);
        // The largest limit, in steps, under which the printing fails.
        let (limit, used) = (1..all / 50)
            .map(|step| all - 50 * step)
            .find_map(|limit| {
                let (failed, used) = run(limit);
                failed.then_some((limit, used))
            })
            .expect("a limit that the text does not fit");
        // Less than a copy of the map was left when it ended, of the thousand
        // that the printing had to write.
        assert!(limit - used < 100, "{used} of {limit}");
    }

    /// A new answer of a site asked many times is written at most twice to be
    /// paid, whether or not all its copies fit, and every copy that is written
    /// is charged.
    #[test]
    fn a_repeated_site_is_written_at_most_twice_to_be_paid() {
        const COPY: u64 = 10_000;
        const COPIES: usize = 1000;
        const SITES: usize = 4;
        let mut pe = Pe::new();
        let jumps: Vec<u32> = (0..SITES as u32)
            .map(|site| called_switch(&mut pe, 0x1400 + 0x400 * site))
            .collect();
        let data = pe.build();
        let sites: Vec<Va> = jumps
            .iter()
            .flat_map(|&jump| std::iter::repeat_n(Va(BASE + u64::from(jump)), COPIES))
            .collect();
        // Only the text of a map costs, so only the second answers do.
        let run = |work: u64| {
            let mut budget = Budget::new(crate::Limits {
                work,
                ..Budget::default().limits()
            });
            let view = PeView::parse(&data, &mut budget).unwrap();
            let mut analysis = Analysis::new(&view, &mut budget);
            let mut written = 0;
            let (report, paid) = answers(&mut analysis, &sites, &mut |_, _, outcome, budget| {
                if matches!(outcome, CaseOutcome::Map(_)) {
                    budget
                        .work(COPY)
                        .map_err(|_| Exhaustion::Cfg(CfgResource::ParentWork))?;
                    written += 1;
                }
                Ok(())
            })
            .unwrap();
            let used = analysis.budget().used().work;
            (
                written,
                report.not_analyzed,
                paid.map(|paid| paid.work),
                used,
            )
        };
        let all = COPY * (COPIES * SITES) as u64;
        let (written, short, paid, used) = run(Budget::default().limits().work);
        assert_eq!((written, short, paid), (2 * SITES, 0, Some(all)));
        let rest = used - all;
        // Room for half of the copies of the last site, then for one site alone.
        for (missing, not_analyzed) in [
            (COPY * COPIES as u64 / 2, 1),
            (5 * COPY * COPIES as u64 / 2, 3),
        ] {
            let (written, short, paid, used) = run(used - missing);
            assert_eq!(short, not_analyzed, "{missing}");
            assert_eq!(written, 2 * SITES, "{missing}");
            assert!(paid.unwrap() <= all - COPY * COPIES as u64, "{missing}");
            assert!(COPY * written as u64 <= used - rest, "{missing}");
        }
    }

    /// A switch in an exported function, one of whose targets is exported
    /// too, so that its text names it. Returns the jump.
    fn exported_switch(pe: &mut Pe, start: u32) -> u32 {
        pe.export("Dispatch", start);
        pe.export("Target", start + 0x60);
        // push ebp; mov ebp, esp; mov eax, [ebp+8]; cmp eax, 2; ja; jmp table.
        pe.code(start, &[0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08]);
        pe.code(start + 6, &[0x83, 0xf8, 0x02, 0x77, 0x65, 0xff, 0x24, 0x85]);
        pe.pointer(start + 14, start + 0x40);
        for (entry, target) in (0..).zip([start + 0x50, start + 0x60, start + 0x50]) {
            pe.pointer(start + 0x40 + 4 * entry, target);
        }
        for target in [start + 0x50, start + 0x60, start + 0x70] {
            pe.code(target, &[0x5d, 0xc3]);
        }
        start + 11
    }

    fn map_text(
        analysis: &mut Analysis<'_, '_>,
        budget: &mut Budget,
        map: &CaseOutcome,
    ) -> Result<(), Exhaustion> {
        write_outcome(&mut std::io::sink(), analysis, budget, "site", map)
            .map_err(|_| Exhaustion::Cfg(CfgResource::ParentWork))
    }

    /// The copies of a site are charged as if each one were written, so what
    /// is built once for the text is built by the first of them.
    #[test]
    fn the_copies_of_a_site_are_charged_as_if_each_were_written() {
        let mut second = Pe::new();
        let called = called_switch(&mut second, 0x1400);
        let mut first = Pe::new();
        let exported = exported_switch(&mut first, 0x1100);
        for (pe, jump) in [(second, called), (first, exported)] {
            let data = pe.build();
            let va = Va(BASE + u64::from(jump));
            for copies in [1, 2, 3, 50] {
                let run = |by_copies: bool| {
                    let mut budget = Budget::default();
                    let view = PeView::parse(&data, &mut budget).unwrap();
                    let mut analysis = Analysis::new(&view, &mut budget);
                    let mut map = None;
                    answers(&mut analysis, &[va], &mut |_, _, outcome, _| {
                        map = Some(outcome.clone());
                        Ok(())
                    })
                    .unwrap();
                    let map = map.expect("an answer");
                    assert!(matches!(map, CaseOutcome::Map(_)), "{map:?}");
                    let before = analysis.budget().used();
                    let cost = if by_copies {
                        pay_copies(&mut analysis, copies, |analysis, budget| {
                            map_text(analysis, budget, &map)
                        })
                        .unwrap()
                    } else {
                        let mut all = analysis.budget().trial();
                        for _ in 0..copies {
                            map_text(&mut analysis, &mut all, &map).unwrap();
                        }
                        analysis.budget().charge_trial(&all).unwrap();
                        all.used()
                    };
                    assert!(cost.work > 0);
                    let after = analysis.budget().used();
                    (
                        cost,
                        after.work - before.work,
                        after.memory_bytes - before.memory_bytes,
                    )
                };
                assert_eq!(run(true), run(false), "{copies}");
            }
        }
    }

    /// A quota that keeps a site from being answered again leaves a map and
    /// counts it, turns an answer that found no map into not analyzed and
    /// leaves what the bytes say.
    #[test]
    fn a_cut_keeps_what_a_flow_could_not_change() {
        let map = CaseOutcome::Map(CaseMap {
            site: Va(0x40_100f),
            selector: Register::EAX,
            bound: 3,
            default: None,
            table: Va(0x40_1040),
            index_table: None,
            chain: Va(0x40_1000),
            arithmetic: Arithmetic::Steps {
                steps: Vec::new(),
                checked: false,
            },
            label_offset: None,
            slots: Vec::new(),
            evidence: CaseEvidence::Unanchored {
                why: FromBytes::Uncovered { nearest: None },
            },
            unfollowed: None,
            region: None,
            starts: Vec::new(),
            ways: Ways::Unproven,
            place: ways::Place::default(),
        });
        let cause = Exhaustion::Cfg(CfgResource::SessionWork);
        let mut unchecked = None;
        let mut outcome = Some(map.clone());
        cut(&mut outcome, cause, &mut unchecked);
        cut(&mut outcome, Exhaustion::BatchFlows, &mut unchecked);
        // The evidence keeps the first quota.
        let mut kept = map;
        if let CaseOutcome::Map(map) = &mut kept {
            let why = FromBytes::Cut {
                cause,
                nearest: None,
            };
            map.evidence = CaseEvidence::Unanchored { why };
        }
        assert_eq!((&outcome, unchecked), (&Some(kept), Some((2, cause))));

        let nearest = None;
        let (start, first, second) = (Va(0x40_1000), Va(0x40_1000), Va(0x40_1100));
        for denial in [
            CaseOutcome::NotRecovered { nearest },
            CaseOutcome::NoBound,
            CaseOutcome::Refused {
                reason: UnresolvedReason::JumpTableAmbiguousBound,
                start,
                weakness: None,
            },
            CaseOutcome::NotHeld { start },
            CaseOutcome::OwnersDisagree { first, second },
        ] {
            let mut outcome = Some(denial);
            cut(&mut outcome, cause, &mut unchecked);
            assert_eq!(outcome, Some(CaseOutcome::NotAnalyzed(cause)));
        }
        for fact in [
            CaseOutcome::NoJump,
            CaseOutcome::NotThroughTable {
                jump: "jmp eax".to_owned(),
            },
            CaseOutcome::Inside {
                start,
                at: first,
                data: false,
            },
            CaseOutcome::SitesDisagree { first, second },
        ] {
            let mut outcome = Some(fact.clone());
            cut(&mut outcome, cause, &mut unchecked);
            assert_eq!(outcome, Some(fact));
        }
        assert_eq!(unchecked, Some((2, cause)));
    }

    /// Grouping the slots of a map pays for at least the comparisons that it
    /// makes, the same whatever their order, and gives the groups that a search
    /// of each slot among the earlier ones gives.
    #[test]
    fn grouping_the_slots_pays_for_what_it_compares() {
        let mut state = 7u32;
        for count in [0usize, 1, 2, 31, 32, 33, 1_024, 4_096] {
            for kinds in [1, 2, 40, u32::MAX] {
                let slots: Vec<Slot> = (0..count as u32)
                    .map(|value| {
                        state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
                        Slot {
                            value,
                            entry: value,
                            target: Va(u64::from((state >> 8) % kinds)),
                            outside_span: false,
                        }
                    })
                    .collect();
                let most = grouping_work(count).unwrap();
                let mut budget = Budget::new(Limits {
                    work: most,
                    ..Limits::default()
                });
                crate::LOOKED.set(0);
                let order = by_target(&slots, &mut budget).unwrap();
                let compared = crate::LOOKED.get();
                let paid = budget.used().work;
                assert!(compared <= paid, "{count} {compared} {paid}");
                assert_eq!(paid, most, "{count}");
                let mut groups: Vec<(Va, Vec<u32>)> = Vec::new();
                for slot in &slots {
                    match groups.iter_mut().find(|(target, _)| *target == slot.target) {
                        Some((_, values)) => values.push(slot.value),
                        None => groups.push((slot.target, vec![slot.value])),
                    }
                }
                let found: Vec<(Va, Vec<u32>)> = order
                    .chunk_by(|one, next| one.0 == next.0)
                    .map(|group| {
                        let values = group.iter().map(|&(_, slot)| slot).collect();
                        (slots[group[0].1 as usize].target, values)
                    })
                    .collect();
                assert_eq!(found, groups);
            }
        }
    }

    /// The two copies that are written are charged as far as they go, and the
    /// ones beyond them at the price of the second, at once when they all fit
    /// and not at all when they do not, by the quota that they would exhaust
    /// first.
    #[test]
    fn copies_are_charged_as_written_and_beyond_as_they_fit() {
        let data = Pe::new().build();
        // What `copies` of 16 units and `bytes` are refused by, and what they
        // charge, with `left` bytes of memory when it is given. The first copy
        // costs `first` times as much as each of the others.
        let run = |copies: usize, bytes: u64, first: u64, left: Option<u64>| {
            let mut budget = Budget::default();
            let view = PeView::parse(&data, &mut budget).unwrap();
            let mut analysis = Analysis::new(&view, &mut budget);
            if let Some(left) = left {
                let budget = analysis.budget();
                budget.reserve(budget.remaining_memory() - left).unwrap();
            }
            let before = analysis.budget().used();
            let mut times = first;
            let paid = pay_copies(&mut analysis, copies, |_, budget| {
                let times = std::mem::replace(&mut times, 1);
                budget
                    .work(16 * times)
                    .and_then(|()| budget.reserve(bytes * times))
                    .map_err(|error| parent_exhaustion(&error).unwrap())
            });
            let after = analysis.budget().used();
            (
                paid.err(),
                after.work - before.work,
                after.memory_bytes - before.memory_bytes,
            )
        };
        assert_eq!(run(10, 32, 1, None), (None, 160, 320));
        assert_eq!(run(10, 32, 3, None), (None, 192, 384));
        // The memory ends long before the work, and only the two copies that
        // were written are charged.
        let memory = Exhaustion::Cfg(CfgResource::ParentMemory);
        assert_eq!(run(10, 32, 1, Some(80)), (Some(memory), 32, 64));
        // The second copy ends at its memory, and what was written until then
        // is charged.
        assert_eq!(run(10, 32, 1, Some(48)), (Some(memory), 32, 32));
        // The product of the other copies by the price of one is 2^64, which
        // no list of sites is long enough to ask for.
        #[cfg(target_pointer_width = "64")]
        {
            let work = Exhaustion::Cfg(CfgResource::ParentWork);
            assert_eq!(run((1 << 60) + 2, 0, 1, None), (Some(work), 32, 0));
        }
    }
}
