//! Effect of a call with the source of each field, and the [`CallEffects`] of the dataflow.
//!
//! Sources. A row of the RTL table that applies (`rtl_table`), the body of a local callee with an
//! exact flow (`body`), the decorated name of the callee (`signature`) and the register
//! convention alone. The default destroys EAX, ECX and EDX, gives the result
//! in EAX, keeps EBX, ESI, EDI and EBP only under the convention, leaves the stack unknown and
//! says the call may not return, as `ConservativeEffects` does.
//!
//! Per field. Two names at one address give the join of their stacks, and two proofs that
//! disagree leave the field unknown and count a conflict, the least upper bound `Fields::join`
//! computes for whole effects. A proof by the body or a measurement of the table is never set
//! aside for the name or the convention:
//!
//! - stack. The body, then the table, then an exact count of the name. Normal returns of the
//!   body that disagree, or the body and the table disagreeing, give an unknown stack. A `ret`
//!   of the body also contradicts the table or the name when the body has tails and proves no
//!   count. A name that does not admit the count of the body or the table, exact or as a range,
//!   is overruled and the conflict is counted. A count of the body rests on where its returns
//!   leave ESP (`body::ReturnStack`). It carries nothing when that is proven,
//!   `AbiBodyUnderAbi` when it is proven under the convention for the calls of the body, and
//!   `AbiAssumed` when only those calls leave it in doubt. The table comes before these last
//!   two. A body that moves ESP by an amount that is not known gives no count and sets the name
//!   aside, which only tells the arguments, but not the table, which has the bytes of the
//!   routine. One that leaves ESP at another place contradicts both, which is counted
//!   (`Conflicts::BODY_STACK`). A count from the table carries `RtlMeasured`, from
//!   the name `AbiAssumed`.
//! - flow. `NoReturn` only from the body (`body::BodyFacts::no_return`). Nothing here proves
//!   that a call returns, so `Returns` is never given.
//! - registers. EBX, ESI, EDI or EBP that the body or the table shows written while the routine
//!   cannot give its entry value back (`body::BodyFacts::unrestored`) is destroyed. Otherwise a
//!   table row that measured it kept gives `Preservation::Measured`, unless the body and the
//!   row disagree on the stack or the returns of the body disagree, which shows the flow in the
//!   image is not the measured one. The row comes first, as the table does for the stack.
//!   Then a register the body proves kept with no hypothesis
//!   (`body::BodyFacts::kept`) gives `Preservation::BodyProven`, and one it proves kept under
//!   the convention for its calls (`kept_under_abi`) gives `Preservation::BodyProvenUnderAbi`.
//!   The rest is `Assumed`. [`EffectStats`] counts the registers a row measured kept that the
//!   body also proves kept, those it does not prove, and those where the two disagree.
//! - frame. A body that shows the routine reading the EBP it receives
//!   (`body::BodyFacts::caller_frame`) works in the frame of its caller. Any other routine is
//!   taken not to, under the convention.
//! - result. Always EAX. No source states that a routine has no result.
//!
//! A local target that returns with an exception frame that it links (`linked_frame`) has
//! `links_frame`, and the value queries refuse a function that calls it. A body that calls such
//! a routine proves nothing, so the flow of each local callee of a body read is asked of the
//! flow cache too, unless it is known already or a reading of its instructions shows that it
//! returns with no frame linked (`linked_frame`). What a flow that a quota cut says of a link
//! is not kept, and a cut flow that may return linked refuses the body with that quota.
//!
//! The work of a callee (its flow, the reading of its body, its name, the bytes of a table row)
//! is done by [`EffectCache::prepare`] under a budget, once per target, before the dataflow
//! asks [`CallEffects::effect`], which takes no budget. A body that the analysis of the callee
//! itself already read ([`EffectCache::keep_body`]) is not read again. A refusal is classed by
//! how its quota counts ([`crate::cfg::QuotaKind`]). The first cumulative quota that refuses a
//! charge of `prepare` (the work of the session or of the parent, the re-decode work, the memory
//! of the parent) ends it, and every target not yet prepared then keeps the default with that
//! quota as its cause. A quota of one flow, or of the live memory, refuses the body of that
//! target only (`BodyRefusal::Exhausted` with the quota). Any effect that a quota refused has
//! the default fields and summary ([`CallEffect::summary`]), whatever its name and the table say,
//! which stay in `name`, `table` and `conflicts` as what they said. Its entry stays, so it is not prepared again and gives the
//! same quota to every later call, and the targets after it are still prepared. Effects already
//! prepared stay as they are. An exhausted quota is never read as a fact or as an absence.
//!
//! Handlers. The dataflow gives the handlers of an exception frame, of any kind, the frame
//! pointer that the frame saved (`EbpHandler`) when the routine of its stub has evidence. A
//! routine that an export or an import names has it by the name. One that the flow knows by its
//! first bytes has it only when [`EffectCache::prepare_handlers`] finds the measured bytes up
//! to where it gives control to the handler (`handlers`).
//!
//! Image. A `CallRef` does not name its image, and an entry is found by the RVA of its target.
//! So the cache keeps to the image of its first preparation and gives its effects to the
//! dataflow only through [`EffectCache::analyse`], which refuses a flow of another image before
//! any call is read. The cache does not implement [`CallEffects`] itself, and
//! [`EffectCache::effect_of`] takes the flow of the call with it.

use std::collections::BTreeMap;

use super::body::{
    BodyFacts, BodyRefusal, ReturnStack, SAVED, StackWrites, left_before_jumps, read_calling,
    read_work,
};
use super::constructor::ConstructorFrame;
use super::handlers::gives_frame_pointer;
use super::linked_frame::{
    Walk, cut_before_jumps, cut_by_quota, is_code, may_link, returns_linked, section_of,
};
use super::managed::managed;
use super::rtl_table::{self, RtlRow, VersionEvidence, saved_bits};
use super::signature::constructed_class;
use super::{SelfKind, SigCompleteness, StackKnowledge, Stop, settle_self, signature};
use crate::cfg::{
    CallKind, CallRef, CfgBudget, CfgError, CfgResource, CfgStop, ExceptionFrame,
    FRAME_STUB_BY_NAME, FRAME_STUB_BY_SIGNATURE, Flow, FlowCache, FlowOptions, FrameKind,
    UnresolvedReason, WorkKind, search_work,
};
use crate::code_index::CodeIndex;
use crate::dataflow::frame::cleanup::Managed;
use crate::dataflow::{
    self, CallEffects, CallFlow, CallSummary, ClassTables, ConservativeEffects, DataflowOptions,
    DataflowResult, DegradeCause, EAX, EBP, EBX, EDI, ESI, ESP, GivesBack, Hypothesis,
    HypothesisSet, Left, MayLeave, MayWrite, Preservation, Solution, StackDelta, Writes,
    given_at_returns,
};
use crate::locate::Exhaustion;
use crate::symbols::{ExportTable, ImportTable, ImportTarget};
use crate::x86::GprMask;
use crate::{Budget, ExportKind, ImageId, PeView, Rva, Va};

/// Where a field of an effect comes from.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EffectEvidence {
    /// A row of the RTL table, measured in a binary (`measured`) or from an independent source
    /// (`independent`).
    RtlTable { measured: bool, independent: bool },
    /// The body of the callee in the image.
    BodyProven,
    /// The body of the callee, under the convention for the calls that it makes. Only the
    /// stack has it, since a register states it in its [`Preservation`].
    BodyUnderAbi,
    /// The decorated name of the callee.
    DecoratedName(SigCompleteness),
    /// Only the register convention.
    AbiAssumed,
    /// No source, the conservative default.
    Unknown,
}

const TABLE: EffectEvidence = EffectEvidence::RtlTable {
    measured: true,
    independent: false,
};

/// A value with its source.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Sourced<T> {
    pub value: T,
    pub source: EffectEvidence,
}

impl<T> Sourced<T> {
    const fn new(value: T, source: EffectEvidence) -> Self {
        Self { value, source }
    }
}

/// The effect of a call on the registers, the stack and the flow, field by field.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Fields {
    /// EAX, ECX and EDX always, plus the callee-saved registers shown destroyed.
    pub clobbers: Sourced<GprMask>,
    pub result: Sourced<GprMask>,
    /// EBX, ESI, EDI and EBP, in that order. `None` when the register is destroyed.
    pub preserved: [Sourced<Option<Preservation>>; 4],
    pub stack: Sourced<StackDelta>,
    pub flow: Sourced<CallFlow>,
    /// Whether the callee works in the frame of its caller (`body::BodyFacts::caller_frame`).
    pub caller_frame: Sourced<bool>,
    /// Whether what the body proves rests on [`Hypothesis::PrivateFrame`] (`body::BodyFacts::private`).
    pub private: bool,
    /// What the body leaves for certain in what it receives (`body::BodyFacts::left`).
    pub left: Left,
    /// The body writes nothing in memory but below the frame of its caller
    /// (`body::BodyFacts::writes_nothing`).
    pub writes_nothing: bool,
    /// The body does not show where it leaves ESP and no call of it explains that, and no source
    /// tells the count.
    pub moves_stack: bool,
    /// What the body shows that it gives back in EAX (`body::BodyFacts::gives_eax`).
    pub gives_eax: GivesBack,
    /// What the body uses of what it receives in EAX, ECX and EDX (`body::BodyFacts::uses`).
    pub uses: GprMask,
}

/// EBX, ESI, EDI and EBP as indexes of the dataflow, in the order of `SAVED`.
const SAVED_GPRS: [u8; 4] = [EBX, ESI, EDI, EBP];

/// EAX, ECX and EDX, which every call may change.
pub const VOLATILE: GprMask = GprMask(0b1101);

impl Fields {
    /// The default without any source.
    pub const CONSERVATIVE: Fields = Fields {
        clobbers: Sourced::new(VOLATILE, EffectEvidence::AbiAssumed),
        result: Sourced::new(GprMask(1 << EAX), EffectEvidence::Unknown),
        preserved: [Sourced::new(Some(Preservation::Assumed), EffectEvidence::AbiAssumed); 4],
        stack: Sourced::new(StackDelta::Unknown, EffectEvidence::Unknown),
        flow: Sourced::new(CallFlow::MayNotReturn, EffectEvidence::Unknown),
        caller_frame: Sourced::new(false, EffectEvidence::AbiAssumed),
        private: false,
        left: Left::NOTHING,
        writes_nothing: false,
        moves_stack: false,
        gives_eax: GivesBack::Unknown,
        uses: GprMask(0),
    };

    /// The summary the dataflow reads. A destroyed callee-saved register is in `clobbers` and
    /// its slot of `preserved` names ESP, which the dataflow ignores there.
    pub fn summary(&self) -> CallSummary {
        let mut clobbers = self.clobbers.value;
        let mut preserved = [(ESP, Preservation::Assumed); 4];
        for (at, field) in self.preserved.iter().enumerate() {
            match field.value {
                Some(preservation) => preserved[at] = (SAVED_GPRS[at], preservation),
                None => clobbers.insert(SAVED[at]),
            }
        }
        let proof = match self.private {
            true => HypothesisSet::of(Hypothesis::PrivateFrame),
            false => HypothesisSet::EMPTY,
        };
        let stack_hypotheses = match (self.stack.value, self.stack.source) {
            (StackDelta::Unknown, _) => HypothesisSet::EMPTY,
            (_, EffectEvidence::RtlTable { .. }) => HypothesisSet::of(Hypothesis::RtlMeasured),
            (_, EffectEvidence::BodyProven) => proof,
            (_, EffectEvidence::BodyUnderAbi) => proof.with(Hypothesis::AbiBodyUnderAbi),
            (_, _) => HypothesisSet::of(Hypothesis::AbiAssumed),
        };
        CallSummary {
            clobbers,
            result: self.result.value,
            preserved,
            stack: self.stack.value,
            flow: self.flow.value,
            stack_hypotheses,
            caller_frame: self.caller_frame.value,
            proof,
            left: self.left,
            may: MayLeave::NOTHING,
            writes_nothing: self.writes_nothing,
            moves_stack: self.moves_stack,
            gives_eax: self.gives_eax,
            uses: self.uses,
        }
    }

    /// The least upper bound of two effects of the same level. A register mask is the union, and
    /// any other field that differs in value or in source becomes the default (destroyed,
    /// unknown, may not return) with an `Unknown` source.
    pub fn join(&self, other: &Fields) -> Fields {
        fn mask(a: Sourced<GprMask>, b: Sourced<GprMask>) -> Sourced<GprMask> {
            let source = if a.source == b.source {
                a.source
            } else {
                EffectEvidence::Unknown
            };
            Sourced::new(GprMask(a.value.0 | b.value.0), source)
        }
        fn same<T: Copy + PartialEq>(a: Sourced<T>, b: Sourced<T>, top: T) -> Sourced<T> {
            if a == b {
                a
            } else {
                Sourced::new(top, EffectEvidence::Unknown)
            }
        }
        let mut preserved = self.preserved;
        for (field, theirs) in preserved.iter_mut().zip(other.preserved) {
            *field = same(*field, theirs, None);
        }
        Fields {
            clobbers: mask(self.clobbers, other.clobbers),
            result: mask(self.result, other.result),
            preserved,
            stack: same(self.stack, other.stack, StackDelta::Unknown),
            flow: same(self.flow, other.flow, CallFlow::MayNotReturn),
            caller_frame: same(self.caller_frame, other.caller_frame, true),
            private: self.private || other.private,
            left: if self.left == other.left {
                self.left
            } else {
                Left::NOTHING
            },
            writes_nothing: self.writes_nothing && other.writes_nothing,
            moves_stack: self.moves_stack || other.moves_stack,
            gives_eax: self.gives_eax.join(other.gives_eax),
            uses: GprMask(self.uses.0 & other.uses.0),
        }
    }

    /// Whether `other` states nothing that `self` does not, field by field. A kept register,
    /// a stack count or a flow of `other` is one of `self` with the same source, and `other`
    /// destroys every register `self` destroys.
    pub fn le(&self, other: &Fields) -> bool {
        let subset = |a: GprMask, b: GprMask| a.0 & !b.0 == 0;
        subset(self.clobbers.value, other.clobbers.value)
            && subset(self.result.value, other.result.value)
            && self
                .preserved
                .iter()
                .zip(&other.preserved)
                .all(|(mine, theirs)| theirs.value.is_none() || mine == theirs)
            && (other.stack.value == StackDelta::Unknown || self.stack == other.stack)
            && (other.flow.value == CallFlow::MayNotReturn || self.flow == other.flow)
            && (other.caller_frame.value || self.caller_frame == other.caller_frame)
            && (other.left.is_empty() || self.left == other.left)
            && (self.writes_nothing || !other.writes_nothing)
            && (other.moves_stack || !self.moves_stack)
            && (other.gives_eax == GivesBack::Unknown || self.gives_eax == other.gives_eax)
            && subset(other.uses, self.uses)
    }
}

/// What the call targets.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Target {
    /// Code of the image at this RVA.
    Local(u32),
    /// The import slot at this RVA, by `call dword [slot]` or through a `jmp dword [slot]` thunk.
    Import(u32),
    /// The CFG left the call unresolved.
    Unresolved(UnresolvedReason),
    /// A slot that more than one import shares.
    AmbiguousImport(u32),
}

/// What the name of the callee gave.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NameInfo {
    /// No name at the target.
    None,
    /// An import by ordinal.
    Ordinal,
    /// The names at the target, their completeness (the weakest) and the join of their stacks.
    Signature {
        completeness: SigCompleteness,
        stack: StackKnowledge,
        helper: bool,
        self_kind: SelfKind,
    },
    /// Nesting or a parameter list above the bounds of the decoder.
    Bound,
}

/// What the body of a local callee gave. Almost every one that is kept has facts, so a box for them
/// would only add an allocation.
#[allow(clippy::large_enum_variant)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BodyInfo {
    /// The target is not code of the image.
    NotLocal,
    /// A `jmp dword [slot]` thunk, read as the import it jumps to.
    Thunk,
    Facts(BodyFacts),
    Refused(BodyRefusal),
    /// The CFG does not start a flow there.
    InvalidStart,
}

/// What the RTL table gave.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TableInfo {
    /// No row has the name of the callee.
    NoRow,
    /// The row applies, the bytes of the callee are the measured ones.
    Applied(&'static RtlRow),
    /// A row has the name, but the bytes differ or are not in the image (an import).
    Unverified(&'static RtlRow),
    /// A row has the name, but the image does not show that Delphi 5 built it
    /// (`rtl_table::VersionEvidence::delphi5`), so its bytes are not checked.
    OtherVersion(&'static RtlRow),
}

/// Conflicts between sources, each counted once per target.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Conflicts(pub u8);

impl Conflicts {
    /// The body removes another count than the name says.
    pub const NAME_BODY: u8 = 1;
    /// The body removes another count than the table says.
    pub const TABLE_BODY: u8 = 2;
    /// Two normal returns of the body remove different counts.
    pub const BODY_RETURNS: u8 = 4;
    /// The table removes another count than the name says.
    pub const TABLE_NAME: u8 = 8;
    /// The body writes a callee-saved register with no instruction that may restore it.
    pub const BODY_REGISTERS: u8 = 16;
    /// A normal return of the body does not find its return address where the call left it, or
    /// two paths of the body leave ESP at different places.
    pub const BODY_STACK: u8 = 32;

    pub fn has(self, bit: u8) -> bool {
        self.0 & bit != 0
    }
}

/// The effect of the calls to one target, with what each source gave.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CallEffect {
    pub target: Target,
    /// The fields of the effect, the default when a quota refused it ([`CallEffect::refusal`]).
    pub fields: Fields,
    pub name: NameInfo,
    pub body: BodyInfo,
    pub table: TableInfo,
    pub conflicts: Conflicts,
    /// Role of EAX on entry, with the reading the body settles for a member whose first
    /// parameter is a metaclass. `None` without a name.
    pub self_kind: Option<Sourced<SelfKind>>,
    /// What the callee does to managed values, by its name alone.
    pub(crate) managed: Option<Managed>,
    /// The cumulative quota that stopped the preparation before this target, when it did. A
    /// quota that refused the body of this target alone is in `body`
    /// (`BodyRefusal::Exhausted`).
    pub refused: Option<Exhaustion>,
    /// What the body leaves before it jumps to other code or returns, when only the jump or a write
    /// by `fs` is why it was not read, or what the other code leaves when the body is only the jump.
    /// A body that was read has it in its facts.
    pub left: Left,
    /// What the routine may write in what it received, by its own instructions, of the lists of the
    /// cache.
    pub(crate) may: MayLeave,
    /// The routine returns with an exception frame that it links (`linked_frame`), or has a trap or
    /// a way to another code segment, past which it may link one, or its dataflow refuses it for what
    /// it does with its return address or its stack ([`ReturnStack::Elsewhere`]). So the dataflow
    /// states nothing of a function that calls it.
    pub links_frame: bool,
}

impl CallEffect {
    /// The default for a target, with no source read.
    pub const fn conservative(target: Target) -> Self {
        Self {
            target,
            fields: Fields::CONSERVATIVE,
            name: NameInfo::None,
            body: BodyInfo::NotLocal,
            table: TableInfo::NoRow,
            conflicts: Conflicts(0),
            self_kind: None,
            managed: None,
            refused: None,
            left: Left::NOTHING,
            may: MayLeave::NOTHING,
            links_frame: false,
        }
    }

    /// The quota that refused this effect, if one did. A cumulative quota that stopped the
    /// preparation before the target, or a quota that refused the body of the target alone.
    pub fn refusal(&self) -> Option<Exhaustion> {
        match self.body {
            BodyInfo::Refused(BodyRefusal::Exhausted(exhaustion)) => Some(exhaustion),
            _ => self.refused,
        }
    }

    /// The summary the dataflow reads, the only one that [`EffectCache::analyse`],
    /// [`EffectCache::audit`] and the dataflow of the value queries use. An effect that a quota
    /// refused gives the default, whatever its name and the table say, since with more budget its
    /// body could contradict them. It is the one of the target, and
    /// [`CallSummary::at`] gives the one of a call to it.
    pub fn summary(&self) -> CallSummary {
        if self.refusal().is_some() {
            ConservativeEffects::SUMMARY
        } else {
            CallSummary {
                may: self.may,
                ..self.fields.summary()
            }
        }
    }
}

/// The target of a call reference, before thunks are followed.
pub fn target_of(call: &CallRef) -> Target {
    match call.kind {
        CallKind::Local => match call.target() {
            Some(rva) => Target::Local(rva),
            None => Target::Unresolved(UnresolvedReason::Indirect),
        },
        CallKind::ImportUnambiguous => Target::Import(call.target_rva),
        CallKind::ImportAmbiguous => Target::AmbiguousImport(call.target_rva),
        CallKind::Unresolved(reason) => Target::Unresolved(reason),
    }
}

/// Whether a direct call to `target` runs what the image does not have as code. It may do all that
/// a routine does.
fn leaves_the_code(target: Target) -> bool {
    matches!(target, Target::Unresolved(reason) if reason != UnresolvedReason::Indirect)
}

/// The bytes that a body removes, with the source that where its returns find the stack gives
/// the count.
fn count_of_body(facts: &BodyFacts) -> Option<(u16, EffectEvidence)> {
    let source = match facts.stack {
        ReturnStack::Proven => EffectEvidence::BodyProven,
        ReturnStack::UnderAbi => EffectEvidence::BodyUnderAbi,
        ReturnStack::Assumed => EffectEvidence::AbiAssumed,
        ReturnStack::Unknown
        | ReturnStack::Moved
        | ReturnStack::Conflict
        | ReturnStack::Elsewhere => return None,
    };
    facts.pops.map(|pops| (pops, source))
}

/// Combines the sources of one target into its fields, by the rules of the module.
pub fn combine(
    table: Option<&RtlRow>,
    body: Option<&BodyFacts>,
    name: Option<StackKnowledge>,
) -> (Fields, Conflicts) {
    let mut fields = Fields::CONSERVATIVE;
    let mut conflicts = 0u8;
    let name_pops = match name {
        Some(StackKnowledge::Exact(dwords)) => dwords.checked_mul(4),
        _ => None,
    };
    let table_pops = table.and_then(|row| row.pops);
    let returns_disagree = body.is_some_and(|facts| facts.pops_conflict);
    // the body contradicts a count when its returns disagree or remove another one
    let contradicts = |count: u16| {
        returns_disagree
            || body
                .and_then(|facts| facts.ret_pops)
                .is_some_and(|ret| ret != count)
    };
    if returns_disagree {
        conflicts |= Conflicts::BODY_RETURNS;
    }
    let stack = body.map(|facts| facts.stack);
    if matches!(stack, Some(ReturnStack::Conflict | ReturnStack::Elsewhere)) {
        conflicts |= Conflicts::BODY_STACK;
    }
    let body_pops = body.and_then(count_of_body);
    // a name tells the arguments, and nothing of a block that the body moves ESP over
    let moved = body.is_some_and(|facts| {
        matches!(facts.stack, ReturnStack::Unknown | ReturnStack::Moved)
            && facts.stack_writes == StackWrites::Other
    });
    let unknown = Sourced::new(StackDelta::Unknown, EffectEvidence::Unknown);
    fields.stack = match (body_pops, table_pops, name_pops) {
        _ if returns_disagree || conflicts & Conflicts::BODY_STACK != 0 => unknown,
        (Some((proved, _)), Some(measured), _) if proved != measured => {
            conflicts |= Conflicts::TABLE_BODY;
            unknown
        }
        (Some((proved, source @ EffectEvidence::BodyProven)), _, _)
        | (Some((proved, source)), None, _) => Sourced::new(StackDelta::CalleePops(proved), source),
        (None, Some(measured), _) if contradicts(measured) => {
            conflicts |= Conflicts::TABLE_BODY;
            unknown
        }
        (_, Some(measured), _) => Sourced::new(StackDelta::CalleePops(measured), TABLE),
        (None, None, Some(bytes)) if !moved && !contradicts(bytes) => Sourced::new(
            StackDelta::CalleePops(bytes),
            EffectEvidence::DecoratedName(SigCompleteness::Complete),
        ),
        (None, None, _) => unknown,
    };
    fields.gives_eax = body.map_or(GivesBack::Unknown, |facts| facts.gives_eax);
    fields.uses = body.map_or(GprMask(0), |facts| facts.uses);
    // no count tells where ESP is after it
    let moves = stack == Some(ReturnStack::Moved)
        || returns_disagree
        || body.is_some_and(|facts| facts.uncounted);
    fields.moves_stack = moves && fields.stack.value == StackDelta::Unknown;
    // a count the name does not admit, a range or an exact one, is a conflict with the name
    if let Some(name) = name {
        let admits =
            |count: u16| count.is_multiple_of(4) && StackKnowledge::Exact(count / 4).le(name);
        let body_counts = body.and_then(|facts| facts.ret_pops);
        if (returns_disagree && name_pops.is_some())
            || body_counts.is_some_and(|count| !admits(count))
        {
            conflicts |= Conflicts::NAME_BODY;
        }
        if table_pops.is_some_and(|measured| !admits(measured)) {
            conflicts |= Conflicts::TABLE_NAME;
        }
    }
    if let Some(facts) = body
        && facts.no_return
    {
        fields.flow = Sourced::new(CallFlow::NoReturn, EffectEvidence::BodyProven);
    }
    if body.is_some_and(|facts| facts.caller_frame) {
        fields.caller_frame = Sourced::new(true, EffectEvidence::BodyProven);
    }
    fields.left = body.map_or(Left::NOTHING, |facts| facts.left);
    fields.writes_nothing =
        body.is_some_and(|facts| facts.writes_nothing && facts.stack == ReturnStack::Proven);
    let body_unrestored = body.map_or(0, |facts| saved_bits(facts.unrestored));
    if body_unrestored != 0 {
        conflicts |= Conflicts::BODY_REGISTERS;
    }
    let table_unrestored = table.map_or(0, |row| row.unrestored);
    // a body that disagrees with the row on the stack, or whose returns disagree, is not the
    // routine the row measured
    let kept = match table {
        Some(row) if conflicts & (Conflicts::TABLE_BODY | Conflicts::BODY_RETURNS) == 0 => row.kept,
        _ => 0,
    };
    fields.private = body.is_some_and(|facts| facts.private);
    let body_kept = body.map_or(0, |facts| saved_bits(facts.kept));
    let body_under_abi = body.map_or(0, |facts| saved_bits(facts.kept_under_abi));
    let mut clobber_source = EffectEvidence::AbiAssumed;
    for (at, field) in fields.preserved.iter_mut().enumerate() {
        let bit = 1u8 << at;
        if body_unrestored & bit != 0 {
            *field = Sourced::new(None, EffectEvidence::BodyProven);
            clobber_source = EffectEvidence::BodyProven;
        } else if table_unrestored & bit != 0 {
            *field = Sourced::new(None, TABLE);
            if clobber_source == EffectEvidence::AbiAssumed {
                clobber_source = TABLE;
            }
        } else if kept & bit != 0 {
            *field = Sourced::new(Some(Preservation::Measured), TABLE);
        } else if body_kept & bit != 0 {
            *field = Sourced::new(Some(Preservation::BodyProven), EffectEvidence::BodyProven);
        } else if body_under_abi & bit != 0 {
            *field = Sourced::new(
                Some(Preservation::BodyProvenUnderAbi),
                EffectEvidence::BodyProven,
            );
        }
    }
    fields.clobbers.source = clobber_source;
    (fields, Conflicts(conflicts))
}

/// Effects of the call targets of a session, prepared under a budget and read without one.
#[derive(Debug, Default)]
pub struct EffectCache {
    /// Prepared local and import targets, by `key`. Unresolved calls and ambiguous slots need
    /// no preparation and always have the default.
    entries: BTreeMap<(u8, u32), CallEffect>,
    refused: Option<Exhaustion>,
    stats: EffectStats,
    /// Evidence of the version, read at the first local target with a row.
    version: Option<VersionEvidence>,
    /// The image of the first preparation. The entries and the evidence of the version belong
    /// to it, so another image is refused.
    image: Option<ImageId>,
    /// Facts of the bodies of local targets that an analysis of their own flow read, by RVA.
    bodies: BTreeMap<u32, (BodyFacts, MayLeave)>,
    /// What the routines read may write.
    writes: Writes,
    /// The kind of the frames whose handlers receive their EBP from the routine of a stub, by
    /// the RVA of the stub, `None` when its bytes are not the measured ones
    /// ([`EffectCache::prepare_handlers`]).
    stubs: BTreeMap<u32, Option<FrameKind>>,
    /// What is known of the routine at an RVA about the frames that it returns with, for the
    /// targets and the callees of the bodies read.
    links: BTreeMap<u32, Link>,
    /// The bytes that every return of the routine at an RVA removes, by the reading of its
    /// instructions, for the callees of the bodies read.
    removed: BTreeMap<u32, Option<u16>>,
    /// What the code at an RVA leaves to the callers of the routines that only jump there.
    jumps: BTreeMap<Jump, Result<Leaves, BodyRefusal>>,
    /// [`CallEffects::tables`] of the analyses through the cache.
    pub(crate) tables: ClassTables,
    /// The code at an RVA read as the one of the routines that are only a jump there ([`elsewhere`]).
    reads: BTreeMap<u32, Read>,
    /// Whether that code returns with a frame that it links.
    links_elsewhere: BTreeMap<u32, bool>,
    /// The last place in a section, the second of the key, where that code goes on past what a flow
    /// from its start holds.
    returns: BTreeMap<(u32, u32), Option<u32>>,
    /// The buffers of the search for such a frame.
    walk: Walk,
    /// The local callees of the body being read.
    callees: Vec<u32>,
}

/// What the answers of a function owe to the routines that it calls, when they cannot be given.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Owed {
    /// One returns with an exception frame that it links, or may do it, since no flow shows all of
    /// it ([`CallEffect::links_frame`], [`leaves_the_code`]).
    LinkedFrame,
    /// A quota refused what one of them does.
    Quota(Exhaustion),
}

/// Counters of [`EffectCache::prepare`].
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct EffectStats {
    /// Targets prepared, one entry each.
    pub targets: u64,
    /// Local targets whose flow was asked of the cache.
    pub flows: u64,
    /// Bodies read.
    pub bodies: u64,
    /// Names decoded.
    pub names: u64,
    /// Table rows checked against the bytes of a target.
    pub rows_checked: u64,
    /// Readings of the evidence of the version, at most one.
    pub versions: u64,
    /// Bytes reserved in the parent budget for the entries, the kept bodies and the buffers of
    /// the search for linked frames.
    pub bytes: u64,
    /// Bodies kept from the analysis of their own flow ([`EffectCache::keep_body`]).
    pub bodies_kept: u64,
    /// Local targets whose kept body took the place of building their flow and reading it.
    pub bodies_reused: u64,
    /// Semantic re-decode work of the bodies read here.
    pub body_redecode: u64,
    /// Session work of asking the flows of local targets, and of the callees of the bodies
    /// read, built or found in the cache.
    pub flow_work: u64,
    /// Local targets whose body a quota of one flow or of the live memory refused, each kept
    /// with its quota.
    pub bodies_refused: u64,
    /// Registers that an applied row measured kept and the body proves kept, with no
    /// hypothesis or under the convention.
    pub measured_body_proven: u64,
    /// Registers that an applied row measured kept and the body does not prove kept.
    pub measured_body_unproven: u64,
    /// Registers where an applied row and the body disagree, one kept and the other written
    /// without restoring it.
    pub measured_body_disagree: u64,
    /// Targets with an applied row and no facts of their body, whatever refused it, so the
    /// three counts above leave their rows out.
    pub measured_without_body: u64,
    /// Of those, the targets whose body a quota refused.
    pub measured_body_exhausted: u64,
}

/// [`read_calling`] of `flow`. When the flow is not exact, `left` says what it leaves before its
/// jumps to other code, unless a limit cut a part of it, which refuses the body. What it may write is
/// added to `list`.
fn read_what_it_leaves<'a>(
    budget: &mut CfgBudget<'_>,
    image: &'a PeView<'a>,
    flow: &Flow,
    removed: &dyn Fn(&CallRef) -> Option<u16>,
    links_frame: bool,
    left: &mut Left,
    list: &mut Writes,
) -> Result<Result<BodyFacts, BodyRefusal>, CfgError> {
    let body = read_calling(budget, image, flow, removed, list)?;
    // the part that is not read may do anything to the caller
    if let Err(BodyRefusal::NotExact(_)) = body {
        if let Some(cut) = cut_before_jumps(budget, flow)? {
            return Ok(Err(BodyRefusal::Exhausted(Exhaustion::Cfg(cut))));
        }
        // nothing is asked of a function that calls one that returns with a frame linked
        if !links_frame {
            match left_before_jumps(budget, image, flow, removed, list)? {
                Ok(found) => *left = found,
                Err(refusal) => return Ok(Err(refusal)),
            }
        }
    }
    Ok(body)
}

/// Whether `flow` makes a direct call that [`leaves_the_code`].
fn calls_what_is_no_code(flow: &Flow) -> bool {
    let mut calls = flow.calls.iter();
    calls.any(|call| leaves_the_code(target_of(call)))
}

/// What a routine leaves in what it received, for certain and on some path.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct Leaves {
    left: Left,
    may: MayLeave,
}

/// A routine to read.
#[derive(Clone, Copy, Debug)]
struct Asked {
    rva: u32,
    /// The routine that only jumps to the code at `rva`, which is then its own.
    from: Option<u32>,
    /// Whether it is the cast of `as`.
    is_cast: bool,
}

/// Start of the name of the cast of `as`, whose signature changed from one compiler to another.
pub(crate) const AS_CLASS: &[u8] = b"@System@@AsClass$";

/// What the constructor or the cast of `as` that `flow` is gives back. The cast has to choose between
/// two ways and to have a call or a jump to other code, since the error is raised there.
fn given_back(
    budget: &mut CfgBudget<'_>,
    image: &PeView<'_>,
    index: &CodeIndex<'_>,
    imports: &ImportTable<'_>,
    flow: &Flow,
    is_cast: bool,
) -> Result<Result<GivesBack, Exhaustion>, CfgError> {
    let frame = match is_cast {
        true => {
            let mut edges = flow.unresolved.iter();
            let raises = !flow.calls.is_empty() || edges.any(|edge| edge.is_jump_out());
            if !raises || flow.blocks.len() < 3 {
                return Ok(Ok(GivesBack::Unshown));
            }
            None
        }
        false => match super::constructor_frame(budget, image, index, imports, flow)? {
            None => return Ok(Ok(GivesBack::Unshown)),
            frame => frame,
        },
    };
    given_at_returns(budget, image, flow, frame)
}

/// A routine that is only a jump.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Jump {
    to: u32,
    /// Whether it may return with an exception frame linked.
    links_frame: bool,
    /// Whether its own flow is exact.
    exact: bool,
    /// Whether the code at `to` is the one of the routine ([`elsewhere`]).
    is_elsewhere: bool,
}

/// What the flow of a routine says.
#[derive(Clone, Copy, Debug)]
struct Read {
    body: BodyInfo,
    left: Left,
    may: MayLeave,
    links_frame: bool,
    /// Whether no quota cut the flow, so that `links_frame` is known.
    is_whole: bool,
    /// What the returns have in EAX, when it was asked of a flow whose facts do not tell it.
    result: Option<GivesBack>,
}

/// Where `flow` goes, when it is only a direct jump to other code.
fn only_jump(flow: &Flow) -> Option<u32> {
    match (&flow.blocks[..], &flow.unresolved[..]) {
        ([block], [edge]) if block.instruction_count == 1 && edge.is_jump_out() => edge.target(),
        _ => None,
    }
}

/// Where the code of a routine is whose own `flow` is only a direct jump to code that is in no reach
/// of it and starts no function. That code has a reach of its own, so its flow says all that the
/// routine does.
fn elsewhere(image: &PeView<'_>, flow: &Result<&Flow, CfgError>) -> Option<u32> {
    let flow = flow.as_ref().ok()?;
    let ([block], [edge]) = (&flow.blocks[..], &flow.unresolved[..]) else {
        return None;
    };
    let is_out = edge.reason == UnresolvedReason::OutsideSpan && block.instruction_count == 1;
    let to = edge.target().filter(|_| is_out)?;
    is_code(image, to).then_some(to)
}

/// The refusal of a routine that is code elsewhere and goes on where it started, since no flow
/// holds both parts.
const IN_TWO_PARTS: Exhaustion = Exhaustion::Cfg(CfgResource::Span);

impl EffectCache {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn stats(&self) -> EffectStats {
        self.stats
    }

    /// Evidence of the version of the image, once a local target with a row asked for it.
    pub fn version(&self) -> Option<VersionEvidence> {
        self.version
    }

    /// The cumulative quota that stopped the preparation, if one did.
    pub fn refused(&self) -> Option<Exhaustion> {
        self.refused
    }

    /// The image the cache was first prepared for, the only one it serves.
    pub fn image(&self) -> Option<ImageId> {
        self.image
    }

    /// The effect of `call`, a call of `flow`, or the default when its target was not prepared.
    /// A flow of another image than the cache, or a call that is not one of the flow, is
    /// refused, since the entry is found by the RVA of the target alone.
    pub fn effect_of(&self, flow: &Flow, call: &CallRef) -> Result<CallEffect, CfgError> {
        self.check(flow)?;
        let found = flow
            .calls
            .binary_search_by_key(&call.site_rva, |own| own.site_rva)
            .is_ok_and(|at| flow.calls[at] == *call);
        if !found {
            return Err(CfgError::Internal("the call is not one of the flow"));
        }
        Ok(self.lookup(call))
    }

    /// The facts of the body at `rva` kept from the analysis of its own flow.
    pub fn kept_body(&self, rva: u32) -> Option<&BodyFacts> {
        self.bodies.get(&rva).map(|(facts, _)| facts)
    }

    /// Work of one search among the effects or the stubs, while `more` of
    /// them may still be added.
    pub(crate) fn search_work(&self, more: usize) -> u64 {
        let most = self.entries.len().max(self.stubs.len());
        crate::values::search_work(most.saturating_add(more))
    }

    /// Whether `call` has a target that needs preparation and was not prepared.
    pub(crate) fn needs(&self, call: &CallRef) -> bool {
        key(target_of(call)).is_some_and(|key| !self.entries.contains_key(&key))
    }

    /// Refuses a flow of another image than the one the cache serves.
    fn check(&self, flow: &Flow) -> Result<(), CfgError> {
        if self.image == Some(flow.key.image_id) {
            Ok(())
        } else {
            Err(CfgError::ImageMismatch)
        }
    }

    /// How many calls [`EffectCache::managed_calls`] gives, with the work of both charged. Each
    /// call of `flow` takes a search among the effects.
    pub(crate) fn count_managed(
        &self,
        flow: &Flow,
        cfg: &mut CfgBudget<'_>,
    ) -> Result<usize, CfgStop> {
        let work = flow.calls.len() as u64 * 2 * (1 + self.search_work(0));
        cfg.charge_work(work, WorkKind::Query)?;
        Ok(self.managed_calls(flow).count())
    }

    /// What each call of `flow` does to managed values, by the address of the call, for those that
    /// do something.
    pub(crate) fn managed_calls<'f>(
        &'f self,
        flow: &'f Flow,
    ) -> impl Iterator<Item = (u32, Managed)> + 'f {
        let calls = flow.calls.iter();
        calls.filter_map(|call| {
            let effect = self.entries.get(&key(target_of(call))?)?;
            Some((call.site_rva, effect.managed?))
        })
    }

    fn lookup(&self, call: &CallRef) -> CallEffect {
        let target = target_of(call);
        match key(target) {
            None => CallEffect::conservative(target),
            Some(key) => self.entries.get(&key).copied().unwrap_or(CallEffect {
                refused: self.refused,
                ..CallEffect::conservative(target)
            }),
        }
    }

    /// The dataflow of `flow` with the effects of the cache. A flow of another image than the
    /// cache, or than `image`, is refused with `CfgError::ImageMismatch` before any call is read,
    /// so no call takes the effect of a target of another image.
    pub fn analyse(
        &self,
        budget: &mut CfgBudget<'_>,
        image: &PeView<'_>,
        flow: &Flow,
        options: DataflowOptions,
    ) -> Result<DataflowResult, CfgError> {
        self.check(flow)?;
        dataflow::analyse(budget, image, flow, &Bound(self), options)
    }

    /// [`dataflow::analyse_census`] with the effects of the cache.
    pub fn analyse_census(
        &self,
        budget: &mut CfgBudget<'_>,
        image: &PeView<'_>,
        flow: &Flow,
        options: DataflowOptions,
    ) -> Result<(DataflowResult, Option<dataflow::Census>), CfgError> {
        self.check(flow)?;
        dataflow::analyse_census(budget, image, flow, &Bound(self), options)
    }

    /// [`dataflow::audit`] of `flow` with the effects of the cache, refused as in
    /// [`EffectCache::analyse`] for a flow of another image.
    pub fn audit(
        &self,
        budget: &mut CfgBudget<'_>,
        image: &PeView<'_>,
        flow: &Flow,
        seed: u64,
    ) -> Result<Option<dataflow::Audit>, CfgError> {
        self.check(flow)?;
        if flow.key.image_id != image.id() {
            return Err(CfgError::ImageMismatch);
        }
        dataflow::audit(budget, image, flow, &Bound(self), seed)
    }

    /// [`EffectCache::analyse`] through [`dataflow::analyse_with`].
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn analyse_with<'p, O: dataflow::Observe, R>(
        &self,
        budget: &mut CfgBudget<'p>,
        image: &PeView<'_>,
        flow: &Flow,
        frame: Option<ConstructorFrame>,
        options: DataflowOptions,
        observer: &mut O,
        then: impl FnOnce(&mut CfgBudget<'p>, &mut dataflow::Program, &Solution, &mut O) -> R,
    ) -> Result<(DataflowResult, Option<R>), CfgError> {
        self.check(flow)?;
        let effects = Bound(self);
        dataflow::analyse_with(
            budget, image, flow, frame, &effects, options, observer, then,
        )
    }

    /// What the answers of the function that makes `calls` owe to them. A routine that returns
    /// with a frame that it links comes first, since no budget changes that, apart from the call
    /// at `explained`, the one of `ClassCreate` in a constructor. Then the quota that a call
    /// owes its effect to, in the order of the calls. That is the quota that stopped the
    /// preparation before its target, or the quota of the flow of a local target that refused
    /// its body. With more budget either could give another effect, so a value that crosses
    /// such a call is not a fact. A target that needs preparation and has none is an error,
    /// since the caller prepares the calls first.
    pub(crate) fn owed(
        &self,
        calls: &[CallRef],
        explained: Option<usize>,
    ) -> Result<Option<Owed>, CfgError> {
        let mut quota = None;
        for (at, call) in calls.iter().enumerate() {
            let target = target_of(call);
            if leaves_the_code(target) {
                return Ok(Some(Owed::LinkedFrame));
            }
            let Some(key) = key(target) else {
                continue;
            };
            match self.entries.get(&key) {
                None => match self.refused {
                    Some(exhaustion) => {
                        quota.get_or_insert(exhaustion);
                    }
                    None => return Err(CfgError::Internal("a call target was not prepared")),
                },
                Some(effect) if effect.links_frame && explained != Some(at) => {
                    return Ok(Some(Owed::LinkedFrame));
                }
                Some(CallEffect {
                    body: BodyInfo::Refused(BodyRefusal::Exhausted(exhaustion)),
                    ..
                }) => {
                    quota.get_or_insert(*exhaustion);
                }
                Some(_) => {}
            }
        }
        Ok(quota.map(Owed::Quota))
    }

    /// Keeps the facts of the body of `flow`, read by the analysis of the flow itself, so that a
    /// call to its start needs neither its flow nor another reading. The flow is the exact one
    /// with `FlowOptions::LOCATE` of a local target of the image of the cache, and `facts` are
    /// what [`super::body::read_body`] gives for it, the registers it keeps included
    /// (`body::with_proof`), with what it may write in `list`. The query work of the reading and the bytes of the entry are
    /// charged here. Nothing is kept for a target already prepared or kept, or when a quota
    /// refuses the charges.
    pub(crate) fn keep_body(
        &mut self,
        image: &PeView<'_>,
        flow: &Flow,
        facts: BodyFacts,
        list: &Writes,
        budget: &mut CfgBudget<'_>,
    ) -> bool {
        if self.check(flow).is_err()
            || flow.key.image_id != image.id()
            || flow.key.options != FlowOptions::LOCATE
            || dataflow::flow_evidence(flow) != dataflow::FlowEvidence::Exact
        {
            return false;
        }
        let Some(rva) = image.va_to_rva(flow.key.start).map(|rva| rva.0) else {
            return false;
        };
        if self.entries.contains_key(&(0, rva)) || self.bodies.contains_key(&rva) {
            return false;
        }
        let entry = size_of::<(u32, (BodyFacts, MayLeave))>() as u64 * 2;
        if budget
            .charge_work(read_work(flow), WorkKind::Query)
            .is_err()
            || budget.parent_mut().reserve(entry).is_err()
        {
            return false;
        }
        self.stats.bytes += entry;
        let first = self.writes.end();
        let work = budget.charge_work(list.end() as u64, WorkKind::Query);
        let kept = work.is_ok() && self.writes.add(budget.parent_mut(), list.all()).is_ok();
        self.stats.bytes += std::mem::take(&mut self.writes.charged);
        if !kept {
            return false;
        }
        self.stats.bodies_kept += 1;
        self.bodies.insert(rva, (facts, self.writes.since(first)));
        true
    }

    /// Prepares the targets of `calls` not prepared yet, in their order. Flows of local callees
    /// come from `flows` with `FlowOptions::LOCATE`, the profile of the claims, charged to
    /// `budget`, and so do the reading of their bodies, the decoding of names (parent work) and
    /// the bytes of table rows (parent work). After the first cumulative quota that refuses a
    /// charge, no target is prepared again. A quota of one flow or of the live memory refuses
    /// the body of its target alone, which keeps an entry with that quota, and the preparation
    /// goes on with the next target. Errors other than quotas are inconsistencies of the image and
    /// the flows. `image`, `index`, `exports` and `imports` must be of one image, the same in
    /// every call, or the call fails with `CfgError::ImageMismatch` and prepares nothing.
    #[allow(clippy::too_many_arguments)]
    pub fn prepare<'a>(
        &mut self,
        image: &'a PeView<'a>,
        index: &CodeIndex<'a>,
        exports: &ExportTable<'a>,
        imports: &ImportTable<'a>,
        flows: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        calls: &[CallRef],
    ) -> Result<(), CfgError> {
        let id = image.id();
        if id != index.image_id()
            || id != exports.image_id()
            || id != imports.image_id()
            || *self.image.get_or_insert(id) != id
        {
            return Err(CfgError::ImageMismatch);
        }
        for call in calls {
            if self.refused.is_some() {
                return Ok(());
            }
            self.prepare_target(
                image,
                index,
                exports,
                imports,
                flows,
                budget,
                target_of(call),
            )?;
        }
        Ok(())
    }

    /// The stubs that [`EffectCache::prepare_handlers`] takes, by their RVA, each with the kind
    /// of its frame. They are the ones whose routine `flow` knows by its first bytes.
    pub fn handler_stubs(flow: &Flow) -> impl Iterator<Item = (u32, FrameKind)> + '_ {
        flow.exception_frames
            .iter()
            .filter(|frame| frame.flags & FRAME_STUB_BY_SIGNATURE != 0)
            .map(|frame| (frame.handler_rva, frame.kind))
    }

    /// Whether a stub of `stubs` needs [`EffectCache::prepare_handlers`].
    pub(crate) fn needs_stubs(&self, stubs: &[(u32, FrameKind)]) -> bool {
        stubs.iter().any(|(stub, _)| !self.stubs.contains_key(stub))
    }

    /// Checks the bytes of the RTL routine that each stub of `stubs`
    /// ([`EffectCache::handler_stubs`]) jumps to with `jmp rel32`, up to where it gives control
    /// to the handler, so the dataflow gives the handler the frame pointer that the frame saved
    /// (`EbpHandler`). The bytes of each stub and of its routine (parent work) and the bytes of
    /// its entry (parent memory) are charged here, and a quota that refuses them ends the
    /// preparation as a cumulative quota does in [`EffectCache::prepare`].
    pub fn prepare_handlers(
        &mut self,
        image: &PeView<'_>,
        budget: &mut CfgBudget<'_>,
        stubs: &[(u32, FrameKind)],
    ) -> Result<(), CfgError> {
        let id = image.id();
        if *self.image.get_or_insert(id) != id {
            return Err(CfgError::ImageMismatch);
        }
        for &(stub, kind) in stubs {
            if self.refused.is_some() {
                return Ok(());
            }
            if self.stubs.contains_key(&stub) {
                continue;
            }
            let entry = size_of::<(u32, Option<FrameKind>)>() as u64 * 2;
            let parent = budget.parent_mut();
            let found =
                parent
                    .reserve(entry)
                    .and_then(|()| match image.read(Rva(stub), 5, parent) {
                        Ok([0xe9, a, b, c, d]) => {
                            let rel = u32::from_le_bytes([*a, *b, *c, *d]);
                            let routine = Rva(stub.wrapping_add(5).wrapping_add(rel));
                            gives_frame_pointer(kind, image, routine, parent)
                        }
                        Ok(_) | Err(crate::Error::Malformed(_)) => Ok(false),
                        Err(error) => Err(error),
                    });
            match found {
                Ok(found) => {
                    self.stats.bytes += entry;
                    self.stubs.insert(stub, found.then_some(kind));
                }
                Err(error) => {
                    self.refused = Some(Exhaustion::Cfg(CfgStop::Budget(error).resource()));
                    return Ok(());
                }
            }
        }
        Ok(())
    }

    /// The quota that the frame pointer of the handlers of `stubs` owes its evidence to, the
    /// cumulative quota that stopped [`EffectCache::prepare_handlers`] before a stub. With more
    /// budget the evidence could hold, so a value that rests on such a handler is not a fact. A
    /// stub that needs preparation and has none is an error.
    pub(crate) fn handler_refusal(
        &self,
        stubs: &[(u32, FrameKind)],
    ) -> Result<Option<Exhaustion>, CfgError> {
        if !self.needs_stubs(stubs) {
            return Ok(None);
        }
        match self.refused {
            Some(exhaustion) => Ok(Some(exhaustion)),
            None => Err(CfgError::Internal("a handler stub was not prepared")),
        }
    }

    /// Whether the routine of the stub of `frame` has the evidence of `EbpHandler`.
    fn handler_evidence(&self, frame: &ExceptionFrame) -> bool {
        frame.flags & FRAME_STUB_BY_NAME != 0
            || self.stubs.get(&frame.handler_rva) == Some(&Some(frame.kind))
    }

    /// Prepares `target` as [`EffectCache::prepare`] prepares the target of a call, when it
    /// needs preparation and has none.
    #[allow(clippy::too_many_arguments)]
    fn prepare_target<'a>(
        &mut self,
        image: &'a PeView<'a>,
        index: &CodeIndex<'a>,
        exports: &ExportTable<'a>,
        imports: &ImportTable<'a>,
        flows: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        target: Target,
    ) -> Result<(), CfgError> {
        let Some(key) = key(target) else {
            return Ok(());
        };
        if self.entries.contains_key(&key) {
            return Ok(());
        }
        let entry = size_of::<((u8, u32), CallEffect)>() as u64 * 2;
        if let Err(error) = budget.parent_mut().reserve(entry) {
            self.refused = Some(Exhaustion::Cfg(CfgStop::Budget(error).resource()));
            return Ok(());
        }
        self.stats.bytes += entry;
        match self.compute(image, index, exports, imports, flows, budget, target)? {
            Ok(effect) => {
                self.stats.targets += 1;
                self.entries.insert(key, effect);
            }
            Err(exhaustion) if exhaustion.spent() => self.refused = Some(exhaustion),
            // `compute` turns a quota that is not cumulative into the refusal of the body,
            // so none comes here; one would keep the default with its quota
            Err(exhaustion) => {
                self.stats.targets += 1;
                self.stats.bodies_refused += 1;
                let body = BodyInfo::Refused(BodyRefusal::Exhausted(exhaustion));
                self.entries.insert(
                    key,
                    CallEffect {
                        body,
                        ..CallEffect::conservative(target)
                    },
                );
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn compute<'a>(
        &mut self,
        image: &'a PeView<'a>,
        index: &CodeIndex<'a>,
        exports: &ExportTable<'a>,
        imports: &ImportTable<'a>,
        flows: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        target: Target,
    ) -> Result<Result<CallEffect, Exhaustion>, CfgError> {
        let mut effect = CallEffect::conservative(target);
        let quota = |error: crate::Error| Exhaustion::Cfg(CfgStop::Budget(error).resource());
        let slot = match target {
            Target::Unresolved(_) | Target::AmbiguousImport(_) => return Ok(Ok(effect)),
            Target::Import(slot) => Some(slot),
            Target::Local(rva) => {
                if let Err(error) = budget.parent_mut().work(1) {
                    return Ok(Err(quota(error)));
                }
                thunk_slot(image, imports, rva)
            }
        };
        if let Some(slot) = slot {
            if matches!(target, Target::Local(_)) {
                effect.body = BodyInfo::Thunk;
            }
            let (module, name) = match imports
                .by_slot(Rva(slot))
                .map(|(module, import)| (module, import.target))
            {
                Some((module, ImportTarget::Name { name, .. })) => (module, name),
                Some((_, ImportTarget::Ordinal(_))) => {
                    effect.name = NameInfo::Ordinal;
                    return Ok(Ok(effect));
                }
                None => return Ok(Ok(effect)),
            };
            if let Some(row) = rtl_table::row(name) {
                effect.table = TableInfo::Unverified(row);
            }
            effect.managed = managed(name);
            let class =
                |class: &[u8], budget: &mut Budget| imports.imports_name(module, class, budget);
            match self.name_info(name, class, budget) {
                Ok(info) => effect.name = info,
                Err(exhaustion) => return Ok(Err(exhaustion)),
            }
            let (fields, conflicts) = combine(None, None, name_stack(effect.name));
            effect.fields = fields;
            effect.conflicts = conflicts;
            effect.self_kind = name_self(effect.name);
            return Ok(Ok(effect));
        }
        let Target::Local(rva) = target else {
            return Ok(Ok(effect));
        };
        let va = Va(image.image_base().0 + u64::from(rva));
        // names at the target, the weakest completeness and the join of their stacks
        let functions = index.exports();
        if let Err(error) = budget.parent_mut().work(search_work(functions.len())) {
            return Ok(Err(quota(error)));
        }
        let first = functions.partition_point(|export| {
            crate::look();
            export.va < va
        });
        let mut info = NameInfo::None;
        let mut row = None;
        let mut is_cast = false;
        let mut named: Option<Option<Managed>> = None;
        for export in functions[first..]
            .iter()
            .take_while(|export| export.va == va)
        {
            // one unit per name walked, the names that say nothing included
            if let Err(error) = budget.parent_mut().work(1) {
                return Ok(Err(quota(error)));
            }
            if export.kind != ExportKind::Function {
                continue;
            }
            if let Some(found) = rtl_table::row(export.name) {
                row = Some(found);
            }
            is_cast |= export.name.starts_with(AS_CLASS);
            let class =
                |class: &[u8], budget: &mut Budget| Ok(exports.by_name(class, budget)?.is_some());
            let next = match self.name_info(export.name, class, budget) {
                Ok(next) => next,
                Err(exhaustion) => return Ok(Err(exhaustion)),
            };
            info = join_names(info, next);
            // A name that is not of such a routine says nothing against another one.
            if let Some(does) = managed(export.name) {
                named = Some(named.map_or(Some(does), |other| other.filter(|&one| one == does)));
            }
        }
        effect.name = info;
        effect.managed = named.flatten();
        if let Some(row) = row {
            let version = match self.version {
                Some(version) => version,
                None => {
                    self.stats.versions += 1;
                    match rtl_table::version_evidence(image, index.exports(), budget.parent_mut()) {
                        Ok(version) => *self.version.insert(version),
                        Err(error) => return Ok(Err(quota(error))),
                    }
                }
            };
            effect.table = if version.delphi5() {
                self.stats.rows_checked += 1;
                match rtl_table::verify(row, image, Rva(rva), budget.parent_mut()) {
                    Ok(true) => TableInfo::Applied(row),
                    Ok(false) => TableInfo::Unverified(row),
                    Err(error) => return Ok(Err(quota(error))),
                }
            } else {
                TableInfo::OtherVersion(row)
            };
        }
        // what a routine that only jumps leaves is in the flow of where it goes
        let kept = self.bodies.get(&rva).filter(|_| !is_cast);
        if let Some(&(facts, may)) = kept.filter(|(facts, _)| !facts.only_jumps()) {
            self.stats.bodies_reused += 1;
            effect.may = may;
            effect.body = BodyInfo::Facts(facts);
            return Ok(self.finish(effect, Some(facts), None, index, va, budget));
        }
        self.stats.flows += 1;
        let asked = Asked {
            rva,
            from: None,
            is_cast,
        };
        let read = match self.read_routine(image, index, imports, flows, budget, asked)? {
            Ok(read) => read,
            Err(exhaustion) => return Ok(Err(exhaustion)),
        };
        if matches!(read.body, BodyInfo::Refused(BodyRefusal::Exhausted(_))) {
            self.stats.bodies_refused += 1;
        }
        effect.body = read.body;
        effect.left = read.left;
        effect.may = read.may;
        effect.links_frame = read.links_frame;
        let facts = match effect.body {
            BodyInfo::Facts(facts) => Some(facts),
            _ => None,
        };
        Ok(self.finish(effect, facts, read.result, index, va, budget))
    }

    /// Reads the routine that is `asked`. `Err` is a cumulative quota, which stops the preparation.
    /// Any other refuses the body.
    #[allow(clippy::too_many_arguments)]
    fn read_routine<'a>(
        &mut self,
        image: &'a PeView<'a>,
        index: &CodeIndex<'a>,
        imports: &ImportTable<'a>,
        flows: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        asked: Asked,
    ) -> Result<Result<Read, Exhaustion>, CfgError> {
        let Asked { rva, from, is_cast } = asked;
        let mut read = Read {
            body: BodyInfo::InvalidStart,
            left: Left::NOTHING,
            may: MayLeave::NOTHING,
            links_frame: false,
            is_whole: false,
            result: None,
        };
        let refused = |exhaustion: Exhaustion, read: Read| match exhaustion.spent() {
            true => Err(exhaustion),
            false => Ok(Read {
                body: BodyInfo::Refused(BodyRefusal::Exhausted(exhaustion)),
                ..read
            }),
        };
        let va = Va(image.image_base().0 + u64::from(rva));
        let work = budget.session_work();
        let flow = flows.get(image, index, imports, va, FlowOptions::LOCATE, budget);
        self.stats.flow_work += budget.session_work() - work;
        if from.is_none()
            && let Some(to) = elsewhere(image, &flow)
        {
            return self.read_elsewhere(image, index, imports, flows, budget, asked, to);
        }
        let flow = match flow {
            Ok(flow) => flow,
            Err(CfgError::Exhausted(resource)) => {
                return Ok(refused(Exhaustion::Cfg(resource), read));
            }
            Err(CfgError::InvalidStart) => return Ok(Ok(read)),
            Err(error) => return Err(error),
        };
        if let Some(from) = from
            && let Err(exhaustion) = self.keep_return(image, flow, from, rva, budget)
        {
            return Ok(refused(exhaustion, read));
        }
        match self.search_link(budget, image, flow) {
            Ok(linked) => read.links_frame = linked,
            Err(CfgError::Exhausted(resource)) => {
                return Ok(refused(Exhaustion::Cfg(resource), read));
            }
            Err(error) => return Err(error),
        }
        // a flow that a quota cut does not show that the routine links nothing
        read.is_whole = cut_by_quota(budget, flow)?.is_none();
        if from.is_none()
            && let Err(exhaustion) = self.keep_link_of(rva, read, budget)
        {
            return Ok(Err(exhaustion));
        }
        // the flow cache that gives the flows of the callees may evict this one
        if let Err(exhaustion) = self.list_callees(flow, budget) {
            return Ok(Err(exhaustion));
        }
        self.stats.bodies += 1;
        let (links, left) = (read.links_frame, &mut read.left);
        let (mut body, may) =
            self.read_body_of(image, index, imports, budget, flow, links, left)?;
        read.may = may;
        if is_cast || matches!(body, Err(BodyRefusal::NotExact(DegradeCause::FrameOrphans))) {
            let found = match given_back(budget, image, index, imports, flow, is_cast) {
                Err(CfgError::Exhausted(resource)) => Err(Exhaustion::Cfg(resource)),
                found => found?,
            };
            match found {
                Ok(gives) => read.result = Some(gives),
                Err(exhaustion) => return Ok(refused(exhaustion, read)),
            }
        }
        if let Some(to) = only_jump(flow) {
            let jump = Jump {
                to,
                links_frame: read.links_frame,
                exact: body.is_ok(),
                is_elsewhere: false,
            };
            match self.left_by_jump(image, index, imports, flows, budget, jump, rva)? {
                Ok(leaves) => (read.left, read.may) = (leaves.left, leaves.may),
                Err(refusal) => {
                    (read.left, read.may) = (Left::NOTHING, MayLeave::NOTHING);
                    body = Err(refusal);
                }
            }
        } else if body.is_ok() || !read.left.is_empty() {
            // a body that calls a routine that returns with a frame linked proves nothing, as a
            // flow of its own that the dataflow refuses, and leaves nothing
            let calls_out = calls_what_is_no_code(flow);
            if let Err(refusal) =
                self.refuse_a_linker(image, index, imports, flows, budget, calls_out)?
            {
                (read.left, read.may) = (Left::NOTHING, MayLeave::NOTHING);
                body = Err(refusal);
            }
        }
        read.body = match body {
            Ok(facts) => BodyInfo::Facts(facts),
            Err(BodyRefusal::Exhausted(exhaustion)) if exhaustion.spent() => {
                return Ok(Err(exhaustion));
            }
            Err(refusal) => BodyInfo::Refused(refusal),
        };
        Ok(Ok(read))
    }

    /// Reads the routine at `rva` where it goes, `to`, which is read once however many routines
    /// only jump there.
    #[allow(clippy::too_many_arguments)]
    fn read_elsewhere<'a>(
        &mut self,
        image: &'a PeView<'a>,
        index: &CodeIndex<'a>,
        imports: &ImportTable<'a>,
        flows: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        asked: Asked,
        to: u32,
    ) -> Result<Result<Read, Exhaustion>, CfgError> {
        let Asked { rva, is_cast, .. } = asked;
        let search = crate::values::search_work(self.reads.len());
        if let Err(stop) = budget.charge_work(search, WorkKind::Query) {
            return Ok(Err(Exhaustion::Cfg(stop.resource())));
        }
        let read = match self.reads.get(&to) {
            Some(&read) => read,
            None => {
                let there = Asked {
                    rva: to,
                    from: Some(rva),
                    is_cast,
                };
                let read = match self.read_routine(image, index, imports, flows, budget, there)? {
                    Ok(read) => read,
                    Err(exhaustion) => return Ok(Err(exhaustion)),
                };
                if let Err(exhaustion) = self.pay_entry::<(u32, Read)>(budget) {
                    return Ok(Err(exhaustion));
                }
                self.reads.insert(to, read);
                read
            }
        };
        // a flow that a quota refused does not say where it goes on
        if matches!(
            read.body,
            BodyInfo::InvalidStart | BodyInfo::Refused(BodyRefusal::Exhausted(_))
        ) {
            return Ok(Ok(read));
        }
        match self.goes_back(image, index, imports, flows, budget, rva, to)? {
            Ok(false) => {}
            Ok(true) => {
                return Ok(Ok(Read {
                    body: BodyInfo::Refused(BodyRefusal::Exhausted(IN_TWO_PARTS)),
                    left: Left::NOTHING,
                    may: MayLeave::NOTHING,
                    links_frame: false,
                    is_whole: false,
                    result: None,
                }));
            }
            Err(exhaustion) => return Ok(Err(exhaustion)),
        }
        Ok(self.keep_link_of(rva, read, budget).map(|()| read))
    }

    /// Whether the code at `to` of the routine at `from`, which only jumps there, goes on at `from`
    /// or after it in the section of the routine. A flow of the routine would hold that part if the
    /// jump were a short one.
    #[allow(clippy::too_many_arguments)]
    fn goes_back<'a>(
        &mut self,
        image: &'a PeView<'a>,
        index: &CodeIndex<'a>,
        imports: &ImportTable<'a>,
        flows: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        from: u32,
        to: u32,
    ) -> Result<Result<bool, Exhaustion>, CfgError> {
        let search = crate::values::search_work(self.returns.len());
        if let Err(stop) = budget.charge_work(search, WorkKind::Query) {
            return Ok(Err(Exhaustion::Cfg(stop.resource())));
        }
        let key = (to, section_of(image, from));
        if !self.returns.contains_key(&key) {
            let va = Va(image.image_base().0 + u64::from(to));
            let work = budget.session_work();
            let flow = flows.get(image, index, imports, va, FlowOptions::LOCATE, budget);
            self.stats.flow_work += budget.session_work() - work;
            let flow = match flow {
                Ok(flow) => flow,
                Err(CfgError::InvalidStart) => return Ok(Ok(false)),
                Err(CfgError::Exhausted(resource)) => return Ok(Err(Exhaustion::Cfg(resource))),
                Err(error) => return Err(error),
            };
            if let Err(exhaustion) = self.keep_return(image, flow, from, to, budget) {
                return Ok(Err(exhaustion));
            }
        }
        let last = self.returns.get(&key).copied().flatten();
        Ok(Ok(last.is_some_and(|last| last >= from)))
    }

    /// Keeps the last code in the section of `from` where `flow`, the one of the code at `to`, goes
    /// that starts no function and that no longer reach of it would hold.
    fn keep_return(
        &mut self,
        image: &PeView<'_>,
        flow: &Flow,
        from: u32,
        to: u32,
        budget: &mut CfgBudget<'_>,
    ) -> Result<(), Exhaustion> {
        let section = section_of(image, from);
        let looks = 2 * flow.unresolved.len() as u64 * search_work(image.sections().len());
        budget
            .charge_work(looks, WorkKind::Query)
            .map_err(|stop| Exhaustion::Cfg(stop.resource()))?;
        let outs = flow.unresolved.iter();
        let last = outs
            .filter(|edge| edge.reason == UnresolvedReason::OutsideSpan && edge.limit.is_none())
            .filter_map(|edge| edge.target())
            .filter(|&target| section_of(image, target) == section && is_code(image, target))
            .max();
        self.pay_entry::<((u32, u32), Option<u32>)>(budget)?;
        self.returns.insert((to, section), last);
        Ok(())
    }

    /// Reserves the bytes of an entry of a map of the cache.
    fn pay_entry<T>(&mut self, budget: &mut CfgBudget<'_>) -> Result<(), Exhaustion> {
        let entry = size_of::<T>() as u64 * 2;
        budget
            .parent_mut()
            .reserve(entry)
            .map_err(|error| Exhaustion::Cfg(CfgStop::Budget(error).resource()))?;
        self.stats.bytes += entry;
        Ok(())
    }

    /// Refuses the body that calls the routines in `callees` when one returns with a frame linked,
    /// or may do it, as when it calls what is no code of the image (`calls_out`).
    fn refuse_a_linker<'a>(
        &mut self,
        image: &'a PeView<'a>,
        index: &CodeIndex<'a>,
        imports: &ImportTable<'a>,
        flows: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        calls_out: bool,
    ) -> Result<Result<(), BodyRefusal>, CfgError> {
        let linked = match calls_out {
            true => Ok(true),
            false => self.calls_a_linker(image, index, imports, flows, budget)?,
        };
        Ok(match linked {
            Ok(false) => Ok(()),
            Ok(true) => Err(BodyRefusal::NotExact(DegradeCause::FrameLinkedByCall)),
            Err(exhaustion) => Err(BodyRefusal::Exhausted(exhaustion)),
        })
    }

    /// What `jump`, of the routine at `from`, leaves by the code where it goes, which is read once
    /// however many routines only jump there.
    #[allow(clippy::too_many_arguments)]
    fn left_by_jump<'a>(
        &mut self,
        image: &'a PeView<'a>,
        index: &CodeIndex<'a>,
        imports: &ImportTable<'a>,
        flows: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        jump: Jump,
        from: u32,
    ) -> Result<Result<Leaves, BodyRefusal>, CfgError> {
        let refused = |stop: CfgStop| BodyRefusal::Exhausted(Exhaustion::Cfg(stop.resource()));
        let search = crate::values::search_work(self.jumps.len());
        if let Err(stop) = budget.charge_work(search, WorkKind::Query) {
            return Ok(Err(refused(stop)));
        }
        if let Some(&left) = self.jumps.get(&jump) {
            return Ok(left);
        }
        let left = self.read_where_it_jumps(image, index, imports, flows, budget, jump, from)?;
        // a cumulative quota stops the preparation
        if matches!(left, Err(BodyRefusal::Exhausted(exhaustion)) if exhaustion.spent()) {
            return Ok(left);
        }
        if let Err(exhaustion) = self.pay_entry::<(Jump, Result<Leaves, BodyRefusal>)>(budget) {
            return Ok(Err(BodyRefusal::Exhausted(exhaustion)));
        }
        self.jumps.insert(jump, left);
        Ok(left)
    }

    #[allow(clippy::too_many_arguments)]
    fn read_where_it_jumps<'a>(
        &mut self,
        image: &'a PeView<'a>,
        index: &CodeIndex<'a>,
        imports: &ImportTable<'a>,
        flows: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        jump: Jump,
        from: u32,
    ) -> Result<Result<Leaves, BodyRefusal>, CfgError> {
        let start = Va(image.image_base().0 + u64::from(jump.to));
        let flow = flows.get(image, index, imports, start, FlowOptions::LOCATE, budget);
        if !jump.is_elsewhere
            && let Some(to) = elsewhere(image, &flow)
        {
            let there = Jump {
                to,
                is_elsewhere: true,
                ..jump
            };
            let left = self.left_by_jump(image, index, imports, flows, budget, there, jump.to)?;
            if matches!(left, Err(BodyRefusal::Exhausted(_))) {
                return Ok(left);
            }
            return Ok(
                match self.goes_back(image, index, imports, flows, budget, jump.to, to)? {
                    Ok(false) => left,
                    Ok(true) => Err(BodyRefusal::Exhausted(IN_TWO_PARTS)),
                    Err(exhaustion) => Err(BodyRefusal::Exhausted(exhaustion)),
                },
            );
        }
        let flow = match flow {
            Ok(flow) => flow,
            Err(CfgError::InvalidStart) => return Ok(Ok(Leaves::default())),
            Err(CfgError::Exhausted(resource)) => {
                return Ok(Err(BodyRefusal::Exhausted(Exhaustion::Cfg(resource))));
            }
            Err(error) => return Err(error),
        };
        if jump.is_elsewhere
            && let Err(exhaustion) = self.keep_return(image, flow, from, jump.to, budget)
        {
            return Ok(Err(BodyRefusal::Exhausted(exhaustion)));
        }
        // the jump makes no calls, so the ones that count are those of the other code
        let calls_out = calls_what_is_no_code(flow);
        if let Err(exhaustion) = self.list_callees(flow, budget) {
            return Ok(Err(BodyRefusal::Exhausted(exhaustion)));
        }
        let mut left = Left::NOTHING;
        let links = jump.links_frame;
        let (body, may) =
            self.read_body_of(image, index, imports, budget, flow, links, &mut left)?;
        match body {
            Ok(facts) => left = facts.left,
            Err(BodyRefusal::NotExact(_)) => {}
            Err(refusal) => return Ok(Err(refusal)),
        }
        let leaves = Leaves { left, may };
        if !jump.exact && left.is_empty() {
            return Ok(Ok(leaves));
        }
        let refused = self.refuse_a_linker(image, index, imports, flows, budget, calls_out)?;
        Ok(refused.map(|()| leaves))
    }

    fn search_link<'a>(
        &mut self,
        budget: &mut CfgBudget<'_>,
        image: &'a PeView<'a>,
        flow: &Flow,
    ) -> Result<bool, CfgError> {
        let linked = returns_linked(budget, image, flow, &mut self.walk);
        self.stats.bytes += std::mem::take(&mut self.walk.charged);
        linked
    }

    /// Adds `told` to what is known of the routine at `rva`. An answer kept before stays.
    fn keep_link(
        &mut self,
        rva: u32,
        told: Link,
        budget: &mut CfgBudget<'_>,
    ) -> Result<(), Exhaustion> {
        if let Some(known) = self.links.get_mut(&rva) {
            known.read = known.read.or(told.read);
            known.flow = known.flow.or(told.flow);
            return Ok(());
        }
        self.pay_entry::<(u32, Link)>(budget)?;
        self.links.insert(rva, told);
        Ok(())
    }

    /// Keeps what `read` says of the frames of the routine at `rva`.
    fn keep_link_of(
        &mut self,
        rva: u32,
        read: Read,
        budget: &mut CfgBudget<'_>,
    ) -> Result<(), Exhaustion> {
        if !read.is_whole {
            return Ok(());
        }
        let told = Link {
            read: None,
            flow: Some(read.links_frame),
        };
        self.keep_link(rva, told, budget)
    }

    /// Lists in `callees` the local targets that `flow` calls.
    fn list_callees(&mut self, flow: &Flow, budget: &mut CfgBudget<'_>) -> Result<(), Exhaustion> {
        self.callees.clear();
        budget
            .charge_work(flow.calls.len() as u64, WorkKind::Query)
            .map_err(|stop| Exhaustion::Cfg(stop.resource()))?;
        let parent = budget.parent_mut();
        let held = parent.used().memory_bytes;
        let grown = parent.allocate(&mut self.callees, flow.calls.len());
        self.stats.bytes += parent.used().memory_bytes - held;
        grown.map_err(|error| Exhaustion::Cfg(CfgStop::Budget(error).resource()))?;
        self.callees
            .extend(flow.calls.iter().filter_map(|call| match target_of(call) {
                Target::Local(rva) => Some(rva),
                _ => None,
            }));
        Ok(())
    }

    /// Reads the body of `flow` ([`read_what_it_leaves`]) with what the returns of its `callees`
    /// remove, and what it may write.
    #[allow(clippy::too_many_arguments)]
    fn read_body_of<'a>(
        &mut self,
        image: &'a PeView<'a>,
        index: &CodeIndex<'a>,
        imports: &ImportTable<'a>,
        budget: &mut CfgBudget<'_>,
        flow: &Flow,
        links_frame: bool,
        left: &mut Left,
    ) -> Result<(Result<BodyFacts, BodyRefusal>, MayLeave), CfgError> {
        let refused = |exhaustion| (Err(BodyRefusal::Exhausted(exhaustion)), MayLeave::NOTHING);
        if let Err(exhaustion) = self.read_removed(image, index, imports, budget)? {
            return Ok(refused(exhaustion));
        }
        // the dataflow asks once for each call
        let search = crate::values::search_work(self.removed.len());
        if let Err(stop) = budget.charge_work(search * flow.calls.len() as u64, WorkKind::Query) {
            return Ok(refused(Exhaustion::Cfg(stop.resource())));
        }
        let removed = |call: &CallRef| match target_of(call) {
            Target::Local(rva) => self.removed.get(&rva).copied().flatten(),
            _ => None,
        };
        let redecode = budget.redecode_work();
        let first = self.writes.end();
        let list = &mut self.writes;
        let body = read_what_it_leaves(budget, image, flow, &removed, links_frame, left, list)?;
        let may = self.writes.since(first);
        self.stats.bytes += std::mem::take(&mut self.writes.charged);
        self.stats.body_redecode += budget.redecode_work() - redecode;
        Ok((body, may))
    }

    /// Reads what the returns of each of `callees` remove, once for each routine. The same reading
    /// tells whether it may link a frame.
    fn read_removed<'a>(
        &mut self,
        image: &'a PeView<'a>,
        index: &CodeIndex<'a>,
        imports: &ImportTable<'a>,
        budget: &mut CfgBudget<'_>,
    ) -> Result<Result<(), Exhaustion>, CfgError> {
        for at in 0..self.callees.len() {
            let rva = self.callees[at];
            let search = crate::values::search_work(self.removed.len());
            if let Err(stop) = budget.charge_work(search, WorkKind::Query) {
                return Ok(Err(Exhaustion::Cfg(stop.resource())));
            }
            if self.removed.contains_key(&rva) {
                continue;
            }
            let va = Va(image.image_base().0 + u64::from(rva));
            let may = may_link(budget, image, index, imports, va, false, &mut self.walk);
            self.stats.bytes += std::mem::take(&mut self.walk.charged);
            let may = match may {
                Ok(may) => may,
                Err(CfgError::Exhausted(resource)) => return Ok(Err(Exhaustion::Cfg(resource))),
                Err(error) => return Err(error),
            };
            // a reading that says that it may link one does not go to the end
            let removed = self.walk.removed().filter(|_| !may);
            if let Err(exhaustion) = self.pay_entry::<(u32, Option<u16>)>(budget) {
                return Ok(Err(exhaustion));
            }
            self.removed.insert(rva, removed);
            // the one of a routine that only jumps to its code is asked there
            if self.walk.elsewhere.is_none() {
                let told = Link {
                    read: Some(may),
                    flow: None,
                };
                if let Err(exhaustion) = self.keep_link(rva, told, budget) {
                    return Ok(Err(exhaustion));
                }
            }
        }
        Ok(Ok(()))
    }

    /// Whether one of `callees` returns with a frame that it links, which both the reading of
    /// its instructions and its flow have to say, so that the answer of a body does not depend
    /// on which of the two was asked for before. The quota that refused one of them is the
    /// answer when no callee is known to do it.
    fn calls_a_linker<'a>(
        &mut self,
        image: &'a PeView<'a>,
        index: &CodeIndex<'a>,
        imports: &ImportTable<'a>,
        flows: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
    ) -> Result<Result<bool, Exhaustion>, CfgError> {
        for at in 0..self.callees.len() {
            let rva = self.callees[at];
            let search = crate::values::search_work(self.links.len().max(self.bodies.len()));
            if let Err(stop) = budget.charge_work(search, WorkKind::Query) {
                return Ok(Err(Exhaustion::Cfg(stop.resource())));
            }
            let known = self.links.get(&rva).copied();
            // a body is kept of an exact flow only
            let is_told = known.is_some_and(|known| known.flow.is_some());
            if !is_told && self.bodies.contains_key(&rva) {
                continue;
            }
            let known = known.unwrap_or_default();
            let linked = match (known.read, known.flow) {
                (Some(false), _) | (_, Some(false)) => false,
                (Some(true), Some(true)) => true,
                _ => {
                    let va = Va(image.image_base().0 + u64::from(rva));
                    match self.link_of(image, index, imports, flows, budget, va, known) {
                        Ok(Ok(linked)) => linked,
                        Ok(Err(exhaustion)) => return Ok(Err(exhaustion)),
                        Err(CfgError::InvalidStart) => {
                            let none = Link {
                                read: None,
                                flow: Some(false),
                            };
                            if let Err(exhaustion) = self.keep_link(rva, none, budget) {
                                return Ok(Err(exhaustion));
                            }
                            false
                        }
                        Err(CfgError::Exhausted(resource)) => {
                            return Ok(Err(Exhaustion::Cfg(resource)));
                        }
                        Err(error) => return Err(error),
                    }
                }
            };
            if linked {
                return Ok(Ok(true));
            }
        }
        Ok(Ok(false))
    }

    /// Whether the routine at `va` returns with a frame that it links, with what `known` lacks
    /// asked for. Its flow is built only when its instructions say that it may link one. They
    /// are read once, and what they say is kept before the flow is asked.
    #[allow(clippy::too_many_arguments)]
    fn link_of<'a>(
        &mut self,
        image: &'a PeView<'a>,
        index: &CodeIndex<'a>,
        imports: &ImportTable<'a>,
        flows: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        va: Va,
        known: Link,
    ) -> Result<Result<bool, Exhaustion>, CfgError> {
        let rva = (va.0 - image.image_base().0) as u32;
        if known.read.is_none() {
            let may = may_link(budget, image, index, imports, va, false, &mut self.walk);
            self.stats.bytes += std::mem::take(&mut self.walk.charged);
            let may = may?;
            if let Some(to) = self.walk.elsewhere {
                return self.link_elsewhere(image, index, imports, flows, budget, rva, to);
            }
            let read = Link {
                read: Some(may),
                flow: None,
            };
            if let Err(exhaustion) = self.keep_link(rva, read, budget) {
                return Ok(Err(exhaustion));
            }
            if !may {
                return Ok(Ok(false));
            }
        }
        if let Some(linked) = known.flow {
            return Ok(Ok(linked));
        }
        let work = budget.session_work();
        let flow = flows.get(image, index, imports, va, FlowOptions::LOCATE, budget);
        self.stats.flow_work += budget.session_work() - work;
        let flow = flow?;
        let linked = self.search_link(budget, image, flow)?;
        if !linked && let Some(resource) = cut_by_quota(budget, flow)? {
            return Ok(Err(Exhaustion::Cfg(resource)));
        }
        let told = Link {
            read: None,
            flow: Some(linked),
        };
        Ok(self.keep_link(rva, told, budget).map(|()| linked))
    }

    /// [`EffectCache::link_of`] for the routine at `rva` that only jumps to its code at `to`, which
    /// is asked once however many routines only jump there.
    #[allow(clippy::too_many_arguments)]
    fn link_elsewhere<'a>(
        &mut self,
        image: &'a PeView<'a>,
        index: &CodeIndex<'a>,
        imports: &ImportTable<'a>,
        flows: &mut FlowCache,
        budget: &mut CfgBudget<'_>,
        rva: u32,
        to: u32,
    ) -> Result<Result<bool, Exhaustion>, CfgError> {
        let search = crate::values::search_work(self.links_elsewhere.len());
        if let Err(stop) = budget.charge_work(search, WorkKind::Query) {
            return Ok(Err(Exhaustion::Cfg(stop.resource())));
        }
        let linked = match self.links_elsewhere.get(&to) {
            Some(&linked) => linked,
            None => {
                let va = Va(image.image_base().0 + u64::from(to));
                let may = may_link(budget, image, index, imports, va, true, &mut self.walk);
                self.stats.bytes += std::mem::take(&mut self.walk.charged);
                let mut linked = may?;
                if linked {
                    let work = budget.session_work();
                    let flow = flows.get(image, index, imports, va, FlowOptions::LOCATE, budget);
                    self.stats.flow_work += budget.session_work() - work;
                    let flow = flow?;
                    if let Err(exhaustion) = self.keep_return(image, flow, rva, to, budget) {
                        return Ok(Err(exhaustion));
                    }
                    linked = self.search_link(budget, image, flow)?;
                    if !linked && let Some(resource) = cut_by_quota(budget, flow)? {
                        return Ok(Err(Exhaustion::Cfg(resource)));
                    }
                }
                if let Err(exhaustion) = self.pay_entry::<(u32, bool)>(budget) {
                    return Ok(Err(exhaustion));
                }
                self.links_elsewhere.insert(to, linked);
                linked
            }
        };
        match self.goes_back(image, index, imports, flows, budget, rva, to)? {
            Ok(false) => {}
            Ok(true) => return Ok(Err(IN_TWO_PARTS)),
            Err(exhaustion) => return Ok(Err(exhaustion)),
        }
        let told = Link {
            read: Some(linked),
            flow: Some(linked),
        };
        Ok(self.keep_link(rva, told, budget).map(|()| linked))
    }

    /// Combines the sources of a local target and settles its Self by the body.
    fn finish(
        &mut self,
        mut effect: CallEffect,
        facts: Option<BodyFacts>,
        result: Option<GivesBack>,
        index: &CodeIndex<'_>,
        va: Va,
        budget: &mut CfgBudget<'_>,
    ) -> Result<CallEffect, Exhaustion> {
        let table = match effect.table {
            TableInfo::Applied(row) => Some(row),
            _ => None,
        };
        let (mut fields, conflicts) = combine(table, facts.as_ref(), name_stack(effect.name));
        if fields.left.is_empty() {
            fields.left = effect.left;
        }
        fields.gives_eax = match (result, fields.gives_eax) {
            (Some(result), _) => result,
            (None, GivesBack::Unknown) => GivesBack::Unshown,
            (None, gives) => gives,
        };
        // it may go back to another place of the caller
        effect.links_frame |= facts.is_some_and(|facts| facts.stack == ReturnStack::Elsewhere);
        if let (Some(row), Some(facts)) = (table, facts.as_ref()) {
            let proven = saved_bits(facts.kept) | saved_bits(facts.kept_under_abi);
            let unrestored = saved_bits(facts.unrestored);
            self.stats.measured_body_proven += u64::from((row.kept & proven).count_ones());
            self.stats.measured_body_unproven +=
                u64::from((row.kept & !proven & !unrestored).count_ones());
            self.stats.measured_body_disagree +=
                u64::from(((row.kept & unrestored) | (row.unrestored & proven)).count_ones());
        }
        if table.is_some() && facts.is_none() {
            self.stats.measured_without_body += 1;
            if matches!(effect.body, BodyInfo::Refused(BodyRefusal::Exhausted(_))) {
                self.stats.measured_body_exhausted += 1;
            }
        }
        // a body refused by a quota leaves the default, and the name and the row stay in
        // `name`, `table` and `conflicts` as what they said
        effect.fields = if effect.refusal().is_some() {
            Fields::CONSERVATIVE
        } else {
            fields
        };
        effect.conflicts = conflicts;
        effect.self_kind = name_self(effect.name);
        let count = facts.as_ref().and_then(count_of_body);
        if let (
            Some((pops, source)),
            Some(Sourced {
                value: SelfKind::Ambiguous,
                ..
            }),
        ) = (count, effect.self_kind)
        {
            let exports = index.exports();
            budget
                .parent_mut()
                .work(search_work(exports.len()))
                .map_err(|error| Exhaustion::Cfg(CfgStop::Budget(error).resource()))?;
            let first = exports.partition_point(|export| {
                crate::look();
                export.va < va
            });
            let mut settled: Option<SelfKind> = None;
            for export in exports[first..].iter().take_while(|export| export.va == va) {
                budget
                    .parent_mut()
                    .work(1)
                    .map_err(|error| Exhaustion::Cfg(CfgStop::Budget(error).resource()))?;
                if export.kind != ExportKind::Function {
                    continue;
                }
                self.stats.names += 1;
                let kind = match signature(export.name, budget.parent_mut()).and_then(|signature| {
                    settle_self(&signature, export.name, pops, budget.parent_mut())
                }) {
                    Ok(kind) => kind,
                    Err(Stop::Bound) => SelfKind::Ambiguous,
                    Err(Stop::Budget(error)) => {
                        return Err(Exhaustion::Cfg(CfgStop::Budget(error).resource()));
                    }
                };
                settled = Some(match settled {
                    Some(other) if other != kind => SelfKind::Ambiguous,
                    _ => kind,
                });
            }
            if let Some(kind) = settled.filter(|&kind| kind != SelfKind::Ambiguous) {
                effect.self_kind = Some(Sourced::new(kind, source));
            }
        }
        Ok(effect)
    }

    /// What `name` tells. The one of a constructor does not tell whether its owner is a class or
    /// a record, and `has_vmt` answers it, given the name of the VMT, only when the two readings
    /// remove different counts. Only a class has a VMT to name.
    fn name_info(
        &mut self,
        name: &[u8],
        has_vmt: impl FnOnce(&[u8], &mut Budget) -> crate::Result<bool>,
        budget: &mut CfgBudget<'_>,
    ) -> Result<NameInfo, Exhaustion> {
        self.stats.names += 1;
        let quota = |error| Exhaustion::Cfg(CfgStop::Budget(error).resource());
        let budget = budget.parent_mut();
        let signature = match signature(name, budget) {
            Ok(signature) => signature,
            Err(Stop::Bound) => return Ok(NameInfo::Bound),
            Err(Stop::Budget(error)) => return Err(quota(error)),
        };
        let mut stack = signature.stack();
        if let Some(of_class) = signature.class_stack()
            && let Some(vmt) = constructed_class(name, budget).map_err(quota)?
            && has_vmt(vmt, budget).map_err(quota)?
        {
            stack = of_class;
        }
        Ok(NameInfo::Signature {
            completeness: signature.completeness(),
            stack,
            helper: signature.helper(),
            self_kind: signature.self_kind(),
        })
    }
}

/// The effects of a cache for the dataflow of a flow that [`EffectCache::analyse`] checked to be
/// of the image of the cache. The summary is found by the RVA of the target.
struct Bound<'c>(&'c EffectCache);

impl CallEffects for Bound<'_> {
    fn effect(&self, site: &CallRef) -> CallSummary {
        key(target_of(site))
            .and_then(|key| self.0.entries.get(&key))
            .map_or(ConservativeEffects::SUMMARY, CallEffect::summary)
    }

    fn writes(&self) -> &[MayWrite] {
        self.0.writes.all()
    }

    fn handler_ebp(&self, _flow: &Flow, frame: &ExceptionFrame) -> bool {
        self.0.handler_evidence(frame)
    }

    fn tables(&self) -> ClassTables {
        self.0.tables.clone()
    }
}

/// What is known of a routine about the frames that it returns with, by the reading of its
/// instructions and by its flow (`linked_frame`). `None` for what was not asked for.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct Link {
    read: Option<bool>,
    flow: Option<bool>,
}

/// Key of a target that needs preparation.
fn key(target: Target) -> Option<(u8, u32)> {
    match target {
        Target::Local(rva) => Some((0, rva)),
        Target::Import(slot) => Some((1, slot)),
        Target::Unresolved(_) | Target::AmbiguousImport(_) => None,
    }
}

/// The import slot of a `jmp dword [slot]` thunk at `rva`.
fn thunk_slot(image: &PeView<'_>, imports: &ImportTable<'_>, rva: u32) -> Option<u32> {
    let bytes = image.tail(Rva(rva)).ok()?;
    let [0xff, 0x25, a, b, c, d, ..] = *bytes else {
        return None;
    };
    let slot = image.va_to_rva(Va(u64::from(u32::from_le_bytes([a, b, c, d]))))?;
    imports.by_slot(slot).map(|_| slot.0)
}

/// The stack a name gives, only for a complete name.
fn name_stack(info: NameInfo) -> Option<StackKnowledge> {
    match info {
        NameInfo::Signature {
            completeness: SigCompleteness::Complete,
            stack,
            ..
        } => Some(stack),
        _ => None,
    }
}

fn name_self(info: NameInfo) -> Option<Sourced<SelfKind>> {
    match info {
        NameInfo::Signature {
            completeness,
            self_kind,
            ..
        } => Some(Sourced::new(
            self_kind,
            EffectEvidence::DecoratedName(completeness),
        )),
        _ => None,
    }
}

/// Two names at one address. The weaker completeness, the join of the stacks, and the kind of
/// Self only when both agree.
fn join_names(a: NameInfo, b: NameInfo) -> NameInfo {
    match (a, b) {
        (NameInfo::None, other) | (other, NameInfo::None) => other,
        (
            NameInfo::Signature {
                completeness: ca,
                stack: sa,
                helper: ha,
                self_kind: ka,
            },
            NameInfo::Signature {
                completeness: cb,
                stack: sb,
                helper: hb,
                self_kind: kb,
            },
        ) => NameInfo::Signature {
            completeness: if ca == cb {
                ca
            } else {
                SigCompleteness::Malformed
            },
            stack: sa.join(sb),
            helper: ha || hb,
            self_kind: if ka == kb { ka } else { SelfKind::Ambiguous },
        },
        _ => NameInfo::Bound,
    }
}

#[cfg(test)]
#[path = "effects_tests.rs"]
mod tests;
