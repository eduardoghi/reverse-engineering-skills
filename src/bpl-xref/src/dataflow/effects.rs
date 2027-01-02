//! What a call does to the registers, the meeting point with the ABI.
//!
//! The dataflow never reads names. A [`CallEffects`] implementation tells,
//! for each call site of a flow, which registers the call destroys, which it
//! keeps and on what evidence, how much stack the callee removes and whether
//! it returns. [`ConservativeEffects`] assumes only the register convention.
//! A register that is in neither `clobbers` nor `preserved` is destroyed, and
//! a register in both is destroyed too, so no missing or contradictory
//! information ever keeps a value. A destroyed register may hold any value,
//! its old one included.

use std::sync::Arc;

use super::domain::{EBP, EBX, EDI, ESI, ESP, Gpr};
use super::hypotheses::{Hypothesis, HypothesisSet};
use super::left::Left;
use super::may::{MayLeave, MayWrite};
use crate::cfg::{CallRef, ExceptionFrame, Flow};
use crate::x86::GprMask;

/// Why a register keeps its value across a call.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Preservation {
    /// Measured in the RTL table, valid under its conditions (adds
    /// `RtlMeasured`).
    Measured,
    /// Proven by the body of the callee, with no assumption about the calls
    /// it makes (adds nothing).
    BodyProven,
    /// Proven by the body of the callee, assuming the convention for the
    /// calls it makes (adds `AbiBodyUnderAbi`).
    BodyProvenUnderAbi,
    /// Only the register convention says so (adds `AbiAssumed`, which also
    /// supposes that the callee leaves the stack arguments it does not
    /// remove as they were).
    Assumed,
}

impl Preservation {
    /// The hypothesis that a value kept on this evidence depends on.
    pub fn hypotheses(self) -> HypothesisSet {
        match self {
            Preservation::Measured => HypothesisSet::of(Hypothesis::RtlMeasured),
            Preservation::BodyProven => HypothesisSet::EMPTY,
            Preservation::BodyProvenUnderAbi => HypothesisSet::of(Hypothesis::AbiBodyUnderAbi),
            Preservation::Assumed => HypothesisSet::of(Hypothesis::AbiAssumed),
        }
    }
}

/// Bytes that the callee removes from the stack beyond the return address.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum StackDelta {
    CalleePops(u16),
    Unknown,
    /// The callee links an exception frame that it leaves in the stack of its
    /// caller, so its address stays in the chain of frames. How many bytes it
    /// removes is not taken from any source, and any position may change
    /// there and later. Only the analysis gives it, to the call of
    /// `ClassCreate` in a constructor.
    LinksFrame,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum CallFlow {
    Returns,
    /// The call may not return. The next instruction stays a successor, the
    /// values after it hold for the executions where it returns, and the
    /// points after it are marked as reached only if it returns
    /// (`State::needs_return`).
    MayNotReturn,
    /// Only the CFG cuts the successor of a call (`BLOCK_NORETURN_CALL`).
    /// When a summary says so and the CFG still has the successor, the
    /// dataflow treats it as `MayNotReturn`.
    NoReturn,
}

/// The effect of one call on the registers and the stack.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CallSummary {
    /// Registers whose value is unknown after the call, the results included.
    /// The callee may write them on some paths only, so the old value stays
    /// possible.
    pub clobbers: GprMask,
    /// Registers that hold a result, `Origin(site, CallResult)` after the
    /// call. They are destroyed like the clobbers.
    pub result: GprMask,
    /// EBX, ESI, EDI and EBP with the evidence of their preservation.
    pub preserved: [(Gpr, Preservation); 4],
    pub stack: StackDelta,
    pub flow: CallFlow,
    /// Hypotheses that the stack delta depends on, added after the call to
    /// ESP and, since the count says which arguments the callee reads, to the
    /// results, the destroyed registers and the memory. A delta measured in
    /// the RTL carries `RtlMeasured`, one proven by the body is empty, one
    /// assumed or proven under the convention carries `AbiAssumed` or
    /// `AbiBodyUnderAbi`. A delta that is not a count makes ESP `TopF` and does
    /// not use the field, so `ConservativeEffects` leaves it empty.
    pub stack_hypotheses: HypothesisSet,
    /// The callee works in the frame of its caller, by the frame pointer that
    /// it receives in EBP, so it may write any stack position and keep the
    /// address of one. The convention does not hold there, whatever else
    /// says so.
    pub caller_frame: bool,
    /// What the proof of the registers that the body of the callee keeps rests on besides the
    /// convention ([`Hypothesis::PrivateFrame`]).
    pub proof: HypothesisSet,
    /// What the callee leaves for certain in what it receives.
    pub left: Left,
    /// What the callee may write in what it receives, on some path.
    pub may: MayLeave,
    /// The callee writes nothing in memory but below the frame of its caller.
    pub writes_nothing: bool,
    /// The callee may leave ESP over the frame of its caller, since its body calls nothing and
    /// does not show where its returns find it. Then nothing is supposed of where the caller
    /// writes by the stack after the call.
    pub moves_stack: bool,
    /// What its body shows that it gives back in EAX. A constructor that gives back a class made no
    /// object.
    pub gives_eax: GivesBack,
    /// EAX, ECX and EDX that the body of the callee uses as it receives them.
    pub uses: GprMask,
}

/// What a body shows that every return has in EAX.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum GivesBack {
    #[default]
    Unknown,
    /// Something that the body, which was read, does not show.
    Unshown,
    /// What it received there.
    Received,
    Number(u32),
    /// The address of a dword of the module where the block of the return put this number last.
    Object(u32),
    /// One of the two, by the path.
    NumberOrReceived(u32),
    ObjectOrReceived(u32),
}

impl GivesBack {
    /// What both of two ways show. Two that differ in more than what was received show nothing.
    pub(crate) fn join(self, other: Self) -> Self {
        use GivesBack as G;
        match (self, other) {
            (one, other) if one == other => one,
            (G::Received, G::Number(at) | G::NumberOrReceived(at))
            | (G::Number(at) | G::NumberOrReceived(at), G::Received) => G::NumberOrReceived(at),
            (G::Received, G::Object(table) | G::ObjectOrReceived(table))
            | (G::Object(table) | G::ObjectOrReceived(table), G::Received) => {
                G::ObjectOrReceived(table)
            }
            (G::Number(one), G::NumberOrReceived(other))
            | (G::NumberOrReceived(one), G::Number(other))
                if one == other =>
            {
                G::NumberOrReceived(one)
            }
            (G::Object(one), G::ObjectOrReceived(other))
            | (G::ObjectOrReceived(one), G::Object(other))
                if one == other =>
            {
                G::ObjectOrReceived(one)
            }
            _ => G::Unknown,
        }
    }
}

impl CallSummary {
    /// What a register kept on `preservation`, one of `preserved`, depends on.
    pub fn keeping(&self, preservation: Preservation) -> HypothesisSet {
        let own = preservation.hypotheses();
        match preservation {
            Preservation::BodyProven | Preservation::BodyProvenUnderAbi => own.union(self.proof),
            Preservation::Measured | Preservation::Assumed => own,
        }
    }

    /// The effect of `call` when its target has this one, which the dataflow
    /// uses. `TryFinallyExit` runs a finally body of the caller, which works
    /// in the frame of the caller and may write any register but EBP. Nothing
    /// comes back from a call to the next instruction, and the word that it
    /// pushed is still there.
    pub fn at(mut self, call: &CallRef) -> Self {
        if call.runs_finally {
            self.caller_frame = true;
            self.clobbers.0 |= 1 << EBX | 1 << ESI | 1 << EDI;
            self.writes_nothing = false;
            self.gives_eax = GivesBack::Unknown;
        }
        if call.goes_to_the_next() {
            self.stack = StackDelta::Unknown;
            self.stack_hypotheses = HypothesisSet::EMPTY;
            self.gives_eax = GivesBack::Unknown;
            self.uses = GprMask(0);
        }
        self
    }
}

/// Where the tables of some classes start and end, as [`CallEffects::tables`] has them.
pub type ClassTables = Arc<Vec<(u32, u32)>>;

/// Effects of the calls of a flow, asked once per call site.
pub trait CallEffects {
    /// The effect of the target. The dataflow adds to it what the call itself
    /// tells ([`CallSummary::at`]).
    fn effect(&self, site: &CallRef) -> CallSummary;

    /// The writes that [`CallSummary::may`] is a part of.
    fn writes(&self) -> &[MayWrite] {
        &[]
    }

    /// Whether the RTL routine of the stub of `frame`, a frame of `flow`, has
    /// the evidence of `EbpHandler`, so its handlers receive the frame
    /// pointer that the frame saved. None by default.
    fn handler_ebp(&self, _flow: &Flow, _frame: &ExceptionFrame) -> bool {
        false
    }

    /// The tables of the classes of the image, each by where it starts and ends, in order and apart
    /// from each other, for a reader that asks whether the function writes in one. None by default.
    fn tables(&self) -> ClassTables {
        ClassTables::default()
    }
}

/// The default of the ABI without any measurement. EAX, ECX and EDX are
/// destroyed, EAX holds the result, EBX, ESI, EDI and EBP are kept only
/// under the convention, the stack delta is unknown and the call may not
/// return.
#[derive(Clone, Copy, Debug, Default)]
pub struct ConservativeEffects;

impl ConservativeEffects {
    pub const SUMMARY: CallSummary = CallSummary {
        clobbers: GprMask(0b1101),
        result: GprMask(0b0001),
        preserved: [
            (EBX, Preservation::Assumed),
            (ESI, Preservation::Assumed),
            (EDI, Preservation::Assumed),
            (EBP, Preservation::Assumed),
        ],
        stack: StackDelta::Unknown,
        flow: CallFlow::MayNotReturn,
        stack_hypotheses: HypothesisSet::EMPTY,
        caller_frame: false,
        proof: HypothesisSet::EMPTY,
        left: Left::NOTHING,
        may: MayLeave::NOTHING,
        writes_nothing: false,
        moves_stack: false,
        gives_eax: GivesBack::Unknown,
        uses: GprMask(0),
    };
}

impl CallEffects for ConservativeEffects {
    fn effect(&self, _site: &CallRef) -> CallSummary {
        Self::SUMMARY
    }
}

/// The summary of a call instruction that the flow has no reference for,
/// which only a partial flow can hold. Every register is destroyed. Its
/// `preserved` names only ESP, which the stack field governs, so it keeps
/// nothing.
pub(crate) const UNKNOWN_CALL: CallSummary = CallSummary {
    clobbers: GprMask(0xff),
    result: GprMask(0),
    preserved: [(ESP, Preservation::Assumed); 4],
    stack: StackDelta::Unknown,
    flow: CallFlow::MayNotReturn,
    stack_hypotheses: HypothesisSet::EMPTY,
    caller_frame: false,
    proof: HypothesisSet::EMPTY,
    left: Left::NOTHING,
    may: MayLeave::NOTHING,
    writes_nothing: false,
    moves_stack: false,
    gives_eax: GivesBack::Unknown,
    uses: GprMask(0),
};
