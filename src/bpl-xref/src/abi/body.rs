//! What the body of a callee proves about its return, read from a flow the CFG already built.
//!
//! Only an exact flow (`dataflow::flow_evidence` gives `Exact`) is read, and the reading stays
//! at depth 1. The calls of the body are not followed, so no fact here depends on the effect
//! of another routine and no cycle can arise.
//!
//! - `pops` is the immediate of the normal `ret` instructions when they all agree and the body
//!   has no jump to another function and no other exit. The terminal `ret` of a finally body
//!   (`BLOCK_FINALLY_RETURN`) returns to the continuation pushed before it, not to the caller,
//!   and is left out. That every other `ret` returns to the caller is the hypothesis of the
//!   flow itself. What those counts mean for the caller rests on `stack`.
//! - `stack` tells whether those `ret` find their return address where the call left it. The
//!   dataflow below answers it with the kept registers. `Proven` rests on no hypothesis,
//!   `UnderAbi` only on the convention for the calls of the body, which a frame restored by
//!   `mov esp, ebp` needs, and `Conflict` is a known place that is another one, or two at one
//!   point. Without a proof, the body is `Assumed` when it changes ESP only by amounts that its
//!   instructions tell (`stack_writes`), so that only its calls or the runtime that enters its
//!   handlers may have moved it, and `Unknown` when it moves it by a value, as a routine that
//!   reserves a block of the stack for its caller does.
//! - `no_return` needs more than a missing `ret`. The body has no normal `ret`, no jump to
//!   another function, no unresolved or indirect call and no other exit, so every path ends in
//!   a call that the CFG cuts (`BLOCK_NORETURN_CALL`, `RaiseExcept` or `RaiseAgain`) or never
//!   ends. A return through an exception is not a normal return.
//! - `unrestored` holds the registers of EBX, ESI, EDI and EBP that the body writes while it
//!   cannot give the entry value back. That is the case when no instruction writes the register
//!   with a value read from memory (`pop`, `leave`, `popad`, a load), or when no instruction reads
//!   the register at all, so the body never kept its value anywhere. It is evidence against the
//!   convention. A read and a reload are needed for a restore but prove none. An instruction that
//!   reads the register and loads from memory in one step, such as `add ebx, [eax]`, counts as
//!   both, so `add ebx, [eax]; ret` is not in `unrestored` by this alone. The dataflow below adds
//!   the registers that some reached `ret` has with another value
//!   (`dataflow::KeptAtReturns::lost`), such as the EBX of a body that saves it and then loads
//!   another one, and, in a body that calls nothing, each one that it writes and that some `ret`
//!   is not shown to have. When the body does not show where its `ret` find ESP and its calls do
//!   not explain it, they may leave by another stack, as the switch of a fiber does, and other
//!   code may give the registers back later or not. Then the dataflow proves none kept. A body
//!   that calls nothing and moves ESP by a value too has every register that it writes in
//!   `unrestored` (`ReturnStack::Moved` or `Conflict` with `StackWrites::Other`), and any other
//!   one only the ones that no instruction reads (`unread`). ESP moves by a value when it takes
//!   the received EBP, or one that the dataflow does not show to be an address of the stack of the
//!   call (`dataflow::KeptAtReturns::switches`).
//! - `caller_frame` tells that some path from the entry uses the EBP that the body receives,
//!   so the body works by the frame pointer of its caller, as a routine written in assembly
//!   to share the code of others does. That is a read of EBP before the whole register is
//!   written, or a read of `[ebp]` while EBP is the frame that `push ebp; mov ebp, esp` or
//!   `enter` set, where the received value is. A write that may not happen, such as
//!   `cmovcc`, ends neither. A `push ebp`, a `pushad` or an `enter` of up to one level only
//!   saves it and does not count, and neither does an operation whose result does not depend
//!   on it, such as `xor ebp, ebp`, or one that reads only its low half. Any other store of
//!   it does. An instruction whose accesses are not described counts as a read of the
//!   received one. The paths follow every edge of the flow, the ones to the handlers
//!   included. The convention stays assumed for a body that only leaves the EBP it received
//!   to a routine that it calls or jumps to, or that takes the saved one from the stack in
//!   another way, such as `push ebp; pop eax` or a read through ESP.
//! - `uses` holds the registers of EAX, ECX and EDX whose entry value the block of the entry reads,
//!   which every execution of the body does. A `push` may only make room, and does not count.
//! - `kept` and `kept_under_abi` come from the dataflow of the body, every call of it under
//!   `ConservativeEffects`, with the bytes that it removes when a reading of the returns of the
//!   routine called tells them (`linked_frame::Walk::removed`), which rest on `AbiAssumed`. An
//!   analysis of the flow itself gives the same facts for a body without calls (`with_proof`). A
//!   register is kept when every normal `ret` that some path reaches holds its entry value,
//!   `kept` when that value rests on no hypothesis and `kept_under_abi` when it rests only on
//!   `AbiAssumed`, the convention for the calls of the body. Any other hypothesis, such as
//!   `NoAlias` for a store through an unknown pointer, proves nothing. A body that writes none of
//!   the four, nor memory but by a `push`, nor ESP but by its calls and returns, and has no
//!   exception handler and no call of an unresolved target needs no dataflow. They are `kept` when
//!   it has no call and `kept_under_abi` otherwise. The proof needs a normal `ret`, no jump to
//!   another function, no other exit and every register access described, which no instruction
//!   that gives the control to other code has ([`Instruction::hands_over`]), and a register it
//!   proves kept is not in `unrestored`, as a restore from another register shows. A body whose
//!   dataflow is not exact proves no register kept. A quota that stops the dataflow refuses the
//!   body (`BodyRefusal::Exhausted`), as one that stops its reading does, since with more budget
//!   the facts could differ. The whole body is refused, the `pops` that the reading alone gives
//!   included. The dataflow of the proof has the ceilings of a flow of its own, so a function pays
//!   them besides those of its own analysis.

use crate::PeView;
use crate::cfg::{
    BLOCK_FINALLY_RETURN, BLOCK_NORETURN_CALL, BasicBlock, CallKind, CallRef, CfgBudget, CfgError,
    CfgResource, EDGE_EXC_HANDLER, FaultSite, Flow, RedecodeKind, Visit, WorkKind, search_work,
};
use crate::dataflow::{
    Asks, FlowEvidence, GivesBack, Hypothesis, HypothesisSet, KeptAtReturns, Left, Writes,
    evidence_before_jumps, flow_evidence, kept_at_returns,
};
use crate::locate::Exhaustion;
use crate::semantics::ops::may_keep_destination;
use crate::x86::{
    FlowControl, GprMask, Instruction, MemoryOperand, Mnemonic, OpAccess, OperandKind, Register,
};

/// Work of reading the edges and the unresolved references of one block or flow.
const READ_WORK: u64 = 1;

/// The callee-saved registers, in the order of `crate::x86::GprMask`.
pub const SAVED: [Register; 4] = [Register::EBX, Register::ESI, Register::EDI, Register::EBP];

/// The bit of EBP in a `crate::x86::GprMask`.
const EBP_BIT: u16 = 1 << crate::dataflow::EBP;

/// The bits of the three registers that every call may change.
const VOLATILE: u16 =
    1 << crate::dataflow::EAX | 1 << crate::dataflow::ECX | 1 << crate::dataflow::EDX;

/// How a body changes ESP other than by its calls and returns.
#[derive(Clone, Copy, Debug, Default, Eq, Ord, PartialEq, PartialOrd)]
pub enum StackWrites {
    #[default]
    None,
    /// It writes the word at ESP, the return address while nothing moves ESP, or it moves ESP
    /// only by amounts that its instructions tell, such as a `push` or `add esp, 8`, or back to
    /// its frame, such as `mov esp, ebp` or `leave`, when EBP holds nothing else in the body.
    Counted,
    /// By another value too, such as `sub esp, eax`.
    Other,
}

/// Where the normal returns of a body leave ESP, apart from the bytes that they remove.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum ReturnStack {
    /// Where the call found it, with no hypothesis.
    Proven,
    /// The same under the convention for the calls of the body.
    UnderAbi,
    /// Not proven, and only the calls of the body, the runtime that enters its handlers or an
    /// instruction whose accesses are not described may have moved it by an amount that the
    /// body does not tell. The `ret` leaves it there if the routines called and the body itself
    /// follow the convention, also when a loop or two paths that meet left it unknown before a
    /// call.
    Assumed,
    /// The body moves it by an amount that is not known and makes a call, or where it is rests on
    /// more than the convention.
    #[default]
    Unknown,
    /// The body makes no call and the dataflow, which follows all of it, does not show where it
    /// is.
    Moved,
    /// Two paths of the body leave it at known places that differ, or one leaves it elsewhere.
    Conflict,
    /// A `ret` finds a known address that is not the one of the call, and so it goes to another
    /// place than the one after it, or the body does with its stack what the dataflow does not
    /// follow (`dataflow/strays.rs`).
    Elsewhere,
}

/// Facts of an exact body.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct BodyFacts {
    /// Normal `ret` instructions.
    pub returns: u32,
    /// Bytes every normal `ret` removes besides the return address, when there is at least one,
    /// they all agree and the body has no jump to another function and no other exit.
    pub pops: Option<u16>,
    /// The same count when the normal `ret` instructions agree, jumps to another function or
    /// not. Its paths are a part of the body, so a source that states another count is
    /// contradicted even when `pops` is `None`.
    pub ret_pops: Option<u16>,
    /// Two normal `ret` instructions remove different counts.
    pub pops_conflict: bool,
    /// Where those `ret` instructions find their return address, which the counts rest on.
    pub stack: ReturnStack,
    /// Whether any of what the dataflow found of the kept registers and of the stack rests on
    /// [`Hypothesis::PrivateFrame`], which `kept`, `kept_under_abi` and `stack` do not say.
    pub private: bool,
    pub stack_writes: StackWrites,
    /// The returns of a body without calls leave ESP at places that differ, or at another one than
    /// that of the call ([`ReturnStack::Conflict`]), so no count tells where it is after it.
    pub uncounted: bool,
    /// Jumps to another function.
    pub tails: u32,
    /// Calls whose target the flow does not resolve, indirect calls included.
    pub unresolved_calls: u32,
    /// Blocks without a normal successor that end neither in a normal `ret` nor in a call the CFG
    /// cuts, such as a finally terminal whose continuation the flow lacks.
    pub other_exits: u32,
    /// Blocks that end in a call the CFG cuts.
    pub noreturn_calls: u32,
    pub no_return: bool,
    /// EBX, ESI, EDI and EBP written by some instruction of the body.
    pub written: GprMask,
    /// Instructions whose accesses are not described ([`is_described`]), or that give the
    /// control to other code ([`Instruction::hands_over`]), which may write a register that
    /// `written` lacks.
    pub incomplete_accesses: u32,
    /// EBX, ESI, EDI and EBP written while the body cannot give their entry value back, that one of
    /// its returns has with another value, or that a body without calls is not shown to give back.
    pub unrestored: GprMask,
    /// The ones of `unrestored` that no instruction reads, so the body has their entry value
    /// nowhere.
    pub unread: GprMask,
    /// EBX, ESI, EDI and EBP that every reached normal return gives back, with no hypothesis.
    pub kept: GprMask,
    /// The same, resting only on the convention for the calls of the body.
    pub kept_under_abi: GprMask,
    /// Some path from the entry reads the EBP of the caller other than to save it, before the
    /// body sets EBP or from the word of its own frame that saved it.
    pub caller_frame: bool,
    /// ESP may take the value of EBP while that is what the body received there or a word of the
    /// stack, so only the dataflow tells whether it is still the stack of the call.
    pub pops_frame: bool,
    /// The body has an `enter`, after which the dataflow does not follow ESP.
    pub enters: bool,
    /// The body writes through a register or may push above its return address, so `left` was
    /// searched for.
    pub leaves: bool,
    /// The values that every reached normal return leaves for certain by what the body received.
    pub left: Left,
    /// The body writes all of EAX with something that is not a load of the module, so what its
    /// returns have there needs the dataflow.
    pub sets_result: bool,
    /// Some block that returns ends with a load of the module or what a call gave in EAX, or with a
    /// part of it written after the whole, so the returns do not show one thing there.
    pub loses_result: bool,
    /// Some instruction of it writes a part of EAX.
    pub writes_result: bool,
    /// What every reached normal return has in EAX.
    pub gives_eax: GivesBack,
    /// No instruction writes in memory but by a push below the return address, and nothing else
    /// runs before the body returns.
    pub writes_nothing: bool,
    /// Some instruction other than a push or a call writes in memory.
    pub stores: bool,
    /// EAX, ECX and EDX that the block of the entry reads before it writes them, other than to push
    /// them, so the body uses what it receives there.
    pub uses: GprMask,
    pub instructions: u64,
}

/// Why a body proves nothing.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BodyRefusal {
    /// The flow is not exact for the dataflow, with its cause.
    NotExact(crate::dataflow::DegradeCause),
    /// A quota stopped the flow or its reading.
    Exhausted(Exhaustion),
}

/// Reads the facts of `flow`. The flow must be the one of the callee, built with exception
/// frames and jump tables. Decoding is charged as a semantic re-decode, the rest as query work.
pub fn read_body<'a>(
    budget: &mut CfgBudget<'_>,
    image: &'a PeView<'a>,
    flow: &Flow,
) -> Result<Result<BodyFacts, BodyRefusal>, CfgError> {
    read_calling(budget, image, flow, &|_| None, &mut Writes::default())
}

/// [`read_body`] when `removed` gives the bytes that the routine of a call takes out of the stack.
/// What the body may write in what it received is added to `list`.
pub(crate) fn read_calling<'a>(
    budget: &mut CfgBudget<'_>,
    image: &'a PeView<'a>,
    flow: &Flow,
    removed: &dyn Fn(&CallRef) -> Option<u16>,
    list: &mut Writes,
) -> Result<Result<BodyFacts, BodyRefusal>, CfgError> {
    match flow_evidence(flow) {
        FlowEvidence::Exact => match read_facts(budget, image, flow)? {
            Ok(facts) => prove_kept(budget, image, flow, removed, facts, list),
            Err(refusal) => Ok(Err(refusal)),
        },
        FlowEvidence::Degraded(cause) => Ok(Err(BodyRefusal::NotExact(cause))),
        FlowEvidence::Incomplete(exhaustion) => Ok(Err(BodyRefusal::Exhausted(exhaustion))),
    }
}

impl BodyFacts {
    /// Whether the body is only a jump to other code.
    pub(crate) fn only_jumps(&self) -> bool {
        self.instructions == 1 && self.tails == 1
    }
}

/// What the body of `flow` leaves when it is not exact only for its jumps to code that no strong
/// evidence shows to start a function, or for its writes by `fs`. Nothing else is told of such a body.
pub(crate) fn left_before_jumps<'a>(
    budget: &mut CfgBudget<'_>,
    image: &'a PeView<'a>,
    flow: &Flow,
    removed: &dyn Fn(&CallRef) -> Option<u16>,
    list: &mut Writes,
) -> Result<Result<Left, BodyRefusal>, CfgError> {
    if let Err(stop) = budget.charge_work(flow.blocks.len() as u64, WorkKind::Query) {
        return Ok(Err(BodyRefusal::Exhausted(Exhaustion::Cfg(
            stop.resource(),
        ))));
    }
    let empty = flow.blocks.iter().any(|block| block.instruction_count == 0);
    if empty || evidence_before_jumps(flow) != FlowEvidence::Exact {
        return Ok(Ok(Left::NOTHING));
    }
    Ok(match read_facts(budget, image, flow)? {
        // the registers that it keeps are not told
        Ok(facts) if !facts.leaves => Ok(Left::NOTHING),
        Ok(facts) => prove_kept(budget, image, flow, removed, facts, list)?.map(|facts| facts.left),
        Err(refusal) => Err(refusal),
    })
}

/// Reads the facts of `flow` whatever its evidence. Only the measurement of the RTL table, which
/// states its own conditions, uses a flow that is not exact.
pub(crate) fn read_facts<'a>(
    budget: &mut CfgBudget<'_>,
    image: &'a PeView<'a>,
    flow: &Flow,
) -> Result<Result<BodyFacts, BodyRefusal>, CfgError> {
    if let Err(stop) = budget.charge_work(read_work(flow), WorkKind::Query) {
        return Ok(Err(BodyRefusal::Exhausted(Exhaustion::Cfg(
            stop.resource(),
        ))));
    }
    let mut reader = BodyReader::new(budget, image, flow);
    for (at, block) in flow.blocks.iter().enumerate() {
        let walk = budget.visit_block(image, flow, block, RedecodeKind::Semantic, |instruction| {
            reader.instruction(at, instruction);
            Visit::Continue
        });
        match walk {
            Ok(_) => {}
            Err(error) => {
                reader.discard(budget);
                return match error {
                    CfgError::Exhausted(resource) => {
                        Ok(Err(BodyRefusal::Exhausted(Exhaustion::Cfg(resource))))
                    }
                    error => Err(error),
                };
            }
        }
    }
    let facts = reader.finish(budget)?;
    Ok(facts.map_err(|resource| BodyRefusal::Exhausted(Exhaustion::Cfg(resource))))
}

/// `facts` of the exact `flow` with the registers that its dataflow proves kept, by the rules of
/// the module. The dataflow is charged to `budget` as an analysis, and a quota that stops it
/// refuses the body.
pub(crate) fn prove_kept(
    budget: &mut CfgBudget<'_>,
    image: &PeView<'_>,
    flow: &Flow,
    removed: &dyn Fn(&CallRef) -> Option<u16>,
    facts: BodyFacts,
    list: &mut Writes,
) -> Result<Result<BodyFacts, BodyRefusal>, CfgError> {
    let found = match plan(flow, &facts) {
        Plan::Dataflow => {
            let mut found = kept_at_returns(budget, image, flow, removed, facts.asks(), list)?;
            // what the calls are supposed to remove does not say that the body returns elsewhere
            let is_denied = match &found {
                Ok(found) => found.as_ref().is_none_or(|found| found.elsewhere),
                Err(_) => false,
            };
            if is_denied {
                if let Err(stop) = budget.charge_work(flow.calls.len() as u64, WorkKind::Query) {
                    let exhaustion = Exhaustion::Cfg(stop.resource());
                    return Ok(Err(BodyRefusal::Exhausted(exhaustion)));
                }
                if flow.calls.iter().any(|call| removed(call).is_some()) {
                    found = kept_at_returns(budget, image, flow, &|_| None, facts.asks(), list)?;
                }
            }
            match found {
                Ok(found) => found,
                Err(exhaustion) => return Ok(Err(BodyRefusal::Exhausted(exhaustion))),
            }
        }
        _ => None,
    };
    Ok(Ok(with_proof(flow, facts, found)))
}

/// `facts` with the registers kept, from `found` when the proof needs the dataflow, which
/// [`prove_kept`] or the analysis of the flow itself (`dataflow::kept_in_program`) gives.
pub(crate) fn with_proof(
    flow: &Flow,
    mut facts: BodyFacts,
    found: Option<KeptAtReturns>,
) -> BodyFacts {
    if facts.pops_frame && found.as_ref().is_none_or(|found| found.switches) {
        facts.stack_writes = StackWrites::Other;
    }
    // what is left when no proof tells more
    let calls = !flow.calls.is_empty() || facts.incomplete_accesses != 0 || has_handlers(flow);
    let unproven = if calls && facts.stack_writes < StackWrites::Other {
        ReturnStack::Assumed
    } else {
        ReturnStack::Unknown
    };
    match plan(flow, &facts) {
        Plan::Nothing => facts.stack = unproven,
        Plan::Direct { kept, under_abi } => {
            facts.kept = kept;
            facts.kept_under_abi = under_abi;
            if !calls && !facts.writes_result {
                facts.gives_eax = GivesBack::Received;
            }
            facts.stack = if calls {
                ReturnStack::Assumed
            } else {
                ReturnStack::Proven
            };
        }
        Plan::Dataflow if facts.tails != 0 => {
            let elsewhere = found.as_ref().is_some_and(|found| found.elsewhere);
            facts.stack = match elsewhere {
                true => ReturnStack::Elsewhere,
                false => unproven,
            };
            facts.left = found.map_or(Left::NOTHING, |found| found.left);
        }
        Plan::Dataflow => {
            let Some(found) = found else {
                facts.stack = ReturnStack::Conflict;
                // The known place may be of another stack.
                if !calls {
                    facts.unrestored = facts.lost_with_stack();
                    facts.uncounted = true;
                }
                return facts;
            };
            if found.elsewhere {
                facts.stack = ReturnStack::Elsewhere;
                return facts;
            }
            if found.reached == 0 {
                facts.stack = unproven;
                return facts;
            }
            let convention = HypothesisSet::of(Hypothesis::AbiAssumed);
            let mut private = false;
            let mut rest = |found: HypothesisSet| {
                private |= found.contains(Hypothesis::PrivateFrame);
                let others = found.iter().filter(|&one| one != Hypothesis::PrivateFrame);
                others.fold(HypothesisSet::EMPTY, HypothesisSet::with)
            };
            facts.stack = match found.stack.map(&mut rest) {
                Some(hypotheses) if hypotheses.is_empty() => ReturnStack::Proven,
                Some(hypotheses) if hypotheses.is_subset(convention) => ReturnStack::UnderAbi,
                Some(_) => ReturnStack::Unknown,
                None if calls || facts.enters => unproven,
                None => ReturnStack::Moved,
            };
            facts.left = found.left;
            facts.gives_eax = found.gives_eax;
            if matches!(facts.stack, ReturnStack::Unknown | ReturnStack::Moved) {
                // The `ret` may leave by another stack, as the switch of a fiber does. Then the
                // caller goes on when other code comes back, with what that code leaves.
                facts.unrestored = match facts.stack {
                    ReturnStack::Moved => facts.lost_with_stack(),
                    _ => facts.unread,
                };
                return facts;
            }
            for (at, (register, kept)) in SAVED.into_iter().zip(found.kept).enumerate() {
                if found.lost >> at & 1 != 0 && facts.written.contains(register) {
                    facts.unrestored.insert(register);
                }
                match kept.map(&mut rest) {
                    Some(hypotheses) if hypotheses.is_empty() => facts.kept.insert(register),
                    Some(hypotheses) if hypotheses.is_subset(convention) => {
                        facts.kept_under_abi.insert(register)
                    }
                    // Nothing but the body itself may have given the register back.
                    None if !calls => {
                        facts.unrestored.insert(register);
                        continue;
                    }
                    _ => continue,
                }
                facts.unrestored.remove(register);
            }
            facts.private = private;
        }
    }
    facts
}

/// What the proof of the kept registers of a body needs.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Plan {
    /// The body proves nothing.
    Nothing,
    /// No instruction but a call or a return writes ESP or a callee-saved register, and no
    /// handler receives them unknown.
    Direct {
        kept: GprMask,
        under_abi: GprMask,
    },
    Dataflow,
}

/// The plan of the proof for `facts` of `flow`, by the rules of the module.
pub(crate) fn plan(flow: &Flow, facts: &BodyFacts) -> Plan {
    plan_of(
        flow,
        facts,
        facts.incomplete_accesses,
        facts.written.0,
        facts.leaves || facts.needs_result(),
    )
}

fn plan_of(flow: &Flow, facts: &BodyFacts, incomplete: u32, written: u16, leaves: bool) -> Plan {
    if facts.other_exits != 0 || incomplete != 0 {
        return Plan::Nothing;
    }
    if facts.tails != 0 {
        // the other code may change any register, and only the numbers left before it are read
        return if leaves {
            Plan::Dataflow
        } else {
            Plan::Nothing
        };
    }
    if facts.returns == 0 {
        return Plan::Nothing;
    }
    let mut saved = GprMask::default();
    for register in SAVED {
        saved.insert(register);
    }
    let handlers = has_handlers(flow);
    // a write may change the return address or a register that a push saved, and a call by a
    // register may be of a routine that nobody read
    let plain = facts.stack_writes == StackWrites::None
        && !handlers
        && !leaves
        && !facts.stores
        && facts.unresolved_calls == 0;
    if written & saved.0 == 0 && plain {
        // only the calls may change them
        let none = GprMask::default();
        return if flow.calls.is_empty() {
            Plan::Direct {
                kept: saved,
                under_abi: none,
            }
        } else {
            Plan::Direct {
                kept: none,
                under_abi: saved,
            }
        };
    }
    Plan::Dataflow
}

fn has_handlers(flow: &Flow) -> bool {
    flow.edges.iter().any(|edge| edge.kind == EDGE_EXC_HANDLER)
}

/// Query work of reading the edges and the unresolved references of `flow`, apart from the
/// decoding of its blocks.
pub(crate) fn read_work(flow: &Flow) -> u64 {
    READ_WORK * (flow.blocks.len() as u64 + flow.unresolved.len() as u64 + 1)
}

/// What an instruction does with the EBP that the body received, while EBP still holds it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ReceivedUse {
    Nothing,
    Reads,
    Writes,
}

/// What EBP is at a point of a body, by the way that reached it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
enum Frame {
    /// The one that the body received.
    Received,
    /// The same, and ESP is at the copy that a `push ebp` left.
    Pushed,
    /// The address of that copy, the frame of the body.
    Own,
    /// Another value.
    Lost,
    /// A use of the frame of the caller came before.
    Used,
}

/// What EBP may be at the start of a block that is worth following.
const STARTS: [Frame; 3] = [Frame::Received, Frame::Pushed, Frame::Own];

impl Frame {
    fn bit(self) -> u8 {
        1 << self as u8
    }

    fn step(self, instruction: &Instruction) -> Self {
        let operands = instruction.operands();
        let is = |at: usize, register| {
            operands.get(at).map(|operand| operand.kind) == Some(OperandKind::Register(register))
        };
        match (self, instruction.mnemonic) {
            (Frame::Lost | Frame::Used, _) => self,
            (Frame::Own, Mnemonic::Leave) => Frame::Received,
            (Frame::Own, Mnemonic::Pop | Mnemonic::Popad) => self,
            (Frame::Own, _) if reads_saved(instruction) => Frame::Used,
            (Frame::Own, Mnemonic::Mov) if is(0, Register::EBP) && is(1, Register::ESP) => self,
            (Frame::Own, _) if replaces(instruction, Register::EBP) => Frame::Lost,
            (Frame::Own, _) => self,
            // the levels past the first are copied from the frame of the caller
            (_, Mnemonic::Enter) => match operands.get(1).map(|operand| operand.kind) {
                Some(OperandKind::Immediate { value: 0 | 1, .. }) => Frame::Own,
                _ => Frame::Used,
            },
            (_, Mnemonic::Push) if is(0, Register::EBP) => Frame::Pushed,
            (Frame::Pushed, Mnemonic::Mov) if is(0, Register::EBP) && is(1, Register::ESP) => {
                Frame::Own
            }
            _ => match received_use(instruction) {
                ReceivedUse::Reads => Frame::Used,
                ReceivedUse::Writes => Frame::Lost,
                ReceivedUse::Nothing
                    if instruction.access.write_gpr.contains(Register::ESP)
                        && !may_keep(instruction, Register::ESP) =>
                {
                    Frame::Received
                }
                ReceivedUse::Nothing => self,
            },
        }
    }
}

/// Whether `instruction`, which writes `register`, may leave it as it was, as a `cmovcc` whose
/// condition is false does.
fn may_keep(instruction: &Instruction, register: Register) -> bool {
    instruction.access.conditional_write_gpr.contains(register)
        || may_keep_destination(instruction.mnemonic)
}

/// Whether `instruction` writes the whole `register` whatever happens. Only such a write ends
/// the search for a use of the value that it held.
fn replaces(instruction: &Instruction, register: Register) -> bool {
    instruction.access.write_gpr32.contains(register) && !may_keep(instruction, register)
}

/// Whether `instruction` reads the word at EBP, which in the frame of the body is the EBP that
/// it saved.
fn reads_saved(instruction: &Instruction) -> bool {
    instruction.operands().iter().any(|operand| {
        let OperandKind::Memory(memory) = operand.kind else {
            return false;
        };
        memory.base == Register::EBP
            && memory.index == Register::None
            && memory.displacement == 0
            && matches!(
                operand.access,
                OpAccess::Read | OpAccess::ReadWrite | OpAccess::ReadCondWrite | OpAccess::CondRead
            )
    })
}

/// What EBP is at the end of a block, for each of [`STARTS`].
#[derive(Clone, Copy)]
struct BlockFrames {
    after: [Frame; STARTS.len()],
    /// The bits of the starts that the search took.
    taken: u8,
}

/// The facts of a body built from its instructions, given in the order of `Flow::blocks` with
/// the index of their block, whoever decodes them. [`read_facts`] decodes the blocks itself, and
/// the analysis of a flow that decodes them anyway hands them over in the same order.
pub(crate) struct BodyReader<'f> {
    flow: &'f Flow,
    facts: BodyFacts,
    pops: Option<u16>,
    written: u16,
    restorable: u16,
    read: u16,
    incomplete: u32,
    /// The block being read, how many of its instructions were seen, and the last one.
    block: usize,
    seen: u32,
    last: Option<(FlowControl, Mnemonic, u16)>,
    /// What the block left in EAX is not told by its instructions.
    lost: bool,
    /// The body sets ESP from EBP.
    to_frame: bool,
    /// The body gives EBP a value that is neither its frame nor a word of its stack.
    ebp_as_data: bool,
    /// EBP has what the body received, or a word of the stack, at this point of the block.
    popped: bool,
    /// Whether an instruction puts in memory, through a register, a register, a number or a value
    /// of its own.
    writes: bool,
    /// Bytes that the instructions of the block moved ESP up by so far, from the last address that
    /// EBP gave it if any. The calls do not count, since nothing that a body writes after one is
    /// certain.
    raised: i32,
    /// Whether a push may write above the return address.
    pushes_above: bool,
    /// Blocks read to their end.
    done: usize,
    /// What each block does with EBP, empty when a quota refused its memory.
    frames: Result<Vec<BlockFrames>, CfgResource>,
    /// The bits of what EBP may be at the end of some block that has a successor, and of
    /// `Used`, for each of [`STARTS`].
    ends: [u8; STARTS.len()],
    /// The block of the entry of the flow.
    entry: Option<usize>,
    /// The bits of EAX, ECX and EDX that the block of the entry did not write yet.
    fresh: u16,
}

impl<'f> BodyReader<'f> {
    /// A reader for `flow`, which is of `image`. It holds a few bytes of temporary memory per
    /// block until [`BodyReader::finish`] or [`BodyReader::discard`]. A quota that refuses it refuses
    /// the facts at the end, and not the reading.
    pub(crate) fn new(budget: &mut CfgBudget<'_>, image: &PeView<'_>, flow: &'f Flow) -> Self {
        debug_assert!(flow.unresolved.is_sorted_by_key(|edge| edge.site_rva));
        let untouched = BlockFrames {
            after: STARTS,
            taken: 0,
        };
        let frames = match budget.reserve_temp(frames_bytes(flow)) {
            Ok(()) => Ok(vec![untouched; flow.blocks.len()]),
            Err(stop) => Err(stop.resource()),
        };
        Self {
            flow,
            facts: BodyFacts {
                tails: flow
                    .unresolved
                    .iter()
                    .filter(|edge| edge.is_jump_out())
                    .count() as u32,
                unresolved_calls: flow
                    .calls
                    .iter()
                    .filter(|call| matches!(call.kind, CallKind::Unresolved(_)))
                    .count() as u32,
                ..BodyFacts::default()
            },
            pops: None,
            written: 0,
            restorable: 0,
            read: 0,
            incomplete: 0,
            block: 0,
            seen: 0,
            last: None,
            lost: false,
            to_frame: false,
            ebp_as_data: false,
            popped: false,
            writes: false,
            raised: 0,
            pushes_above: false,
            done: 0,
            frames,
            ends: [0; STARTS.len()],
            entry: image
                .va_to_rva(flow.key.start)
                .and_then(|rva| flow.block_starts().binary_search(&rva.0).ok()),
            fresh: VOLATILE,
        }
    }

    /// Gives back the memory of a reading that stopped before its end.
    pub(crate) fn discard(self, budget: &mut CfgBudget<'_>) {
        if self.frames.is_ok() {
            budget.release_temp(frames_bytes(self.flow), FaultSite::DataflowTemp);
        }
    }

    /// One instruction of the block at `at` of `Flow::blocks`.
    pub(crate) fn instruction(&mut self, at: usize, instruction: &Instruction) {
        if at != self.block || self.seen == 0 {
            self.block = at;
            self.seen = 0;
            self.last = None;
            self.lost = false;
            self.popped = self.entry == Some(at);
            self.raised = 0;
        }
        if self.entry == Some(at) {
            if instruction.mnemonic != Mnemonic::Push {
                self.facts.uses.0 |= instruction.access.read_gpr.0 & self.fresh;
            }
            // What comes after a call reads what the callee left.
            let calls = matches!(
                instruction.flow,
                FlowControl::Call | FlowControl::IndirectCall
            );
            self.fresh = if calls {
                0
            } else {
                self.fresh & !all_writes(instruction)
            };
        }
        let (writes, restores) = saved_writes(instruction);
        self.read |= saved_reads(instruction);
        self.incomplete += u32::from(!is_described(instruction));
        self.written |= writes;
        self.restorable |= restores;
        self.facts.stack_writes = self.facts.stack_writes.max(stack_writes(instruction));
        self.facts.enters |= instruction.mnemonic == Mnemonic::Enter;
        let by_ebp = sets_stack_by_ebp(instruction);
        self.to_frame |= by_ebp;
        self.facts.pops_frame |= by_ebp && self.popped;
        if writes & EBP_BIT != 0 {
            use Mnemonic as M;
            self.popped = matches!(instruction.mnemonic, M::Pop | M::Popad | M::Leave);
        }
        self.ebp_as_data |= sets_ebp_as_data(instruction);
        self.writes |= writes_through(instruction);
        self.facts.writes_result |= instruction.access.write_gpr.contains(Register::EAX);
        let sets = sets_result(instruction);
        self.facts.sets_result |= sets;
        let calls = matches!(
            instruction.flow,
            FlowControl::Call | FlowControl::IndirectCall
        );
        if calls || instruction.access.write_gpr.contains(Register::EAX) {
            self.lost = !sets;
        }
        // ESP only gets above the entry when some block raises it more than it lowers it.
        let pushes = matches!(
            instruction.mnemonic,
            Mnemonic::Push | Mnemonic::Pushad | Mnemonic::Pushfd
        );
        self.pushes_above |= pushes && self.raised > 0;
        self.facts.stores |= !pushes && !calls && writes_memory(instruction);
        self.raised = raised(self.raised, instruction);
        if let Ok(frames) = &mut self.frames {
            for frame in &mut frames[at].after {
                *frame = frame.step(instruction);
            }
        }
        self.last = Some((
            instruction.flow,
            instruction.mnemonic,
            ret_immediate(instruction),
        ));
        self.seen += 1;
        let block = &self.flow.blocks[at];
        if self.seen == u32::from(block.instruction_count) {
            self.pushes_above |= block.edge_count > 0 && self.raised > 0;
            self.facts.pops_frame |= block.edge_count > 0 && self.popped;
            if let Ok(frames) = &self.frames {
                for (ends, frame) in self.ends.iter_mut().zip(frames[at].after) {
                    if block.edge_count > 0 || frame == Frame::Used {
                        *ends |= frame.bit();
                    }
                }
            }
            self.end_block(block);
            self.seen = 0;
        }
    }

    fn end_block(&mut self, block: &BasicBlock) {
        let flow = self.flow;
        let facts = &mut self.facts;
        let first = block.edge_first as usize;
        let normal = flow.edges[first..first + usize::from(block.edge_count)]
            .iter()
            .any(|edge| edge.kind != EDGE_EXC_HANDLER);
        facts.instructions += u64::from(block.instruction_count);
        self.done += 1;
        let Some((control, mnemonic, immediate)) = self.last else {
            return;
        };
        let finally = block.flags & BLOCK_FINALLY_RETURN != 0;
        if control == FlowControl::Return && mnemonic == Mnemonic::Ret && !finally {
            facts.returns += 1;
            facts.loses_result |= self.lost;
            match self.pops {
                None => self.pops = Some(immediate),
                Some(other) if other != immediate => facts.pops_conflict = true,
                Some(_) => {}
            }
        } else if !normal {
            if block.flags & BLOCK_NORETURN_CALL != 0 {
                facts.noreturn_calls += 1;
            } else if !is_tail(flow, block.start_rva, block.len) {
                facts.other_exits += 1;
            }
        }
    }

    /// Whether the proof of the kept registers needs the dataflow, once every block was read
    /// to its end, as [`plan`] tells for the facts.
    pub(crate) fn needs_dataflow(&self) -> bool {
        self.complete()
            && plan_of(
                self.flow,
                &self.facts,
                self.incomplete,
                self.written,
                self.leaves() || self.facts.needs_result(),
            ) == Plan::Dataflow
    }

    /// What the proof of the kept registers asks the dataflow besides them.
    pub(crate) fn asks(&self) -> Asks {
        Asks {
            leaves: self.leaves(),
            switches: self.facts.pops_frame && self.to_frame,
            ..Asks::default()
        }
    }

    /// Whether the body may leave a known value in what it received.
    fn leaves(&self) -> bool {
        self.writes || self.pushes_above || self.facts.stack_writes == StackWrites::Other
    }

    /// Whether every block of the flow was read to its end.
    pub(crate) fn complete(&self) -> bool {
        self.done == self.flow.blocks.len()
    }

    /// The facts, once every block was read to its end, or the quota that refused the memory or
    /// the work of the search for the uses of the received EBP.
    pub(crate) fn finish(
        mut self,
        budget: &mut CfgBudget<'_>,
    ) -> Result<Result<BodyFacts, CfgResource>, CfgError> {
        let found = match &mut self.frames {
            Ok(frames) => {
                let entry = self
                    .entry
                    .ok_or(CfgError::Internal("flow entry is no block start"));
                let found = entry
                    .map(|entry| uses_caller_frame(budget, self.flow, entry, frames, self.ends));
                budget.release_temp(frames_bytes(self.flow), FaultSite::DataflowTemp);
                found?
            }
            Err(resource) => Err(*resource),
        };
        self.facts.caller_frame = match found {
            Ok(found) => found,
            Err(resource) => return Ok(Err(resource)),
        };
        if self
            .flow
            .blocks
            .iter()
            .any(|block| block.instruction_count == 0)
        {
            return Err(CfgError::Internal("an exact flow with an empty block"));
        }
        if self.done != self.flow.blocks.len() {
            return Err(CfgError::Internal("a body read before its end"));
        }
        self.facts.leaves = self.leaves();
        let writes = self.facts.stores || self.pushes_above || self.incomplete != 0;
        let runs_more = !self.flow.calls.is_empty()
            || self.facts.unresolved_calls != 0
            || has_handlers(self.flow);
        let facts = &mut self.facts;
        facts.ret_pops = self.pops.filter(|_| !facts.pops_conflict);
        // another exit may leave with another count
        facts.pops = facts
            .ret_pops
            .filter(|_| facts.tails == 0 && facts.other_exits == 0);
        facts.no_return = facts.returns == 0
            && facts.tails == 0
            && facts.unresolved_calls == 0
            && facts.other_exits == 0;
        facts.written = GprMask(self.written);
        if self.to_frame && self.ebp_as_data {
            facts.stack_writes = StackWrites::Other;
        }
        facts.pops_frame &= self.to_frame;
        facts.writes_nothing = !writes
            && !runs_more
            && facts.pops.is_some()
            && facts.stack_writes != StackWrites::Other;
        facts.incomplete_accesses = self.incomplete;
        // a reload may restore only a value the body read, and even then nothing is proven
        facts.unrestored = GprMask(self.written & !(self.restorable & self.read));
        facts.unread = GprMask(self.written & !self.read);
        Ok(Ok(self.facts))
    }
}

/// Bytes of what the blocks of `flow` do with EBP.
fn frames_bytes(flow: &Flow) -> u64 {
    (flow.blocks.len() * size_of::<BlockFrames>()) as u64
}

/// Whether a path of `flow` from the block `entry` uses the frame of the caller, by the EBP
/// that the body received or by the copy that it saved. The ends of the blocks, taken in any
/// order, settle most bodies. Otherwise each block is taken at most once for each value that
/// EBP may have there, with one search per edge, which is charged before.
fn uses_caller_frame(
    budget: &mut CfgBudget<'_>,
    flow: &Flow,
    entry: usize,
    frames: &mut [BlockFrames],
    ends: [u8; STARTS.len()],
) -> Result<bool, CfgResource> {
    let first = frames[entry].after[Frame::Received as usize];
    let mut reached = first.bit();
    if first != Frame::Used {
        // each turn but the last adds one of the starts
        for _ in STARTS {
            for (start, ends) in STARTS.into_iter().zip(ends) {
                if reached & start.bit() != 0 {
                    reached |= ends;
                }
            }
        }
    }
    if first == Frame::Used || reached & Frame::Used.bit() == 0 {
        return Ok(first == Frame::Used);
    }
    // the entry is taken with the received one, whatever the ends give
    let reached = reached | Frame::Received.bit();
    let starts = STARTS
        .into_iter()
        .filter(|start| reached & start.bit() != 0)
        .count();
    let blocks = flow.blocks.len();
    let work = blocks as u64 + flow.edges.len() as u64 * (search_work(blocks) + 1);
    budget
        .charge_work(work * starts as u64, WorkKind::Query)
        .map_err(|stop| stop.resource())?;
    let states = blocks * starts;
    let bytes = (states * size_of::<(u32, Frame)>()) as u64;
    budget.reserve_temp(bytes).map_err(|stop| stop.resource())?;
    let mut pending = Vec::with_capacity(states);
    pending.push((entry as u32, first));
    frames[entry].taken |= Frame::Received.bit();
    let mut found = false;
    'search: while let Some((at, end)) = pending.pop() {
        if end == Frame::Lost {
            continue;
        }
        let block = &flow.blocks[at as usize];
        let first = block.edge_first as usize;
        for edge in &flow.edges[first..first + usize::from(block.edge_count)] {
            let Ok(target) = flow.block_starts().binary_search(&edge.target_rva) else {
                continue;
            };
            let block = &mut frames[target];
            if block.taken & end.bit() != 0 {
                continue;
            }
            block.taken |= end.bit();
            let after = block.after[end as usize];
            if after == Frame::Used {
                found = true;
                break 'search;
            }
            pending.push((target as u32, after));
        }
    }
    budget.release_temp(bytes, FaultSite::DataflowTemp);
    Ok(found)
}

/// What `instruction` does with the received EBP. A partial or a conditional write leaves
/// a part of it. An operand of 16 bits uses no address, which needs the high half too. A
/// `pop ebp` or a `popad` before any other write may give back the EBP that the body saved, so
/// it settles nothing.
fn received_use(instruction: &Instruction) -> ReceivedUse {
    let operand = |at: usize| instruction.operands().get(at).map(|operand| operand.kind);
    let of = |at, register| operand(at) == Some(OperandKind::Register(register));
    match instruction.mnemonic {
        Mnemonic::Pushad | Mnemonic::Popad => return ReceivedUse::Nothing,
        Mnemonic::Push | Mnemonic::Pop if !matches!(operand(0), Some(OperandKind::Memory(_))) => {
            return ReceivedUse::Nothing;
        }
        _ => {}
    }
    let writes = replaces(instruction, Register::EBP);
    // The access of `xor ebp, ebp` and `sub ebp, ebp` lists no read.
    let constant = match (instruction.mnemonic, operand(1)) {
        (Mnemonic::Or, Some(OperandKind::Immediate { value, .. })) => value == u32::MAX,
        (Mnemonic::And, Some(OperandKind::Immediate { value, .. })) => value == 0,
        (Mnemonic::Sbb, _) => of(0, Register::EBP) && of(1, Register::EBP),
        _ => false,
    };
    let kinds = || instruction.operands().iter().map(|operand| operand.kind);
    let half = kinds().any(|kind| kind == OperandKind::Register(Register::BP))
        && !kinds().any(|kind| match kind {
            OperandKind::Memory(memory) => [Register::EBP, Register::BP]
                .iter()
                .any(|&register| memory.base == register || memory.index == register),
            _ => false,
        });
    if saved_reads(instruction) & EBP_BIT != 0 && !(writes && constant) && !half {
        ReceivedUse::Reads
    } else if writes {
        ReceivedUse::Writes
    } else {
        ReceivedUse::Nothing
    }
}

/// Whether `operand` is memory at a constant distance of `register`.
fn is_position(operand: Option<OperandKind>, register: Register) -> bool {
    matches!(
        operand,
        Some(OperandKind::Memory(memory))
            if memory.base == register && memory.index == Register::None
    )
}

/// How far up ESP is after `instruction`, given where it was before, from the
/// address that EBP has once it gives one. Only what [`StackWrites::Counted`]
/// tells counts.
fn raised(before: i32, instruction: &Instruction) -> i32 {
    use Mnemonic as M;
    let operand = |at: usize| instruction.operands().get(at).map(|operand| operand.kind);
    if sets_stack_by_ebp(instruction) {
        return match operand(1) {
            Some(OperandKind::Memory(memory)) => memory.displacement as i32,
            _ => 0,
        };
    }
    let esp = operand(0) == Some(OperandKind::Register(Register::ESP));
    before.saturating_add(match (instruction.mnemonic, operand(1)) {
        (M::Push | M::Pushfd | M::Enter, _) => -4,
        (M::Pushad, _) => -32,
        (M::Pop | M::Popfd, _) => 4,
        (M::Popad, _) => 32,
        (M::Inc, _) if esp => 1,
        (M::Dec, _) if esp => -1,
        (M::Add, Some(OperandKind::Immediate { value, .. })) if esp => value as i32,
        (M::Sub, Some(OperandKind::Immediate { value, .. })) if esp => {
            (value as i32).saturating_neg()
        }
        (M::Lea, Some(OperandKind::Memory(memory))) if esp => memory.displacement as i32,
        _ => 0,
    })
}

/// Whether `instruction` gives ESP the value of EBP, or a constant distance of it.
fn sets_stack_by_ebp(instruction: &Instruction) -> bool {
    let operand = |at: usize| instruction.operands().get(at).map(|operand| operand.kind);
    let is = |at, register| operand(at) == Some(OperandKind::Register(register));
    match instruction.mnemonic {
        Mnemonic::Leave => true,
        Mnemonic::Mov => is(0, Register::ESP) && is(1, Register::EBP),
        Mnemonic::Lea => is(0, Register::ESP) && is_position(operand(1), Register::EBP),
        _ => false,
    }
}

/// Whether `instruction` gives EBP another value than ESP or a word of the stack.
fn sets_ebp_as_data(instruction: &Instruction) -> bool {
    let operand = |at: usize| instruction.operands().get(at).map(|operand| operand.kind);
    let is = |at, register| operand(at) == Some(OperandKind::Register(register));
    saved_writes(instruction).0 & EBP_BIT != 0
        && !match instruction.mnemonic {
            Mnemonic::Enter | Mnemonic::Leave | Mnemonic::Pop | Mnemonic::Popad => true,
            Mnemonic::Mov => is(0, Register::EBP) && is(1, Register::ESP),
            Mnemonic::Lea => is(0, Register::EBP) && is_position(operand(1), Register::ESP),
            _ => false,
        }
}

/// Whether `instruction` writes the word at ESP by an address from ESP.
fn writes_at_esp(instruction: &Instruction) -> bool {
    instruction.operands().iter().any(|operand| {
        matches!(operand.kind, OperandKind::Memory(memory)
            if memory.base == Register::ESP && (memory.displacement as i32) < 4)
            && !matches!(
                operand.access,
                OpAccess::Read | OpAccess::CondRead | OpAccess::None
            )
    })
}

/// How `instruction` changes ESP or the word there, `None` for a call or a return.
fn stack_writes(instruction: &Instruction) -> StackWrites {
    let access = &instruction.access;
    let written = access.write_gpr.0 | access.conditional_write_gpr.0;
    if !GprMask(written).contains(Register::ESP)
        || matches!(
            instruction.flow,
            FlowControl::Call | FlowControl::IndirectCall | FlowControl::Return
        )
    {
        return if writes_at_esp(instruction) {
            StackWrites::Counted
        } else {
            StackWrites::None
        };
    }
    let operand = |at: usize| instruction.operands().get(at).map(|operand| operand.kind);
    let esp = |at| operand(at) == Some(OperandKind::Register(Register::ESP));
    let immediate = matches!(operand(1), Some(OperandKind::Immediate { .. }));
    let counted = match instruction.mnemonic {
        Mnemonic::Push
        | Mnemonic::Pushad
        | Mnemonic::Popad
        | Mnemonic::Pushfd
        | Mnemonic::Popfd
        | Mnemonic::Enter => true,
        Mnemonic::Pop => !esp(0),
        Mnemonic::Add | Mnemonic::Sub => esp(0) && immediate,
        Mnemonic::Inc | Mnemonic::Dec => esp(0),
        Mnemonic::Lea => is_position(operand(1), Register::ESP) || sets_stack_by_ebp(instruction),
        _ => sets_stack_by_ebp(instruction),
    };
    if counted {
        StackWrites::Counted
    } else {
        StackWrites::Other
    }
}

/// Whether the block ends with a jump to other code. The references come in the order of their
/// blocks, so the ones of a block follow each other.
fn is_tail(flow: &Flow, start: u32, len: u16) -> bool {
    let end = start.saturating_add(u32::from(len));
    let first = flow.unresolved.partition_point(|edge| {
        crate::look();
        edge.site_rva < start
    });
    let own = flow.unresolved[first..].iter();
    let mut own = own.take_while(|edge| edge.site_rva < end);
    own.any(|edge| {
        crate::look();
        edge.is_jump_out()
    })
}

/// Whether every register and memory that `instruction` may change is known. The decoder has no
/// room for the eight words of a `pushad` or a `popad`, which the dataflow follows one by one.
fn is_described(instruction: &Instruction) -> bool {
    instruction.lists_its_changes()
        || matches!(instruction.mnemonic, Mnemonic::Pushad | Mnemonic::Popad)
}

/// Whether `instruction` writes in memory, by an operand or not.
fn writes_memory(instruction: &Instruction) -> bool {
    let writes = |access| {
        use OpAccess as A;
        matches!(
            access,
            A::Write | A::CondWrite | A::ReadWrite | A::ReadCondWrite
        )
    };
    let mut operands = instruction.operands().iter();
    operands.any(|one| matches!(one.kind, OperandKind::Memory(_)) && writes(one.access))
        || (instruction.access.implicit_memory().iter()).any(|one| writes(one.access))
}

/// Whether `instruction` may write in memory through a register or in the data of the image.
fn writes_through(instruction: &Instruction) -> bool {
    // The block of the thread is told apart (`strays`).
    let is_told = |memory: &MemoryOperand| {
        (memory.base, memory.index) != (Register::None, Register::None)
            || !matches!(memory.segment, Register::FS | Register::GS)
    };
    let reads = |access| {
        use OpAccess as A;
        matches!(access, A::Read | A::CondRead | A::NoMemAccess | A::None)
    };
    instruction
        .operands()
        .iter()
        .any(|operand| match &operand.kind {
            OperandKind::Memory(memory) => is_told(memory) && !reads(operand.access),
            _ => false,
        })
}

impl BodyFacts {
    /// What the proof asks the dataflow besides the registers.
    fn asks(&self) -> Asks {
        Asks {
            leaves: self.leaves,
            switches: self.pops_frame,
            ..Asks::default()
        }
    }

    /// The registers that a body with no calls does not give back when its `ret` may leave by
    /// another stack.
    fn lost_with_stack(&self) -> GprMask {
        match self.stack_writes {
            StackWrites::Other => self.written,
            _ => self.unread,
        }
    }

    /// Whether what the returns have in EAX needs the dataflow. Nothing says it of a body that ends
    /// in other code.
    fn needs_result(&self) -> bool {
        self.sets_result && !self.loses_result && self.tails == 0
    }
}

/// Whether `instruction` writes all of EAX with something that is not a load of the module.
fn sets_result(instruction: &Instruction) -> bool {
    use Mnemonic as M;
    if !instruction.access.write_gpr32.contains(Register::EAX) {
        return false;
    }
    match (instruction.mnemonic, instruction.operands()) {
        (M::Mov | M::Movzx | M::Movsx, [_, from]) => {
            !matches!(from.kind, OperandKind::Memory(memory)
            if !matches!(memory.base, Register::EBP | Register::ESP))
        }
        _ => true,
    }
}

fn ret_immediate(instruction: &Instruction) -> u16 {
    match instruction.operands().first().map(|operand| operand.kind) {
        Some(OperandKind::Immediate { value, .. }) => value as u16,
        _ => 0,
    }
}

/// Bits of the callee-saved registers that `instruction` may read, all of them when the decoder
/// did not describe its accesses fully or it gives the control to other code.
fn saved_reads(instruction: &Instruction) -> u16 {
    let access = &instruction.access;
    let mut saved = GprMask::default();
    for register in SAVED {
        saved.insert(register);
    }
    if !instruction.lists_its_changes() {
        return saved.0;
    }
    (access.read_gpr.0 | access.conditional_read_gpr.0) & saved.0
}

/// Bits of the registers that `instruction` may write any part of.
fn all_writes(instruction: &Instruction) -> u16 {
    let access = &instruction.access;
    access.write_gpr.0
        | access.write_gpr8.0
        | access.write_gpr16.0
        | access.write_gpr32.0
        | access.conditional_write_gpr.0
}

/// Bits of the callee-saved registers that `instruction` writes, and of those it writes with a
/// value that may come from memory.
fn saved_writes(instruction: &Instruction) -> (u16, u16) {
    let access = &instruction.access;
    let any = all_writes(instruction);
    let mut saved = GprMask::default();
    for register in SAVED {
        saved.insert(register);
    }
    let writes = any & saved.0;
    if writes == 0 {
        return (0, 0);
    }
    let reads_memory = instruction.operands().iter().any(|operand| {
        matches!(operand.kind, OperandKind::Memory(_))
            && matches!(
                operand.access,
                OpAccess::Read | OpAccess::ReadWrite | OpAccess::ReadCondWrite | OpAccess::CondRead
            )
    }) || access.implicit_memory().iter().any(|memory| {
        matches!(
            memory.access,
            OpAccess::Read | OpAccess::ReadWrite | OpAccess::ReadCondWrite | OpAccess::CondRead
        )
    }) || !instruction.lists_its_changes();
    (writes, if reads_memory { writes } else { 0 })
}

#[cfg(test)]
#[path = "body_tests.rs"]
mod tests;
