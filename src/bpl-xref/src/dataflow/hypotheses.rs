//! Compiler hypotheses that a value of the dataflow depends on.
//!
//! Every abstract value carries the set of hypotheses its derivation used.
//! The join and every transfer unite the sets of their operands, so a fact
//! never loses a hypothesis it depends on, and a consumer can refuse a fact
//! that rests on one it does not accept.
//!
//! The dataflow does not see an address of the frame that the code copies in
//! parts through a state smaller than the address, such as the flags, a branch or
//! the status word of the x87, as `add ecx, ecx` and `adc eax, eax` repeated 32
//! times do. [`Hypothesis::PrivateFrame`] says that none is.

use std::fmt;

use crate::listed::listed;

listed! {
    /// One hypothesis. The bit order is fixed, since the sets are compared.
    #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
    pub enum Hypothesis {
        /// What the analysis takes for granted of a call. Without measured or
        /// proven preservation, the call keeps EBX, ESI, EDI and EBP, as the
        /// register convention documents. Any call that receives no frame address
        /// gives none back and leaves the stack above the bytes it removes as it
        /// was. That includes the arguments it does not remove, which the
        /// convention lets it change, so a value kept there holds only if the
        /// callee did not. It also includes that a routine leaves the stack where
        /// its `ret N` says, when its own calls keep its body from showing it.
        AbiAssumed = "abi-assumed",
        /// The body of the callee proves the preservation, or where it leaves the
        /// stack, under [`Hypothesis::AbiAssumed`] for the calls that the body
        /// makes.
        AbiBodyUnderAbi = "abi-body-under-abi",
        /// The effect comes from the measured RTL table, valid only for the
        /// routine bytes and the compiler version that were measured.
        RtlMeasured = "rtl-measured",
        /// A call that may not return returns to the next instruction. Only
        /// claims that a point is reached depend on it, so no value carries it
        /// (`State::reach_hypotheses`).
        Returns = "returns",
        /// A pointer that is not derived from the frame does not point at the
        /// incoming arguments of the function. A stack argument kept across a
        /// write through such a pointer, or across a call that may write through
        /// one, depends on it.
        NoAlias = "no-alias",
        /// The RTL routine that runs a handler of an exception frame gives it the
        /// word that the function pushed as its EBP when it opened the frame, and
        /// nothing that the code does not show changed that word. `TryFinallyExit` runs the finally body with
        /// the EBP of its caller, so the function also reaches it with the EBP
        /// that the frame saved. Only a routine known by its name, or by its bytes
        /// up to where it gives control to the handler, has it.
        EbpHandler = "ebp-handler",
        /// What the dataflow takes for granted of the frame when it keeps a position of it across
        /// a call, or across a write through a pointer that is not derived from the frame, and a
        /// register that the body of the callee gives back from its own frame. It is
        /// [`crate::program::Supposition::PrivateLocals`] for one value, and has its name. Refusing
        /// only one of the two leaves the answers that rest on the other, and
        /// [`Assumptions::named`](crate::vcall::Assumptions::named) refuses both.
        PrivateFrame = "private-locals",
    }
}

impl Hypothesis {
    const fn bit(self) -> u8 {
        1 << self as u8
    }
}

/// Set of hypotheses, ordered by inclusion. A larger set is a weaker fact.
#[derive(Clone, Copy, Default, Eq, Hash, PartialEq)]
pub struct HypothesisSet(u8);

impl HypothesisSet {
    pub const EMPTY: HypothesisSet = HypothesisSet(0);
    /// Every hypothesis, the top of the order.
    pub const ALL: HypothesisSet = HypothesisSet(u8::MAX >> (8 - Hypothesis::ALL.len()));

    pub const fn of(hypothesis: Hypothesis) -> Self {
        HypothesisSet(hypothesis.bit())
    }

    pub const fn union(self, other: HypothesisSet) -> Self {
        HypothesisSet(self.0 | other.0)
    }

    pub const fn with(self, hypothesis: Hypothesis) -> Self {
        HypothesisSet(self.0 | hypothesis.bit())
    }

    pub const fn contains(self, hypothesis: Hypothesis) -> bool {
        self.0 & hypothesis.bit() != 0
    }

    pub const fn is_subset(self, other: HypothesisSet) -> bool {
        self.0 & !other.0 == 0
    }

    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// Whether nothing else than [`Hypothesis::PrivateFrame`] is supposed. The dataflow lists that
    /// one when no address of the frame got out, so the code of the function does not contradict it.
    pub(in crate::dataflow) const fn is_of_the_frame(self) -> bool {
        self.is_subset(HypothesisSet::of(Hypothesis::PrivateFrame))
    }

    pub const fn len(self) -> u32 {
        self.0.count_ones()
    }

    pub fn iter(self) -> impl Iterator<Item = Hypothesis> {
        Hypothesis::ALL
            .into_iter()
            .filter(move |&hypothesis| self.contains(hypothesis))
    }

    pub(crate) const fn bits(self) -> u8 {
        self.0
    }

    pub(crate) const fn from_bits(bits: u8) -> Self {
        HypothesisSet(bits & Self::ALL.0)
    }
}

impl fmt::Debug for HypothesisSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}
