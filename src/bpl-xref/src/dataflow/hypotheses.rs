//! Compiler hypotheses that a value of the dataflow depends on.
//!
//! Every abstract value carries the set of hypotheses its derivation used.
//! The join and every transfer unite the sets of their operands, so a fact
//! never loses a hypothesis it depends on, and a consumer can refuse a fact
//! that rests on one it does not accept.
//!
//! One condition of every value has no hypothesis. The code of the function
//! copies no address of its frame in parts through a state smaller than the
//! address, such as the flags, a branch or the status word of the x87, as
//! `add ecx, ecx` and `adc eax, eax` repeated 32 times do. After such a copy a
//! value may be wrong and list nothing, so a consumer that shows values states
//! it (README, Local dataflow).

use std::fmt;

/// One hypothesis. The bit order is fixed, since the sets are compared.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Hypothesis {
    /// What the analysis takes for granted of a call (H-ABI). Without
    /// measured or proven preservation, the call keeps EBX, ESI, EDI and
    /// EBP, as the register convention documents. Any call that receives no
    /// frame address gives none back and leaves the stack above the bytes it
    /// removes as it was. That includes the arguments it does not remove,
    /// which the convention lets it change, so a value kept there holds only
    /// if the callee did not. It also includes that a routine leaves the stack
    /// where its `ret N` says, when its own calls keep its body from showing
    /// it.
    AbiAssumed,
    /// The body of the callee proves the preservation, or where it leaves the
    /// stack, assuming H-ABI for the calls that the body makes.
    AbiBodyUnderAbi,
    /// The effect comes from the measured RTL table, valid only for the
    /// routine bytes and the compiler version that were measured.
    RtlMeasured,
    /// A call that may not return returns to the next instruction
    /// (H-RETORNA). Only claims that a point is reached depend on it, so no
    /// value carries it (`State::reach_hypotheses`).
    Returns,
    /// A pointer that is not derived from the frame does not point at the
    /// incoming arguments of the function (H-NOALIAS). A stack argument
    /// kept across a write through such a pointer, or across a call that
    /// may write through one, depends on it.
    NoAlias,
    /// The RTL routine that runs a handler of an exception frame gives it the
    /// word that the function pushed as its EBP when it opened the frame, and
    /// nothing changed that word (H-EBP-HANDLER). `TryFinallyExit` runs the
    /// finally body with the EBP of its caller, so the function also reaches
    /// it with the EBP that the frame saved. Only a routine known by its name,
    /// or by its bytes up to where it gives control to the handler, has it.
    EbpHandler,
}

impl Hypothesis {
    pub const ALL: [Hypothesis; 6] = [
        Hypothesis::AbiAssumed,
        Hypothesis::AbiBodyUnderAbi,
        Hypothesis::RtlMeasured,
        Hypothesis::Returns,
        Hypothesis::NoAlias,
        Hypothesis::EbpHandler,
    ];

    const fn bit(self) -> u8 {
        1 << self as u8
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Hypothesis::AbiAssumed => "abi-assumed",
            Hypothesis::AbiBodyUnderAbi => "abi-body-under-abi",
            Hypothesis::RtlMeasured => "rtl-measured",
            Hypothesis::Returns => "returns",
            Hypothesis::NoAlias => "no-alias",
            Hypothesis::EbpHandler => "ebp-handler",
        }
    }
}

/// Set of hypotheses, ordered by inclusion. A larger set is a weaker fact.
#[derive(Clone, Copy, Default, Eq, Hash, PartialEq)]
pub struct HypothesisSet(u8);

impl HypothesisSet {
    pub const EMPTY: HypothesisSet = HypothesisSet(0);
    /// Every hypothesis, the top of the order.
    pub const ALL: HypothesisSet = HypothesisSet(0x3f);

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
