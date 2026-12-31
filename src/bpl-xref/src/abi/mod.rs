//! Delphi 32-bit calling ABI as far as a Borland decorated name states it.
//!
//! `signature` decodes a name such as `@Sysutils@IntToStr$qqri` and places each declared
//! parameter in a register or a stack slot by the convention the name encodes. The name never
//! codes the return type, so a `Signature` holds no result location. A constructor is the only
//! routine known to return a value (the object in EAX), kept as a fact of the name.
//!
//! The layout only states what the measured rules support. Whenever a location depends on
//! something the name does not say (a hidden result, the size of a named type, the reading of
//! Self), it is `Loc::Unknown`, and the stack the callee removes is a `Range` or `Unknown`.
//! Effects of a call (registers destroyed or kept, stack, return) come from `effects`, which
//! joins the name with the RTL table (`rtl_table`) and with what the body of a local callee
//! proves (`body`), and implements `crate::dataflow::CallEffects`. They also tell which callees are
//! the routines that clear, initialize or copy managed values (`managed`).

mod body;
mod constructor;
mod demangle;
mod effects;
mod handlers;
mod linked_frame;
mod managed;
pub mod rtl_table;
mod signature;

#[cfg(test)]
pub(crate) use body::read_work;
pub use body::{BodyFacts, BodyRefusal, ReturnStack, SAVED, StackWrites, read_body};
pub(crate) use body::{BodyReader, with_proof};
pub(crate) use constructor::{ConstructorFrame, constructor_frame};
pub(crate) use demangle::head;
pub use demangle::{Grammar, MAX_DEPTH, MAX_PARAMS, TRUNCATION_FLOOR};
pub(crate) use effects::{AS_CLASS, Owed};
pub use effects::{
    BodyInfo, CallEffect, Conflicts, EffectCache, EffectEvidence, EffectStats, Fields, NameInfo,
    Sourced, TableInfo, Target, VOLATILE, combine, target_of,
};
pub(crate) use managed::managed_type;
pub(crate) use signature::{after_flag, interface};
pub use signature::{settle_self, signature};

use crate::Error;
use crate::x86::Register;

/// Calling convention coded after `$q` in the name. Pascal and safecall have no measured name
/// form, so the decoder never produces them.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CallConv {
    Register,
    Stdcall,
    Cdecl,
    Pascal,
    Safecall,
}

/// How much of the routine the name describes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SigCompleteness {
    /// Every byte follows the grammar and the name is shorter than the linker cut.
    Complete,
    /// The name has the length of the names the linker cut (`TRUNCATION_FLOOR` bytes or more)
    /// and is not RTTI. Parameters may be missing or altered, so none has a location and the
    /// stack is unknown. A shorter name that ends inside a token is `Malformed`.
    Truncated,
    /// The bytes do not follow the Borland grammar, including names without the leading `@`.
    Malformed,
    /// RTTI (`$xp$`), a VMT or a variable. Never said of a name that may have lost its marker.
    NotFunction,
}

/// Role of EAX on entry as far as the name tells it. Locations of parameters are separate,
/// see `Signature::params`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SelfKind {
    /// The routine has no Self.
    None,
    /// EAX holds the object instance.
    Instance,
    /// EAX holds a class reference that the name lists as its first parameter. `signature` never
    /// gives it, since a class method and an instance method taking a `TClass` decorate alike
    /// (`Ambiguous`). It is the reading another source, such as the callee body, may settle.
    MetaclassFirstParam,
    /// More than one role fits. A member whose first parameter is a metaclass is either a class
    /// method (EAX is that parameter) or an instance method that takes a class (EAX is Self).
    /// A constructor receives the class when DL is nonzero and the instance otherwise.
    Ambiguous,
}

/// Where a parameter is on entry to the routine.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Loc {
    /// EAX, EDX or ECX, as the registers of `crate::x86::GprMask`.
    Reg(Register),
    /// `dwords` dwords starting `dword` dwords above the return address (`[esp + 4 + 4 * dword]`
    /// on entry).
    Stack {
        dword: u16,
        dwords: u8,
    },
    Unknown,
}

/// Dwords the callee removes from the stack besides the return address.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StackKnowledge {
    Exact(u16),
    /// A hidden result pointer may or may not be on the stack.
    Range {
        min: u16,
        max: u16,
    },
    Unknown,
}

impl StackKnowledge {
    fn bounds(self) -> Option<(u16, u16)> {
        match self {
            Self::Exact(n) => Some((n, n)),
            Self::Range { min, max } => Some((min, max)),
            Self::Unknown => None,
        }
    }

    fn from_bounds(min: u16, max: u16) -> Self {
        if min == max {
            Self::Exact(min)
        } else {
            Self::Range { min, max }
        }
    }

    /// Least knowledge that admits both values.
    pub fn join(self, other: Self) -> Self {
        match (self.bounds(), other.bounds()) {
            (Some((a, b)), Some((c, d))) => Self::from_bounds(a.min(c), b.max(d)),
            _ => Self::Unknown,
        }
    }

    /// True when every count `self` admits is admitted by `other`.
    pub fn le(self, other: Self) -> bool {
        match (self.bounds(), other.bounds()) {
            (_, None) => true,
            (None, Some(_)) => false,
            (Some((a, b)), Some((c, d))) => c <= a && b <= d,
        }
    }
}

/// What follows the components of the name.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Marker {
    Function,
    Constructor,
    Destructor,
    /// `$b<op>$`, an operator.
    Operator,
}

/// Type modifiers of a parameter, letters `p r x u w z y n`.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Mods {
    bits: u8,
    pointers: u8,
}

impl Mods {
    pub const POINTER: u8 = 1;
    pub const REFERENCE: u8 = 2;
    pub const CONST: u8 = 4;
    pub const UNSIGNED: u8 = 8;
    pub const VOLATILE: u8 = 16;
    pub const SIGNED: u8 = 32;
    /// `y`, a method pointer (`procedure of object`).
    pub const CLOSURE: u8 = 64;
    pub const NEAR: u8 = 128;

    /// The modifiers of `bits`, with `pointers` letters `p`.
    pub fn new(bits: u8, pointers: u8) -> Self {
        Self { bits, pointers }
    }

    pub fn has(self, bit: u8) -> bool {
        self.bits & bit != 0
    }

    /// Whether the value is one pointer to the type, maybe `const`. An array and a pointer to a
    /// pointer have two, and a parameter by reference has the address of its value.
    pub fn is_pointer(self) -> bool {
        self.pointers == 1 && self.bits & !Self::CONST == Self::POINTER
    }
}

/// Type of a parameter. A repeat (`t<n>`) is stored as the type it repeats.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Ty {
    Void,
    /// One letter type, `c s i l j f d g b o`.
    Prim(u8),
    /// A length-prefixed name, as a byte range of the decoded name.
    Named {
        start: u32,
        len: u32,
    },
    /// `a<N>$<type>`.
    Array {
        len: u32,
    },
    /// `q...$<result>`, a procedural type with its parameter count.
    Proc {
        params: u16,
    },
    /// `e`, the `...` of a variadic routine.
    Varargs,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Param {
    mods: Mods,
    ty: Ty,
    loc: Loc,
}

impl Param {
    pub fn mods(&self) -> Mods {
        self.mods
    }

    pub fn ty(&self) -> Ty {
        self.ty
    }

    pub fn loc(&self) -> Loc {
        self.loc
    }

    /// Text of a named type, taken from the name this parameter was decoded from.
    pub fn named<'n>(&self, name: &'n [u8]) -> Option<&'n [u8]> {
        match self.ty {
            Ty::Named { start, len } => {
                let start = usize::try_from(start).ok()?;
                name.get(start..start.checked_add(usize::try_from(len).ok()?)?)
            }
            _ => None,
        }
    }
}

/// Register that holds Self on entry, with "not known" apart from "no Self".
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SelfRegister {
    No,
    Reg(Register),
    Unknown,
}

/// Why `signature` stopped without a result. Neither variant says anything about the name.
#[derive(Debug)]
pub enum Stop {
    /// A quota of the shared budget ran out, or an allocation failed.
    Budget(Error),
    /// Nesting deeper than `MAX_DEPTH` or a parameter list longer than `MAX_PARAMS`.
    Bound,
}

impl From<Error> for Stop {
    fn from(err: Error) -> Self {
        Self::Budget(err)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Signature {
    conv: Option<CallConv>,
    marker: Marker,
    self_kind: SelfKind,
    hidden_flag_dl: bool,
    const_method: bool,
    helper: bool,
    components: u32,
    params: Vec<Param>,
    stack: StackKnowledge,
    class_stack: Option<StackKnowledge>,
    completeness: SigCompleteness,
    grammar: Grammar,
}

impl Signature {
    /// `None` when the marker was not read or names a convention without a measured meaning.
    pub fn conv(&self) -> Option<CallConv> {
        self.conv
    }

    pub fn marker(&self) -> Marker {
        self.marker
    }

    pub fn self_kind(&self) -> SelfKind {
        self.self_kind
    }

    /// Constructor or destructor in the register convention, whose flag goes in DL right after
    /// Self. The constructor of a record has the same name form and takes no flag, so for a
    /// constructor this holds only when its owner is a class.
    pub fn hidden_flag_dl(&self) -> bool {
        self.hidden_flag_dl
    }

    /// `x` or `w` before `q`, a const method.
    pub fn const_method(&self) -> bool {
        self.const_method
    }

    /// A compiler helper such as `@System@@LStrAsg`. Its decorated signature does not describe
    /// its registers or stack, so no parameter location and no stack count is given for it.
    pub fn helper(&self) -> bool {
        self.helper
    }

    /// Number of `@` components before the marker, 0 when no marker was found.
    pub fn components(&self) -> u32 {
        self.components
    }

    /// Declared parameters, without Self, the constructor flag or a hidden result. A truncated
    /// name keeps the types read before its end, without location. A name that stops at an
    /// invalid byte keeps none, whatever its length.
    pub fn params(&self) -> &[Param] {
        &self.params
    }

    pub fn stack(&self) -> StackKnowledge {
        self.stack
    }

    /// The stack of a constructor whose owner is a class, when `stack` is weaker because the
    /// owner may be a record.
    pub fn class_stack(&self) -> Option<StackKnowledge> {
        self.class_stack
    }

    pub fn completeness(&self) -> SigCompleteness {
        self.completeness
    }

    /// How the grammar ended, before the truncation floor is applied.
    pub fn grammar(&self) -> Grammar {
        self.grammar
    }

    pub fn self_register(&self) -> SelfRegister {
        match self.self_kind {
            SelfKind::None => SelfRegister::No,
            SelfKind::Instance | SelfKind::MetaclassFirstParam
                if self.conv == Some(CallConv::Register) && !self.helper =>
            {
                SelfRegister::Reg(Register::EAX)
            }
            _ => SelfRegister::Unknown,
        }
    }

    /// The object comes back in EAX. Only a constructor in the register convention says so, and
    /// it holds when its owner is a class.
    pub fn returns_object_in_eax(&self) -> bool {
        self.marker == Marker::Constructor
            && self.conv == Some(CallConv::Register)
            && matches!(
                self.completeness,
                SigCompleteness::Complete | SigCompleteness::Truncated
            )
    }
}
