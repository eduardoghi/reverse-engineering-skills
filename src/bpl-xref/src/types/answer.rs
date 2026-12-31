//! A type with what it rests on, or why there is none.

use std::fmt;

use super::Type;
use crate::dataflow::Unfollowed;
use crate::dataflow::{DegradeCause, HypothesisSet, Pointed};
use crate::listed::listed;
use crate::locate::Exhaustion;
use crate::program::ProgramSet;
use crate::values::{NotAnalyzed, Refusal};

listed! {
    /// A supposition that is wrong too often for a proof to rest on it. It is not
    /// a [`crate::program::Supposition`], so no proof can have it.
    #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
    pub enum Missing {
        /// The routine is an instance method of a class. Its name does not tell it
        /// from a class method nor from a static one, or can be that of a record or
        /// of a unit, and no record of the RTTI says which it is. One without
        /// `Self` has each parameter one register before.
        InstanceMethod = "instance-method",
        /// The class is not a helper. Its line leaves the images, and no class
        /// below the same import has data ([`super::EntryReader`]).
        NotHelper = "not-a-helper",
        /// The callers found are all that the routine has. They say what it
        /// receives when nothing declares it.
        EveryCaller = "every-caller",
        /// The type of a variable, which no file gives. The class is that of the
        /// methods that receive its value ([`super::Variable`]).
        VariableType = "variable-type",
    }
}

impl Missing {
    const fn bit(self) -> u8 {
        1 << self as u8
    }
}

// Each reason has a bit of its own in the set.
const _: () = assert!(Missing::ALL.len() <= u8::BITS as usize);

/// What a candidate lacks to be a proof.
#[derive(Clone, Copy, Default, Eq, Hash, PartialEq)]
pub struct MissingSet(u8);

impl MissingSet {
    pub const fn of(missing: Missing) -> Self {
        MissingSet(missing.bit())
    }

    pub const fn union(self, other: MissingSet) -> Self {
        MissingSet(self.0 | other.0)
    }

    pub const fn contains(self, missing: Missing) -> bool {
        self.0 & missing.bit() != 0
    }

    pub fn iter(self) -> impl Iterator<Item = Missing> {
        Missing::ALL
            .into_iter()
            .filter(move |&missing| self.contains(missing))
    }
}

impl fmt::Debug for MissingSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}

/// Everything that a type rests on.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub struct Basis {
    /// The hypotheses of the values that lead to the type.
    pub values: HypothesisSet,
    /// Those of reaching the point, as in [`crate::values::Evidence`].
    pub reach: HypothesisSet,
    pub program: ProgramSet,
    /// The addresses that a caller of the function would give for `NoAlias` to be false of an
    /// argument that the type comes from.
    pub(crate) changers: Pointed,
}

impl Basis {
    /// What the bytes of the files prove by themselves.
    pub const FILES: Basis = Basis {
        values: HypothesisSet::EMPTY,
        reach: HypothesisSet::EMPTY,
        program: ProgramSet::EMPTY,
        changers: Pointed::NONE,
    };

    pub const fn on(program: ProgramSet) -> Self {
        Basis {
            program,
            ..Basis::FILES
        }
    }

    pub const fn union(self, other: Basis) -> Self {
        Basis {
            values: self.values.union(other.values),
            reach: self.reach.union(other.reach),
            program: self.program.union(other.program),
            changers: self.changers.union(other.changers),
        }
    }

    pub const fn is_subset(self, other: Basis) -> bool {
        self.values.is_subset(other.values)
            && self.reach.is_subset(other.reach)
            && self.program.is_subset(other.program)
    }

    /// Whether who accepts `values` and `program` accepts what depends on
    /// this. The hypotheses of the reach are not of the fact, but of whether
    /// the point is reached.
    pub(super) const fn accepted(self, values: HypothesisSet, program: ProgramSet) -> bool {
        self.values.is_subset(values) && self.program.is_subset(program)
    }
}

/// One of two statements that cannot both hold.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ConflictSide {
    Typed {
        found: Type,
        /// What it lacks to be a proof, `None` when it is one.
        missing: Option<MissingSet>,
        basis: Basis,
    },
    /// The statement gives no type, and does not say that the value has none.
    NotKnown,
}

/// Why nothing is known of a value.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Unknown {
    /// The routine has neither a record in the RTTI nor a name that says what
    /// it receives.
    NoSignature,
    /// The value is that of a variable of another module, whose type no file
    /// gives ([`super::Variable`]).
    ImportedVariable,
    /// The routine receives an interface by its name, and nobody asked which
    /// one ([`super::ObjectReader::with_interfaces`]).
    Interface,
    /// The value came from a place of the frame that the dataflow lost
    /// ([`crate::dataflow::Unfollowed::Lost`]).
    LostPlace,
    /// The routine receives neither an object nor a class.
    NoSelf,
    /// The routine does not take `Self` in a register, or nothing says that
    /// it does.
    NotInRegister,
    /// The name of the routine gives something that is not a class of the
    /// images, as the methods of a record have.
    NotAClass,
    /// The method is of a helper, so its object is of the class that is
    /// helped, which nothing gives.
    Helper,
    /// The RTTI has the kind of the method with a value that the compilers
    /// are not known to write.
    MethodKind,
    /// The cell of the class cannot be read, or leads out of the images.
    ClassNotRead,
    /// The records and the exported names of the routine are not all of one
    /// method, as when the record of a generic method has its address.
    NotOneMethod,
    /// The routine names a class that its image neither exports nor imports.
    ClassNotNamed,
    /// The routine names an interface that no image has, or without its unit.
    InterfaceNotGiven,
    /// The images have more than one interface of the unit and the name that
    /// the routine gives, and nothing says that they are the same.
    SeveralInterfaces,
    /// Nothing says what a register had when a handler started.
    HandlerEntry,
    /// The value came from the frame or from the stack.
    Frame,
    /// The value was loaded through an address that is not a register and a
    /// constant.
    Address,
    /// The value was calculated.
    Calculated,
    /// A call left the value in a register that is not that of the result.
    Clobbered,
    /// More definitions reach the point than an answer lists.
    ManyDefinitions,
    /// The value is that of a variable, or of another address that the
    /// program may write.
    Variable,
    /// The value is a number.
    NotAnObject,
    /// No record of the RTTI gives the class of what was read from an object.
    NoField,
    /// The value is what EAX has after a call that is not known to give an
    /// object.
    NoResult,
    /// The flag of a constructor does not say whether it creates the object.
    ConstructorFlag,
    /// No value gets there, as when all that could was `nil` and an
    /// instruction before read through it.
    NoValue,
    /// The function writes in the object the table of a class that it is not of
    /// by what the files say, or may put something else where the class comes from
    /// ([`super::Objects::denial`]).
    Overwritten,
    /// The value can be the object of the constructor that the routine is, and
    /// nobody asked of what class that one is
    /// ([`super::ObjectReader::with_created`]). It comes after the ones above, so
    /// who did not ask is told that before any of them.
    Created,
    /// It came from a place of the frame where a callee left another value ([`Unfollowed::Left`]).
    /// It comes last, since nothing else that may be asked gives it a type.
    ChangedPlace,
}

/// How far a type may be trusted.
// An answer is copied, so no part of it is in a box.
#[allow(clippy::large_enum_variant)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TypeEvidence {
    /// The type holds for the flow of the function. Who states something of an
    /// execution of the program also supposes
    /// [`Supposition::KnownAddresses`](crate::program::Supposition::KnownAddresses).
    Proven(Basis),
    /// It would be proven if what is missing held.
    Candidate {
        missing: MissingSet,
        basis: Basis,
    },
    /// More than [`super::MAX_ALTS`] alternatives.
    TooMany,
    /// Two statements about one definition cannot both hold. Each side lists
    /// what its own type rests on. That the definition reaches the register,
    /// and that the point is reached, may rest on more, which is not listed.
    Conflict {
        first: ConflictSide,
        second: ConflictSide,
    },
    Unknown(Unknown),
    /// The flow does not allow facts.
    Degraded(DegradeCause),
    NotAnalyzed(NotAnalyzed),
    /// A quota stopped the work.
    Incomplete(Exhaustion),
}

/// What a consumer may say of an answer. No two of these can be shown the
/// same way.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Level {
    /// The code proves it.
    Proven,
    /// It is proven under what the answer lists.
    Conditional,
    Candidate,
    Unknown,
    Incomplete,
}

/// The type of a value. It is read only through [`TypeAnswer::assert_under`]
/// and [`TypeAnswer::hint`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TypeAnswer {
    found: Option<Type>,
    evidence: TypeEvidence,
}

/// A proven type. What it supposes was accepted, and the hypotheses of
/// reaching the point go with it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Proof<'t> {
    pub found: &'t Type,
    pub basis: Basis,
}

impl TypeAnswer {
    pub fn proven(found: Type, basis: Basis) -> Self {
        Self {
            found: Some(found),
            evidence: TypeEvidence::Proven(basis),
        }
    }

    pub fn candidate(found: Type, missing: MissingSet, basis: Basis) -> Self {
        Self {
            found: Some(found),
            evidence: TypeEvidence::Candidate { missing, basis },
        }
    }

    /// The same answer without `missing`, which leaves no proof.
    pub fn lacking(self, missing: Missing) -> Self {
        let missing = MissingSet::of(missing);
        let evidence = match self.evidence {
            TypeEvidence::Proven(basis) => TypeEvidence::Candidate { missing, basis },
            TypeEvidence::Candidate {
                missing: other,
                basis,
            } => TypeEvidence::Candidate {
                missing: other.union(missing),
                basis,
            },
            other => other,
        };
        Self { evidence, ..self }
    }

    pub(super) fn lacking_all(self, missing: MissingSet) -> Self {
        missing.iter().fold(self, Self::lacking)
    }

    /// The answer for no value at all, which any other one adds to.
    pub(crate) const fn nothing() -> Self {
        Self {
            found: Some(Type::NONE),
            evidence: TypeEvidence::Proven(Basis::FILES),
        }
    }

    pub const fn unknown(why: Unknown) -> Self {
        Self::without(TypeEvidence::Unknown(why))
    }

    pub fn conflict(first: ConflictSide, second: ConflictSide) -> Self {
        Self::without(TypeEvidence::Conflict { first, second })
    }

    pub fn degraded(cause: DegradeCause) -> Self {
        Self::without(TypeEvidence::Degraded(cause))
    }

    pub fn not_analyzed(why: NotAnalyzed) -> Self {
        Self::without(TypeEvidence::NotAnalyzed(why))
    }

    pub fn incomplete(cause: Exhaustion) -> Self {
        Self::without(TypeEvidence::Incomplete(cause))
    }

    /// The answer for a function without a list of its definitions.
    pub fn refused(why: Refusal) -> Self {
        match why {
            Refusal::Degraded(cause) => Self::degraded(cause),
            Refusal::Incomplete(cause) => Self::incomplete(cause),
            Refusal::NotAnalyzed(cause) => Self::not_analyzed(cause),
        }
    }

    pub(super) fn too_many() -> Self {
        Self::without(TypeEvidence::TooMany)
    }

    const fn without(evidence: TypeEvidence) -> Self {
        Self {
            found: None,
            evidence,
        }
    }

    pub fn evidence(&self) -> TypeEvidence {
        self.evidence
    }

    /// The type, only when it is proven under no more than the hypotheses
    /// `values` and the suppositions `program`. This is what a consumer may
    /// state. Those of reaching the point are apart, in [`Proof::basis`].
    pub fn assert_under(&self, values: HypothesisSet, program: ProgramSet) -> Option<Proof<'_>> {
        match (&self.found, self.evidence) {
            (Some(found), TypeEvidence::Proven(basis)) if basis.accepted(values, program) => {
                Some(Proof { found, basis })
            }
            _ => None,
        }
    }

    /// Any type that the answer has, with its evidence, for a consumer that
    /// reports a guess as one.
    pub fn hint(&self) -> Option<(&Type, TypeEvidence)> {
        self.found.as_ref().map(|found| (found, self.evidence))
    }

    pub fn level(&self) -> Level {
        match self.evidence {
            TypeEvidence::Proven(Basis::FILES) => Level::Proven,
            TypeEvidence::Proven(_) => Level::Conditional,
            TypeEvidence::Candidate { .. } => Level::Candidate,
            TypeEvidence::TooMany
            | TypeEvidence::Conflict { .. }
            | TypeEvidence::Unknown(_)
            | TypeEvidence::Degraded(_)
            | TypeEvidence::NotAnalyzed(_) => Level::Unknown,
            TypeEvidence::Incomplete(_) => Level::Incomplete,
        }
    }

    /// The same answer resting on `basis` too.
    pub fn under(self, basis: Basis) -> Self {
        let evidence = match self.evidence {
            TypeEvidence::Proven(own) => TypeEvidence::Proven(own.union(basis)),
            TypeEvidence::Candidate {
                missing,
                basis: own,
            } => TypeEvidence::Candidate {
                missing,
                basis: own.union(basis),
            },
            TypeEvidence::Conflict { first, second } => {
                let side = |side| match side {
                    ConflictSide::Typed {
                        found,
                        missing,
                        basis: own,
                    } => ConflictSide::Typed {
                        found,
                        missing,
                        basis: own.union(basis),
                    },
                    ConflictSide::NotKnown => ConflictSide::NotKnown,
                };
                TypeEvidence::Conflict {
                    first: side(first),
                    second: side(second),
                }
            }
            other => other,
        };
        Self { evidence, ..self }
    }

    /// The answer for a value that is one of the two. A type is as good as
    /// its worst part and rests on what each part does. One part without a
    /// type leaves the whole without one, for the reason of the part that is
    /// further from it. The order of the parts can only choose between two
    /// conflicts, or between two causes that stopped the same work.
    pub fn join(self, other: Self) -> Self {
        let (Some(one), Some(two)) = (&self.found, &other.found) else {
            return if self.distance() >= other.distance() {
                self
            } else {
                other
            };
        };
        let Some(found) = one.join(two) else {
            return Self::too_many();
        };
        let ((one, two), (first, second)) = (
            (self.missing(), other.missing()),
            (self.basis(), other.basis()),
        );
        let basis = first.union(second);
        match one.into_iter().chain(two).reduce(MissingSet::union) {
            None => Self::proven(found, basis),
            Some(missing) => Self::candidate(found, missing, basis),
        }
    }

    /// The answer as one side of a conflict.
    pub fn side(&self) -> ConflictSide {
        self.found
            .map_or(ConflictSide::NotKnown, |found| ConflictSide::Typed {
                found,
                missing: self.missing(),
                basis: self.basis(),
            })
    }

    pub(super) fn missing(&self) -> Option<MissingSet> {
        match self.evidence {
            TypeEvidence::Candidate { missing, .. } => Some(missing),
            _ => None,
        }
    }

    /// The addresses that deny the type when a caller of the function gives one of them.
    pub(crate) fn changers(&self) -> Pointed {
        self.basis().changers
    }

    /// The same answer for another function, whose callers do not have those addresses.
    pub(crate) fn past_the_call(mut self) -> Self {
        if let TypeEvidence::Proven(basis) | TypeEvidence::Candidate { basis, .. } =
            &mut self.evidence
        {
            basis.changers = Pointed::NONE;
        }
        self
    }

    /// What the type rests on, nothing without one.
    pub(super) fn basis(&self) -> Basis {
        match self.evidence {
            TypeEvidence::Proven(basis) | TypeEvidence::Candidate { basis, .. } => basis,
            _ => Basis::FILES,
        }
    }

    /// How far from a type the answer is. `TooMany` comes first, since the
    /// join of the same parts in another order may find another reason before
    /// the limit.
    pub(super) fn distance(&self) -> (u8, u8) {
        match self.evidence {
            TypeEvidence::Proven(_) | TypeEvidence::Candidate { .. } => (0, 0),
            TypeEvidence::TooMany => (1, 0),
            TypeEvidence::Conflict { .. } => (2, 0),
            TypeEvidence::Unknown(why) => (3, why as u8),
            TypeEvidence::Degraded(_) => (4, 0),
            TypeEvidence::NotAnalyzed(_) => (5, 0),
            TypeEvidence::Incomplete(_) => (6, 0),
        }
    }
}

impl From<Unfollowed> for Unknown {
    fn from(why: Unfollowed) -> Self {
        match why {
            Unfollowed::Frame => Unknown::Frame,
            Unfollowed::Lost | Unfollowed::Unread(_) => Unknown::LostPlace,
            Unfollowed::Left(..) => Unknown::ChangedPlace,
            Unfollowed::Address => Unknown::Address,
            Unfollowed::Calculated => Unknown::Calculated,
            Unfollowed::Clobbered => Unknown::Clobbered,
        }
    }
}
