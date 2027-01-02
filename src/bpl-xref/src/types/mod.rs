//! What a value can be when it is an object, a class reference or an
//! interface.
//!
//! A [`Type`] is a set of alternatives, one of which holds for the value. A
//! [`TypeAnswer`] is a type with what it rests on, or the reason why there is
//! none, and [`TypeAnswer::join`] is the answer for a value that comes from
//! one of two places. `vcall` lists by them the methods that a call can reach.
//!
//! The join is a plain union. An alternative that another one covers goes
//! only when the type is read ([`Type::reduced`]), so that the limit of
//! [`MAX_ALTS`] stops a join or not whatever its order.

use crate::classes::{ClassId, ClassWorld};
use crate::interfaces::{InterfaceId, InterfaceKey, InterfaceWorld};
use crate::program::{ProgramSet, Supposing};

mod answer;
mod entry;
mod fields;
mod helpers;
mod objects;
mod symbols;
#[cfg(test)]
mod tests;

pub use answer::{
    Basis, ConflictSide, Level, Missing, MissingSet, Proof, TypeAnswer, TypeEvidence, Unknown,
};
pub use entry::{Declaration, Entry, EntryReader, FirstParameter};
pub use objects::{
    Handed, ObjectReader, Objects, Passed, Source, Sources, Through, Uses, Variable,
};
pub use symbols::{ClassSymbol, SymbolId, Symbols};

/// Most alternatives of a type.
pub const MAX_ALTS: usize = 4;

/// A class by its identity. One that the images do not have is a symbol of a
/// module, and is only equal to itself.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Class {
    Known(ClassId),
    External(SymbolId),
}

/// One thing that a value can be. Without `exact`, the class or any one below
/// it.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Alt {
    Instance {
        class: Class,
        exact: bool,
    },
    /// A class reference.
    Meta {
        class: Class,
        exact: bool,
    },
    /// A pointer to an interface, `None` for one that is not known.
    Interface(Option<InterfaceKey>),
    /// What a pointer to the interface has at offset 0, the address of a table
    /// of methods.
    Table(InterfaceId),
    /// The address of a variable with an object of the class or of one below
    /// it. Only what is read from there is an object.
    Variable(Class),
}

impl Alt {
    /// The interface of `key`. Two types with one GUID are one interface, so
    /// the GUID is its identity when it has one.
    pub fn interface(key: InterfaceKey, interfaces: &InterfaceWorld<'_>) -> Self {
        Alt::Interface(Some(match key {
            InterfaceKey::Type(kind) => interfaces.guid(kind).map_or(key, InterfaceKey::Guid),
            InterfaceKey::Guid(_) => key,
        }))
    }

    /// Whether every value of `other` is one of `self`, by the files alone. A
    /// class below another one through an import is not covered, since that
    /// would suppose the image given for the module.
    pub fn covers(&self, other: &Alt, classes: &ClassWorld<'_, '_>) -> bool {
        match (*self, *other) {
            (
                Alt::Instance { class, exact },
                Alt::Instance {
                    class: other,
                    exact: only,
                },
            )
            | (
                Alt::Meta { class, exact },
                Alt::Meta {
                    class: other,
                    exact: only,
                },
            ) => {
                if exact {
                    only && class == other
                } else {
                    class == other || is_below(other, class, classes)
                }
            }
            (Alt::Interface(one), Alt::Interface(other)) => one.is_none() || one == other,
            _ => false,
        }
    }
}

fn is_below(class: Class, base: Class, classes: &ClassWorld<'_, '_>) -> bool {
    let (Class::Known(class), Class::Known(base)) = (class, base) else {
        return false;
    };
    let proven = Supposing {
        fact: true,
        program: ProgramSet::EMPTY,
    };
    classes.descends(class, base) == Some(proven)
}

/// The alternatives of a value, and whether it can be `nil`. With neither, no
/// value gets there.
#[derive(Clone, Copy, Eq, Hash, PartialEq)]
pub struct Type {
    nil: bool,
    len: u8,
    /// In order and without repetition, then [`FREE`].
    alts: [Alt; MAX_ALTS],
}

const FREE: Alt = Alt::Interface(None);

impl Type {
    /// No value.
    pub const NONE: Type = Type {
        nil: false,
        len: 0,
        alts: [FREE; MAX_ALTS],
    };

    pub const NIL: Type = Type {
        nil: true,
        ..Type::NONE
    };

    pub const fn of(alt: Alt) -> Self {
        let mut alts = [FREE; MAX_ALTS];
        alts[0] = alt;
        Type {
            nil: false,
            len: 1,
            alts,
        }
    }

    /// Whether the value can be `nil`.
    pub fn nil(&self) -> bool {
        self.nil
    }

    /// The alternatives as they were joined. One can cover another.
    pub fn alts(&self) -> &[Alt] {
        &self.alts[..usize::from(self.len)]
    }

    /// The type of a value of either, `None` past [`MAX_ALTS`].
    pub fn join(&self, other: &Type) -> Option<Type> {
        let mut joined = Type {
            nil: self.nil || other.nil,
            ..Type::NONE
        };
        let (mut one, mut two) = (self.alts(), other.alts());
        loop {
            let next = match (one, two) {
                ([], []) => return Some(joined),
                ([alt, ..], []) | ([], [alt, ..]) => *alt,
                ([alt, ..], [other, ..]) => *alt.min(other),
            };
            one = one.strip_prefix(&[next]).unwrap_or(one);
            two = two.strip_prefix(&[next]).unwrap_or(two);
            *joined.alts.get_mut(usize::from(joined.len))? = next;
            joined.len += 1;
        }
    }

    /// Without the alternatives that another one covers. It has the same
    /// values.
    pub fn reduced(&self, classes: &ClassWorld<'_, '_>) -> Type {
        let mut reduced = Type {
            nil: self.nil,
            ..Type::NONE
        };
        // Different alternatives do not cover each other both ways, so what
        // stays does not depend on the order.
        for alt in self.alts() {
            let covered = |other: &Alt| other != alt && other.covers(alt, classes);
            if !self.alts().iter().any(covered) {
                reduced.alts[usize::from(reduced.len)] = *alt;
                reduced.len += 1;
            }
        }
        reduced
    }
}

impl std::fmt::Debug for Type {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut set = f.debug_set();
        set.entries(self.alts());
        if self.nil {
            set.entry(&"nil");
        }
        set.finish()
    }
}

/// Whether an access at `offset` from `nil` may reach memory in use. The first
/// and the last pages of the address space never are.
pub(crate) fn may_reach_through_nil(offset: i32) -> bool {
    offset.unsigned_abs() >= fields::NIL_REACH as u32
}
