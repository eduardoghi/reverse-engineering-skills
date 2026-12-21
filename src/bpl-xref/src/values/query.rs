//! What a value query asks.

use crate::Va;
use crate::dataflow::{EDX, GPRS, Gpr};

/// The value of `location` at `point` of the function that starts at
/// `function`. The point is an address of the flow of that function.
///
/// Queries sort by function, then by the address of the point, so the points
/// of one batch lie in few blocks.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ValueQuery {
    pub function: Va,
    pub point: Point,
    pub location: Location,
}

impl Ord for ValueQuery {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (self.function, self.point.va(), self.point, self.location).cmp(&(
            other.function,
            other.point.va(),
            other.point,
            other.location,
        ))
    }
}

impl PartialOrd for ValueQuery {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// A point of a flow, before or after the instruction at an address.
#[non_exhaustive]
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Point {
    Before(Va),
    /// After an instruction that falls through to the next one or calls,
    /// on the path that goes on past it.
    After(Va),
    /// After a call, on the path where it returns. The state of `After`,
    /// asked only of a call.
    AfterCall(Va),
}

impl Point {
    pub fn va(self) -> Va {
        match self {
            Point::Before(va) | Point::After(va) | Point::AfterCall(va) => va,
        }
    }

    /// Whether the point follows its instruction.
    pub(crate) fn follows(self) -> bool {
        !matches!(self, Point::Before(_))
    }
}

/// The part of a register that [`Location::SubReg`] names.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Width {
    /// 8 bits, the low byte (`AL`) or, with `high`, the next one (`AH`).
    Byte,
    /// The low 16 bits (`AX`).
    Word,
}

/// Where the value lives.
#[non_exhaustive]
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Location {
    /// A general register, by its index in `crate::dataflow` (`EAX` to
    /// `EBP`).
    Reg(Gpr),
    /// Part of a general register, zero-extended. A byte exists only for
    /// `EAX`, `EBX`, `ECX` and `EDX`, and only a byte has a high part.
    SubReg { reg: Gpr, width: Width, high: bool },
    /// The dword at this offset from the entry stack pointer. 0 is the
    /// return address, 4 the first argument on the stack, a negative offset
    /// a local.
    Stack(i32),
    /// The dword at this offset from EBP at the point, when the dataflow
    /// proves that EBP holds an address of the frame there.
    Frame(i32),
}

impl Location {
    /// Whether the location names a register, or a part of one, that
    /// exists.
    pub(crate) fn is_valid(self) -> bool {
        match self {
            Location::Reg(reg) => usize::from(reg) < GPRS,
            Location::SubReg {
                reg,
                width: Width::Byte,
                ..
            } => reg <= EDX,
            Location::SubReg {
                reg,
                width: Width::Word,
                high,
            } => !high && usize::from(reg) < GPRS,
            Location::Stack(_) | Location::Frame(_) => true,
        }
    }
}
