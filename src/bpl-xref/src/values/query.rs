//! What a value query asks.

use crate::Va;
use crate::dataflow::Gpr;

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
}

impl Point {
    pub fn va(self) -> Va {
        match self {
            Point::Before(va) | Point::After(va) => va,
        }
    }
}

/// Where the value lives.
#[non_exhaustive]
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Location {
    /// A general register, by its index in `crate::dataflow` (`EAX` to
    /// `EBP`).
    Reg(Gpr),
}
