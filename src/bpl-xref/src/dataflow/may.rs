//! What an instruction or a call may write in memory.
//!
//! A function does the same thing to an object whether it writes there itself or by a routine, so
//! both are told in one form. The places are told by what a register or a stack argument has right
//! before the instruction, or at the entry of the routine. Who reads the writes says what those have
//! there.
//!
//! These are the writes that some path makes. What a routine leaves for certain, on every path, is
//! told apart ([`Left`]).
//!
//! A write that a certain one covers on every path to the return is not one of those of a routine,
//! nor is one that puts back what was there.

use std::ops::Range;

use super::left::{self, Left, Received};
use super::{Exhaustion, Gpr};

/// Where the address of a write comes from.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Base {
    Register(Gpr),
    /// The dword at this distance from the ESP of the entry of the routine.
    Argument(i32),
    /// The frame of the caller, by the distance from the ESP of the entry of the routine, from 4
    /// on.
    Frame,
    /// The data of the image, by the address.
    Fixed,
    /// The record that `fs:[0]` has at the call, also by the address that `fs:[18h]` gives.
    Record,
    /// An address that is only calculated, which can be any one.
    Any,
}

/// How much of what is at the address the write can change.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Extent {
    Bytes(u8),
    /// Any byte from there on.
    From,
    /// Any byte of what the base has.
    Anywhere,
}

/// What the write puts there.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Put {
    Number(u32),
    /// What the base has, plus this distance.
    Received(Base, i32),
    /// A value that comes from somewhere that is not told, whole.
    Unknown,
    /// A value that the code makes by a calculation or in parts.
    Made,
}

/// A write that a routine, or one that it calls, may make before it returns, or that an instruction
/// makes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct MayWrite {
    pub base: Base,
    /// The object is what is at this distance from the base, and the base itself without it.
    pub via: Option<i32>,
    /// From the object, or the address with [`Base::Fixed`].
    pub disp: i32,
    pub extent: Extent,
    pub value: Put,
    /// Every path to a return makes it.
    pub always: bool,
    /// The image that has `site` and the number, 0 for the one of the call.
    pub image: u16,
    /// The instruction, as an RVA.
    pub site: u32,
}

/// Whether the body of a routine and those of the ones that it calls were read.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Read {
    Whole,
    /// Some were not, the first one called at this RVA.
    Unread(u32),
    Cut(Exhaustion),
}

/// What a call may leave, as a part of a list of writes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct MayLeave {
    pub writes: Range<u32>,
    pub read: Read,
}

impl From<Received> for Base {
    fn from(from: Received) -> Self {
        match from {
            Received::Register(reg) => Base::Register(reg),
            Received::Argument(at) => Base::Argument(at),
            Received::Record => Base::Record,
        }
    }
}

/// The writes of `left`, of a routine that is called at `site`. A place where the paths leave
/// different things has one of them for each.
pub(crate) fn of_left(left: &Left, site: u32) -> impl Iterator<Item = MayWrite> + '_ {
    left.writes().iter().flat_map(move |write| {
        let value = match write.value {
            Some(left::Put::Number(number)) => Put::Number(number),
            Some(left::Put::Received(from, disp)) => Put::Received(from.into(), disp),
            None => Put::Unknown,
        };
        let one = MayWrite {
            base: left.base().into(),
            via: None,
            disp: write.disp,
            extent: Extent::Bytes(write.size),
            value,
            always: !write.or_other,
            image: 0,
            site,
        };
        let other = MayWrite {
            value: Put::Unknown,
            ..one
        };
        [Some(one), write.or_other.then_some(other)]
            .into_iter()
            .flatten()
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dataflow::{EAX, EDX, Write};

    #[test]
    fn what_a_routine_leaves_for_certain_is_what_it_may_write() {
        let write = |disp, value, or_other| Write {
            disp,
            size: 4,
            value,
            or_other,
        };
        let number = Some(left::Put::Number(7));
        let received = Some(left::Put::Received(Received::Register(EDX), 0));
        let all = [
            write(0, number, false),
            write(4, received, true),
            write(8, None, false),
        ];
        let left = Left::of(Received::Register(EAX), &all, false);
        let found: Vec<_> = of_left(&left, 0x1000)
            .map(|one| (one.disp, one.value, one.always))
            .collect();
        assert_eq!(
            found,
            [
                (0, Put::Number(7), true),
                (4, Put::Received(Base::Register(EDX), 0), false),
                (4, Put::Unknown, false),
                (8, Put::Unknown, true),
            ]
        );
        assert!(of_left(&left, 0x1000).all(|one| one.base == Base::Register(EAX)));
    }
}
