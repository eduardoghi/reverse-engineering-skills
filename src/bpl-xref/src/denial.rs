//! What the code that was read shows against what an answer supposes.
//!
//! Whoever finds such a thing gives a [`Denial`], and what `vcall` says of it is in one place, the
//! function `told` of its `denied` module. A new kind takes a variant of [`Contrary`] and its words there.

use crate::dataflow::HypothesisSet;
use crate::images::ImageVa;
use crate::program::{ProgramSet, Supposition};

/// Something in the code that denies what an answer is about to state.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Denial {
    /// The hypotheses and the suppositions that cannot hold together, when it is certain.
    /// [`Supposition::KnownAddresses`] holds up every reading of a flow, so it is only among them
    /// when it is what the code denies.
    pub values: HypothesisSet,
    pub program: ProgramSet,
    /// The instruction or the data that shows it, the image itself for [`Contrary::Unfollowed`].
    pub at: ImageVa,
    pub what: Contrary,
    /// Whether it is so on every way to the call, by an exact flow and with all that it rests on
    /// read to the end. Without that it only keeps the answer from stating, and is no contradiction.
    pub is_certain: bool,
    /// Whether the class would stay if the search for what may be written over it had no limit that
    /// ended it ([`crate::cfg::CfgResource::AddressSearch`]), as far as what was found says.
    pub by_limit: bool,
}

/// What the code does there.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Contrary {
    /// It writes over the address of the table of the object. The number, when it is one.
    Table(Option<u32>),
    /// The function writes something, or this number, in a way that is not followed to the object and
    /// may put it over that address. That is never certain.
    Unfollowed(Option<u32>),
    /// It leaves in a field the address of an object of the module, whose table is of a class that
    /// the field cannot have.
    Field(u32),
    /// By some path it may put over that address something that is not known to be the one of a class
    /// that the object can have. That is never certain.
    OtherTable,
    /// By some path it may put in the field that the object comes from something that is of no class
    /// that the field can have. That is never certain.
    OtherObject,
}

impl Denial {
    /// `what` the instruction at `at` does, against `denied` and what else it `rests` on.
    pub(crate) fn new(
        at: ImageVa,
        what: Contrary,
        denied: Supposition,
        (values, rests): (HypothesisSet, ProgramSet),
    ) -> Self {
        let flow = ProgramSet::of(Supposition::KnownAddresses);
        Self {
            values,
            program: rests.without(flow).union(ProgramSet::of(denied)),
            at,
            what,
            is_certain: true,
            by_limit: false,
        }
    }

    /// The same when `by_limit` says whether only a limit gives it.
    pub(crate) fn only_by_limit(self, by_limit: bool) -> Self {
        Self { by_limit, ..self }
    }

    /// The same, resting on `program` too.
    pub(crate) fn under(self, program: ProgramSet) -> Self {
        let flow = ProgramSet::of(Supposition::KnownAddresses);
        Self {
            program: self.program.union(program.without(flow)),
            ..self
        }
    }

    /// The same when only `is_certain` says whether it can be told so.
    pub(crate) fn only_if(self, is_certain: bool) -> Self {
        Self {
            is_certain: self.is_certain && is_certain,
            ..self
        }
    }

    /// The one of a value that has this one on some ways and `other` on the others. It is the same
    /// in any order.
    pub(crate) fn or(self, other: Self) -> Self {
        let first = if other.at < self.at { other } else { self };
        Self {
            values: self.values.union(other.values),
            program: self.program.union(other.program),
            is_certain: self.is_certain && other.is_certain,
            by_limit: self.by_limit && other.by_limit,
            ..first
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Va;
    use crate::dataflow::Hypothesis;

    /// The code of either way shows it, so it rests on what both need, and is certain when both are.
    #[test]
    fn a_denial_of_two_ways_has_what_both_rest_on_in_any_order() {
        let at = |va| ImageVa {
            image: 0,
            va: Va(va),
        };
        let known = Supposition::KnownAddresses;
        let make = |va, value, rests| {
            let rests = ProgramSet::of(rests).union(ProgramSet::of(known));
            let values = HypothesisSet::of(value);
            let what = Contrary::Table(None);
            Denial::new(at(va), what, Supposition::Declared, (values, rests))
        };
        let far = make(8, Hypothesis::AbiAssumed, Supposition::PublishedField);
        let near = make(4, Hypothesis::Returns, Supposition::GivenModules);
        let both = near.or(far);
        assert_eq!(both, far.or(near));
        assert_eq!((both.at, both.is_certain), (at(4), true));
        assert_eq!(both.values, near.values.union(far.values));
        assert_eq!(both.program, near.program.union(far.program));
        for (one, other) in [(near, far), (far, near)] {
            assert!(!one.only_if(false).or(other).is_certain);
            assert!(!one.or(other.only_if(false)).is_certain);
        }
        // One that does not need the limit is enough.
        for (one, other) in [(true, true), (true, false), (false, true), (false, false)] {
            let both = near.only_by_limit(one).or(far.only_by_limit(other));
            assert_eq!(both.by_limit, one && other);
        }
        // What the flow rests on is told only when it is what the code denies.
        assert!(!both.under(ProgramSet::of(known)).program.contains(known));
        let own = (HypothesisSet::EMPTY, ProgramSet::EMPTY);
        let denied = Denial::new(at(4), Contrary::Table(None), known, own);
        assert_eq!(denied.program, ProgramSet::of(known));
    }
}
