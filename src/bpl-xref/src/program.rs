//! What an answer supposes about the program that will run.
//!
//! The files say what each image has, and not which images the program will
//! load. An answer that needs more than the files says so in a
//! [`ProgramSet`], apart from the hypotheses of a value
//! ([`crate::dataflow::HypothesisSet`]). Whoever joins two answers unites
//! their sets, and a consumer can refuse a fact that supposes what it does
//! not accept ([`Supposing::assert_under`]).

use std::fmt;

use crate::listed::listed;

listed! {
    /// One supposition about the program. The bit order is fixed, since the sets
    /// are compared.
    #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
    pub enum Supposition {
        /// The image given for a module is the one that will be loaded under its
        /// name, and not another version of it. The files deny that when the
        /// image lacks a symbol that another one imports from it, and one of the
        /// two is not used then ([`crate::images::Mismatch`]).
        GivenModules = "given-modules",
        /// A routine is what its name and its record in the RTTI say, and each
        /// value is of the class or the interface that they declare. In the old
        /// compilers the name of a static method is that of an instance method,
        /// and the routine is not static. A class helper declares no data and no
        /// other class descends from one, so a class with data is not one and
        /// neither is any above it. The record of a generic method can have the
        /// address of another routine, and it does not when neither a name nor
        /// another record of the routine shows it. The flag that the constructor
        /// of a class receives in DL says whether EAX has a class or an object. A
        /// constructor gives back the object that it received or created, and not
        /// another one that it put in `Self`. An object keeps the class that it
        /// was created with. The files deny that when the last table that the
        /// function itself puts in the object, on every way to the read, is that
        /// of another class by the code alone, and the type is not used then. A
        /// routine that the function calls may put one too, and that is not seen.
        /// The cast of `as` gives an object of the class that it names, whatever
        /// the routine of the module given does. Who calls a routine passes what
        /// the routine declares, and no caller is asked about it. A test of the
        /// table before the call is not read.
        Declared = "declared-types",
        /// A published field has `nil` or an object of the class that the RTTI
        /// gives. The library writes the ones of a form by name, and does not
        /// check the class. An object that the function itself puts in the field
        /// is not compared, since its table may have been changed before.
        PublishedField = "published-field",
        /// The `NewInstance` that a class overrides gives an object of that very
        /// class, as those of the RTL do. Its code is not read.
        PlainNewInstance = "plain-new-instance",
        /// The exception frame that a class constructor unlinks at its end is the
        /// one that `ClassCreate` linked at its start, so every handler of the
        /// constructor is one that its code shows. That is as sure as in a
        /// function whose flow has no orphan, and no more, since a flow does not
        /// see every frame ([`crate::cfg::Flow::exhaustive`]). The flow shows
        /// where both halves are, and each of these is taken for granted. The
        /// routine imported under the name of `ClassCreate` is that of the RTL,
        /// since the handler of its frame is in the other module. Another one
        /// could give the frame a handler that is in the function. The function
        /// gives back the chain of frames that it received, and no routine that it
        /// calls unlinks a frame of its own. Without that a frame that a called
        /// routine linked could be the one unlinked here, with a handler that the
        /// flow does not show. And the constructor unlinks a frame only when
        /// `ClassCreate` ran. The flow shows that a test decides it and not what
        /// the test compares, so a function that has another frame linked for it
        /// when it allocates no object, and unlinks either at the same place,
        /// would have such a handler too.
        ConstructorFrame = "constructor-frame",
        /// Nothing reaches a position of the frame of the function, nor gives back or leaves in the
        /// memory an address of it, except through an address that the function made and gave away
        /// in this activation. That is so of a callee, and of what the function receives in a
        /// register or an argument, reads from the memory or from a position that it has not
        /// written, or takes from a limit of the stack. No register gets such an address in parts,
        /// through the flags, the way that a branch went or the x87. The same holds for the frame of
        /// a callee where it keeps the registers that it gives back. That is said of the callee as a
        /// whole, so a register that it never writes rests on this too when it keeps another one
        /// there.
        ///
        /// [`Hypothesis::PrivateFrame`](crate::dataflow::Hypothesis::PrivateFrame) says the same
        /// of one value, and refusing only one of the two leaves the answers that rest on the other.
        /// [`Assumptions::named`](crate::vcall::Assumptions::named) refuses both.
        PrivateLocals = "private-locals",
        /// A block that the function gives away starts at the address given, grows up and does not
        /// get to where the function saved the EBP that it received. That is also so of a pointer
        /// that the function reads back from the memory or gets back from a callee.
        UpwardBlocks = "upward-blocks",
        /// While the analysis does not know where the stack is, what the function pushes, and what
        /// a callee or the RTL keeps in the stack, is below every position that the function still
        /// reads, by an address that the analysis places, before it is written again. The one
        /// exception is the push that takes the space of the position before the function uses it.
        /// The exception record that the function links is below every position that it reads, or
        /// whose address it gives away, by an address that the analysis places, while the record is
        /// linked. What closes a `try` takes out the newest record of the function that is still
        /// linked. The function gives away only addresses of positions whose space it has, and who
        /// got one does not use it after the stack goes above it. The record that `ClassCreate`
        /// links for a constructor is one of the function.
        StackBelowLocals = "stack-below-locals",
        /// Only the code of the executable sections runs, and it enters a
        /// function, at its start, past it or in the 64 bytes before it, only by
        /// a near direct branch (`call`, `jmp`, one with a condition, `loop` or
        /// `jecxz`), through a relocated address or by an address that the image
        /// gives to who loads it, as an export, the entry point or a TLS
        /// callback. Code in a section of data or in the headers, a far branch,
        /// `xbegin`, an address that is computed or that no relocation shows, as
        /// one that `push` and `ret` go to, or one that code outside the image
        /// finds by itself would enter it unseen. So would code that jumps by a
        /// table of the function that it reads from an address out of the table,
        /// as `jmp [table - 4 + eax*4]`, code that goes to a branch into the function
        /// by a table that it reads from an address in another row of relocated
        /// dwords, code that begins inside an instruction,
        /// one of the function too, more than 64 bytes before a part of the
        /// function and runs from there into the part, and code that no flow
        /// examines and that takes the `jmp` or the `ret` that guards the part
        /// for bytes of another instruction. No handler goes on inside a function
        /// after a fault or an exception, except where the flow of the function
        /// shows, nor gives it back with anything changed in its registers, flags
        /// or frame. A call gives the control back once, and only to the
        /// instruction after it. A routine that by its name does not give the
        /// control back does not. Nothing else that runs at the same time changes
        /// the frame of a function. The code and the tables of the files do not
        /// change while the program runs, and an object keeps the table that it
        /// was created with. The function and the callers that were read deny
        /// the first of these when one of their calls goes through the stack, or
        /// through a register with an address that enters the function, or a
        /// caller on the way to its branch, on every way and by the code alone.
        /// Then the callers found are not taken for all, and neither are they
        /// when a quota leaves those registers unread.
        KnownAddresses = "known-addresses",
        /// No code outside of the examined flows runs into a function or into one
        /// of its callers, whether it falls into them, jumps past their start or
        /// begins to decode inside an instruction, which may be one of the function
        /// itself or of another examined flow. A flow is examined when its
        /// start is in the index of the starts and near enough before the
        /// address, so code that the index does not have is never examined. One
        /// that only a call or a jump gives ([`Supposition::CalledStart`]) is not
        /// examined for an address that another flow holds. A branch that no
        /// exact flow has counts as known only when something that runs gets to
        /// it, which is looked for from the branch back. Past a call only an
        /// exact flow shows that, or one that lacks only where its jumps go out
        /// of it. Any other branch of a flow that is not exact, and its running
        /// into what comes after it, is code that this says does not enter.
        ///
        /// An answer of `vcall` names it when code that no exact flow shows may be
        /// next to a part of the function, or when bytes read as a branch into it and
        /// are not certain to be that branch. Those bytes may be inside another
        /// instruction, one of the function too, unless the call is reached from
        /// there anyway. It also names it when something else has the address of a
        /// table of the function that leads there, when the image has no
        /// relocations, where nothing tells an address of the function from a
        /// number, and when the search of the file for those ways in did not end or
        /// was not made.
        IndexedOwners = "indexed-owners",
        /// Each call to a routine of the RTL that clears managed values, in a `finally` of the
        /// function that goes on to its epilogue, takes whole variables, from the address given up
        /// to the end of what it clears. A block that the function gives away below that address
        /// does not get to it, and one given away inside does not go past the end. That is also so
        /// of a pointer that the function reads back from the memory or gets back from a callee.
        /// The compiler puts such a `finally` there to clear the strings, interfaces and the like
        /// of the function, and one of the program looks the same. Code there that clears a part of
        /// a variable, as a field of a record, would show the same too.
        CleanupBounds = "cleanup-bounds",
        /// What reads as a call or a jump is one, and the address that it goes to
        /// starts a function, though the bytes before that address do not look
        /// like the end of another one and nothing else says so. The bytes of
        /// that call may be inside an instruction of another function, and
        /// nobody looks. Whatever the second examination of an address adds
        /// supposes it.
        CalledStart = "called-start",
    }
}

impl Supposition {
    const fn bit(self) -> u16 {
        1 << self as u16
    }
}

/// Set of suppositions, ordered by inclusion. A larger set is a weaker fact.
#[derive(Clone, Copy, Default, Eq, Hash, PartialEq)]
pub struct ProgramSet(u16);

impl ProgramSet {
    /// What the bytes of the files prove by themselves.
    pub const EMPTY: ProgramSet = ProgramSet(0);

    pub const ALL: ProgramSet = ProgramSet(u16::MAX >> (16 - Supposition::ALL.len()));

    pub const fn of(supposition: Supposition) -> Self {
        ProgramSet(supposition.bit())
    }

    pub const fn union(self, other: ProgramSet) -> Self {
        ProgramSet(self.0 | other.0)
    }

    pub const fn contains(self, supposition: Supposition) -> bool {
        self.0 & supposition.bit() != 0
    }

    pub const fn is_subset(self, other: ProgramSet) -> bool {
        self.0 & !other.0 == 0
    }

    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// Those that `other` does not have.
    pub const fn without(self, other: ProgramSet) -> Self {
        ProgramSet(self.0 & !other.0)
    }

    pub fn iter(self) -> impl Iterator<Item = Supposition> {
        Supposition::ALL
            .into_iter()
            .filter(move |&supposition| self.contains(supposition))
    }
}

impl fmt::Debug for ProgramSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}

/// A fact and everything that it supposes about the program.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Supposing<T> {
    pub fact: T,
    pub program: ProgramSet,
}

impl<T> Supposing<T> {
    /// The fact, if it supposes nothing besides `allowed`.
    /// [`ProgramSet::EMPTY`] asks for a proof by the files alone.
    pub fn assert_under(self, allowed: ProgramSet) -> Option<T> {
        self.program.is_subset(allowed).then_some(self.fact)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_fact_is_given_only_to_who_accepts_all_that_it_supposes() {
        let given = ProgramSet::of(Supposition::GivenModules);
        let fact = |program| Supposing { fact: 7, program };
        assert_eq!(
            fact(ProgramSet::EMPTY).assert_under(ProgramSet::EMPTY),
            Some(7)
        );
        assert_eq!(fact(ProgramSet::EMPTY).assert_under(given), Some(7));
        assert_eq!(fact(given).assert_under(given), Some(7));
        assert_eq!(fact(given).assert_under(ProgramSet::EMPTY), None);
    }

    #[test]
    fn a_union_keeps_what_each_side_supposes() {
        let given = ProgramSet::of(Supposition::GivenModules);
        assert_eq!(ProgramSet::EMPTY.union(given), given);
        assert_eq!(given.union(ProgramSet::EMPTY), given);
        assert!(ProgramSet::EMPTY.is_empty() && !given.is_empty());
        let both = given.union(ProgramSet::of(Supposition::Declared));
        assert_eq!(
            both.iter().collect::<Vec<_>>(),
            [Supposition::GivenModules, Supposition::Declared]
        );
        let each = Supposition::ALL.map(ProgramSet::of);
        for (at, one) in each.iter().enumerate() {
            assert_eq!(one.iter().collect::<Vec<_>>(), [Supposition::ALL[at]]);
        }
        assert!(given.is_subset(both) && !both.is_subset(given));
        assert_eq!(ProgramSet::EMPTY.iter().count(), 0);
        let all = Supposition::ALL.map(ProgramSet::of);
        let all = all.into_iter().fold(both, ProgramSet::union);
        assert_eq!(all.iter().collect::<Vec<_>>(), Supposition::ALL);
        assert_eq!(format!("{given:?}"), "{GivenModules}");
        assert_eq!(Supposition::GivenModules.as_str(), "given-modules");
    }
}
