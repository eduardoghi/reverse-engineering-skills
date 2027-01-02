//! What an instruction does, read once for the recovery of the flow and for the
//! values. It depends on the decoded instruction only.

pub(crate) mod flags;
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "only the pass of the frame reads the notes")
)]
pub(crate) mod notes;
pub(crate) mod ops;
