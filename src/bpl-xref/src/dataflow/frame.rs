//! Which operation could last change a stack position before a load reads it.
//!
//! A pass of its own over the program that the dataflow solved. The dataflow forgets a position
//! once an address of the frame may have reached other code. This pass keeps what it can still
//! say of the position, and names what that rests on. It gives no value and no address, and
//! nothing that it finds goes back to the dataflow.
//!
//! [`events`] reads the program once and leaves the list of what each operation does to the
//! frame. The rest of the pass works on that list and on the operations, and asks nothing more
//! of the values. [`space`] says what the function gave back of its stack, [`classes`] which
//! registers may hold an address of the frame that did not leave, and [`exposure`] which
//! positions the addresses that left may reach.
//!
//! # What every answer supposes
//!
//! Three things may hold an address of the frame that the function did not put there: a register
//! or an argument that it receives, EBP too, memory out of the frame, and a position of the
//! frame that it has not written since it took the space, or whose space it does not have. Such
//! an address reaches the frame only when it comes from one that the function gave away in this
//! activation. The other case is an old address, which another activation or a callee left behind
//! and which happens to fall in the same place. The address of a record of the function, which it
//! reads back from `fs:[0]` for the link of the next record, is followed only by the RTL, and only
//! whole. No answer lists this.

pub(super) mod classes;
pub(super) mod events;
pub(super) mod exposure;
pub(super) mod space;
