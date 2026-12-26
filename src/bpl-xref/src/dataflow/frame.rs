//! Which operation could last change a stack position before a load reads it.
//!
//! A pass of its own over the program that the dataflow solved. The dataflow forgets a position
//! once an address of the frame may have reached other code. This pass keeps what it can still
//! say of the position, and names what that rests on. It gives no value and no address, and
//! nothing that it finds goes back to the dataflow.
//!
//! [`events`] reads the program once and leaves the list of what each operation does to the
//! frame. The rest of the pass works on that list alone.

pub(super) mod events;
