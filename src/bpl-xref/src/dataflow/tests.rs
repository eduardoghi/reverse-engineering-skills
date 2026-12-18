//! Tests of the local dataflow. `lattice` checks the domain and the
//! transfer, and `interpreter` checks the fixed point against concrete
//! executions with an adversarial callee.

mod interpreter;
mod lattice;
