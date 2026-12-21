//! Tests of the local dataflow. `lattice` checks the domain, `interpreter`
//! checks the transfer and the fixed point against concrete executions with
//! an adversarial callee, `transfers` checks the transfers on the lists
//! against those of `reference`, which set one position at a time, and their
//! payments, and `engine` checks the analysis of real flows, its evidence and
//! its quotas, and `points` checks the states at points of
//! a kept solution and their charges.

mod engine;
mod interpreter;
mod lattice;
mod points;
mod reference;
mod transfers;
