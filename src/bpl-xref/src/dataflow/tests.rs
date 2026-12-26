//! Tests of the local dataflow. `lattice` checks the domain, `interpreter`
//! checks the transfer and the fixed point against concrete executions with
//! an adversarial callee, `transfers` checks the transfers on the lists
//! against those of `reference`, which set one position at a time, and their
//! payments, `origins` checks that the loads and the calls are monotone in each of
//! their inputs, `stores` checks what a write through an address that rests on a
//! hypothesis leaves behind, `control` checks the instructions that give the control to
//! other code, `engine` checks the analysis of real flows, its evidence and
//! its quotas, `defs` checks the pass of the definitions against the transfers and its
//! charges, `frame` checks the events of the stack positions and their charges, and
//! `points` checks the states at points of a kept solution and their charges.

mod control;
mod defs;
mod engine;
mod frame;
mod interpreter;
mod lattice;
mod order;
mod origins;
mod points;
mod reach;
mod reference;
mod stores;
mod thread;
mod transfers;
