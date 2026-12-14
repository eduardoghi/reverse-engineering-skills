//! Bounded, on-demand control-flow graphs.
//!
//! Blocks and edges are kept compactly. Instructions are re-decoded from the
//! original `PeView` when a query needs them; the complete [`Instruction`] IR is
//! never retained by the CFG.

mod budget;

pub use budget::{CfgBudget, CfgError, CfgLimits, CfgResource, CfgStats, CfgStop, WorkKind};

const DECODE_WORK: u64 = 64;
