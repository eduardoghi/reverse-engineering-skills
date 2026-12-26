mod exports;
mod imports;
mod relocations;
mod status;

pub(crate) use exports::classify_work;
pub use exports::{
    ExportKind, ExportName, ExportTable, ExportTarget, Forwarder, ForwarderTarget,
    classify_export_name,
};
pub use imports::{Import, ImportSlot, ImportTable, ImportTarget};
pub use relocations::{BaseRelocation, Highlow, HighlowEntries, Patched, Relocations};
pub use status::{TableIssue, TableState, TableStatus};

use crate::{Error, Result, Rva};

fn advance(rva: Rva, amount: u32) -> Result<Rva> {
    rva.checked_add(amount).ok_or(Error::Overflow("RVA"))
}
