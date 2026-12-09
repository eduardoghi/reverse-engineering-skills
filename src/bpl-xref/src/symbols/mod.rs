mod exports;
mod imports;
mod relocations;

pub use exports::{ExportName, ExportTable, ExportTarget, Forwarder, ForwarderTarget};
pub use imports::{Import, ImportTable, ImportTarget};
pub use relocations::{BaseRelocation, Relocations};

use crate::{Error, Result, Rva};

fn advance(rva: Rva, amount: u32) -> Result<Rva> {
    rva.checked_add(amount)
        .ok_or(Error::Malformed("RVA arithmetic overflow"))
}
