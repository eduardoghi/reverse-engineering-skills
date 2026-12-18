//! Direct branch sites found by a byte scan of the executable sections.
//!
//! [`scan_direct_sites`] finds every `E8`/`E9` (`call`/`jmp rel32`),
//! `0F 80..8F` (`jcc rel32`) and `70..7F`/`EB` (`jcc`/`jmp rel8`) whose
//! target, the address after the branch plus the displacement modulo 2^32,
//! is one of the queried targets. The scan only reads bytes, so a site may
//! lie inside another instruction. Whether an instruction starts there is a
//! claim of [`crate::claim`], never of the scan.
//!
//! The work is charged before the bytes are read, [`SCAN_UNITS_PER_BYTE`]
//! units per byte for the three passes of a block of [`SCAN_BLOCK`] bytes,
//! plus one binary search over the targets for each candidate, charged before
//! it runs. A quota that refuses a block or a candidate stops the scan, and
//! [`SiteScan::stopped`] keeps the last address of the last block scanned in
//! full, so a caller never reads an interrupted scan as complete.

use memchr::{memchr_iter, memchr2_iter};

use crate::cfg::CfgResource;
use crate::locate::Exhaustion;
use crate::strings::for_each_section_bytes;
use crate::{Budget, Error, PeView, Result, Va};

/// Work units per scanned byte, one for each pass over a block.
pub const SCAN_UNITS_PER_BYTE: u64 = 3;
/// Bytes scanned per charge. The scan stops at the first block it cannot
/// pay for.
pub const SCAN_BLOCK: usize = 1 << 12;

const CALL: u8 = 0xe8;
const JMP: u8 = 0xe9;
const TWO_BYTE: u8 = 0x0f;
const SHORT_JMP: u8 = 0xeb;

/// Each rel32 branch whose opcode, `opsize` bytes long, is at one of
/// `positions` in `chunk`, with its target, when the displacement fits in
/// the chunk. `base` is the address of the first byte of `chunk`. The
/// `CodeIndex` reads its direct calls through the same loop.
pub(crate) fn rel32_branches<'c>(
    chunk: &'c [u8],
    base: Va,
    opsize: usize,
    positions: impl Iterator<Item = usize> + 'c,
) -> impl Iterator<Item = (usize, Va)> + 'c {
    positions.filter_map(move |position| {
        let field = position.checked_add(opsize)?;
        let end = field.checked_add(4)?;
        let raw = chunk.get(field..end)?;
        let relative = i32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]);
        let next = (base.0 + end as u64) & u64::from(u32::MAX);
        Some((
            position,
            Va(next.wrapping_add_signed(i64::from(relative)) & u64::from(u32::MAX)),
        ))
    })
}

/// The encoding of a direct branch site.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum BranchForm {
    /// `E8 rel32`.
    Call,
    /// `E9 rel32`.
    Jmp32,
    /// `0F 8x rel32`, with the condition in the low nibble.
    Jcc32 { condition: u8 },
    /// `EB rel8`.
    Jmp8,
    /// `7x rel8`, with the condition in the low nibble.
    Jcc8 { condition: u8 },
}

const CONDITIONS: [&str; 16] = [
    "jo", "jno", "jb", "jae", "je", "jne", "jbe", "ja", "js", "jns", "jp", "jnp", "jl", "jge",
    "jle", "jg",
];

impl BranchForm {
    /// `call`, `jmp` or the mnemonic of the condition, as the Python
    /// reference names it.
    pub fn mnemonic(self) -> &'static str {
        match self {
            Self::Call => "call",
            Self::Jmp32 | Self::Jmp8 => "jmp",
            Self::Jcc32 { condition } | Self::Jcc8 { condition } => {
                CONDITIONS[usize::from(condition & 0xf)]
            }
        }
    }

    /// Whether the branch is a `call` or `jmp` with a 32-bit displacement,
    /// the two forms whose start the Python reference never checks.
    pub fn is_rel32(self) -> bool {
        matches!(self, Self::Call | Self::Jmp32)
    }

    /// Bytes of the encoding.
    pub fn size(self) -> u8 {
        match self {
            Self::Call | Self::Jmp32 => 5,
            Self::Jcc32 { .. } => 6,
            Self::Jmp8 | Self::Jcc8 { .. } => 2,
        }
    }
}

/// A byte sequence that encodes a direct branch to a queried target.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct DirectSite {
    pub site: Va,
    pub target: Va,
    pub form: BranchForm,
}

/// Where a quota stopped the scan.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ScanStop {
    /// The last address of the last block scanned in full, `None` when no
    /// block was. Sites after it may exist that the scan did not find.
    pub reached: Option<Va>,
    pub cause: Exhaustion,
}

/// The sites that a scan found, sorted by address, and where it stopped, if
/// a quota stopped it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SiteScan {
    pub sites: Vec<DirectSite>,
    pub stopped: Option<ScanStop>,
}

/// The quota that a refusal of the parent budget stands for, `None` for an
/// error that is not a quota.
pub(crate) fn parent_exhaustion(error: &Error) -> Option<Exhaustion> {
    match error {
        Error::Limit("work") => Some(Exhaustion::Cfg(CfgResource::ParentWork)),
        Error::Limit("memory") => Some(Exhaustion::Cfg(CfgResource::ParentMemory)),
        _ => None,
    }
}

/// Every direct branch site of the executable sections whose target is in
/// `targets`, which must be sorted, in ascending order of address. Each
/// section is scanned over the bytes that the file holds for it, as the
/// Python reference reads them, and a branch counts only when its whole
/// encoding lies in the section.
pub fn scan_direct_sites(
    image: &PeView<'_>,
    targets: &[Va],
    budget: &mut Budget,
) -> Result<SiteScan> {
    debug_assert!(targets.windows(2).all(|pair| pair[0] <= pair[1]));
    let lookup = u64::from((targets.len().max(1) as u64).ilog2() + 1);
    let mut sites = Vec::new();
    let mut reached = None;
    let mut stopped = None;
    for_each_section_bytes(image, true, budget, |budget, base, chunk| {
        if stopped.is_some() {
            return Ok(());
        }
        match scan_section(
            base,
            chunk,
            targets,
            lookup,
            budget,
            &mut sites,
            &mut reached,
        ) {
            Ok(()) => Ok(()),
            Err(error) => match parent_exhaustion(&error) {
                Some(cause) => {
                    stopped = Some(ScanStop { reached, cause });
                    Ok(())
                }
                None => Err(error),
            },
        }
    })?;
    // The passes of a block find its sites out of order. Sorting is
    // charged, and refused like the scan.
    if let Err(error) = budget.sort(sites.len()) {
        let cause = parent_exhaustion(&error).ok_or(error)?;
        stopped.get_or_insert(ScanStop { reached, cause });
    }
    sites.sort_unstable();
    Ok(SiteScan { sites, stopped })
}

fn scan_section(
    base: Va,
    chunk: &[u8],
    targets: &[Va],
    lookup: u64,
    budget: &mut Budget,
    sites: &mut Vec<DirectSite>,
    reached: &mut Option<Va>,
) -> Result<()> {
    let wanted = |target: Va| targets.binary_search(&target).is_ok();
    let mut from = 0;
    while from < chunk.len() {
        let to = chunk.len().min(from + SCAN_BLOCK);
        budget.work(((to - from) as u64).saturating_mul(SCAN_UNITS_PER_BYTE))?;
        let block = &chunk[from..to];
        let at = |position: usize| Va(base.0 + position as u64);
        let rel32 = rel32_branches(
            chunk,
            base,
            1,
            memchr2_iter(CALL, JMP, block).map(|position| position + from),
        );
        for (position, target) in rel32 {
            budget.work(lookup)?;
            if wanted(target) {
                let form = if chunk[position] == CALL {
                    BranchForm::Call
                } else {
                    BranchForm::Jmp32
                };
                let site = DirectSite {
                    site: at(position),
                    target,
                    form,
                };
                budget.push(sites, site)?;
            }
        }
        let jcc32 = memchr_iter(TWO_BYTE, block)
            .map(|position| position + from)
            .filter(|&position| {
                chunk
                    .get(position + 1)
                    .is_some_and(|&opcode| opcode & 0xf0 == 0x80)
            });
        for (position, target) in rel32_branches(chunk, base, 2, jcc32) {
            budget.work(lookup)?;
            if wanted(target) {
                let site = DirectSite {
                    site: at(position),
                    target,
                    form: BranchForm::Jcc32 {
                        condition: chunk[position + 1] & 0xf,
                    },
                };
                budget.push(sites, site)?;
            }
        }
        for position in from..to {
            let opcode = chunk[position];
            if opcode & 0xf0 != 0x70 && opcode != SHORT_JMP {
                continue;
            }
            let Some(&relative) = chunk.get(position + 1) else {
                continue;
            };
            budget.work(lookup)?;
            let next = (base.0 + position as u64 + 2) & u64::from(u32::MAX);
            let target =
                Va(next.wrapping_add_signed(i64::from(relative as i8)) & u64::from(u32::MAX));
            if wanted(target) {
                let form = if opcode == SHORT_JMP {
                    BranchForm::Jmp8
                } else {
                    BranchForm::Jcc8 {
                        condition: opcode & 0xf,
                    }
                };
                let site = DirectSite {
                    site: at(position),
                    target,
                    form,
                };
                budget.push(sites, site)?;
            }
        }
        *reached = Some(at(to - 1));
        from = to;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rel32_targets_wrap_and_stop_at_the_chunk_end() {
        let chunk = [0xe8, 0xfb, 0xff, 0xff, 0xff, 0xe8, 0, 0, 0];
        let found: Vec<_> =
            rel32_branches(&chunk, Va(0x1000), 1, memchr_iter(CALL, &chunk)).collect();
        // `call $` to itself, and the second call has no room for its field.
        assert_eq!(found, vec![(0, Va(0x1000))]);
        let wrapped: Vec<_> =
            rel32_branches(&[0xe9, 0, 0, 0, 0], Va(0xffff_fffb), 1, [0].into_iter()).collect();
        assert_eq!(wrapped, vec![(0, Va(0))]);
    }

    #[test]
    fn forms_name_the_python_mnemonics() {
        assert_eq!(BranchForm::Call.mnemonic(), "call");
        assert_eq!(BranchForm::Jmp8.mnemonic(), "jmp");
        assert_eq!(BranchForm::Jcc8 { condition: 4 }.mnemonic(), "je");
        assert_eq!(BranchForm::Jcc32 { condition: 0xf }.mnemonic(), "jg");
        assert!(BranchForm::Jmp32.is_rel32() && !BranchForm::Jmp8.is_rel32());
    }
}
