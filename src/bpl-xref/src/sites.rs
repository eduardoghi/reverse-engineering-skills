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
//! it runs, and [`ORDER_WORK`] for each site found, charged before it is kept.
//! A quota that refuses a block, a candidate or a site stops the scan, and
//! [`SiteScan::stopped`] keeps the last address of the last block scanned in
//! full, so a caller never reads an interrupted scan as complete.
//!
//! [`BranchIndex`] holds the branches of an image to every start of its code
//! index, from one scan. It also has the forms that `calls` does not list,
//! `loop`, `loope`, `loopne` and `jecxz` (`E0..E3 rel8`) and the branches with
//! a 16-bit operand size, and it reads the executable sections to the end of
//! the bytes that the loader maps, past the size that they declare, where code
//! added to a finished file goes. A branch there may end in the zeros that
//! complete the page or in the next section. Each `call` to any other address
//! of an executable section is in it too, since it may enter a function past
//! its start. Its scan pays one more unit per byte, for a fourth pass, when the
//! image has a start that a branch of 16 bits can reach, [`MAX_PREFIXES`] more
//! for each branch that may have the prefix, and the last bytes of each
//! section again with the few that follow them. It pays for bytes that it
//! reads and never for the size that a section declares.

use memchr::{memchr_iter, memchr2_iter};

use crate::cfg::{CfgResource, search_work};
use crate::code_index::FunctionStart;
use crate::locate::Exhaustion;
use crate::sorting::{sort_by_key, sort_held};
use crate::strings::for_each_section_bytes;
use crate::{Budget, Error, PeView, Result, Rva, Va};

/// Work units per scanned byte, one for each pass over a block.
pub const SCAN_UNITS_PER_BYTE: u64 = 3;
/// Bytes scanned per charge. The scan stops at the first block it cannot
/// pay for.
pub const SCAN_BLOCK: usize = 1 << 12;
/// Work of putting a site in the order of its block, which has at most one site
/// for each byte, one comparison to tell the block and one for each level.
pub const ORDER_WORK: u64 = SCAN_BLOCK.ilog2() as u64 + 1;

const CALL: u8 = 0xe8;
const JMP: u8 = 0xe9;
const TWO_BYTE: u8 = 0x0f;
const SHORT_JMP: u8 = 0xeb;
const OPERAND_SIZE: u8 = 0x66;
/// An instruction has at most 15 bytes, the last ones not prefixes.
pub(crate) const MAX_PREFIXES: usize = 14;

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
    /// `E0..E3 rel8`, `loopne`, `loope`, `loop` and `jecxz`, with the opcode
    /// in the low bits. Only a [`BranchIndex`] has it.
    Loop8 { opcode: u8 },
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
            Self::Loop8 { opcode } => ["loopne", "loope", "loop", "jecxz"][usize::from(opcode & 3)],
        }
    }

    /// Whether the branch is a `call` or `jmp` with a 32-bit displacement,
    /// the two forms whose start the Python reference never checks.
    pub fn is_rel32(self) -> bool {
        matches!(self, Self::Call | Self::Jmp32)
    }

    /// Whether the displacement has 32 bits, without `word`.
    pub(crate) fn is_long(self) -> bool {
        matches!(self, Self::Call | Self::Jmp32 | Self::Jcc32 { .. })
    }

    /// Bytes of the encoding.
    pub fn size(self) -> u8 {
        match self {
            Self::Call | Self::Jmp32 => 5,
            Self::Jcc32 { .. } => 6,
            Self::Jmp8 | Self::Jcc8 { .. } | Self::Loop8 { .. } => 2,
        }
    }

    /// Bytes from the opcode on, `word` with a 16-bit operand size.
    fn size_as(self, word: bool) -> u8 {
        match self {
            Self::Call | Self::Jmp32 | Self::Jcc32 { .. } if word => self.size() - 2,
            _ => self.size(),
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
    let mut sites = Vec::new();
    let mut reached = None;
    let mut stopped = None;
    let scan = Scan {
        wanted: |target: Va, _| targets.binary_search(&target).is_ok(),
        lookup: u64::from((targets.len().max(1) as u64).ilog2() + 1),
        every: false,
        words: false,
    };
    for_each_section_bytes(image, true, budget, |budget, base, chunk| {
        if stopped.is_some() {
            return Ok(());
        }
        let first = sites.len();
        let found = scan.section(base, chunk, budget, &mut reached, |budget, found| {
            if sites.is_empty() {
                // What the sort of a block needs besides the sites.
                budget.reserve((SCAN_BLOCK / 2 * size_of::<DirectSite>()) as u64)?;
            }
            budget.work(ORDER_WORK)?;
            let site = DirectSite {
                site: found.site,
                target: found.target,
                form: found.form,
            };
            budget.push(&mut sites, site)
        });
        // The passes of a block find its sites out of order. The blocks go up,
        // and so do the sections, so the order of each block is that of all.
        // What it takes is paid for, so a quota leaves those found in order.
        let block = |site: &DirectSite| (site.site.0 - base.0) / SCAN_BLOCK as u64;
        for sites in sites[first..].chunk_by_mut(|one, next| block(one) == block(next)) {
            sort_held(sites);
        }
        match found {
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
    Ok(SiteScan { sites, stopped })
}

/// What a scan looks for.
struct Scan<W> {
    wanted: W,
    /// Work of one question to `wanted`.
    lookup: u64,
    /// Whether the forms that only a [`BranchIndex`] has count.
    every: bool,
    /// Whether an operand size of 16 bits can reach a target, which has to be
    /// below 64 KiB.
    words: bool,
}

/// A branch that a scan found, `site` where its opcode is.
#[derive(Clone, Copy)]
struct Found {
    site: Va,
    target: Va,
    form: BranchForm,
    word: bool,
}

impl<W: Fn(Va, BranchForm) -> bool> Scan<W> {
    fn section(
        &self,
        base: Va,
        chunk: &[u8],
        budget: &mut Budget,
        reached: &mut Option<Va>,
        mut found: impl FnMut(&mut Budget, Found) -> Result<()>,
    ) -> Result<()> {
        let mut from = 0;
        while from < chunk.len() {
            let to = chunk.len().min(from + SCAN_BLOCK);
            budget.work(((to - from) as u64).saturating_mul(SCAN_UNITS_PER_BYTE))?;
            let block = &chunk[from..to];
            let at = |position: usize| Va(base.0 + position as u64);
            let mut take = |budget: &mut Budget, position, target, form, word| {
                budget.work(self.lookup)?;
                if !(self.wanted)(target, form) {
                    return Ok(());
                }
                let site = at(position);
                found(
                    budget,
                    Found {
                        site,
                        target,
                        form,
                        word,
                    },
                )
            };
            let rel32 = memchr2_iter(CALL, JMP, block).map(|position| position + from);
            for (position, target) in rel32_branches(chunk, base, 1, rel32) {
                let form = if chunk[position] == CALL {
                    BranchForm::Call
                } else {
                    BranchForm::Jmp32
                };
                take(budget, position, target, form, false)?;
            }
            let jcc32 = |position: &usize| {
                chunk
                    .get(position + 1)
                    .is_some_and(|&opcode| opcode & 0xf0 == 0x80)
            };
            let conditional = memchr_iter(TWO_BYTE, block)
                .map(|position| position + from)
                .filter(jcc32);
            for (position, target) in rel32_branches(chunk, base, 2, conditional) {
                let condition = chunk[position + 1] & 0xf;
                take(
                    budget,
                    position,
                    target,
                    BranchForm::Jcc32 { condition },
                    false,
                )?;
            }
            for position in from..to {
                let opcode = chunk[position];
                let form = match opcode {
                    SHORT_JMP => BranchForm::Jmp8,
                    0x70..=0x7f => BranchForm::Jcc8 {
                        condition: opcode & 0xf,
                    },
                    0xe0..=0xe3 if self.every => BranchForm::Loop8 { opcode: opcode & 3 },
                    _ => continue,
                };
                let Some(&relative) = chunk.get(position + 1) else {
                    continue;
                };
                let next = base.0 + position as u64 + 2;
                let target = next.wrapping_add_signed(i64::from(relative as i8));
                let target = Va(target & u64::from(u32::MAX));
                take(budget, position, target, form, false)?;
                if self.words && has_word_prefix(chunk, position, budget)? {
                    take(budget, position, Va(target.0 & 0xffff), form, true)?;
                }
            }
            if self.words {
                budget.work((to - from) as u64)?;
                for position in from..to {
                    let form = match chunk[position] {
                        CALL => BranchForm::Call,
                        JMP => BranchForm::Jmp32,
                        TWO_BYTE if jcc32(&position) => BranchForm::Jcc32 {
                            condition: chunk[position + 1] & 0xf,
                        },
                        _ => continue,
                    };
                    let end = position + usize::from(form.size_as(true));
                    let Some(&[low, high]) = chunk.get(end - 2..end) else {
                        continue;
                    };
                    if has_word_prefix(chunk, position, budget)? {
                        let relative = u64::from(u16::from_le_bytes([low, high]));
                        let target = Va((base.0 + end as u64 + relative) & 0xffff);
                        take(budget, position, target, form, true)?;
                    }
                }
            }
            *reached = Some(at(to - 1));
            from = to;
        }
        Ok(())
    }
}

/// Bytes of the last branch that can start in a section, but for its opcode.
const PAST_END: usize = 5;

/// The last bytes of `bytes`, which are at `rva`, with those that the loader
/// leaves after them, so that a branch that goes on past the end is whole.
/// Gives the bytes used and the place of the first one in `bytes`.
fn joined(
    image: &PeView<'_>,
    rva: u32,
    bytes: &[u8],
    seam: &mut [u8; MAX_PREFIXES + 2 * PAST_END],
) -> (usize, usize) {
    let from = bytes.len().saturating_sub(MAX_PREFIXES + PAST_END);
    let kept = &bytes[from..];
    seam[..kept.len()].copy_from_slice(kept);
    let mut len = kept.len();
    for past in 0..PAST_END as u32 {
        let at = rva
            .checked_add(bytes.len() as u32)
            .and_then(|end| end.checked_add(past));
        let Some(byte) = at.and_then(|at| image.loaded_byte(Rva(at))) else {
            break;
        };
        seam[len] = byte;
        len += 1;
    }
    (len, from)
}

/// Whether `byte` changes an instruction that starts after it.
pub(crate) fn is_prefix(byte: u8) -> bool {
    matches!(
        byte,
        0x26 | 0x2e | 0x36 | 0x3e | 0x64 | 0x65 | OPERAND_SIZE | 0x67 | 0xf0 | 0xf2 | 0xf3
    )
}

/// Whether the prefixes right before the opcode at `position` may give it an
/// operand size of 16 bits.
fn has_word_prefix(chunk: &[u8], position: usize, budget: &mut Budget) -> Result<bool> {
    budget.work(MAX_PREFIXES as u64)?;
    Ok(chunk[position.saturating_sub(MAX_PREFIXES)..position]
        .iter()
        .rev()
        .take_while(|&&byte| is_prefix(byte))
        .any(|&byte| byte == OPERAND_SIZE))
}

/// A branch of a [`BranchIndex`], which may lie inside another instruction.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EntrySite {
    target: u32,
    site: u32,
    /// The opcode, whose displacement has 32 or 8 bits without `word`.
    pub form: BranchForm,
    /// Whether the operand size is of 16 bits, so that the target is the low
    /// half of the address.
    pub word: bool,
}

impl EntrySite {
    pub fn target(&self) -> Va {
        Va(u64::from(self.target))
    }

    /// Where the opcode is, after any prefix.
    pub fn site(&self) -> Va {
        Va(u64::from(self.site))
    }

    /// Bytes from the opcode on.
    pub(crate) fn size(&self) -> u8 {
        self.form.size_as(self.word)
    }

    /// `jecxz` reads ECX, and the other forms of its group change it.
    pub(crate) fn is_jecxz(&self) -> bool {
        self.form == BranchForm::Loop8 { opcode: 3 }
    }

    /// Whether an instruction of `len` bytes is this branch, `before` its
    /// bytes until the opcode. A segment or a repeat prefix changes nothing in
    /// a branch, and an operand size prefix changes its target.
    pub fn is(&self, before: &[u8], len: u8) -> bool {
        usize::from(len) == before.len() + usize::from(self.form.size_as(self.word))
            && before.iter().all(|&byte| is_prefix(byte))
            && before.contains(&OPERAND_SIZE) == self.word
    }
}

/// Every direct branch of the executable sections of an image to a start of
/// its code index, and every other one with a displacement of 32 bits to an
/// address of those sections, by target and then by address. The short ones to
/// other addresses are near them ([`short_branches`]).
#[derive(Clone, Debug)]
pub struct BranchIndex {
    sites: Vec<EntrySite>,
    stopped: Option<ScanStop>,
}

impl BranchIndex {
    /// Scans `image` once for `starts`, which must be sorted. A quota that
    /// stops the scan leaves an index without sites that names it.
    pub(crate) fn build(
        image: &PeView<'_>,
        starts: &[FunctionStart],
        budget: &mut Budget,
    ) -> Result<Self> {
        let mut sites: Vec<EntrySite> = Vec::new();
        let mut reached = None;
        let scan = Scan {
            wanted: |target: Va, form: BranchForm| {
                let start = starts.binary_search_by_key(&target, |start| start.va);
                let code = || {
                    let section = image
                        .va_to_rva(target)
                        .and_then(|rva| image.section_at(rva));
                    section.is_some_and(|section| section.executable)
                };
                start.is_ok() || form.is_long() && code()
            },
            lookup: search_work(starts.len()) + search_work(image.sections().len()),
            every: true,
            words: starts.first().is_some_and(|start| start.va.0 <= 0xffff),
        };
        let mut read = || {
            let search = search_work(image.sections().len()) + 1;
            for section in image.sections() {
                budget.work(search)?;
                let bytes = image.mapped_part(section.rva);
                let Some((rva, bytes)) = bytes.filter(|_| section.executable) else {
                    continue;
                };
                let base = Va(image.image_base().0 + u64::from(rva.0));
                let mut add = |budget: &mut Budget, found: Found| {
                    let site = EntrySite {
                        target: found.target.0 as u32,
                        site: found.site.0 as u32,
                        form: found.form,
                        word: found.word,
                    };
                    budget.push(&mut sites, site)
                };
                scan.section(base, bytes, budget, &mut reached, &mut add)?;
                budget.work(PAST_END as u64 * search)?;
                let mut seam = [0; MAX_PREFIXES + 2 * PAST_END];
                let (len, from) = joined(image, rva.0, bytes, &mut seam);
                let end = base.0 + bytes.len() as u64;
                let start = Va(base.0 + from as u64);
                scan.section(
                    start,
                    &seam[..len],
                    budget,
                    &mut reached,
                    |budget, found| {
                        // The others were found above.
                        let size = u64::from(found.form.size_as(found.word));
                        if found.site.0 < end && found.site.0 + size > end {
                            add(budget, found)
                        } else {
                            Ok(())
                        }
                    },
                )?;
            }
            budget.sort(sites.len())?;
            sort_by_key(&mut sites, budget, |site| {
                (site.target, site.site, site.word)
            })
        };
        if let Err(error) = read() {
            let cause = parent_exhaustion(&error).ok_or(error)?;
            return Ok(Self {
                sites: Vec::new(),
                stopped: Some(ScanStop { reached, cause }),
            });
        }
        Ok(Self {
            sites,
            stopped: None,
        })
    }

    /// Where a quota stopped the scan. The index then has no site of any
    /// target.
    pub fn stopped(&self) -> Option<ScanStop> {
        self.stopped
    }

    /// The branches to `target`, by address, or the quota that stopped the
    /// scan. The search is not charged.
    pub fn of(&self, target: Va) -> std::result::Result<&[EntrySite], Exhaustion> {
        if let Some(stop) = self.stopped {
            return Err(stop.cause);
        }
        let first = self.sites.partition_point(|site| site.target() < target);
        let last = self.sites.partition_point(|site| site.target() <= target);
        Ok(&self.sites[first..last])
    }

    /// The branches whose target is from `from` up to `to`, as
    /// [`BranchIndex::of`] gives them.
    pub(crate) fn between(
        &self,
        from: Va,
        to: Va,
    ) -> std::result::Result<&[EntrySite], Exhaustion> {
        if let Some(stop) = self.stopped {
            return Err(stop.cause);
        }
        let first = self.sites.partition_point(|site| site.target() < from);
        let last = self.sites.partition_point(|site| site.target() < to);
        Ok(&self.sites[first..last.max(first)])
    }

    /// The first target that a branch has from `from` on. The search is not
    /// charged.
    pub(crate) fn next_target(&self, from: Va) -> std::result::Result<Option<Va>, Exhaustion> {
        if let Some(stop) = self.stopped {
            return Err(stop.cause);
        }
        let next = self.sites.partition_point(|site| site.target() < from);
        Ok(self.sites.get(next).map(EntrySite::target))
    }

    /// Every branch, by target and then by address.
    pub fn sites(&self) -> &[EntrySite] {
        &self.sites
    }
}

/// Bytes from a short branch to the lowest target that it has, and from the
/// end of one to the highest.
const SHORT_BACK: u64 = 0x80;
const SHORT_AHEAD: u64 = 0x7f;

/// Adds to `sites` the bytes of every branch with a displacement of 8 bits to
/// an address from `from` up to `to`, which are around it in this section or in
/// another one with code, in ascending order.
pub(crate) fn short_branches(
    image: &PeView<'_>,
    from: Va,
    to: Va,
    sites: &mut Vec<EntrySite>,
    budget: &mut Budget,
) -> Result<()> {
    budget.work(image.sections().len() as u64)?;
    if from >= to {
        return Ok(());
    }
    let scan = Scan {
        wanted: |target: Va, form: BranchForm| !form.is_long() && from <= target && target < to,
        lookup: 1,
        every: true,
        words: false,
    };
    for section in image.sections().iter().filter(|one| one.executable) {
        let base = image.image_base().0 + u64::from(section.rva.0);
        let bytes = image.section_bytes(section);
        // A branch of 2 bytes ends at its target less the displacement.
        let first = from.0.saturating_sub(SHORT_AHEAD + 2).max(base);
        let last = (to.0 + SHORT_BACK).min(base + bytes.len() as u64);
        if first >= last {
            continue;
        }
        let chunk = &bytes[(first - base) as usize..(last - base) as usize];
        scan.section(Va(first), chunk, budget, &mut None, |budget, found| {
            let site = EntrySite {
                target: found.target.0 as u32,
                site: found.site.0 as u32,
                form: found.form,
                word: found.word,
            };
            budget.push(sites, site)
        })?;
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
