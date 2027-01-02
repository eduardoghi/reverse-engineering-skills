//! Accounted re-decoding of the blocks of a flow.
//!
//! A flow keeps block ranges and instruction counts, not instructions. These
//! queries decode the instructions of a block again from the image, with the
//! decoder scratch of the session. The work of every instruction a query may
//! decode is charged before decoding starts, from the instruction count of the
//! block, so a query either runs within its charge or fails with
//! `CfgError::Exhausted` before decoding anything. Nothing is retained after
//! the call.

use super::budget::{DecoderLoan, LoanError};
use super::*;
use crate::x86::{DecodeError, Instruction};
use crate::{Budget, Limits, PeView};

/// Purpose of a re-decode, charged as `WorkKind::BoundaryQuery` or
/// `WorkKind::SemanticRedecode`. Construction work kinds stay unreachable.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RedecodeKind {
    /// Instruction boundaries and lengths.
    Boundary,
    /// Operands, accesses or text of the instructions.
    Semantic,
}

impl From<RedecodeKind> for WorkKind {
    fn from(kind: RedecodeKind) -> Self {
        match kind {
            RedecodeKind::Boundary => WorkKind::BoundaryQuery,
            RedecodeKind::Semantic => WorkKind::SemanticRedecode,
        }
    }
}

/// Whether a visit continues with the next instruction.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Visit {
    Continue,
    Stop,
}

/// Position of an address relative to the instructions of one block.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InstructionAt {
    /// An instruction of the block starts at the address.
    Start { len: u8 },
    /// The address lies inside the instruction that starts at `start`.
    Inside { start: Va, len: u8 },
    /// The block does not cover the address.
    NotInBlock,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct BlockWalk {
    /// Instructions decoded, including the one that stopped the visit.
    pub decoded: u32,
    /// The visitor returned `Visit::Stop`.
    pub stopped: bool,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct RangeWalk {
    /// Blocks that intersect the range.
    pub blocks: u32,
    /// Instructions decoded, including those before the range in its first
    /// block.
    pub decoded: u32,
    /// Instructions passed to the visitor.
    pub visited: u32,
    /// The visitor returned `Visit::Stop`.
    pub stopped: bool,
}

const MISMATCH: &str = "re-decoded block does not match the flow";

/// Decoder and work allowance of one prepaid query. The decoder charges its
/// own work to `allowance`, which holds exactly the prepaid units, so it can
/// never spend more than was charged to the session.
struct Prepaid<'a> {
    decoder: DecoderLoan<'a>,
    allowance: Budget,
}

impl<'a> CfgBudget<'_> {
    /// Charges `instructions` decodes of `kind` and lends the session decoder.
    fn prepay(
        &mut self,
        image: &'a PeView<'a>,
        instructions: u64,
        kind: RedecodeKind,
    ) -> Result<Prepaid<'a>, CfgError> {
        let units = instructions.saturating_mul(DECODE_WORK);
        let decoder = match self.lend_decoder(image) {
            Ok(decoder) => decoder,
            Err(LoanError::Stop(stop)) => return Err(stop.into()),
            Err(LoanError::Image) => return Err(CfgError::Internal(MISMATCH)),
        };
        self.charge_work(units, kind.into())?;
        let allowance = Budget::new(Limits {
            file_bytes: 0,
            read_bytes: 0,
            memory_bytes: 0,
            work: units,
        });
        Ok(Prepaid { decoder, allowance })
    }

    fn finish_prepaid(&mut self, prepaid: Prepaid<'_>, decoded: u64) {
        drop(prepaid);
        self.record_redecoded(decoded);
    }

    /// Decodes the instruction at `va` on the account of the parent budget,
    /// for a reading that builds no flow. The session pays no work for it,
    /// only the decoder scratch once. `None` when no valid instruction of
    /// file-backed code decodes there.
    pub(crate) fn decode_for_parent(
        &mut self,
        image: &'a PeView<'a>,
        va: Va,
    ) -> Result<Option<Instruction>, CfgError> {
        let mut decoder = match self.lend_decoder(image) {
            Ok(decoder) => decoder,
            Err(LoanError::Stop(stop)) => return Err(stop.into()),
            Err(LoanError::Image) => return Err(CfgError::Internal(MISMATCH)),
        };
        match decoder.decode(va, self.parent_mut()) {
            Ok(instruction) => Ok(Some(instruction)),
            Err(DecodeError::Budget(error)) => {
                Err(CfgError::Exhausted(super::budget::parent_resource(&error)))
            }
            Err(_) => Ok(None),
        }
    }

    /// Decodes again the instructions of `block` that belong to the flow of
    /// `image`, calling `visit` for each one in address order until it
    /// returns `Visit::Stop`. The work of every instruction of the block is
    /// charged before decoding starts.
    pub fn visit_block(
        &mut self,
        image: &'a PeView<'a>,
        flow: &Flow,
        block: &BasicBlock,
        kind: RedecodeKind,
        mut visit: impl FnMut(&Instruction) -> Visit,
    ) -> Result<BlockWalk, CfgError> {
        check_block(image, flow, block)?;
        let count = u32::from(block.instruction_count);
        let mut prepaid = self.prepay(image, u64::from(count), kind)?;
        let walk = walk_block(image, &mut prepaid, block, count, &mut visit);
        let decoded = walk.as_ref().map_or(0, |walk| walk.decoded);
        self.finish_prepaid(prepaid, u64::from(decoded));
        walk
    }

    /// Whether `va` starts an instruction of `block` or lies inside one. Only
    /// the instructions up to `va` are decoded, and their work is charged
    /// before decoding starts. An address outside the block costs nothing.
    pub fn instruction_in_block(
        &mut self,
        image: &'a PeView<'a>,
        flow: &Flow,
        block: &BasicBlock,
        va: Va,
        kind: RedecodeKind,
    ) -> Result<InstructionAt, CfgError> {
        check_block(image, flow, block)?;
        let Some(offset) = block_offset(image, block, va) else {
            return Ok(InstructionAt::NotInBlock);
        };
        let mut found = InstructionAt::NotInBlock;
        let walk = self.locate_in_block(image, block, &[offset], kind, |_, at, _| found = at)?;
        if found == InstructionAt::NotInBlock || walk.decoded == 0 {
            return Err(CfgError::Internal(MISMATCH));
        }
        Ok(found)
    }

    /// Decodes the one instruction at `va`, which no block of a flow needs
    /// to hold, such as the first instruction of an exception stub that the
    /// flow recognized but does not decode. The work of one decode is
    /// charged before decoding. `None` when no valid instruction of
    /// file-backed code decodes there.
    pub(crate) fn decode_one(
        &mut self,
        image: &'a PeView<'a>,
        va: Va,
        kind: RedecodeKind,
    ) -> Result<Option<Instruction>, CfgError> {
        let mut prepaid = self.prepay(image, 1, kind)?;
        let decoded = prepaid.decoder.decode(va, &mut prepaid.allowance).ok();
        self.finish_prepaid(prepaid, 1);
        Ok(decoded)
    }

    /// Answers each block offset of `offsets`, sorted in ascending order,
    /// with one walk over the block, together with the instruction that
    /// holds it. Work is charged for the instructions up to the last offset.
    /// Offsets must lie inside the block.
    pub(crate) fn locate_in_block(
        &mut self,
        image: &'a PeView<'a>,
        block: &BasicBlock,
        offsets: &[u32],
        kind: RedecodeKind,
        mut answer: impl FnMut(usize, InstructionAt, &Instruction),
    ) -> Result<BlockWalk, CfgError> {
        let Some(&last) = offsets.last() else {
            return Ok(BlockWalk::default());
        };
        if last >= u32::from(block.len) {
            return Err(CfgError::Internal(MISMATCH));
        }
        // Each instruction has at least one byte, so at most `last + 1`
        // instructions start at or before the last offset.
        let count = u32::from(block.instruction_count).min(last + 1);
        let mut prepaid = self.prepay(image, u64::from(count), kind)?;
        let base = image.image_base().0;
        let block_va = base + u64::from(block.start_rva);
        let mut next = 0usize;
        let walk = walk_block(image, &mut prepaid, block, count, &mut |instruction| {
            let start = instruction.address.0 - block_va;
            let end = start + u64::from(instruction.len);
            while let Some(&offset) = offsets.get(next) {
                let offset = u64::from(offset);
                if offset >= end {
                    break;
                }
                let at = if offset == start {
                    InstructionAt::Start {
                        len: instruction.len,
                    }
                } else {
                    InstructionAt::Inside {
                        start: instruction.address,
                        len: instruction.len,
                    }
                };
                answer(next, at, instruction);
                next += 1;
            }
            if next == offsets.len() {
                Visit::Stop
            } else {
                Visit::Continue
            }
        });
        let decoded = walk.as_ref().map_or(0, |walk| walk.decoded);
        self.finish_prepaid(prepaid, u64::from(decoded));
        let walk = walk?;
        if next != offsets.len() {
            return Err(CfgError::Internal(MISMATCH));
        }
        Ok(walk)
    }

    /// Visits the instructions of the flow that start in `[from, to)`, in
    /// address order, across every block that intersects the range. Each
    /// block is decoded from its start, and instructions before `from` are
    /// decoded but not visited. The work of every instruction that may start
    /// before `to` is charged before decoding starts. A range that needs more
    /// than `MAX_BLOCK_INSTRUCTIONS` instructions fails with
    /// `Exhausted(Instructions)` before any charge.
    pub fn visit_range(
        &mut self,
        image: &'a PeView<'a>,
        flow: &Flow,
        from: Va,
        to: Va,
        kind: RedecodeKind,
        mut visit: impl FnMut(&Instruction) -> Visit,
    ) -> Result<RangeWalk, CfgError> {
        if flow.key.image_id != image.id() {
            return Err(CfgError::ImageMismatch);
        }
        let base = image.image_base().0;
        let low = from.0.saturating_sub(base);
        let high = to.0.saturating_sub(base);
        if low >= high {
            return Ok(RangeWalk::default());
        }
        let first = flow
            .block_index
            .partition_point(|&start| u64::from(start) <= low)
            .saturating_sub(1);
        let blocks = flow.blocks.get(first..).unwrap_or_default();
        let blocks = blocks
            .iter()
            .take_while(|block| u64::from(block.start_rva) < high)
            .filter(|block| u64::from(block.start_rva) + u64::from(block.len) > low);
        let mut total = 0u64;
        let mut walk = RangeWalk::default();
        for block in blocks.clone() {
            walk.blocks += 1;
            total += range_limit(block, high);
        }
        if total > u64::from(MAX_BLOCK_INSTRUCTIONS) {
            return Err(CfgError::Exhausted(CfgResource::Instructions));
        }
        if total == 0 {
            return Ok(walk);
        }
        let mut prepaid = self.prepay(image, total, kind)?;
        let mut result = Ok(());
        for block in blocks {
            let limit = range_limit(block, high) as u32;
            let mut stopped = false;
            let step = walk_block(image, &mut prepaid, block, limit, &mut |instruction| {
                let rva = instruction.address.0 - base;
                if rva >= high {
                    return Visit::Stop;
                }
                if rva < low {
                    return Visit::Continue;
                }
                walk.visited += 1;
                if visit(instruction) == Visit::Stop {
                    stopped = true;
                    return Visit::Stop;
                }
                Visit::Continue
            });
            match step {
                Ok(step) => walk.decoded += step.decoded,
                Err(error) => {
                    result = Err(error);
                    break;
                }
            }
            if stopped {
                walk.stopped = true;
                break;
            }
        }
        self.finish_prepaid(prepaid, u64::from(walk.decoded));
        result.map(|()| walk)
    }
}

/// Instructions of `block` that may start before the RVA `high`.
fn range_limit(block: &BasicBlock, high: u64) -> u64 {
    let span = high.saturating_sub(u64::from(block.start_rva));
    u64::from(block.instruction_count).min(span)
}

fn check_block(image: &PeView<'_>, flow: &Flow, block: &BasicBlock) -> Result<(), CfgError> {
    if flow.key.image_id != image.id() {
        return Err(CfgError::ImageMismatch);
    }
    if flow.block_at(Rva(block.start_rva)) != Some(block) {
        return Err(CfgError::Internal("block is not part of the flow"));
    }
    Ok(())
}

/// Offset of `va` from the start of `block`, when the block covers it.
pub(crate) fn block_offset(image: &PeView<'_>, block: &BasicBlock, va: Va) -> Option<u32> {
    let rva = image.va_to_rva(va)?;
    let offset = rva.0.checked_sub(block.start_rva)?;
    (offset < u32::from(block.len)).then_some(offset)
}

/// Decodes at most `limit` instructions of `block` from its start. A decode
/// failure, an instruction that crosses the block end, or a complete walk
/// whose count or length differs from the block is a mismatch, because the
/// flow was built from the same bytes.
fn walk_block(
    image: &PeView<'_>,
    prepaid: &mut Prepaid<'_>,
    block: &BasicBlock,
    limit: u32,
    visit: &mut dyn FnMut(&Instruction) -> Visit,
) -> Result<BlockWalk, CfgError> {
    let base = image.image_base().0;
    let end = block.start_rva + u32::from(block.len);
    let mut pc = block.start_rva;
    let mut walk = BlockWalk::default();
    while walk.decoded < limit && pc < end {
        let instruction = prepaid
            .decoder
            .decode(Va(base + u64::from(pc)), &mut prepaid.allowance)
            .map_err(|_| CfgError::Internal(MISMATCH))?;
        let next = pc + u32::from(instruction.len);
        if instruction.len == 0 || next > end {
            return Err(CfgError::Internal(MISMATCH));
        }
        walk.decoded += 1;
        if visit(&instruction) == Visit::Stop {
            walk.stopped = true;
            return Ok(walk);
        }
        pc = next;
    }
    let count = u32::from(block.instruction_count);
    if (pc >= end || limit >= count) && (pc != end || walk.decoded != count) {
        return Err(CfgError::Internal(MISMATCH));
    }
    Ok(walk)
}
