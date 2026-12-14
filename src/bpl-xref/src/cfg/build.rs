//! Flow construction: decoding, leaders, blocks, edges and calls.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::mem::size_of;

use iced_x86::{ConditionCode, FlowControl};

use super::*;
use crate::code_index::{CodeIndex, StartEvidence};
use crate::symbols::{ImportSlot, ImportTable};
use crate::x86::{BranchKind, DecodeError, Decoder, Instruction, OperandKind, Register};
use crate::{PeView, Rva, Va};

const STRONG_TRANSFER_EVIDENCE: u8 =
    StartEvidence::EXPORT | StartEvidence::PUBLISHED_METHOD | StartEvidence::VMT_SLOT;

#[derive(Clone, Copy, Debug)]
struct Decoded {
    len: u8,
    flow: FlowControl,
    condition: ConditionCode,
    target: Option<u32>,
    issue: Option<UnresolvedReason>,
}

struct Builder<'a, 'b, 'c> {
    image: &'a PeView<'a>,
    index: &'a CodeIndex<'a>,
    imports: &'a ImportTable<'a>,
    options: FlowOptions,
    start_rva: u32,
    end_rva: u32,
    decoded: BTreeMap<u32, Decoded>,
    pending: BTreeMap<u32, Option<u32>>,
    calls: Vec<CallRef>,
    unresolved: Vec<UnresolvedEdge>,
    status: FlowStatus,
    metrics: FlowMetrics,
    temp_bytes: u64,
    finish_work: u64,
    finish_temp: u64,
    budget: &'b mut CfgBudget<'c>,
}

pub(crate) fn build_flow_accounted<'a, 'b, 'c>(
    image: &'a PeView<'a>,
    index: &'a CodeIndex<'a>,
    imports: &'a ImportTable<'a>,
    start: Va,
    options: FlowOptions,
    budget: &'b mut CfgBudget<'c>,
    decode_kind: WorkKind,
) -> Result<Flow, CfgError> {
    if image.id() != index.image_id() || image.id() != imports.image_id() {
        return Err(CfgError::ImageMismatch);
    }
    let key = FlowKey {
        image_id: image.id(),
        start,
        options,
    };
    let Some(start_rva) = image.va_to_rva(start) else {
        return Ok(Flow::empty(
            key,
            FlowStatus::Failed(FlowFailure::InvalidStart),
        ));
    };
    if !matches!(image.code_class(start), crate::CodeClass::Code) {
        return Ok(Flow::empty(
            key,
            FlowStatus::Failed(FlowFailure::InvalidStart),
        ));
    }
    let section_end = image
        .section_at(start_rva)
        .map(|section| section.rva.0.saturating_add(section.content_size()))
        .unwrap_or(start_rva.0);
    let end_rva = start_rva
        .0
        .saturating_add(options.max_span)
        .min(section_end);
    budget.reset_flow_work();
    let mut builder = Builder {
        image,
        index,
        imports,
        options,
        start_rva: start_rva.0,
        end_rva,
        decoded: BTreeMap::new(),
        pending: BTreeMap::new(),
        calls: Vec::new(),
        unresolved: Vec::new(),
        status: FlowStatus::Complete,
        metrics: FlowMetrics::default(),
        temp_bytes: 0,
        finish_work: 0,
        finish_temp: 0,
        budget,
    };
    builder.enqueue(start_rva.0, None);
    let memory_before = builder.budget.parent_used_memory();
    let mut decoder = match Decoder::new(image, builder.budget.parent_mut()) {
        Ok(decoder) => decoder,
        Err(DecodeError::Budget(_)) => {
            builder.observe_factory_memory(memory_before);
            builder.status = FlowStatus::Partial(PartialReason::Resource(CfgResource::SessionWork));
            return Ok(builder.finish(key));
        }
        Err(_) => return Ok(builder.finish(key)),
    };
    builder.observe_factory_memory(memory_before);
    let work_before = builder.budget.session_work();
    builder.decode(&mut decoder, decode_kind);
    let decode_work = builder.budget.session_work().saturating_sub(work_before);
    match decode_kind {
        WorkKind::Reconstruction => builder.metrics.reconstruction_work = decode_work,
        WorkKind::InitialDecode => builder.metrics.initial_decode_work = decode_work,
        _ => {}
    }
    Ok(builder.finish(key))
}

impl Builder<'_, '_, '_> {
    fn partial(&mut self, reason: PartialReason) {
        if self.status == FlowStatus::Complete {
            if std::env::var_os("CFG_DEBUG").is_some() {
                eprintln!(
                    "partial set {:?}\n{}",
                    reason,
                    std::backtrace::Backtrace::force_capture()
                );
            }
            self.status = FlowStatus::Partial(reason);
        }
    }

    fn stop(&mut self, stop: CfgStop) {
        let reason = match stop {
            CfgStop::Resource(resource) => PartialReason::Resource(resource),
            CfgStop::Budget(_) => PartialReason::Resource(CfgResource::SessionWork),
        };
        self.partial(reason);
    }

    fn observe_factory_memory(&mut self, before: u64) {
        let after = self.budget.parent_used_memory();
        let delta = after.saturating_sub(before);
        self.budget.observe_parent_memory(before);
        self.temp_bytes = self.temp_bytes.saturating_add(delta);
    }

    fn temp_reserve(&mut self, bytes: u64) -> Result<(), CfgStop> {
        self.budget.reserve_temp(bytes)?;
        self.temp_bytes = self.temp_bytes.saturating_add(bytes);
        Ok(())
    }

    fn temp_release(&mut self, bytes: u64) {
        let bytes = bytes.min(self.temp_bytes);
        self.budget.release_temp(bytes);
        self.temp_bytes -= bytes;
    }

    fn push_unresolved(&mut self, edge: UnresolvedEdge) -> Result<(), CfgStop> {
        if self.unresolved.iter().any(|existing| {
            existing.site_rva == edge.site_rva
                && existing.target_rva == edge.target_rva
                && existing.target_known == edge.target_known
                && existing.reason == edge.reason
        }) {
            return Ok(());
        }
        push_accounted(
            &mut self.unresolved,
            edge,
            self.budget,
            &mut self.temp_bytes,
        )
    }

    fn record_unresolved(&mut self, edge: UnresolvedEdge) {
        if let Err(stop) = self.push_unresolved(edge) {
            self.stop(stop);
        }
    }

    fn enqueue(&mut self, target: u32, site: Option<u32>) {
        if self.pending.contains_key(&target) {
            return;
        }
        if let Err(stop) = self.temp_reserve(QUEUE_BYTES) {
            self.stop(stop);
            return;
        }
        self.pending.insert(target, site);
    }

    fn pop_pending(&mut self) -> Option<(u32, Option<u32>)> {
        let entry = self.pending.pop_first()?;
        self.temp_release(QUEUE_BYTES);
        Some(entry)
    }

    fn overlap_at(&self, pc: u32, len: u32) -> Option<u32> {
        if let Some((&start, decoded)) = self.decoded.range(..=pc).next_back()
            && pc != start
            && pc < start.saturating_add(u32::from(decoded.len))
        {
            return Some(start);
        }
        let end = pc.saturating_add(len);
        self.decoded
            .range(pc..)
            .next()
            .map(|(&start, _)| start)
            .filter(|&start| start < end)
    }

    fn consider_branch_target(&mut self, site: u32, target: u32) -> Option<UnresolvedReason> {
        if target < self.start_rva || target >= self.end_rva {
            return Some(UnresolvedReason::OutsideSpan);
        }
        let va = Va(self.image.image_base().0 + u64::from(target));
        match self.image.code_class(va) {
            crate::CodeClass::Code => {}
            crate::CodeClass::Unbacked => return Some(UnresolvedReason::Unbacked),
            crate::CodeClass::Outside => return Some(UnresolvedReason::OutsideCode),
        }
        if target != self.start_rva
            && self
                .index
                .start(va)
                .is_some_and(|start| start.evidence.contains(STRONG_TRANSFER_EVIDENCE))
        {
            return Some(UnresolvedReason::TargetFunction);
        }
        self.enqueue(target, Some(site));
        None
    }

    fn decode(&mut self, decoder: &mut Decoder<'_>, kind: WorkKind) {
        while let Some((pc, origin)) = self.pop_pending() {
            if pc < self.start_rva || pc >= self.end_rva {
                self.record_unresolved(UnresolvedEdge {
                    site_rva: origin.unwrap_or(pc),
                    target_rva: pc,
                    target_known: true,
                    reason: UnresolvedReason::OutsideSpan,
                });
                self.partial(PartialReason::UnresolvedTarget);
                continue;
            }
            if self.decoded.contains_key(&pc) {
                continue;
            }
            if self.overlap_at(pc, 1).is_some() {
                self.record_unresolved(UnresolvedEdge {
                    site_rva: origin.unwrap_or(pc),
                    target_rva: pc,
                    target_known: true,
                    reason: UnresolvedReason::InsideInstruction,
                });
                self.metrics.overlap_conflicts += 1;
                self.partial(PartialReason::StructuralConflict);
                continue;
            }
            if self.decoded.len() >= self.options.max_instructions as usize {
                self.partial(PartialReason::Resource(CfgResource::Instructions));
                return;
            }
            if (self.decoded.len() as u64 + 1).saturating_mul(SINGLE_FLOW_PER_INSTRUCTION)
                > self.budget.limits.single_flow_bytes
            {
                self.partial(PartialReason::Resource(CfgResource::SingleFlow));
                return;
            }
            let previous_work_reserve = self.finish_work;
            let previous_temp_reserve = self.finish_temp;
            self.finish_work = self.finish_work.saturating_add(FINISH_WORK_PER_INSTRUCTION);
            self.finish_temp = self.finish_temp.saturating_add(FINISH_TEMP_PER_INSTRUCTION);
            self.budget
                .set_finish_reserve(self.finish_work, self.finish_temp);
            if let Err(stop) = self.budget.ensure_decode_budget(kind) {
                self.finish_work = previous_work_reserve;
                self.finish_temp = previous_temp_reserve;
                self.budget
                    .set_finish_reserve(self.finish_work, self.finish_temp);
                self.stop(stop);
                return;
            }
            let before = self.budget.parent_used_work();
            let decoded = decoder.decode(
                Va(self.image.image_base().0 + u64::from(pc)),
                self.budget.parent_mut(),
            );
            if let Err(stop) = self.budget.observe_decoder_work(before, kind) {
                self.stop(stop);
                return;
            }
            let instruction = match decoded {
                Ok(instruction) => instruction,
                Err(DecodeError::Budget(_)) => {
                    self.partial(PartialReason::Resource(CfgResource::SessionWork));
                    return;
                }
                Err(DecodeError::Invalid { .. })
                | Err(DecodeError::Truncated { .. })
                | Err(DecodeError::Unbacked { .. })
                | Err(DecodeError::Unmapped(_))
                | Err(DecodeError::NotExecutable(_))
                | Err(DecodeError::UnsupportedImage { .. })
                | Err(DecodeError::AddressSpace) => {
                    self.record_unresolved(UnresolvedEdge {
                        site_rva: origin.unwrap_or(pc),
                        target_rva: pc,
                        target_known: true,
                        reason: UnresolvedReason::InvalidInstruction,
                    });
                    self.partial(PartialReason::InvalidInstruction);
                    return;
                }
            };
            let len = u32::from(instruction.len);
            if len == 0 || pc.saturating_add(len) > self.end_rva {
                self.partial(PartialReason::InvalidInstruction);
                return;
            }
            if self.overlap_at(pc, len).is_some() {
                self.finish_work = previous_work_reserve;
                self.finish_temp = previous_temp_reserve;
                self.budget
                    .set_finish_reserve(self.finish_work, self.finish_temp);
                self.record_unresolved(UnresolvedEdge {
                    site_rva: origin.unwrap_or(pc),
                    target_rva: pc,
                    target_known: true,
                    reason: UnresolvedReason::InsideInstruction,
                });
                self.metrics.overlap_conflicts += 1;
                self.partial(PartialReason::StructuralConflict);
                continue;
            }
            if let Err(stop) = self.temp_reserve(TEMP_INSTRUCTION_BYTES) {
                self.stop(stop);
                return;
            }
            let (target, issue) = branch_target(self.image, &instruction);
            if matches!(instruction.flow, FlowControl::IndirectBranch) {
                self.record_unresolved(UnresolvedEdge {
                    site_rva: pc,
                    target_rva: 0,
                    target_known: false,
                    reason: UnresolvedReason::IndirectBranch,
                });
            }
            if matches!(
                instruction.flow,
                FlowControl::Call | FlowControl::IndirectCall
            ) {
                let (target, kind) = call_target(self.image, self.imports, &instruction);
                if let Err(stop) = push_accounted(
                    &mut self.calls,
                    CallRef {
                        site_rva: pc,
                        target_rva: target.unwrap_or(0),
                        target_known: target.is_some(),
                        kind,
                    },
                    self.budget,
                    &mut self.temp_bytes,
                ) {
                    self.stop(stop);
                    return;
                }
                if let Err(stop) = self.budget.charge_work(CALL_WORK, WorkKind::Construction) {
                    self.stop(stop);
                    return;
                }
                if let CallKind::Unresolved(reason) = kind {
                    self.record_unresolved(UnresolvedEdge {
                        site_rva: pc,
                        target_rva: target.unwrap_or(0),
                        target_known: target.is_some(),
                        reason,
                    });
                }
            }
            self.decoded.insert(
                pc,
                Decoded {
                    len: instruction.len,
                    flow: instruction.flow,
                    condition: instruction.condition,
                    target,
                    issue,
                },
            );
            let flow = instruction.flow;
            match flow {
                FlowControl::ConditionalBranch => {
                    if let Some(target) = target
                        && let Some(reason) = self.consider_branch_target(pc, target)
                        && let Some(entry) = self.decoded.get_mut(&pc)
                    {
                        entry.issue = Some(reason);
                    }
                    let next = pc.saturating_add(len);
                    if next < self.end_rva {
                        self.enqueue(next, Some(pc));
                    } else {
                        self.record_unresolved(UnresolvedEdge {
                            site_rva: pc,
                            target_rva: next,
                            target_known: true,
                            reason: UnresolvedReason::OutsideSpan,
                        });
                        self.partial(PartialReason::UnresolvedTarget);
                    }
                }
                FlowControl::UnconditionalBranch => {
                    if let Some(target) = target
                        && let Some(reason) = self.consider_branch_target(pc, target)
                        && let Some(entry) = self.decoded.get_mut(&pc)
                    {
                        entry.issue = Some(reason);
                    }
                }
                FlowControl::Call
                | FlowControl::IndirectCall
                | FlowControl::Next
                | FlowControl::XbeginXabortXend => {
                    let next = pc.saturating_add(len);
                    if next < self.end_rva {
                        self.enqueue(next, Some(pc));
                    }
                }
                FlowControl::Return
                | FlowControl::IndirectBranch
                | FlowControl::Interrupt
                | FlowControl::Exception => {}
            }
        }
    }

    fn finish(mut self, key: FlowKey) -> Flow {
        self.budget.clear_finish_reserve();
        let construction_before = self.budget.stats().construction_work;
        let pending_bytes = QUEUE_BYTES.saturating_mul(self.pending.len() as u64);
        self.pending.clear();
        self.temp_release(pending_bytes);

        let candidate_count = self.decoded.len() as u64;
        let starts_bytes = TEMP_STARTS_BYTES.saturating_mul(candidate_count);
        if self.temp_reserve(starts_bytes).is_err() {
            self.partial(PartialReason::Resource(CfgResource::LiveMemory));
        }
        let sort_work = candidate_count.saturating_mul(log2_ceil(candidate_count.max(1)));
        if sort_work > 0
            && self
                .budget
                .charge_work(sort_work, WorkKind::Construction)
                .is_err()
        {
            self.partial(PartialReason::Resource(CfgResource::FlowWork));
        }
        let mut starts: Vec<(u32, Decoded)> = self.decoded.iter().map(|(&k, &v)| (k, v)).collect();
        starts.sort_unstable_by_key(|&(start, _)| start);
        resolve_overlaps(&mut starts, &mut self.unresolved, &mut self.metrics);
        self.decoded = starts.iter().copied().collect();
        self.temp_release(starts_bytes);

        let mut leaders: BTreeSet<u32> = BTreeSet::new();
        leaders.insert(self.start_rva);
        let mut leaders_bytes = 0u64;
        for &(start, decoded) in &starts {
            if let Some(target) = decoded.target
                && self.decoded.contains_key(&target)
                && matches!(
                    decoded.flow,
                    FlowControl::ConditionalBranch | FlowControl::UnconditionalBranch
                )
            {
                if self.temp_reserve(TEMP_LEADER_BYTES).is_err() {
                    self.partial(PartialReason::Resource(CfgResource::LiveMemory));
                    break;
                }
                leaders_bytes += TEMP_LEADER_BYTES;
                leaders.insert(target);
            }
            if matches!(
                decoded.flow,
                FlowControl::ConditionalBranch
                    | FlowControl::UnconditionalBranch
                    | FlowControl::Return
                    | FlowControl::IndirectBranch
                    | FlowControl::Interrupt
                    | FlowControl::Exception
            ) {
                let next = start.saturating_add(u32::from(decoded.len));
                if self.decoded.contains_key(&next) {
                    if self.temp_reserve(TEMP_LEADER_BYTES).is_err() {
                        self.partial(PartialReason::Resource(CfgResource::LiveMemory));
                        break;
                    }
                    leaders_bytes += TEMP_LEADER_BYTES;
                    leaders.insert(next);
                }
            }
        }

        let mut blocks: Vec<BasicBlock> = Vec::new();
        let mut block_index: Vec<u32> = Vec::new();
        let mut current: Option<(u32, u32, u32)> = None;
        let mut truncated_blocks = false;
        for &(start, decoded) in &starts {
            let instruction_end = start.saturating_add(u32::from(decoded.len));
            let split = current.is_some_and(|(block_start, block_end, count)| {
                leaders.contains(&start)
                    || start != block_end
                    || instruction_end.saturating_sub(block_start) > MAX_BLOCK_BYTES
                    || count >= MAX_BLOCK_INSTRUCTIONS
            });
            if split && let Some((block_start, block_end, count)) = current.take() {
                if blocks.len() >= self.options.max_blocks as usize {
                    truncated_blocks = true;
                    break;
                }
                if let Err(stop) = self.budget.charge_work(BLOCK_WORK, WorkKind::Construction) {
                    self.stop(stop);
                    truncated_blocks = true;
                    break;
                }
                if let (Ok(len), Ok(count)) = (
                    u16::try_from(block_end.saturating_sub(block_start)),
                    u16::try_from(count),
                ) {
                    if push_accounted(
                        &mut blocks,
                        BasicBlock {
                            start_rva: block_start,
                            len,
                            flags: 0,
                            instruction_count: count,
                            edge_first: 0,
                            edge_count: 0,
                        },
                        self.budget,
                        &mut self.temp_bytes,
                    )
                    .is_err()
                        || push_accounted(
                            &mut block_index,
                            block_start,
                            self.budget,
                            &mut self.temp_bytes,
                        )
                        .is_err()
                    {
                        self.partial(PartialReason::Resource(CfgResource::SingleFlow));
                        truncated_blocks = true;
                        break;
                    }
                } else {
                    self.partial(PartialReason::StructuralConflict);
                    truncated_blocks = true;
                    break;
                }
            }
            if current.is_none() {
                current = Some((start, start, 0));
            }
            if let Some((block_start, _, count)) = current {
                current = Some((block_start, instruction_end, count.saturating_add(1)));
            }
        }
        if let Some((block_start, block_end, count)) = current
            && !truncated_blocks
        {
            if blocks.len() < self.options.max_blocks as usize {
                if let Err(stop) = self.budget.charge_work(BLOCK_WORK, WorkKind::Construction) {
                    self.stop(stop);
                } else if let (Ok(len), Ok(count)) = (
                    u16::try_from(block_end.saturating_sub(block_start)),
                    u16::try_from(count),
                ) {
                    if push_accounted(
                        &mut blocks,
                        BasicBlock {
                            start_rva: block_start,
                            len,
                            flags: 0,
                            instruction_count: count,
                            edge_first: 0,
                            edge_count: 0,
                        },
                        self.budget,
                        &mut self.temp_bytes,
                    )
                    .is_err()
                        || push_accounted(
                            &mut block_index,
                            block_start,
                            self.budget,
                            &mut self.temp_bytes,
                        )
                        .is_err()
                    {
                        self.partial(PartialReason::Resource(CfgResource::SingleFlow));
                    }
                } else {
                    self.partial(PartialReason::StructuralConflict);
                }
            } else {
                truncated_blocks = true;
            }
        }
        if truncated_blocks {
            self.partial(PartialReason::Resource(CfgResource::Blocks));
        }
        self.temp_release(leaders_bytes);

        let block_of: HashMap<u32, usize> = blocks
            .iter()
            .enumerate()
            .map(|(index, block)| (block.start_rva, index))
            .collect();
        let mut out_edges: Vec<Edge> = Vec::new();
        let mut edge_failed = false;
        for block in blocks.iter_mut() {
            let start = block.start_rva;
            let end = start.saturating_add(u32::from(block.len));
            let Some((last_start, last)) = self
                .decoded
                .range(start..end)
                .next_back()
                .map(|(&start, &decoded)| (start, decoded))
            else {
                continue;
            };
            let mut specs: Vec<(Option<u32>, u8, u8)> = Vec::new();
            match last.flow {
                FlowControl::ConditionalBranch => {
                    if let Some(reason) = last.issue {
                        self.record_unresolved(UnresolvedEdge {
                            site_rva: last_start,
                            target_rva: last.target.unwrap_or(0),
                            target_known: last.target.is_some(),
                            reason,
                        });
                        if reason != UnresolvedReason::TargetFunction {
                            self.partial(PartialReason::UnresolvedTarget);
                        }
                    } else if let Some(target) = last.target {
                        specs.push((Some(target), EDGE_CONDITIONAL_TRUE, last.condition as u8));
                    }
                    let next = last_start.saturating_add(u32::from(last.len));
                    specs.push((Some(next), EDGE_CONDITIONAL_FALSE, last.condition as u8));
                }
                FlowControl::UnconditionalBranch => {
                    if let Some(reason) = last.issue {
                        self.record_unresolved(UnresolvedEdge {
                            site_rva: last_start,
                            target_rva: last.target.unwrap_or(0),
                            target_known: last.target.is_some(),
                            reason,
                        });
                        if reason != UnresolvedReason::TargetFunction {
                            self.partial(PartialReason::UnresolvedTarget);
                        }
                    } else if let Some(target) = last.target {
                        specs.push((Some(target), EDGE_UNCONDITIONAL, 0));
                    }
                }
                FlowControl::Call
                | FlowControl::IndirectCall
                | FlowControl::Next
                | FlowControl::XbeginXabortXend => {
                    let next = last_start.saturating_add(u32::from(last.len));
                    if block_of.contains_key(&next) {
                        specs.push((Some(next), EDGE_NEXT, 0));
                    }
                }
                FlowControl::Return
                | FlowControl::IndirectBranch
                | FlowControl::Interrupt
                | FlowControl::Exception => {}
            }
            let mut local_edges: Vec<Edge> = Vec::new();
            for (target, kind, condition) in specs {
                let Some(target) = target else { continue };
                if block_of.contains_key(&target) {
                    if !local_edges
                        .iter()
                        .any(|edge: &Edge| edge.target_rva == target && edge.kind == kind)
                    {
                        local_edges.push(Edge {
                            target_rva: target,
                            kind,
                            condition,
                            flags: 0,
                        });
                    }
                } else if self.decoded.range(..=target).next_back().is_some_and(
                    |(&start, decoded)| {
                        target != start && target < start.saturating_add(u32::from(decoded.len))
                    },
                ) {
                    self.record_unresolved(UnresolvedEdge {
                        site_rva: last_start,
                        target_rva: target,
                        target_known: true,
                        reason: UnresolvedReason::InsideInstruction,
                    });
                    self.metrics.overlap_conflicts += 1;
                } else {
                    let va = Va(self.image.image_base().0 + u64::from(target));
                    let reason = if target < self.start_rva || target >= self.end_rva {
                        Some(UnresolvedReason::OutsideSpan)
                    } else {
                        match self.image.code_class(va) {
                            crate::CodeClass::Code => {
                                if self.index.start(va).is_some_and(|start| {
                                    start.evidence.contains(STRONG_TRANSFER_EVIDENCE)
                                }) {
                                    Some(UnresolvedReason::TargetFunction)
                                } else {
                                    None
                                }
                            }
                            crate::CodeClass::Unbacked => Some(UnresolvedReason::Unbacked),
                            crate::CodeClass::Outside => Some(UnresolvedReason::OutsideCode),
                        }
                    };
                    if let Some(reason) = reason {
                        self.record_unresolved(UnresolvedEdge {
                            site_rva: last_start,
                            target_rva: target,
                            target_known: true,
                            reason,
                        });
                    }
                }
            }
            if out_edges.len().saturating_add(local_edges.len()) > self.options.max_edges as usize {
                self.partial(PartialReason::Resource(CfgResource::Edges));
                edge_failed = true;
                break;
            }
            if edge_failed {
                break;
            }
            let edge_work = EDGE_WORK.saturating_mul(local_edges.len() as u64);
            if let Err(stop) = self.budget.charge_work(edge_work, WorkKind::Construction) {
                self.stop(stop);
                edge_failed = true;
                break;
            }
            let Ok(edge_first) = u32::try_from(out_edges.len()) else {
                self.partial(PartialReason::StructuralConflict);
                break;
            };
            let Ok(edge_count) = u16::try_from(local_edges.len()) else {
                self.partial(PartialReason::StructuralConflict);
                break;
            };
            for edge in local_edges {
                if push_accounted(&mut out_edges, edge, self.budget, &mut self.temp_bytes).is_err()
                {
                    self.partial(PartialReason::Resource(CfgResource::SingleFlow));
                    edge_failed = true;
                    break;
                }
            }
            if edge_failed {
                break;
            }
            block.edge_first = edge_first;
            block.edge_count = edge_count;
        }
        if edge_failed {
            self.partial(PartialReason::Resource(CfgResource::Edges));
        }
        if blocks.is_empty() && self.status == FlowStatus::Complete {
            self.status = FlowStatus::Partial(PartialReason::InvalidInstruction);
        }

        let calls = std::mem::take(&mut self.calls);
        let unresolved = std::mem::take(&mut self.unresolved);
        let NormalizedFlow {
            blocks,
            block_index,
            edges: out_edges,
            calls,
            unresolved,
            dropped,
        } = normalize_flow(
            blocks,
            block_index,
            out_edges,
            calls,
            unresolved,
            &self.decoded,
            self.start_rva,
        );
        if dropped && self.status == FlowStatus::Complete {
            self.status = FlowStatus::Partial(PartialReason::StructuralConflict);
        }
        let mut flow = Flow {
            key,
            status: self.status,
            blocks,
            edges: out_edges,
            calls,
            unresolved,
            block_index,
            live_bytes: 0,
            metrics: self.metrics,
        };
        flow.metrics.instructions = flow
            .blocks
            .iter()
            .map(|block| u32::from(block.instruction_count))
            .sum();
        flow.metrics.decoded_bytes = flow.blocks.iter().map(|block| u32::from(block.len)).sum();

        if std::env::var_os("CFG_DEBUG").is_some() {
            eprintln!(
                "finish pre blocks {} live {} temp {} single {}",
                flow.blocks.len(),
                flow_retained_bytes(&flow),
                self.temp_bytes,
                self.budget.limits.single_flow_bytes
            );
        }
        if flow.blocks.is_empty() {
            clear_to_empty_vectors(&mut flow);
        } else if flow_retained_bytes(&flow) > self.budget.limits.single_flow_bytes {
            truncate_to_single_flow(
                &mut flow,
                self.budget.limits.single_flow_bytes,
                self.start_rva,
            );
            self.partial(PartialReason::Resource(CfgResource::SingleFlow));
            if flow.blocks.is_empty() {
                clear_to_empty_vectors(&mut flow);
            }
        }
        let final_live = flow_retained_bytes(&flow);
        if final_live > self.temp_bytes {
            let extra = final_live - self.temp_bytes;
            if self.budget.reserve_temp(extra).is_err() {
                clear_to_empty(&mut flow, PartialReason::Resource(CfgResource::LiveMemory));
            } else {
                self.temp_bytes = self.temp_bytes.saturating_add(extra);
            }
        }
        let final_live = flow_retained_bytes(&flow);
        if self.budget.transfer_temp_to_retained(final_live).is_err() {
            clear_to_empty(&mut flow, PartialReason::Resource(CfgResource::SingleFlow));
        }
        flow.live_bytes = flow_retained_bytes(&flow);
        flow.metrics.instructions = flow
            .blocks
            .iter()
            .map(|block| u32::from(block.instruction_count))
            .sum();
        flow.metrics.decoded_bytes = flow.blocks.iter().map(|block| u32::from(block.len)).sum();
        flow.metrics.construction_work = self
            .budget
            .stats()
            .construction_work
            .saturating_sub(construction_before);
        self.temp_release(self.temp_bytes);
        flow
    }
}

fn push_accounted<T>(
    vec: &mut Vec<T>,
    value: T,
    budget: &mut CfgBudget<'_>,
    temp_bytes: &mut u64,
) -> Result<(), CfgStop> {
    let extra = if vec.len() == vec.capacity() {
        let new_cap = vec.capacity().max(1).saturating_mul(2);
        new_cap.saturating_sub(vec.capacity()) as u64 * size_of::<T>() as u64
    } else {
        0
    };
    if extra > 0 {
        budget.reserve_temp(extra)?;
        *temp_bytes = temp_bytes.saturating_add(extra);
    }
    vec.push(value);
    Ok(())
}

fn log2_ceil(value: u64) -> u64 {
    if value <= 1 {
        0
    } else {
        u64::from(64 - (value - 1).leading_zeros())
    }
}

fn resolve_overlaps(
    starts: &mut Vec<(u32, Decoded)>,
    unresolved: &mut Vec<UnresolvedEdge>,
    metrics: &mut FlowMetrics,
) {
    starts.sort_unstable_by_key(|&(start, _)| start);
    let mut kept: Vec<(u32, Decoded)> = Vec::with_capacity(starts.len());
    let mut last_end = 0u32;
    for &(start, decoded) in starts.iter() {
        if start < last_end {
            unresolved.push(UnresolvedEdge {
                site_rva: start,
                target_rva: start,
                target_known: true,
                reason: UnresolvedReason::InsideInstruction,
            });
            metrics.overlap_conflicts += 1;
            continue;
        }
        last_end = start.saturating_add(u32::from(decoded.len));
        kept.push((start, decoded));
    }
    *starts = kept;
}

fn normalize_flow(
    blocks: Vec<BasicBlock>,
    block_index: Vec<u32>,
    edges: Vec<Edge>,
    calls: Vec<CallRef>,
    unresolved: Vec<UnresolvedEdge>,
    decoded: &BTreeMap<u32, Decoded>,
    start_rva: u32,
) -> NormalizedFlow {
    let old_index: HashMap<u32, usize> = block_index
        .iter()
        .enumerate()
        .map(|(index, &start)| (start, index))
        .collect();
    let mut reachable: BTreeSet<u32> = BTreeSet::new();
    let mut queue: VecDeque<u32> = VecDeque::new();
    if old_index.contains_key(&start_rva) {
        reachable.insert(start_rva);
        queue.push_back(start_rva);
    }
    while let Some(start) = queue.pop_front() {
        let Some(&index) = old_index.get(&start) else {
            continue;
        };
        let block = &blocks[index];
        let first = block.edge_first as usize;
        let end = (first + usize::from(block.edge_count)).min(edges.len());
        for edge in &edges[first..end] {
            if old_index.contains_key(&edge.target_rva) && reachable.insert(edge.target_rva) {
                queue.push_back(edge.target_rva);
            }
        }
    }
    let dropped = blocks.len() != reachable.len();
    let mut new_blocks = Vec::new();
    let mut new_index = Vec::new();
    for block in &blocks {
        if !reachable.contains(&block.start_rva) {
            continue;
        }
        new_index.push(block.start_rva);
        let first = block.edge_first as usize;
        let end = (first + usize::from(block.edge_count)).min(edges.len());
        new_blocks.push(BasicBlock {
            edge_first: first as u32,
            edge_count: (end - first) as u16,
            ..*block
        });
    }
    let surviving: BTreeSet<u32> = new_index.iter().copied().collect();
    let mut cleaned_edges = Vec::new();
    for block in &mut new_blocks {
        let first = block.edge_first as usize;
        let end = first + usize::from(block.edge_count);
        let edge_first = cleaned_edges.len() as u32;
        let mut count = 0u16;
        for edge in &edges[first..end] {
            if surviving.contains(&edge.target_rva) {
                cleaned_edges.push(*edge);
                count += 1;
            }
        }
        block.edge_first = edge_first;
        block.edge_count = count;
    }
    let site_allowed = |site: u32| {
        decoded.contains_key(&site)
            && new_blocks.iter().any(|block| {
                site >= block.start_rva && site < block.start_rva + u32::from(block.len)
            })
    };
    let calls = calls
        .into_iter()
        .filter(|call| site_allowed(call.site_rva))
        .collect();
    let unresolved = unresolved
        .into_iter()
        .filter(|edge| site_allowed(edge.site_rva))
        .collect();
    NormalizedFlow {
        blocks: new_blocks,
        block_index: new_index,
        edges: cleaned_edges,
        calls,
        unresolved,
        dropped,
    }
}

struct NormalizedFlow {
    blocks: Vec<BasicBlock>,
    block_index: Vec<u32>,
    edges: Vec<Edge>,
    calls: Vec<CallRef>,
    unresolved: Vec<UnresolvedEdge>,
    dropped: bool,
}

fn flow_retained_bytes(flow: &Flow) -> u64 {
    flow.blocks.capacity() as u64 * size_of::<BasicBlock>() as u64
        + flow.edges.capacity() as u64 * size_of::<Edge>() as u64
        + flow.calls.capacity() as u64 * size_of::<CallRef>() as u64
        + flow.unresolved.capacity() as u64 * size_of::<UnresolvedEdge>() as u64
        + flow.block_index.capacity() as u64 * size_of::<u32>() as u64
}

fn truncate_to_single_flow(flow: &mut Flow, limit: u64, start_rva: u32) {
    while !flow.blocks.is_empty() && flow_retained_bytes(flow) > limit {
        let last = flow.blocks.len() - 1;
        let start = flow.blocks[last].start_rva;
        let len = u32::from(flow.blocks[last].len);
        flow.blocks.pop();
        flow.block_index.pop();
        flow.edges
            .retain(|edge| edge.target_rva < start || edge.target_rva >= start + len);
        flow.unresolved
            .retain(|edge| edge.site_rva < start || edge.site_rva >= start + len);
        flow.calls
            .retain(|call| call.site_rva < start || call.site_rva >= start + len);
    }
    let surviving: BTreeSet<u32> = flow.blocks.iter().map(|block| block.start_rva).collect();
    let edges = std::mem::take(&mut flow.edges);
    let mut kept_edges = Vec::new();
    for block in &mut flow.blocks {
        let first = block.edge_first as usize;
        let end = (first + usize::from(block.edge_count)).min(edges.len());
        let edge_first = kept_edges.len() as u32;
        let mut count = 0u16;
        for edge in &edges[first..end] {
            if surviving.contains(&edge.target_rva) {
                kept_edges.push(*edge);
                count += 1;
            }
        }
        block.edge_first = edge_first;
        block.edge_count = count;
    }
    flow.edges = kept_edges;
    prune_unreachable(flow, start_rva);
    flow.blocks.shrink_to_fit();
    flow.block_index.shrink_to_fit();
    flow.edges.shrink_to_fit();
    flow.calls.shrink_to_fit();
    flow.unresolved.shrink_to_fit();
}

fn prune_unreachable(flow: &mut Flow, start_rva: u32) {
    let mut reachable: BTreeSet<u32> = BTreeSet::new();
    let mut queue: VecDeque<u32> = VecDeque::new();
    if flow.block_starts().contains(&start_rva) {
        reachable.insert(start_rva);
        queue.push_back(start_rva);
    }
    let index_by_start: HashMap<u32, usize> = flow
        .block_index
        .iter()
        .enumerate()
        .map(|(index, &start)| (start, index))
        .collect();
    while let Some(start) = queue.pop_front() {
        let Some(&index) = index_by_start.get(&start) else {
            continue;
        };
        let block = flow.blocks[index];
        let first = block.edge_first as usize;
        let end = (first + usize::from(block.edge_count)).min(flow.edges.len());
        for edge in &flow.edges[first..end] {
            if index_by_start.contains_key(&edge.target_rva) && reachable.insert(edge.target_rva) {
                queue.push_back(edge.target_rva);
            }
        }
    }
    let old_blocks = std::mem::take(&mut flow.blocks);
    let old_edges = std::mem::take(&mut flow.edges);
    flow.block_index.clear();
    let surviving: BTreeSet<u32> = old_blocks
        .iter()
        .map(|block| block.start_rva)
        .filter(|start| reachable.contains(start))
        .collect();
    for block in old_blocks {
        if !reachable.contains(&block.start_rva) {
            continue;
        }
        let first = block.edge_first as usize;
        let end = (first + usize::from(block.edge_count)).min(old_edges.len());
        let edge_first = flow.edges.len() as u32;
        let mut count = 0u16;
        for edge in &old_edges[first..end] {
            if surviving.contains(&edge.target_rva) {
                flow.edges.push(*edge);
                count += 1;
            }
        }
        flow.blocks.push(BasicBlock {
            edge_first,
            edge_count: count,
            ..block
        });
        flow.block_index.push(block.start_rva);
    }
    flow.calls.retain(|call| {
        flow.blocks.iter().any(|block| {
            call.site_rva >= block.start_rva
                && call.site_rva < block.start_rva + u32::from(block.len)
        })
    });
    flow.unresolved.retain(|edge| {
        flow.blocks.iter().any(|block| {
            edge.site_rva >= block.start_rva
                && edge.site_rva < block.start_rva + u32::from(block.len)
        })
    });
}

fn clear_to_empty_vectors(flow: &mut Flow) {
    flow.blocks = Vec::new();
    flow.edges = Vec::new();
    flow.calls = Vec::new();
    flow.unresolved = Vec::new();
    flow.block_index = Vec::new();
}

fn clear_to_empty(flow: &mut Flow, reason: PartialReason) {
    flow.blocks = Vec::new();
    flow.edges = Vec::new();
    flow.calls = Vec::new();
    flow.unresolved = Vec::new();
    flow.block_index = Vec::new();
    flow.live_bytes = 0;
    if flow.status == FlowStatus::Complete {
        flow.status = FlowStatus::Partial(reason);
    }
}

fn branch_target(
    image: &PeView<'_>,
    instruction: &Instruction,
) -> (Option<u32>, Option<UnresolvedReason>) {
    for operand in instruction.operands() {
        if let OperandKind::NearBranch { target, kind } = operand.kind {
            let mapped = image.va_to_rva(Va(u64::from(target)));
            return match mapped {
                Some(rva) => (Some(rva.0), None),
                None if kind == BranchKind::Near16 => (None, Some(UnresolvedReason::Near16)),
                None => (None, Some(UnresolvedReason::OutsideCode)),
            };
        }
    }
    (None, None)
}

fn classify_import_slot(imports: &ImportTable<'_>, rva: Rva) -> Option<CallKind> {
    match imports.slot_at(rva) {
        ImportSlot::Ambiguous => Some(CallKind::ImportAmbiguous),
        ImportSlot::Unambiguous(_, _) => Some(match imports.by_slot(rva) {
            Some(_) => CallKind::ImportUnambiguous,
            None => CallKind::ImportAmbiguous,
        }),
        ImportSlot::NotImport => None,
    }
}

fn call_target(
    image: &PeView<'_>,
    imports: &ImportTable<'_>,
    instruction: &Instruction,
) -> (Option<u32>, CallKind) {
    if instruction.flow == FlowControl::IndirectCall {
        let first = instruction.operands().first().map(|operand| operand.kind);
        if let Some(OperandKind::Memory(memory)) = first
            && memory.base == Register::None
            && memory.index == Register::None
            && memory.segment_prefix == Register::None
            && let Some(rva) = image.va_to_rva(Va(u64::from(memory.displacement)))
            && let Some(kind) = classify_import_slot(imports, rva)
        {
            return (Some(rva.0), kind);
        }
        return (None, CallKind::Unresolved(UnresolvedReason::Indirect));
    }
    for operand in instruction.operands() {
        if let OperandKind::NearBranch { target, kind } = operand.kind {
            if kind == BranchKind::Near16 {
                if let Some(rva) = image.va_to_rva(Va(u64::from(target))) {
                    return classify_local_or_import(image, imports, rva, target);
                }
                return (None, CallKind::Unresolved(UnresolvedReason::Near16));
            }
            return match image.va_to_rva(Va(u64::from(target))) {
                Some(rva) => classify_local_or_import(image, imports, rva, target),
                None => (None, CallKind::Unresolved(UnresolvedReason::OutsideCode)),
            };
        }
    }
    (None, CallKind::Unresolved(UnresolvedReason::Indirect))
}

fn classify_local_or_import(
    image: &PeView<'_>,
    imports: &ImportTable<'_>,
    rva: Rva,
    target_va: u32,
) -> (Option<u32>, CallKind) {
    if let Some(kind) = classify_import_slot(imports, rva) {
        return (Some(rva.0), kind);
    }
    match image.code_class(Va(u64::from(target_va))) {
        crate::CodeClass::Code => (Some(rva.0), CallKind::Local),
        crate::CodeClass::Unbacked => (
            Some(rva.0),
            CallKind::Unresolved(UnresolvedReason::Unbacked),
        ),
        crate::CodeClass::Outside => (
            Some(rva.0),
            CallKind::Unresolved(UnresolvedReason::OutsideCode),
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn candidate(len: u8) -> Decoded {
        Decoded {
            len,
            flow: FlowControl::Next,
            condition: ConditionCode::None,
            target: None,
            issue: None,
        }
    }

    #[test]
    fn overlap_resolution_is_order_independent() {
        let base = vec![
            (0x1000, candidate(2)),
            (0x1002, candidate(5)),
            (0x1005, candidate(1)),
        ];
        let mut forward = base.clone();
        let mut reverse = base;
        reverse.reverse();
        let mut unresolved_forward = Vec::new();
        let mut unresolved_reverse = Vec::new();
        let mut metrics_forward = FlowMetrics::default();
        let mut metrics_reverse = FlowMetrics::default();
        resolve_overlaps(&mut forward, &mut unresolved_forward, &mut metrics_forward);
        resolve_overlaps(&mut reverse, &mut unresolved_reverse, &mut metrics_reverse);
        assert_eq!(
            forward.iter().map(|&(start, _)| start).collect::<Vec<_>>(),
            reverse.iter().map(|&(start, _)| start).collect::<Vec<_>>()
        );
        assert_eq!(forward.len(), 2);
        assert_eq!(metrics_forward.overlap_conflicts, 1);
        assert_eq!(metrics_reverse.overlap_conflicts, 1);
    }
}
