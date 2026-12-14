//! Flow construction: decoding, leaders, blocks, edges and calls.

use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};
use std::mem::size_of;

use iced_x86::{ConditionCode, FlowControl};

use super::*;
use crate::code_index::{CodeIndex, StartEvidence};
use crate::symbols::{ImportSlot, ImportTable};
use crate::x86::{
    BranchKind, CodeSize, DecodeError, Decoder, Instruction, MemorySize, OperandKind, Register,
};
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
    unresolved_seen: HashSet<(u32, u32, bool, u8)>,
    status: FlowStatus,
    metrics: FlowMetrics,
    temp_bytes: u64,
    finish_work: u64,
    finish_temp: u64,
    #[cfg(test)]
    reverse_pending: bool,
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
        unresolved_seen: HashSet::new(),
        status: FlowStatus::Complete,
        metrics: FlowMetrics::default(),
        temp_bytes: 0,
        finish_work: 0,
        finish_temp: 0,
        #[cfg(test)]
        reverse_pending: false,
        budget,
    };
    builder.enqueue(start_rva.0, None);
    let factory_bytes = Decoder::factory_bytes() as u64;
    if let Err(stop) = builder.temp_reserve(factory_bytes) {
        builder.stop(stop);
        return Ok(builder.finish(key));
    }
    let mut decoder = match Decoder::new_precharged(image) {
        Ok(decoder) => decoder,
        Err(_) => return Ok(builder.finish(key)),
    };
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
        let key = (
            edge.site_rva,
            edge.target_rva,
            edge.target_known,
            edge.reason as u8,
        );
        if self.unresolved_seen.contains(&key) {
            return Ok(());
        }
        self.temp_reserve(TEMP_UNRESOLVED_KEY_BYTES)?;
        self.unresolved_seen.insert(key);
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
        #[cfg(test)]
        let entry = if self.reverse_pending {
            let key = *self.pending.keys().next_back()?;
            let value = self.pending.remove(&key)?;
            (key, value)
        } else {
            self.pending.pop_first()?
        };
        #[cfg(not(test))]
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
            if let Some(conflict_start) = self.overlap_at(pc, len) {
                if conflict_start < pc {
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
                // The new instruction starts lower and wins. Discard every
                // already-decoded higher instruction whose bytes it covers.
                let end = pc.saturating_add(len);
                let covered: Vec<u32> = self
                    .decoded
                    .range(pc..end)
                    .map(|(&start, _)| start)
                    .filter(|&start| start != pc)
                    .collect();
                for start in covered {
                    self.decoded.remove(&start);
                    self.metrics.overlap_conflicts += 1;
                }
                self.partial(PartialReason::StructuralConflict);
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
                    } else {
                        self.record_unresolved(UnresolvedEdge {
                            site_rva: pc,
                            target_rva: next,
                            target_known: true,
                            reason: UnresolvedReason::OutsideSpan,
                        });
                        if self.start_rva.saturating_add(self.options.max_span) <= self.end_rva {
                            self.partial(PartialReason::Resource(CfgResource::Span));
                        } else {
                            self.partial(PartialReason::UnresolvedTarget);
                        }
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
        let mut status = self.status;

        // Leaders are derived directly from the ordered decoded map. There is
        // no candidate vector to sort or rebuild.
        let mut leaders: BTreeSet<u32> = BTreeSet::new();
        let mut leaders_bytes = 0u64;
        if reserve_temp_accounted(self.budget, &mut self.temp_bytes, TEMP_LEADER_BYTES).is_ok() {
            leaders.insert(self.start_rva);
            leaders_bytes += TEMP_LEADER_BYTES;
        } else {
            mark_partial(
                &mut status,
                PartialReason::Resource(CfgResource::LiveMemory),
            );
        }
        for (&start, decoded) in &self.decoded {
            let mut add_leader = |leader: u32, leaders: &mut BTreeSet<u32>, bytes: &mut u64| {
                if leaders.contains(&leader) {
                    return;
                }
                if reserve_temp_accounted(self.budget, &mut self.temp_bytes, TEMP_LEADER_BYTES)
                    .is_ok()
                {
                    leaders.insert(leader);
                    *bytes += TEMP_LEADER_BYTES;
                } else {
                    mark_partial(
                        &mut status,
                        PartialReason::Resource(CfgResource::LiveMemory),
                    );
                }
            };
            if let Some(target) = decoded.target
                && self.decoded.contains_key(&target)
                && matches!(
                    decoded.flow,
                    FlowControl::ConditionalBranch | FlowControl::UnconditionalBranch
                )
            {
                add_leader(target, &mut leaders, &mut leaders_bytes);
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
                    add_leader(next, &mut leaders, &mut leaders_bytes);
                }
            }
        }

        let mut blocks: Vec<BasicBlock> = Vec::new();
        let mut block_index: Vec<u32> = Vec::new();
        let mut current: Option<(u32, u32, u32)> = None;
        let mut truncated_blocks = false;
        for (&start, decoded) in &self.decoded {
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
                    mark_partial(&mut status, resource_reason(stop));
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
                        mark_partial(
                            &mut status,
                            PartialReason::Resource(CfgResource::SingleFlow),
                        );
                        truncated_blocks = true;
                        break;
                    }
                } else {
                    mark_partial(&mut status, PartialReason::StructuralConflict);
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
                    mark_partial(&mut status, resource_reason(stop));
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
                        mark_partial(
                            &mut status,
                            PartialReason::Resource(CfgResource::SingleFlow),
                        );
                    }
                } else {
                    mark_partial(&mut status, PartialReason::StructuralConflict);
                }
            } else {
                truncated_blocks = true;
            }
        }
        if truncated_blocks {
            mark_partial(&mut status, PartialReason::Resource(CfgResource::Blocks));
        }
        drop(leaders);
        self.temp_release(leaders_bytes);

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
            let mut specs = [(0u32, 0u8, 0u8); 2];
            let mut spec_count = 0usize;
            let mut add_spec = |target: u32, kind: u8, condition: u8| {
                if spec_count < specs.len() {
                    specs[spec_count] = (target, kind, condition);
                    spec_count += 1;
                }
            };
            match last.flow {
                FlowControl::ConditionalBranch => {
                    if let Some(reason) = last.issue {
                        if let Err(stop) = self.push_unresolved(UnresolvedEdge {
                            site_rva: last_start,
                            target_rva: last.target.unwrap_or(0),
                            target_known: last.target.is_some(),
                            reason,
                        }) {
                            mark_partial(&mut status, resource_reason(stop));
                            edge_failed = true;
                        }
                        if !matches!(
                            reason,
                            UnresolvedReason::TargetFunction | UnresolvedReason::FarBranch
                        ) {
                            mark_partial(&mut status, PartialReason::UnresolvedTarget);
                        }
                    } else if let Some(target) = last.target {
                        add_spec(target, EDGE_CONDITIONAL_TRUE, last.condition as u8);
                    }
                    let next = last_start.saturating_add(u32::from(last.len));
                    add_spec(next, EDGE_CONDITIONAL_FALSE, last.condition as u8);
                }
                FlowControl::UnconditionalBranch => {
                    if let Some(reason) = last.issue {
                        if let Err(stop) = self.push_unresolved(UnresolvedEdge {
                            site_rva: last_start,
                            target_rva: last.target.unwrap_or(0),
                            target_known: last.target.is_some(),
                            reason,
                        }) {
                            mark_partial(&mut status, resource_reason(stop));
                            edge_failed = true;
                        }
                        if !matches!(
                            reason,
                            UnresolvedReason::TargetFunction | UnresolvedReason::FarBranch
                        ) {
                            mark_partial(&mut status, PartialReason::UnresolvedTarget);
                        }
                    } else if let Some(target) = last.target {
                        add_spec(target, EDGE_UNCONDITIONAL, 0);
                    }
                }
                FlowControl::Call
                | FlowControl::IndirectCall
                | FlowControl::Next
                | FlowControl::XbeginXabortXend => {
                    let next = last_start.saturating_add(u32::from(last.len));
                    if block_index.binary_search(&next).is_ok() {
                        add_spec(next, EDGE_NEXT, 0);
                    }
                }
                FlowControl::Return
                | FlowControl::IndirectBranch
                | FlowControl::Interrupt
                | FlowControl::Exception => {}
            }
            if edge_failed {
                break;
            }
            let mut local_edges = [Edge {
                target_rva: 0,
                kind: 0,
                condition: 0,
                flags: 0,
            }; 2];
            let mut local_edge_count = 0usize;
            for &(target, kind, condition) in &specs[..spec_count] {
                if block_index.binary_search(&target).is_ok() {
                    if !local_edges[..local_edge_count]
                        .iter()
                        .any(|edge: &Edge| edge.target_rva == target && edge.kind == kind)
                        && local_edge_count < local_edges.len()
                    {
                        local_edges[local_edge_count] = Edge {
                            target_rva: target,
                            kind,
                            condition,
                            flags: 0,
                        };
                        local_edge_count += 1;
                    }
                } else if self.decoded.range(..=target).next_back().is_some_and(
                    |(&start, decoded)| {
                        target != start && target < start.saturating_add(u32::from(decoded.len))
                    },
                ) {
                    if let Err(stop) = self.push_unresolved(UnresolvedEdge {
                        site_rva: last_start,
                        target_rva: target,
                        target_known: true,
                        reason: UnresolvedReason::InsideInstruction,
                    }) {
                        mark_partial(&mut status, resource_reason(stop));
                        edge_failed = true;
                    }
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
                                    Some(UnresolvedReason::Deferred)
                                }
                            }
                            crate::CodeClass::Unbacked => Some(UnresolvedReason::Unbacked),
                            crate::CodeClass::Outside => Some(UnresolvedReason::OutsideCode),
                        }
                    };
                    if let Some(reason) = reason
                        && let Err(stop) = self.push_unresolved(UnresolvedEdge {
                            site_rva: last_start,
                            target_rva: target,
                            target_known: true,
                            reason,
                        })
                    {
                        mark_partial(&mut status, resource_reason(stop));
                        edge_failed = true;
                    }
                }
            }
            let local_edges = &local_edges[..local_edge_count];
            if edge_failed {
                break;
            }
            if out_edges.len().saturating_add(local_edges.len()) > self.options.max_edges as usize {
                mark_partial(&mut status, PartialReason::Resource(CfgResource::Edges));
                edge_failed = true;
                break;
            }
            let edge_work = EDGE_WORK.saturating_mul(local_edges.len() as u64);
            if let Err(stop) = self.budget.charge_work(edge_work, WorkKind::Construction) {
                mark_partial(&mut status, resource_reason(stop));
                edge_failed = true;
                break;
            }
            let Ok(edge_first) = u32::try_from(out_edges.len()) else {
                mark_partial(&mut status, PartialReason::StructuralConflict);
                break;
            };
            let Ok(edge_count) = u16::try_from(local_edges.len()) else {
                mark_partial(&mut status, PartialReason::StructuralConflict);
                break;
            };
            for edge in local_edges.iter().copied() {
                if push_accounted(&mut out_edges, edge, self.budget, &mut self.temp_bytes).is_err()
                {
                    mark_partial(
                        &mut status,
                        PartialReason::Resource(CfgResource::SingleFlow),
                    );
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
            mark_partial(&mut status, PartialReason::Resource(CfgResource::Edges));
        }
        if blocks.is_empty() && status == FlowStatus::Complete {
            status = FlowStatus::Partial(PartialReason::InvalidInstruction);
        }

        let mut calls = std::mem::take(&mut self.calls);
        let mut unresolved = std::mem::take(&mut self.unresolved);
        let normalize_work = (blocks.len() as u64).saturating_mul(2);
        let normalize_budget = if normalize_work > 0 {
            self.budget
                .charge_work(normalize_work, WorkKind::Construction)
        } else {
            Ok(())
        };
        let dropped = match normalize_budget {
            Err(stop) => {
                mark_partial(&mut status, resource_reason(stop));
                blocks = Vec::new();
                block_index = Vec::new();
                out_edges = Vec::new();
                calls = Vec::new();
                unresolved = Vec::new();
                false
            }
            Ok(()) => match normalize_flow_in_place(
                &mut blocks,
                &mut block_index,
                &mut out_edges,
                &mut calls,
                &mut unresolved,
                &self.decoded,
                self.start_rva,
                self.budget,
                &mut self.temp_bytes,
            ) {
                Ok(dropped) => dropped,
                Err(stop) => {
                    mark_partial(&mut status, resource_reason(stop));
                    blocks = Vec::new();
                    block_index = Vec::new();
                    out_edges = Vec::new();
                    calls = Vec::new();
                    unresolved = Vec::new();
                    false
                }
            },
        };
        if dropped && status == FlowStatus::Complete {
            status = FlowStatus::Partial(PartialReason::StructuralConflict);
        }

        let mut flow = Flow {
            key,
            status,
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

        if flow.blocks.is_empty() {
            clear_to_empty_vectors(&mut flow);
        } else if flow_retained_bytes(&flow) > self.budget.limits.single_flow_bytes {
            clear_to_empty(&mut flow, PartialReason::Resource(CfgResource::SingleFlow));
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
        // Drop temporary structures before releasing their accounting.
        self.decoded = BTreeMap::new();
        self.unresolved_seen = HashSet::new();
        self.temp_release(self.temp_bytes);
        flow
    }
}

fn mark_partial(status: &mut FlowStatus, reason: PartialReason) {
    if *status == FlowStatus::Complete {
        *status = FlowStatus::Partial(reason);
    }
}

fn resource_reason(stop: CfgStop) -> PartialReason {
    PartialReason::Resource(match stop {
        CfgStop::Resource(resource) => resource,
        CfgStop::Budget(_) => CfgResource::SessionWork,
    })
}

fn reserve_temp_accounted(
    budget: &mut CfgBudget<'_>,
    temp_bytes: &mut u64,
    bytes: u64,
) -> Result<(), CfgStop> {
    budget.reserve_temp(bytes)?;
    *temp_bytes = temp_bytes.saturating_add(bytes);
    Ok(())
}

fn push_accounted<T>(
    vec: &mut Vec<T>,
    value: T,
    budget: &mut CfgBudget<'_>,
    temp_bytes: &mut u64,
) -> Result<(), CfgStop> {
    let extra = if vec.len() == vec.capacity() {
        let current = vec.capacity();
        let min_cap = if size_of::<T>() == 1 {
            8
        } else if size_of::<T>() <= 1024 {
            4
        } else {
            1
        };
        let new_cap = current.max(min_cap).saturating_mul(2).max(current + 1);
        let new_cap = if current == 0 { min_cap } else { new_cap };
        new_cap.saturating_sub(current) as u64 * size_of::<T>() as u64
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

fn flow_retained_bytes(flow: &Flow) -> u64 {
    flow.blocks.capacity() as u64 * size_of::<BasicBlock>() as u64
        + flow.edges.capacity() as u64 * size_of::<Edge>() as u64
        + flow.calls.capacity() as u64 * size_of::<CallRef>() as u64
        + flow.unresolved.capacity() as u64 * size_of::<UnresolvedEdge>() as u64
        + flow.block_index.capacity() as u64 * size_of::<u32>() as u64
}

fn block_index_find(block_index: &[u32], target: u32) -> Option<usize> {
    block_index.binary_search(&target).ok()
}

fn site_in_block(block_index: &[u32], site: u32) -> Option<usize> {
    let position = block_index.partition_point(|&start| start <= site);
    let index = position.checked_sub(1)?;
    Some(index)
}

#[allow(clippy::too_many_arguments)]
fn normalize_flow_in_place(
    blocks: &mut Vec<BasicBlock>,
    block_index: &mut Vec<u32>,
    edges: &mut Vec<Edge>,
    calls: &mut Vec<CallRef>,
    unresolved: &mut Vec<UnresolvedEdge>,
    decoded: &BTreeMap<u32, Decoded>,
    start_rva: u32,
    budget: &mut CfgBudget<'_>,
    temp_bytes: &mut u64,
) -> Result<bool, CfgStop> {
    let count = blocks.len();
    if count == 0 {
        return Ok(false);
    }
    let reachable_bytes = (count as u64).saturating_mul(size_of::<bool>() as u64 + 4);
    reserve_temp_accounted(budget, temp_bytes, reachable_bytes)?;
    let mut reachable = vec![false; count];
    let mut queue: VecDeque<u32> = VecDeque::new();
    if let Some(start_position) = block_index_find(block_index, start_rva) {
        reachable[start_position] = true;
        queue.push_back(start_rva);
    }
    while let Some(start) = queue.pop_front() {
        let Some(position) = block_index_find(block_index, start) else {
            continue;
        };
        let block = &blocks[position];
        let first = block.edge_first as usize;
        let end = (first + usize::from(block.edge_count)).min(edges.len());
        for edge in &edges[first..end] {
            if let Some(target) = block_index_find(block_index, edge.target_rva)
                && !reachable[target]
            {
                reachable[target] = true;
                queue.push_back(edge.target_rva);
            }
        }
    }
    drop(queue);
    let dropped = reachable.iter().any(|&value| !value);
    if dropped {
        let mut write_block = 0usize;
        let mut write_edge = 0usize;
        for read_block in 0..count {
            if !reachable[read_block] {
                continue;
            }
            let block = blocks[read_block];
            let first = block.edge_first as usize;
            let end = (first + usize::from(block.edge_count)).min(edges.len());
            let edge_first = write_edge as u32;
            let mut edge_count = 0u16;
            for edge_index in first..end {
                let edge = edges[edge_index];
                if block_index_find(block_index, edge.target_rva)
                    .is_some_and(|target| reachable[target])
                {
                    edges[write_edge] = edge;
                    write_edge += 1;
                    edge_count += 1;
                }
            }
            blocks[write_block] = BasicBlock {
                edge_first,
                edge_count,
                ..block
            };
            write_block += 1;
        }
        blocks.truncate(write_block);
        edges.truncate(write_edge);
        let mut write_index = 0usize;
        for read_index in 0..count {
            if reachable[read_index] {
                block_index[write_index] = block_index[read_index];
                write_index += 1;
            }
        }
        block_index.truncate(write_index);
        let surviving = |site: u32| {
            site_in_block(block_index, site).is_some_and(|index| {
                let block = blocks[index];
                site < block.start_rva + u32::from(block.len)
            })
        };
        calls.retain(|call| decoded.contains_key(&call.site_rva) && surviving(call.site_rva));
        unresolved.retain(|edge| decoded.contains_key(&edge.site_rva) && surviving(edge.site_rva));
    }
    drop(reachable);
    budget.release_temp(reachable_bytes);
    *temp_bytes = temp_bytes.saturating_sub(reachable_bytes);
    Ok(dropped)
}

fn clear_to_empty_vectors(flow: &mut Flow) {
    flow.blocks = Vec::new();
    flow.edges = Vec::new();
    flow.calls = Vec::new();
    flow.unresolved = Vec::new();
    flow.block_index = Vec::new();
}

fn clear_to_empty(flow: &mut Flow, reason: PartialReason) {
    clear_to_empty_vectors(flow);
    flow.live_bytes = 0;
    mark_partial(&mut flow.status, reason);
}

fn branch_target(
    image: &PeView<'_>,
    instruction: &Instruction,
) -> (Option<u32>, Option<UnresolvedReason>) {
    for operand in instruction.operands() {
        match operand.kind {
            OperandKind::NearBranch { target, kind } => {
                let mapped = image.va_to_rva(Va(u64::from(target)));
                return match mapped {
                    Some(rva) => (Some(rva.0), None),
                    None if kind == BranchKind::Near16 => (None, Some(UnresolvedReason::Near16)),
                    None => (None, Some(UnresolvedReason::OutsideCode)),
                };
            }
            OperandKind::FarBranch { .. } => {
                return (None, Some(UnresolvedReason::FarBranch));
            }
            _ => {}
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
            && memory.address_size == CodeSize::Code32
            && matches!(
                memory.size,
                MemorySize::UInt32 | MemorySize::Int32 | MemorySize::DwordOffset
            )
            && let Some(rva) = image.va_to_rva(Va(u64::from(memory.displacement)))
            && let Some(kind) = classify_import_slot(imports, rva)
        {
            return (Some(rva.0), kind);
        }
        return (None, CallKind::Unresolved(UnresolvedReason::Indirect));
    }
    for operand in instruction.operands() {
        match operand.kind {
            OperandKind::NearBranch { target, kind } => {
                if kind == BranchKind::Near16 {
                    if let Some(rva) = image.va_to_rva(Va(u64::from(target))) {
                        return classify_direct(image, rva, target);
                    }
                    return (None, CallKind::Unresolved(UnresolvedReason::Near16));
                }
                return match image.va_to_rva(Va(u64::from(target))) {
                    Some(rva) => classify_direct(image, rva, target),
                    None => (None, CallKind::Unresolved(UnresolvedReason::OutsideCode)),
                };
            }
            OperandKind::FarBranch { .. } => {
                return (None, CallKind::Unresolved(UnresolvedReason::FarBranch));
            }
            _ => {}
        }
    }
    (None, CallKind::Unresolved(UnresolvedReason::Indirect))
}

fn classify_direct(image: &PeView<'_>, rva: Rva, target_va: u32) -> (Option<u32>, CallKind) {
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
    use crate::{Budget, ClassIndex, ExportTable, ImportTable};

    fn put16(data: &mut [u8], offset: usize, value: u16) {
        data[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
    }

    fn put32(data: &mut [u8], offset: usize, value: u32) {
        data[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
    }

    fn fixture(text: &[u8]) -> Vec<u8> {
        let headers = 0x400usize;
        let raw = 0x200usize;
        let mut data = vec![0u8; headers + raw];
        data[..2].copy_from_slice(b"MZ");
        put32(&mut data, 0x3c, 0x80);
        data[0x80..0x84].copy_from_slice(b"PE\0\0");
        put16(&mut data, 0x84, 0x14c);
        put16(&mut data, 0x86, 1);
        let optional = 0x98usize;
        let table = optional + 96 + 16 * 8;
        put16(&mut data, 0x94, (table - optional) as u16);
        put16(&mut data, optional, 0x10b);
        put32(&mut data, optional + 28, 0x40_0000);
        put32(&mut data, optional + 32, 0x1000);
        put32(&mut data, optional + 36, 0x200);
        put32(&mut data, optional + 56, 0x2000);
        put32(&mut data, optional + 60, headers as u32);
        put32(&mut data, optional + 92, 16);
        data[table..table + 5].copy_from_slice(b".text");
        put32(&mut data, table + 8, raw as u32);
        put32(&mut data, table + 12, 0x1000);
        put32(&mut data, table + 16, raw as u32);
        put32(&mut data, table + 20, headers as u32);
        put32(&mut data, table + 36, 0x6000_0020);
        data[headers..headers + text.len()].copy_from_slice(text);
        data
    }

    fn build_with_order(text: &[u8], reverse: bool) -> Flow {
        build_with_order_limit(text, reverse, None)
    }

    fn build_with_order_limit(text: &[u8], reverse: bool, temp_limit: Option<u64>) -> Flow {
        let data = fixture(text);
        let mut parent = Budget::default();
        let view = PeView::parse(&data, &mut parent).unwrap();
        let exports = ExportTable::parse(&view, &mut parent).unwrap();
        let imports = ImportTable::parse(&view, &mut parent).unwrap();
        let classes = ClassIndex::discover(&view, &mut parent).unwrap();
        let index = CodeIndex::build(&view, &exports, &imports, &classes, &mut parent).unwrap();
        let mut limits = CfgLimits::for_budget(&parent, 0x200);
        if let Some(temp_limit) = temp_limit {
            limits.temp_live_bytes = temp_limit;
            limits.total_live_bytes = temp_limit.saturating_mul(2);
        }
        let mut budget = CfgBudget::new(&mut parent, limits);
        budget.reset_flow_work();
        let mut builder = Builder {
            image: &view,
            index: &index,
            imports: &imports,
            options: FlowOptions::default(),
            start_rva: 0x1000,
            end_rva: 0x1200,
            decoded: BTreeMap::new(),
            pending: BTreeMap::new(),
            calls: Vec::new(),
            unresolved: Vec::new(),
            unresolved_seen: HashSet::new(),
            status: FlowStatus::Complete,
            metrics: FlowMetrics::default(),
            temp_bytes: 0,
            finish_work: 0,
            finish_temp: 0,
            reverse_pending: reverse,
            budget: &mut budget,
        };
        builder.enqueue(0x1000, None);
        let factory_bytes = Decoder::factory_bytes() as u64;
        builder.temp_reserve(factory_bytes).unwrap();
        let mut decoder = Decoder::new_precharged(&view).unwrap();
        builder.decode(&mut decoder, WorkKind::InitialDecode);
        let key = FlowKey {
            image_id: view.id(),
            start: Va(0x40_1000),
            options: FlowOptions::default(),
        };
        builder.finish(key)
    }

    #[test]
    fn normalize_compacts_without_mutating_lookup_index_early() {
        let mut parent = Budget::default();
        let limits = CfgLimits::for_budget(&parent, 0x1000);
        let mut budget = CfgBudget::new(&mut parent, limits);
        let mut temp_bytes = 0u64;
        let decoded = BTreeMap::from([
            (
                0x1000,
                Decoded {
                    len: 1,
                    flow: FlowControl::Return,
                    condition: ConditionCode::None,
                    target: None,
                    issue: None,
                },
            ),
            (
                0x1010,
                Decoded {
                    len: 1,
                    flow: FlowControl::Return,
                    condition: ConditionCode::None,
                    target: None,
                    issue: None,
                },
            ),
            (
                0x1020,
                Decoded {
                    len: 1,
                    flow: FlowControl::Return,
                    condition: ConditionCode::None,
                    target: None,
                    issue: None,
                },
            ),
            (
                0x1030,
                Decoded {
                    len: 1,
                    flow: FlowControl::Return,
                    condition: ConditionCode::None,
                    target: None,
                    issue: None,
                },
            ),
        ]);
        let mut blocks = vec![
            BasicBlock {
                start_rva: 0x1000,
                len: 1,
                flags: 0,
                instruction_count: 1,
                edge_first: 0,
                edge_count: 1,
            },
            BasicBlock {
                start_rva: 0x1010,
                len: 1,
                flags: 0,
                instruction_count: 1,
                edge_first: 1,
                edge_count: 0,
            },
            BasicBlock {
                start_rva: 0x1020,
                len: 1,
                flags: 0,
                instruction_count: 1,
                edge_first: 1,
                edge_count: 1,
            },
            BasicBlock {
                start_rva: 0x1030,
                len: 1,
                flags: 0,
                instruction_count: 1,
                edge_first: 2,
                edge_count: 0,
            },
        ];
        let mut block_index = vec![0x1000, 0x1010, 0x1020, 0x1030];
        let mut edges = vec![
            Edge {
                target_rva: 0x1020,
                kind: EDGE_UNCONDITIONAL,
                condition: 0,
                flags: 0,
            },
            Edge {
                target_rva: 0x1030,
                kind: EDGE_UNCONDITIONAL,
                condition: 0,
                flags: 0,
            },
        ];
        let mut calls = Vec::new();
        let mut unresolved = Vec::new();
        let dropped = normalize_flow_in_place(
            &mut blocks,
            &mut block_index,
            &mut edges,
            &mut calls,
            &mut unresolved,
            &decoded,
            0x1000,
            &mut budget,
            &mut temp_bytes,
        )
        .unwrap();
        assert!(dropped);
        assert_eq!(block_index, vec![0x1000, 0x1020, 0x1030]);
        assert_eq!(blocks.len(), 3);
        assert_eq!(blocks[0].edge_first, 0);
        assert_eq!(blocks[0].edge_count, 1);
        assert_eq!(edges[0].target_rva, 0x1020);
        assert_eq!(blocks[1].edge_first, 1);
        assert_eq!(blocks[1].edge_count, 1);
        assert_eq!(edges[1].target_rva, 0x1030);
        assert_eq!(blocks[2].edge_count, 0);
    }

    #[test]
    fn normalize_failure_is_reported_before_allocation() {
        let mut parent = Budget::default();
        let limits = CfgLimits {
            temp_live_bytes: 0,
            ..CfgLimits::for_budget(&parent, 0x1000)
        };
        let mut budget = CfgBudget::new(&mut parent, limits);
        let mut temp_bytes = 0u64;
        let decoded = BTreeMap::from([(
            0x1000,
            Decoded {
                len: 1,
                flow: FlowControl::Return,
                condition: ConditionCode::None,
                target: None,
                issue: None,
            },
        )]);
        let mut blocks = vec![BasicBlock {
            start_rva: 0x1000,
            len: 1,
            flags: 0,
            instruction_count: 1,
            edge_first: 0,
            edge_count: 0,
        }];
        let mut block_index = vec![0x1000];
        let mut edges = Vec::new();
        let mut calls = Vec::new();
        let mut unresolved = Vec::new();
        assert!(
            normalize_flow_in_place(
                &mut blocks,
                &mut block_index,
                &mut edges,
                &mut calls,
                &mut unresolved,
                &decoded,
                0x1000,
                &mut budget,
                &mut temp_bytes,
            )
            .is_err()
        );
    }

    #[test]
    fn finish_clears_vectors_when_normalization_reserve_fails() {
        let factory = Decoder::factory_bytes() as u64;
        let flow = build_with_order_limit(&[0xc3], false, Some(factory + 194));
        assert!(matches!(
            flow.status,
            FlowStatus::Partial(PartialReason::Resource(CfgResource::LiveMemory))
        ));
        assert!(flow.blocks.is_empty());
        assert!(flow.edges.is_empty());
        assert!(flow.calls.is_empty());
        assert!(flow.unresolved.is_empty());
        assert_eq!(flow.block_starts(), &[] as &[u32]);
        assert_eq!(flow.live_bytes, 0);
    }

    #[test]
    fn constructor_is_independent_of_effective_discovery_order() {
        let text = [0x74, 0x03, 0xb8, 0x00, 0x00, 0xc3, 0x00, 0xc3];
        let forward = build_with_order(&text, false);
        let reverse = build_with_order(&text, true);
        assert_eq!(forward.status, reverse.status);
        assert_eq!(forward.block_starts(), reverse.block_starts());
        assert_eq!(forward.edges, reverse.edges);
        assert_eq!(
            forward.status,
            FlowStatus::Partial(PartialReason::StructuralConflict)
        );
        assert_eq!(forward.block_starts(), &[0x1000, 0x1002]);
    }
}
