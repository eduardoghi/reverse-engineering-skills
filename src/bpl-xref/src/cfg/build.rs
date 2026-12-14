//! Flow construction: decoding, leaders, blocks, edges and calls.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::mem::size_of;

use iced_x86::{ConditionCode, FlowControl};

use super::*;
use crate::code_index::CodeIndex;
use crate::symbols::{ImportSlot, ImportTable};
use crate::x86::{BranchKind, DecodeError, Decoder, Instruction, OperandKind};
use crate::{PeView, Rva, Va};

#[derive(Clone, Copy, Debug)]
struct Decoded {
    len: u8,
    flow: FlowControl,
    condition: ConditionCode,
    target: Option<u32>,
}

struct Builder<'a, 'b, 'c> {
    image: &'a PeView<'a>,
    index: &'a CodeIndex<'a>,
    imports: &'a ImportTable<'a>,
    options: FlowOptions,
    start_rva: u32,
    end_rva: u32,
    decoded: BTreeMap<u32, Decoded>,
    leaders: BTreeSet<u32>,
    queue: VecDeque<u32>,
    calls: Vec<CallRef>,
    unresolved: Vec<UnresolvedEdge>,
    status: FlowStatus,
    metrics: FlowMetrics,
    temp_bytes: u64,
    budget: &'b mut CfgBudget<'c>,
}

pub fn build_flow<'a, 'b, 'c>(
    image: &'a PeView<'a>,
    index: &'a CodeIndex<'a>,
    imports: &'a ImportTable<'a>,
    start: Va,
    options: FlowOptions,
    budget: &'b mut CfgBudget<'c>,
    decode_kind: WorkKind,
) -> Result<Flow, CfgError> {
    if image.id() != index.image_id() {
        return Err(CfgError::ImageMismatch);
    }
    if image.id() != imports.image_id() {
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
        leaders: BTreeSet::new(),
        queue: VecDeque::new(),
        calls: Vec::new(),
        unresolved: Vec::new(),
        status: FlowStatus::Complete,
        metrics: FlowMetrics::default(),
        temp_bytes: 0,
        budget,
    };
    builder.queue.push_back(start_rva.0);
    builder.leaders.insert(start_rva.0);
    let mut decoder = match Decoder::new(image, builder.budget.parent_mut()) {
        Ok(decoder) => decoder,
        Err(DecodeError::Budget(_)) => {
            builder.status = FlowStatus::Partial(PartialReason::Resource(CfgResource::SessionWork));
            return Ok(builder.finish(key));
        }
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
            self.status = FlowStatus::Partial(reason);
        }
    }

    fn finish(mut self, key: FlowKey) -> Flow {
        let construction_before = self.budget.stats.construction_work;
        let mut blocks = Vec::new();
        let mut block_index = Vec::new();
        let mut block_of: HashMap<u32, usize> = HashMap::new();
        let mut starts: Vec<(u32, Decoded)> = self.decoded.iter().map(|(&k, &v)| (k, v)).collect();
        starts.sort_unstable_by_key(|&(start, _)| start);
        let mut current: Option<(u32, u32, u32)> = None;
        let mut truncated_blocks = false;
        for &(start, decoded) in &starts {
            let instruction_end = start.saturating_add(u32::from(decoded.len));
            let split = current.is_some_and(|(block_start, block_end, count)| {
                self.leaders.contains(&start)
                    || start != block_end
                    || instruction_end.saturating_sub(block_start) > MAX_BLOCK_BYTES
                    || count >= MAX_BLOCK_INSTRUCTIONS
            });
            if split && let Some((block_start, block_end, count)) = current.take() {
                if blocks.len() >= self.options.max_blocks as usize {
                    truncated_blocks = true;
                    break;
                }
                if let Err(stop) = self.budget.reserve_temp(TEMP_BLOCK_BYTES) {
                    self.stop(stop);
                    truncated_blocks = true;
                    break;
                }
                self.temp_bytes = self.temp_bytes.saturating_add(TEMP_BLOCK_BYTES);
                if let Err(stop) = self.budget.charge_work(BLOCK_WORK, WorkKind::Construction) {
                    self.stop(stop);
                    truncated_blocks = true;
                    break;
                }
                let (Some(len), Some(count)) = (
                    u16::try_from(block_end.saturating_sub(block_start)).ok(),
                    u16::try_from(count).ok(),
                ) else {
                    self.partial(PartialReason::StructuralConflict);
                    truncated_blocks = true;
                    break;
                };
                let index = blocks.len();
                block_of.insert(block_start, index);
                block_index.push(block_start);
                blocks.push(BasicBlock {
                    start_rva: block_start,
                    len,
                    flags: 0,
                    instruction_count: count,
                    edge_first: 0,
                    edge_count: 0,
                });
            }
            if current.is_none() {
                current = Some((start, start, 0));
            }
            if let Some((block_start, _, count)) = current {
                current = Some((block_start, instruction_end, count.saturating_add(1)));
            }
        }
        if let Some((block_start, block_end, count)) = current {
            if blocks.len() < self.options.max_blocks as usize {
                if let Err(stop) = self.budget.reserve_temp(TEMP_BLOCK_BYTES) {
                    self.stop(stop);
                    truncated_blocks = true;
                } else if let Err(stop) =
                    self.budget.charge_work(BLOCK_WORK, WorkKind::Construction)
                {
                    self.stop(stop);
                    truncated_blocks = true;
                } else {
                    self.temp_bytes = self.temp_bytes.saturating_add(TEMP_BLOCK_BYTES);
                    if let (Ok(len), Ok(count)) = (
                        u16::try_from(block_end.saturating_sub(block_start)),
                        u16::try_from(count),
                    ) {
                        let index = blocks.len();
                        block_of.insert(block_start, index);
                        block_index.push(block_start);
                        blocks.push(BasicBlock {
                            start_rva: block_start,
                            len,
                            flags: 0,
                            instruction_count: count,
                            edge_first: 0,
                            edge_count: 0,
                        });
                    } else {
                        self.partial(PartialReason::StructuralConflict);
                        truncated_blocks = true;
                    }
                }
            } else {
                truncated_blocks = true;
            }
        }
        if truncated_blocks {
            self.partial(PartialReason::Resource(CfgResource::Blocks));
        }
        let calls = std::mem::take(&mut self.calls);
        let mut unresolved = std::mem::take(&mut self.unresolved);
        let decoded = std::mem::take(&mut self.decoded);
        let mut out_edges = Vec::new();
        for block in blocks.iter_mut() {
            let start = block.start_rva;
            let end = start.saturating_add(u32::from(block.len));
            let last_start = decoded
                .range(start..end)
                .next_back()
                .map(|(&start, _)| start);
            let Some(last_start) = last_start else {
                continue;
            };
            let last = decoded[&last_start];
            let mut local_edges = Vec::new();
            let mut push_edge =
                |target: u32, kind: u8, condition: u8| {
                    if block_of.contains_key(&target) {
                        let duplicate = local_edges
                            .iter()
                            .any(|edge: &Edge| edge.target_rva == target && edge.kind == kind);
                        if !duplicate {
                            local_edges.push(Edge {
                                target_rva: target,
                                kind,
                                condition,
                                flags: 0,
                            });
                        }
                    } else if decoded.range(..=target).next_back().is_some_and(
                        |(&start, decoded)| {
                            target != start && target < start.saturating_add(u32::from(decoded.len))
                        },
                    ) {
                        unresolved.push(UnresolvedEdge {
                            site_rva: last_start,
                            target_rva: Some(target),
                            reason: UnresolvedReason::InsideInstruction,
                        });
                        self.metrics.overlap_conflicts += 1;
                    } else {
                        unresolved.push(UnresolvedEdge {
                            site_rva: last_start,
                            target_rva: Some(target),
                            reason: UnresolvedReason::OutsideCode,
                        });
                    }
                };
            match last.flow {
                FlowControl::ConditionalBranch => {
                    if let Some(target) = last.target {
                        push_edge(target, EDGE_CONDITIONAL_TRUE, last.condition as u8);
                    }
                    let next = last_start.saturating_add(u32::from(last.len));
                    push_edge(next, EDGE_CONDITIONAL_FALSE, last.condition as u8);
                }
                FlowControl::UnconditionalBranch => {
                    if let Some(target) = last.target {
                        push_edge(target, EDGE_UNCONDITIONAL, 0);
                    }
                }
                FlowControl::Call
                | FlowControl::IndirectCall
                | FlowControl::Next
                | FlowControl::XbeginXabortXend => {
                    let next = last_start.saturating_add(u32::from(last.len));
                    push_edge(next, EDGE_NEXT, 0);
                }
                FlowControl::Return
                | FlowControl::IndirectBranch
                | FlowControl::Interrupt
                | FlowControl::Exception => {}
            }
            if out_edges.len().saturating_add(local_edges.len()) > self.options.max_edges as usize {
                self.partial(PartialReason::Resource(CfgResource::Edges));
                break;
            }
            if let Err(stop) = self
                .budget
                .reserve_temp(TEMP_EDGE_BYTES.saturating_mul(local_edges.len() as u64))
            {
                self.stop(stop);
                break;
            }
            self.temp_bytes = self
                .temp_bytes
                .saturating_add(TEMP_EDGE_BYTES.saturating_mul(local_edges.len() as u64));
            if let Err(stop) = self.budget.charge_work(
                EDGE_WORK.saturating_mul(local_edges.len() as u64),
                WorkKind::Construction,
            ) {
                self.stop(stop);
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
            out_edges.extend(local_edges);
            block.edge_first = edge_first;
            block.edge_count = edge_count;
            self.metrics.instructions = self
                .metrics
                .instructions
                .saturating_add(u32::from(block.instruction_count));
        }
        if blocks.is_empty() && self.status == FlowStatus::Complete {
            self.status = FlowStatus::Partial(PartialReason::InvalidInstruction);
        }
        let live_bytes = (blocks.capacity() * size_of::<BasicBlock>()
            + out_edges.capacity() * size_of::<Edge>()
            + calls.capacity() * size_of::<CallRef>()
            + unresolved.capacity() * size_of::<UnresolvedEdge>()
            + block_index.capacity() * size_of::<u32>()) as u64;
        let unresolved_bytes = TEMP_UNRESOLVED_BYTES.saturating_mul(unresolved.len() as u64);
        if self.budget.reserve_temp(unresolved_bytes).is_err() {
            self.partial(PartialReason::Resource(CfgResource::LiveMemory));
        } else {
            self.temp_bytes = self.temp_bytes.saturating_add(unresolved_bytes);
        }
        self.budget.release_temp(self.temp_bytes);
        self.temp_bytes = 0;
        self.metrics.construction_work = self
            .budget
            .stats
            .construction_work
            .saturating_sub(construction_before);
        let mut flow = Flow {
            key,
            status: self.status,
            blocks,
            edges: out_edges,
            calls,
            unresolved,
            block_index,
            live_bytes,
            metrics: self.metrics,
        };
        flow.metrics.decoded_bytes = flow.blocks.iter().map(|block| u32::from(block.len)).sum();
        flow
    }

    fn decode(&mut self, decoder: &mut Decoder<'_>, kind: WorkKind) {
        while let Some(mut pc) = self.queue.pop_front() {
            loop {
                if pc < self.start_rva || pc >= self.end_rva {
                    self.partial(PartialReason::UnresolvedTarget);
                    break;
                }
                if self.decoded.contains_key(&pc) {
                    break;
                }
                if let Some((start, decoded)) = self
                    .decoded
                    .range(..=pc)
                    .next_back()
                    .map(|(&start, &decoded)| (start, decoded))
                    && pc < start.saturating_add(u32::from(decoded.len))
                {
                    self.unresolved.push(UnresolvedEdge {
                        site_rva: start,
                        target_rva: Some(pc),
                        reason: UnresolvedReason::InsideInstruction,
                    });
                    self.metrics.overlap_conflicts += 1;
                    self.partial(PartialReason::StructuralConflict);
                    break;
                }
                if self.decoded.len() >= self.options.max_instructions as usize {
                    self.partial(PartialReason::Resource(CfgResource::Instructions));
                    return;
                }
                if let Err(stop) = self.budget.ensure_decode_budget() {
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
                        self.partial(PartialReason::InvalidInstruction);
                        return;
                    }
                };
                let len = u32::from(instruction.len);
                if len == 0 || pc.saturating_add(len) > self.end_rva {
                    self.partial(PartialReason::InvalidInstruction);
                    return;
                }
                let (target, target_issue) = branch_target(self.image, &instruction);
                if let Err(stop) = self.budget.reserve_temp(TEMP_INSTRUCTION_BYTES) {
                    self.stop(stop);
                    return;
                }
                self.temp_bytes = self.temp_bytes.saturating_add(TEMP_INSTRUCTION_BYTES);
                self.decoded.insert(
                    pc,
                    Decoded {
                        len: instruction.len,
                        flow: instruction.flow,
                        condition: instruction.condition,
                        target,
                    },
                );
                if matches!(
                    instruction.flow,
                    FlowControl::Call | FlowControl::IndirectCall
                ) {
                    let (target, kind) = call_target(
                        self.image,
                        self.imports,
                        target,
                        target_issue,
                        instruction.flow == FlowControl::IndirectCall,
                    );
                    let bytes = TEMP_CALL_BYTES;
                    if let Err(stop) = self.budget.reserve_temp(bytes) {
                        self.stop(stop);
                        return;
                    }
                    self.temp_bytes = self.temp_bytes.saturating_add(bytes);
                    if let Err(stop) = self.budget.charge_work(CALL_WORK, WorkKind::Construction) {
                        self.stop(stop);
                        return;
                    }
                    self.calls.push(CallRef {
                        site_rva: pc,
                        target_rva: target.unwrap_or(0),
                        kind,
                    });
                }
                if let Some(reason) = target_issue {
                    self.unresolved.push(UnresolvedEdge {
                        site_rva: pc,
                        target_rva: None,
                        reason,
                    });
                    self.partial(PartialReason::UnresolvedTarget);
                    if matches!(
                        instruction.flow,
                        FlowControl::ConditionalBranch | FlowControl::UnconditionalBranch
                    ) {
                        break;
                    }
                }
                match instruction.flow {
                    FlowControl::ConditionalBranch => {
                        if let Some(target) = target {
                            self.leaders.insert(target);
                            self.enqueue_branch(pc, target);
                        }
                        let next = pc.saturating_add(len);
                        self.leaders.insert(next);
                        self.queue.push_back(next);
                        break;
                    }
                    FlowControl::UnconditionalBranch => {
                        if let Some(target) = target {
                            self.leaders.insert(target);
                            self.enqueue_branch(pc, target);
                        }
                        break;
                    }
                    FlowControl::Return | FlowControl::IndirectBranch | FlowControl::Exception => {
                        break;
                    }
                    FlowControl::Call
                    | FlowControl::IndirectCall
                    | FlowControl::Next
                    | FlowControl::Interrupt
                    | FlowControl::XbeginXabortXend => {
                        pc = pc.saturating_add(len);
                    }
                }
            }
        }
    }

    fn enqueue_branch(&mut self, site: u32, target: u32) {
        if let Some((start, decoded)) = self
            .decoded
            .range(..=target)
            .next_back()
            .map(|(&start, &decoded)| (start, decoded))
            && target < start.saturating_add(u32::from(decoded.len))
            && target != start
        {
            self.unresolved.push(UnresolvedEdge {
                site_rva: site,
                target_rva: Some(target),
                reason: UnresolvedReason::InsideInstruction,
            });
            self.metrics.overlap_conflicts += 1;
            self.partial(PartialReason::StructuralConflict);
            return;
        }
        if target < self.start_rva || target >= self.end_rva {
            self.unresolved.push(UnresolvedEdge {
                site_rva: site,
                target_rva: Some(target),
                reason: UnresolvedReason::OutsideSpan,
            });
            self.partial(PartialReason::UnresolvedTarget);
            return;
        }
        let target_va = Va(self.image.image_base().0 + u64::from(target));
        match self.image.code_class(target_va) {
            crate::CodeClass::Code => {}
            crate::CodeClass::Unbacked => {
                self.unresolved.push(UnresolvedEdge {
                    site_rva: site,
                    target_rva: Some(target),
                    reason: UnresolvedReason::Unbacked,
                });
                self.partial(PartialReason::UnresolvedTarget);
                return;
            }
            crate::CodeClass::Outside => {
                self.unresolved.push(UnresolvedEdge {
                    site_rva: site,
                    target_rva: Some(target),
                    reason: UnresolvedReason::OutsideCode,
                });
                self.partial(PartialReason::UnresolvedTarget);
                return;
            }
        }
        if self
            .index
            .contains(Va(self.image.image_base().0 + u64::from(target)))
            && target != self.start_rva
        {
            self.unresolved.push(UnresolvedEdge {
                site_rva: site,
                target_rva: Some(target),
                reason: UnresolvedReason::TargetFunction,
            });
            return;
        }
        self.queue.push_back(target);
    }

    fn stop(&mut self, stop: CfgStop) {
        let reason = match stop {
            CfgStop::Resource(resource) => PartialReason::Resource(resource),
            CfgStop::Budget(_) => PartialReason::Resource(CfgResource::SessionWork),
        };
        self.partial(reason);
    }
}

fn branch_target(
    image: &PeView<'_>,
    instruction: &Instruction,
) -> (Option<u32>, Option<UnresolvedReason>) {
    for operand in instruction.operands() {
        if let OperandKind::NearBranch { target, kind } = operand.kind {
            if kind == BranchKind::Near16 {
                return (None, Some(UnresolvedReason::Near16));
            }
            return match image.va_to_rva(Va(u64::from(target))) {
                Some(rva) => (Some(rva.0), None),
                None => (None, Some(UnresolvedReason::OutsideCode)),
            };
        }
    }
    (None, None)
}

fn call_target(
    image: &PeView<'_>,
    imports: &ImportTable<'_>,
    target: Option<u32>,
    target_issue: Option<UnresolvedReason>,
    indirect: bool,
) -> (Option<u32>, CallKind) {
    if indirect {
        return (None, CallKind::Unresolved(UnresolvedReason::Indirect));
    }
    if let Some(reason) = target_issue {
        return (target, CallKind::Unresolved(reason));
    }
    let Some(target) = target else {
        return (None, CallKind::Unresolved(UnresolvedReason::Indirect));
    };
    let va = Va(image.image_base().0 + u64::from(target));
    let rva = Rva(target);
    match imports.slot_at(rva) {
        ImportSlot::Ambiguous => return (Some(target), CallKind::ImportAmbiguous),
        ImportSlot::Unambiguous(_, _) => {
            return (Some(target), CallKind::ImportUnambiguous);
        }
        ImportSlot::NotImport => {}
    }
    match image.code_class(va) {
        crate::CodeClass::Code => (Some(target), CallKind::Local),
        crate::CodeClass::Unbacked => (
            Some(target),
            CallKind::Unresolved(UnresolvedReason::Unbacked),
        ),
        crate::CodeClass::Outside => (
            Some(target),
            CallKind::Unresolved(UnresolvedReason::OutsideCode),
        ),
    }
}
