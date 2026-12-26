//! Function start index for one image.
//!
//! The index is built once from metadata, virtual method slots and bounded
//! scans of the executable bytes. Every start keeps the evidence that produced
//! it. Calls and prologues found in raw bytes are candidates, not proof that
//! the address is a valid instruction boundary or a confirmed function.

use std::collections::HashMap;

use memchr::{memchr_iter, memchr3_iter};

mod routine_names;

#[cfg(test)]
pub(crate) use routine_names::NAME_WINDOW;
pub(crate) use routine_names::{Routine, routine_by_name};
use routine_names::{RoutineExport, charged_routine_by_name};

use crate::hash_bytes::table_bytes;
use crate::rtti::{CandidateSource, ClassIndex, MethodTarget, method_target};
use crate::sites::rel32_branches;
use crate::strings::budgeted_sort;
use crate::symbols::{
    ExportKind, ExportTable, ExportTarget, ImportTable, TableIssue, TableState,
    classify_export_name, classify_work,
};
use crate::x86::{DecodeError, validate_32_bit_image};
use crate::{Budget, Error, ImageId, PeView, Result, Rva, Va};

const PROLOGUE: [u8; 3] = [0x55, 0x8b, 0xec];
const CALL_OPCODE: u8 = 0xe8;
const JMP32_OPCODE: u8 = 0xe9;
const JMP8_OPCODE: u8 = 0xeb;

/// Bit set of the evidence that contributed a start.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct StartEvidence(u8);

impl StartEvidence {
    pub const EXPORT: u8 = 1 << 0;
    pub const PUBLISHED_METHOD: u8 = 1 << 1;
    pub const VMT_SLOT: u8 = 1 << 2;
    pub const DIRECT_CALL: u8 = 1 << 3;
    pub const PROLOGUE: u8 = 1 << 4;
    pub const EXPORT_UNKNOWN: u8 = 1 << 5;
    pub const SECTION_START: u8 = 1 << 6;
    /// A direct call or jump to a prologue that has no boundary pattern
    /// before it, which is all that gave the start.
    pub const BRANCH_WITHOUT_BOUNDARY: u8 = 1 << 7;

    pub fn empty() -> Self {
        Self(0)
    }

    pub fn bits(self) -> u8 {
        self.0
    }

    pub fn contains(self, evidence: u8) -> bool {
        self.0 & evidence != 0
    }

    pub fn insert(&mut self, evidence: u8) {
        self.0 |= evidence;
    }

    pub fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Exported or published-method metadata.
    pub fn is_metadata(self) -> bool {
        self.contains(Self::EXPORT | Self::PUBLISHED_METHOD)
    }

    /// A start that came from a structural or byte-scan candidate.
    pub fn is_candidate(self) -> bool {
        self.contains(Self::VMT_SLOT | Self::DIRECT_CALL | Self::PROLOGUE | Self::EXPORT_UNKNOWN)
    }
}

impl std::ops::BitOrAssign for StartEvidence {
    fn bitor_assign(&mut self, other: Self) {
        self.0 |= other.0;
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FunctionStart {
    pub va: Va,
    pub evidence: StartEvidence,
    /// The address satisfies the same boundary heuristic used for raw scans.
    /// This is not proof that the byte decodes as an instruction start.
    pub boundary: bool,
}

impl FunctionStart {
    pub fn is_metadata(self) -> bool {
        self.evidence.is_metadata()
    }

    pub fn is_candidate(self) -> bool {
        self.evidence.is_candidate()
    }

    /// Whether only a direct call or jump to its prologue put the start in
    /// the index, without the boundary pattern before it. A stray `e8`, `e9`
    /// or `eb` can name such an address too, so the start speaks only for an
    /// address that no other start holds.
    pub fn needs_its_caller(self) -> bool {
        self.evidence
            .contains(StartEvidence::BRANCH_WITHOUT_BOUNDARY)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExportFunction<'a> {
    pub va: Va,
    pub ordinal: u32,
    pub name: &'a [u8],
    pub kind: ExportKind,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct StateCounts {
    pub absent: u64,
    pub complete: u64,
    pub partial: u64,
    pub invalid: u64,
}

impl StateCounts {
    pub fn add(&mut self, state: TableState) {
        match state {
            TableState::Absent => self.absent += 1,
            TableState::Complete => self.complete += 1,
            TableState::Partial => self.partial += 1,
            TableState::Invalid => self.invalid += 1,
        }
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct CandidateCounts {
    pub direct_calls: u64,
    pub prologues: u64,
    pub accepted: u64,
    pub outside_code: u64,
    pub unbacked_code: u64,
    pub import_slot: u64,
    pub unaligned: u64,
    pub no_file_byte: u64,
    pub no_room_before: u64,
    pub cross_region: u64,
    pub section_start: u64,
    pub no_boundary: u64,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct TargetCounts {
    pub accepted: u64,
    pub outside_code: u64,
    pub unbacked_code: u64,
    pub import_slot: u64,
}

impl TargetCounts {
    fn add(&mut self, target: MethodTarget) {
        match target {
            MethodTarget::Code => self.accepted += 1,
            MethodTarget::OutsideCode => self.outside_code += 1,
            MethodTarget::UnbackedCode => self.unbacked_code += 1,
            MethodTarget::ImportSlot => self.import_slot += 1,
        }
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ScanCounts {
    pub sections: u64,
    pub truncated_sections: u64,
    pub unreadable_sections: u64,
    pub bytes: u64,
}

#[derive(Clone, Debug)]
pub struct IndexState {
    pub export_state: TableState,
    pub export_issues: Vec<(TableIssue, u64)>,
    pub import_state: TableState,
    pub import_issues: Vec<(TableIssue, u64)>,
    pub class_source: CandidateSource,
    pub relocation_state: TableState,
    pub relocation_issues: Vec<(TableIssue, u64)>,
    pub published_methods: StateCounts,
    pub export_targets: TargetCounts,
    pub published_targets: TargetCounts,
    pub vmt_targets: TargetCounts,
    pub vmt_without_end: u64,
    pub scan: ScanCounts,
}

/// What the exports of an image give to the index.
#[derive(Default)]
struct Exported<'a> {
    functions: Vec<ExportFunction<'a>>,
    routines: Vec<RoutineExport<'a>>,
}

pub struct CodeIndex<'a> {
    image_id: ImageId,
    starts: Vec<FunctionStart>,
    /// Positions in `starts` of those that need a caller, ascending. They are
    /// few, so the positions that need none are read as what is left.
    callers: Vec<u32>,
    exports: Vec<ExportFunction<'a>>,
    /// The first export named after an RTL routine at each address that has
    /// one, ascending by address.
    routines: Vec<RoutineExport<'a>>,
    state: IndexState,
    candidates: CandidateCounts,
}

impl<'a> CodeIndex<'a> {
    /// Builds the index once for an image. `exports` and `classes` must be the
    /// indexes already parsed for the same image, so no parser is duplicated.
    pub fn build(
        image: &PeView<'a>,
        exports: &ExportTable<'a>,
        imports: &ImportTable<'_>,
        classes: &ClassIndex,
        budget: &mut Budget,
    ) -> Result<Self> {
        validate_32_bit_image(image).map_err(validation_error)?;
        if exports.image_id() != image.id()
            || imports.image_id() != image.id()
            || classes.image_id() != image.id()
        {
            return Err(Error::Malformed("image identity mismatch"));
        }
        let mut starts = StartSet::new();
        let mut exported = Exported::default();
        let mut candidates = CandidateCounts::default();
        let mut class_state = ClassAccumulators::default();
        let mut export_targets = TargetCounts::default();
        let mut scan = ScanCounts::default();

        collect_exports(
            image,
            exports,
            imports,
            budget,
            &mut starts,
            &mut exported,
            &mut export_targets,
        )?;
        let Exported {
            mut functions,
            mut routines,
        } = exported;
        budgeted_sort(
            &mut functions,
            budget,
            |a, b| (a.name.len().min(b.name.len()) + 1) as u64,
            |a, b| (a.va.0, a.name).cmp(&(b.va.0, b.name)),
        )?;
        routine_names::first_per_address(&mut routines, budget)?;

        collect_classes(
            image,
            classes,
            imports,
            budget,
            &mut starts,
            &mut class_state,
        )?;
        scan_executable(
            image,
            imports,
            budget,
            &mut starts,
            &mut candidates,
            &mut scan,
        )?;

        let mut starts = starts.into_sorted(budget)?;
        budget.work(starts.len() as u64)?;
        let mut waiting = 0;
        for start in &mut starts {
            start.boundary = boundary(image, start.va, budget)?;
            if start.boundary && is_section_start(image, start.va) {
                start.evidence.insert(StartEvidence::SECTION_START);
            }
            waiting += usize::from(start.needs_its_caller());
        }
        let mut callers = Vec::new();
        if waiting > 0 {
            budget.work(starts.len() as u64)?;
            budget.allocate(&mut callers, waiting)?;
            callers.extend(
                (0u32..)
                    .zip(&starts)
                    .filter(|(_, start)| start.needs_its_caller())
                    .map(|(position, _)| position),
            );
        }

        let export_issues = {
            let mut issues = Vec::new();
            for issue in exports.status().issues() {
                budget.push(&mut issues, issue)?;
            }
            issues
        };
        let import_issues = {
            let mut issues = Vec::new();
            for issue in imports.status().issues() {
                budget.push(&mut issues, issue)?;
            }
            issues
        };
        let relocation_issues = {
            let mut issues = Vec::new();
            for &issue in classes.relocation_issues() {
                budget.push(&mut issues, issue)?;
            }
            issues
        };
        let image_id = image.id();
        let state = IndexState {
            export_state: exports.status().state(),
            export_issues,
            import_state: imports.status().state(),
            import_issues,
            class_source: classes.source(),
            relocation_state: classes.relocation_state(),
            relocation_issues,
            published_methods: class_state.published_methods,
            export_targets,
            published_targets: class_state.published_targets,
            vmt_targets: class_state.vmt_targets,
            vmt_without_end: class_state.vmt_without_end,
            scan,
        };
        Ok(Self {
            image_id,
            starts,
            callers,
            exports: functions,
            routines,
            state,
            candidates,
        })
    }

    pub fn image_id(&self) -> ImageId {
        self.image_id
    }

    /// All starts, ordered by address and with one record per address.
    pub fn starts(&self) -> &[FunctionStart] {
        &self.starts
    }

    /// How many starts need no caller.
    pub(crate) fn bounded_len(&self) -> usize {
        self.starts.len() - self.callers.len()
    }

    /// How many of the positions before `end` hold a start that needs none.
    pub(crate) fn bounded_rank(&self, end: usize) -> usize {
        end - callers_before(&self.callers, end)
    }

    /// The positions before `end` of the starts that need no caller, nearest
    /// first. Each one costs one search at most, however long a run of the
    /// others it passes.
    pub(crate) fn bounded_before(&self, end: usize) -> impl Iterator<Item = usize> + '_ {
        bounded_before(&self.callers, end)
    }

    /// The first position at or after `from` of a start that needs no caller.
    pub(crate) fn bounded_from(&self, from: usize) -> Option<usize> {
        bounded_from(&self.callers, from).filter(|&position| position < self.starts.len())
    }

    /// Alias for `starts`, matching the Python `function_starts` name.
    pub fn function_starts(&self) -> &[FunctionStart] {
        &self.starts
    }

    pub fn starts_with_evidence(&self, evidence: u8) -> impl Iterator<Item = &FunctionStart> + '_ {
        self.starts
            .iter()
            .filter(move |start| start.evidence.contains(evidence))
    }

    /// Exported functions, ordered by address and then name. Aliases keep
    /// separate records with the same address.
    pub fn exports(&self) -> &[ExportFunction<'a>] {
        &self.exports
    }

    /// The RTL routine that the export names at `va` give, the first in the
    /// order of `exports`. The names are not read here, so the cost does not
    /// depend on how many the address has.
    pub(crate) fn routine_at(&self, va: Va) -> Option<Routine> {
        routine_names::find(&self.routines, va)
    }

    pub fn state(&self) -> &IndexState {
        &self.state
    }

    pub fn candidates(&self) -> CandidateCounts {
        self.candidates
    }

    pub fn start(&self, va: Va) -> Option<&FunctionStart> {
        self.starts
            .binary_search_by_key(&va.0, |start| start.va.0)
            .ok()
            .map(|index| &self.starts[index])
    }

    pub fn contains(&self, va: Va) -> bool {
        self.start(va).is_some()
    }

    /// Nearest start at or before `va`. This binary search is not charged by
    /// the index. Consumers that perform repeated queries must charge their own
    /// work before calling it.
    pub fn previous_start(&self, va: Va) -> Option<&FunctionStart> {
        let index = self.starts.partition_point(|start| start.va.0 <= va.0);
        self.starts.get(index.checked_sub(1)?)
    }

    /// Nearest start strictly after `va`. This binary search is not charged by
    /// the index. Consumers that perform repeated queries must charge their own
    /// work before calling it.
    pub fn next_start(&self, va: Va) -> Option<&FunctionStart> {
        let index = self.starts.partition_point(|start| start.va.0 <= va.0);
        self.starts.get(index)
    }

    /// Starts backed by export or published-method metadata. Iteration is
    /// linear and must be charged by the consumer when it repeats over a large
    /// index.
    pub fn metadata_starts(&self) -> impl Iterator<Item = &FunctionStart> + '_ {
        self.starts_with_evidence(StartEvidence::EXPORT | StartEvidence::PUBLISHED_METHOD)
    }

    /// Starts that came from a VMT slot, a raw call or a prologue scan.
    pub fn candidate_starts(&self) -> impl Iterator<Item = &FunctionStart> + '_ {
        self.starts_with_evidence(
            StartEvidence::VMT_SLOT
                | StartEvidence::DIRECT_CALL
                | StartEvidence::PROLOGUE
                | StartEvidence::EXPORT_UNKNOWN,
        )
    }
}

fn validation_error(error: DecodeError) -> Error {
    match error {
        DecodeError::UnsupportedImage { .. } => Error::Malformed("code index requires PE32 I386"),
        DecodeError::AddressSpace => Error::Malformed("code index address space"),
        DecodeError::Budget(error) => error,
        _ => Error::Malformed("code index image"),
    }
}

fn collect_exports<'a>(
    image: &PeView<'a>,
    exports: &ExportTable<'a>,
    imports: &ImportTable<'_>,
    budget: &mut Budget,
    starts: &mut StartSet,
    exported: &mut Exported<'a>,
    targets: &mut TargetCounts,
) -> Result<()> {
    for name in exports.names() {
        let bytes = name.name;
        budget.work(classify_work(bytes))?;
        if bytes.is_empty() {
            continue;
        }
        let kind = classify_export_name(bytes);
        // the search of the ordinal among the slots without an address
        budget.work(exports.ordinal_work())?;
        let Some(ExportTarget::Address(rva)) = exports.by_ordinal(name.ordinal) else {
            continue;
        };
        let Some(va) = image.rva_to_va(rva) else {
            continue;
        };
        budget.push(
            &mut exported.functions,
            ExportFunction {
                va,
                ordinal: name.ordinal,
                name: bytes,
                kind,
            },
        )?;
        if let Some(routine) = charged_routine_by_name(bytes, budget)? {
            budget.push(&mut exported.routines, (va, bytes, routine))?;
        }
        if kind == ExportKind::Data {
            continue;
        }
        let target = method_target(image, imports, va, budget)?;
        targets.add(target);
        if target != MethodTarget::Code {
            continue;
        }
        let evidence = if kind == ExportKind::Function {
            StartEvidence::EXPORT
        } else {
            StartEvidence::EXPORT_UNKNOWN
        };
        starts.insert(budget, va, evidence)?;
    }
    Ok(())
}

#[derive(Default)]
struct ClassAccumulators {
    published_methods: StateCounts,
    published_targets: TargetCounts,
    vmt_targets: TargetCounts,
    vmt_without_end: u64,
}

fn collect_classes(
    image: &PeView<'_>,
    classes: &ClassIndex,
    imports: &ImportTable<'_>,
    budget: &mut Budget,
    starts: &mut StartSet,
    state: &mut ClassAccumulators,
) -> Result<()> {
    for class in classes.classes() {
        let methods = classes.published_methods(image, class.vmt, budget)?;
        state.published_methods.add(methods.status.state());
        for method in methods.methods {
            let target = method_target(image, imports, method.code, budget)?;
            state.published_targets.add(target);
            if target != MethodTarget::Code {
                continue;
            }
            budget.work(method.name.len() as u64)?;
            starts.insert(budget, method.code, StartEvidence::PUBLISHED_METHOD)?;
        }
        let first = i64::from(classes.parent_offset()) + 4;
        let consider = |budget: &mut Budget,
                        offset: i32,
                        starts: &mut StartSet,
                        state: &mut ClassAccumulators|
         -> Result<()> {
            if let Some(target) = classes.virtual_slot(image, class.vmt, offset, budget)? {
                let kind = method_target(image, imports, target, budget)?;
                state.vmt_targets.add(kind);
                if kind == MethodTarget::Code {
                    starts.insert(budget, target, StartEvidence::VMT_SLOT)?;
                }
            }
            Ok(())
        };

        // Negative TObject slots are valid even when the class has no known end.
        let mut offset = first;
        while offset <= -4 {
            let Ok(offset_i32) = i32::try_from(offset) else {
                break;
            };
            budget.work(16)?;
            consider(budget, offset_i32, starts, state)?;
            offset += 4;
        }

        let Some(end) = classes.vmt_end(class.vmt) else {
            state.vmt_without_end += 1;
            continue;
        };
        if end.0 <= class.vmt.0 {
            continue;
        }
        let Some(vmt_rva) = image.va_to_rva(class.vmt) else {
            continue;
        };
        let backed_end = match image.region(vmt_rva) {
            Some(crate::AddressRegion::File { available, .. }) if available > 0 => {
                class.vmt.0.saturating_add(u64::from(available))
            }
            _ => continue,
        };
        let end = end.0.min(backed_end);
        if end <= class.vmt.0 {
            continue;
        }
        let bytes = end - class.vmt.0;
        let Some(last) = i64::try_from(bytes).ok() else {
            continue;
        };
        let count = last / 4;
        budget.work(count.saturating_mul(16) as u64)?;
        let mut offset = 0;
        while offset + 4 <= last {
            let Ok(offset_i32) = i32::try_from(offset) else {
                break;
            };
            consider(budget, offset_i32, starts, state)?;
            offset += 4;
        }
    }
    Ok(())
}

fn scan_executable(
    image: &PeView<'_>,
    imports: &ImportTable<'_>,
    budget: &mut Budget,
    starts: &mut StartSet,
    candidates: &mut CandidateCounts,
    scan: &mut ScanCounts,
) -> Result<()> {
    for section in image.sections() {
        if !section.executable {
            continue;
        }
        let body = section.content_size().min(section.raw_size);
        if body == 0 {
            continue;
        }
        let length = body.min(section.available_mapped_bytes());
        if length < body {
            scan.truncated_sections += 1;
        }
        if length == 0 {
            continue;
        }
        let chunk = match image.read(section.rva, length, budget) {
            Ok(chunk) => chunk,
            Err(Error::Malformed(_)) => {
                scan.unreadable_sections += 1;
                continue;
            }
            Err(error) => return Err(error),
        };
        scan.sections += 1;
        scan.bytes += u64::from(length);
        let base = image
            .rva_to_va(section.rva)
            .ok_or(Error::Overflow("code section address"))?;

        budget.work(u64::from(length).saturating_mul(2))?;
        for position in memchr3_iter(CALL_OPCODE, JMP32_OPCODE, JMP8_OPCODE, chunk) {
            let opcode = chunk[position];
            let target = if opcode == JMP8_OPCODE {
                chunk.get(position + 1).map(|&relative| {
                    let next = base.0 + position as u64 + 2;
                    let target = next.wrapping_add_signed(i64::from(i8::from_le_bytes([relative])));
                    Va(target & u64::from(u32::MAX))
                })
            } else {
                // `calls` finds its direct sites with the same loop (`sites`).
                rel32_branches(chunk, base, 1, std::iter::once(position))
                    .next()
                    .map(|(_, target)| target)
            };
            let Some(target) = target else {
                continue;
            };
            if opcode == CALL_OPCODE {
                candidates.direct_calls += 1;
                consider_candidate(
                    image,
                    imports,
                    budget,
                    starts,
                    candidates,
                    target,
                    StartEvidence::DIRECT_CALL,
                )?;
            } else {
                consider_jump(
                    image, imports, budget, starts, candidates, base, chunk, target,
                )?;
            }
        }

        for position in memchr_iter(PROLOGUE[0], chunk) {
            if position + PROLOGUE.len() > chunk.len()
                || chunk[position..position + PROLOGUE.len()] != PROLOGUE
            {
                continue;
            }
            candidates.prologues += 1;
            let target = Va(base.0 + position as u64);
            consider_candidate(
                image,
                imports,
                budget,
                starts,
                candidates,
                target,
                StartEvidence::PROLOGUE,
            )?;
        }
    }
    Ok(())
}

fn consider_candidate(
    image: &PeView<'_>,
    imports: &ImportTable<'_>,
    budget: &mut Budget,
    starts: &mut StartSet,
    candidates: &mut CandidateCounts,
    va: Va,
    evidence: u8,
) -> Result<()> {
    match method_target(image, imports, va, budget)? {
        MethodTarget::Code => {}
        MethodTarget::OutsideCode => {
            candidates.outside_code += 1;
            return Ok(());
        }
        MethodTarget::UnbackedCode => {
            candidates.unbacked_code += 1;
            return Ok(());
        }
        MethodTarget::ImportSlot => {
            candidates.import_slot += 1;
            return Ok(());
        }
    }
    match boundary_reason(image, va, budget)? {
        reason @ (BoundaryReason::Ok | BoundaryReason::SectionStart) => {
            candidates.accepted += 1;
            let mut evidence = evidence;
            if reason == BoundaryReason::SectionStart {
                candidates.section_start += 1;
                evidence |= StartEvidence::SECTION_START;
            }
            starts.insert(budget, va, evidence)?;
        }
        BoundaryReason::Unaligned => candidates.unaligned += 1,
        BoundaryReason::NoFileByte => candidates.no_file_byte += 1,
        BoundaryReason::NoRoomBefore => candidates.no_room_before += 1,
        BoundaryReason::CrossRegion => candidates.cross_region += 1,
        BoundaryReason::NoPattern => {
            if evidence == StartEvidence::DIRECT_CALL
                && opens_with_prologue(image, va, budget)?
                && accept_without_boundary(budget, starts, candidates, va, evidence)?
            {
                return Ok(());
            }
            candidates.no_boundary += 1;
        }
    }
    Ok(())
}

/// Takes the prologue at `va`, which no boundary pattern precedes, as a start
/// that a call or a jump names. A start that an export or a class gave keeps
/// its evidence, and the answer is then `false`.
fn accept_without_boundary(
    budget: &mut Budget,
    starts: &mut StartSet,
    candidates: &mut CandidateCounts,
    va: Va,
    evidence: u8,
) -> Result<bool> {
    if starts
        .get(budget, va)?
        .is_some_and(|known| !known.contains(StartEvidence::BRANCH_WITHOUT_BOUNDARY))
    {
        return Ok(false);
    }
    candidates.accepted += 1;
    let evidence = evidence | StartEvidence::PROLOGUE | StartEvidence::BRANCH_WITHOUT_BOUNDARY;
    starts.insert(budget, va, evidence)?;
    Ok(true)
}

/// A direct jump names a start only where nothing else would, at a prologue
/// without the boundary pattern. Other targets of jumps are mostly inside
/// the function that jumps.
#[allow(clippy::too_many_arguments)]
fn consider_jump(
    image: &PeView<'_>,
    imports: &ImportTable<'_>,
    budget: &mut Budget,
    starts: &mut StartSet,
    candidates: &mut CandidateCounts,
    base: Va,
    chunk: &[u8],
    target: Va,
) -> Result<()> {
    if !target.0.is_multiple_of(4) {
        return Ok(());
    }
    // A target in the section that is being scanned needs no read.
    let here = target
        .0
        .checked_sub(base.0)
        .and_then(|offset| usize::try_from(offset).ok())
        .and_then(|offset| chunk.get(offset..offset.checked_add(PROLOGUE.len())?));
    let prologue = match here {
        Some(bytes) => bytes == PROLOGUE,
        None => opens_with_prologue(image, target, budget)?,
    };
    if prologue
        && matches!(
            method_target(image, imports, target, budget)?,
            MethodTarget::Code
        )
        && boundary_reason(image, target, budget)? == BoundaryReason::NoPattern
    {
        accept_without_boundary(budget, starts, candidates, target, 0)?;
    }
    Ok(())
}

/// Whether the bytes at `va` are `push ebp; mov ebp, esp`, all in one region.
fn opens_with_prologue(image: &PeView<'_>, va: Va, budget: &mut Budget) -> Result<bool> {
    let Some(rva) = image.va_to_rva(va) else {
        return Ok(false);
    };
    match image.read(rva, PROLOGUE.len() as u32, budget) {
        Ok(bytes) => Ok(bytes == PROLOGUE),
        Err(Error::Malformed(_)) => Ok(false),
        Err(error) => Err(error),
    }
}

struct StartSet {
    entries: HashMap<u64, StartEvidence>,
}

impl StartSet {
    fn new() -> Self {
        Self {
            entries: HashMap::new(),
        }
    }

    fn get(&self, budget: &mut Budget, va: Va) -> Result<Option<StartEvidence>> {
        budget.work(1)?;
        Ok(self.entries.get(&va.0).copied())
    }

    fn insert(&mut self, budget: &mut Budget, va: Va, evidence: u8) -> Result<()> {
        budget.work(1)?;
        if let Some(current) = self.entries.get_mut(&va.0) {
            current.insert(evidence);
            return Ok(());
        }
        if self.entries.len() == self.entries.capacity() {
            // Rehashing moves every resident entry.
            budget.work(self.entries.len() as u64)?;
            let next = self.entries.capacity().saturating_mul(2).max(32);
            budget.reserve(table_bytes::<(u64, StartEvidence)>(next))?;
            self.entries
                .try_reserve(next - self.entries.len())
                .map_err(|_| Error::Allocation)?;
        }
        self.entries.insert(va.0, StartEvidence(evidence));
        Ok(())
    }

    fn into_sorted(self, budget: &mut Budget) -> Result<Vec<FunctionStart>> {
        let mut starts = Vec::new();
        budget.allocate(&mut starts, self.entries.len())?;
        budget.work(self.entries.len() as u64)?;
        for (va, evidence) in self.entries {
            starts.push(FunctionStart {
                va: Va(va),
                evidence,
                boundary: false,
            });
        }
        // The map yields its entries in an order that changes between processes,
        // and so does the number of comparisons of the sort. Its worst case is
        // charged up front, so the work depends only on the number of starts.
        budget.work(sort_bound(starts.len())?)?;
        budgeted_sort(
            &mut starts,
            budget,
            |_, _| 0,
            |a, b| {
                crate::look();
                a.va.0.cmp(&b.va.0)
            },
        )?;
        Ok(starts)
    }
}

/// Upper bound of the comparisons [`budgeted_sort`] makes on `entries` items. A
/// sift makes at most two per level it goes through. Building the heap goes
/// through at most `entries - entries.count_ones()` levels, the sum of the
/// heights of its nodes, and each extraction from a heap of `end` items through
/// at most `floor(log2 end)`, which adds up to
/// `entries * k - 2^(k + 1) + 2` levels for `k = floor(log2 entries)`.
pub(crate) fn sort_bound(entries: usize) -> Result<u64> {
    if entries < 2 {
        return Ok(0);
    }
    let count = entries as u64;
    let k = count.ilog2();
    // The product holds `2^(k + 1) - 2`, since `count` is at least `2^k`.
    let extractions = count
        .checked_mul(u64::from(k))
        .map(|product| product - ((2u64 << k) - 2))
        .ok_or(Error::Limit("work"))?;
    (count - u64::from(count.count_ones()))
        .checked_add(extractions)
        .and_then(|levels| levels.checked_mul(2))
        .ok_or(Error::Limit("work"))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum BoundaryReason {
    Ok,
    Unaligned,
    NoFileByte,
    NoRoomBefore,
    CrossRegion,
    SectionStart,
    NoPattern,
}

fn is_section_start(image: &PeView<'_>, va: Va) -> bool {
    let Some(rva) = image.va_to_rva(va) else {
        return false;
    };
    image
        .section_at(rva)
        .is_some_and(|section| section.executable && section.rva == rva)
}

/// The boundary heuristic shared by call and prologue scans.
///
/// An address that passes is aligned to four bytes and follows a return,
/// short jump, padding or epilogue pattern in the same mapped region. It is
/// not proof of a function or of a valid instruction start. The three bytes
/// before the address are read through `PeView`, including the region check.
pub fn boundary(image: &PeView<'_>, va: Va, budget: &mut Budget) -> Result<bool> {
    Ok(matches!(
        boundary_reason(image, va, budget)?,
        BoundaryReason::Ok | BoundaryReason::SectionStart
    ))
}

fn boundary_reason(image: &PeView<'_>, va: Va, budget: &mut Budget) -> Result<BoundaryReason> {
    budget.work(1)?;
    if !va.0.is_multiple_of(4) {
        return Ok(BoundaryReason::Unaligned);
    }
    let Some(rva) = image.va_to_rva(va) else {
        return Ok(BoundaryReason::NoFileByte);
    };
    match image.region(rva) {
        Some(crate::AddressRegion::File { available, .. }) if available > 0 => {}
        _ => return Ok(BoundaryReason::NoFileByte),
    }
    if let Some(section) = image.section_at(rva)
        && section.executable
        && rva == section.rva
    {
        return Ok(BoundaryReason::SectionStart);
    }
    if rva.0 < 3 {
        return Ok(BoundaryReason::NoRoomBefore);
    }
    let previous_rva = Rva(rva.0 - 3);
    let same_region = match (image.section_at(rva), image.section_at(previous_rva)) {
        (Some(current), Some(previous)) => current.rva == previous.rva,
        (None, None) => rva.0 < image.headers_size(),
        _ => false,
    };
    if !same_region {
        return Ok(BoundaryReason::CrossRegion);
    }
    let before = match image.read(previous_rva, 3, budget) {
        Ok(before) => before,
        Err(Error::Malformed(_)) => return Ok(BoundaryReason::NoRoomBefore),
        Err(error) => return Err(error),
    };
    let ok = matches!(before[2], 0xc3 | 0x90 | 0xcc | 0x00)
        || before[1..3] == [0x8b, 0xc0]
        || before == [0x8d, 0x40, 0x00]
        || before[0] == 0xc2
        || before[1] == 0xeb;
    Ok(if ok {
        BoundaryReason::Ok
    } else {
        BoundaryReason::NoPattern
    })
}

/// The first index in `low..high` of which `holds` is false, when it is true of
/// all the ones before.
fn partition(mut low: usize, mut high: usize, holds: impl Fn(usize) -> bool) -> usize {
    while low < high {
        let middle = low + (high - low) / 2;
        crate::look();
        if holds(middle) {
            low = middle + 1;
        } else {
            high = middle;
        }
    }
    low
}

/// How many of the ascending `callers` lie before the position `end`.
fn callers_before(callers: &[u32], end: usize) -> usize {
    partition(0, callers.len(), |at| (callers[at] as usize) < end)
}

/// The positions before `end` that are not in the ascending `callers`, nearest
/// first. Along a run of consecutive positions, position minus index stays the
/// same, so one search finds where a run starts.
fn bounded_before(callers: &[u32], end: usize) -> impl Iterator<Item = usize> + '_ {
    let mut next = end;
    // How many callers lie before `next`.
    let mut before = callers_before(callers, end);
    std::iter::from_fn(move || {
        let mut position = next.checked_sub(1)?;
        if before > 0 && callers[before - 1] as usize == position {
            let last = before - 1;
            let run = position - last;
            before = partition(0, last, |at| (callers[at] as usize) - at < run);
            let Some(passed) = (callers[before] as usize).checked_sub(1) else {
                next = 0;
                return None;
            };
            position = passed;
        }
        next = position;
        Some(position)
    })
}

/// The first position at or after `from` that is not in the ascending
/// `callers`.
fn bounded_from(callers: &[u32], from: usize) -> Option<usize> {
    let at = callers_before(callers, from);
    if callers
        .get(at)
        .is_none_or(|&position| position as usize != from)
    {
        return Some(from);
    }
    let run = from - at;
    let after = partition(at, callers.len(), |other| {
        (callers[other] as usize) - other <= run
    });
    (callers[after - 1] as usize).checked_add(1)
}

#[cfg(test)]
#[allow(clippy::duplicate_mod)]
#[path = "../tests/support/locate_images.rs"]
mod locate_images;

#[cfg(test)]
mod tests {
    use super::locate_images::{self, Pe, TEXT_RVA};
    use super::*;
    use crate::Limits;
    use crate::strings::export_names_by_rva;

    fn looked() -> u64 {
        crate::LOOKED.with(std::cell::Cell::get)
    }

    fn forget_looks() {
        crate::LOOKED.with(|looked| looked.set(0));
    }

    /// The sites of each block are put in order by themselves, in the room that
    /// was paid for one block.
    #[test]
    fn two_blocks_of_sites_take_the_comparisons_of_each() {
        const PAIRS: u32 = 60;
        let block = crate::sites::SCAN_BLOCK as u32;
        let mut pe = Pe::new();
        for start in [TEXT_RVA, TEXT_RVA + block] {
            for at in 0..PAIRS {
                // jz near and call, both to the next pair.
                let code = [0x0f, 0x84, 10, 0, 0, 0, 0xe8, 5, 0, 0, 0];
                pe.code(start + 16 * at, &code);
            }
        }
        let data = pe.build();
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut scan = |blocks: u32| {
            let sites = (0..blocks).flat_map(|at| (0..PAIRS).map(move |pair| (at, pair)));
            let targets: Vec<_> = sites
                .map(|(at, pair)| TEXT_RVA + at * block + 16 * pair + 16)
                .map(|rva| Va(locate_images::BASE + u64::from(rva)))
                .collect();
            forget_looks();
            let scan = crate::sites::scan_direct_sites(&view, &targets, &mut budget).unwrap();
            (scan.sites.len(), looked())
        };
        let [none, one, both] = [0, 1, 2].map(&mut scan);
        assert_eq!([none.0, one.0], [0, 2 * PAIRS as usize]);
        assert_eq!(both.0, 2 * one.0);
        assert!(one.1 - none.1 >= one.0 as u64);
        assert_eq!(both.1 - one.1, one.1 - none.1);
    }

    /// An image with `names` export names, the first `forwarders` of them of
    /// forwarders and the rest of data in code, which no other search of the
    /// image is made for.
    fn image_with_forwarders(names: u32, forwarders: u32) -> Vec<u8> {
        // the end of the data section, inside the export directory once it is
        // stretched to there
        let text = locate_images::DATA_RVA + locate_images::DATA_RAW as u32 - 4;
        let mut pe = Pe::new();
        pe.code(TEXT_RVA, &[0xc3]);
        for at in 0..names {
            let target = if at < forwarders { text } else { TEXT_RVA };
            pe.export(&format!("@Unit@_data{at:03}"), target);
        }
        let mut data = pe.build();
        let size = text + 4 - locate_images::EXPORT_RVA;
        locate_images::put32(&mut data, locate_images::OPTIONAL + 100, size);
        let at = locate_images::HEADERS
            + locate_images::TEXT_RAW
            + (text - locate_images::DATA_RVA) as usize;
        data[at..at + 4].copy_from_slice(b"A.b\0");
        data
    }

    /// Both walks of the export names that search an ordinal, the index and
    /// the list by address, pay for each name the search among the slots
    /// without an address before they search any.
    #[test]
    fn each_search_of_an_ordinal_is_paid_before_it_runs() {
        const NAMES: u32 = 64;
        for forwarders in [0, 1, 40] {
            let data = image_with_forwarders(NAMES, forwarders);
            let mut parse = Budget::default();
            let image = PeView::parse(&data, &mut parse).unwrap();
            let exports = ExportTable::parse(&image, &mut parse).unwrap();
            let imports = ImportTable::parse(&image, &mut parse).unwrap();
            assert_eq!(exports.names().len(), NAMES as usize);
            let search = match forwarders {
                0 => 0,
                count => crate::cfg::search_work(count as usize),
            };
            assert_eq!(exports.ordinal_work(), search);
            let read: u64 = exports
                .names()
                .iter()
                .map(|name| classify_work(name.name))
                .sum();
            let collect = |budget: &mut Budget| {
                forget_looks();
                collect_exports(
                    &image,
                    &exports,
                    &imports,
                    budget,
                    &mut StartSet::new(),
                    &mut Exported::default(),
                    &mut TargetCounts::default(),
                )
            };
            let mut budget = Budget::default();
            collect(&mut budget).unwrap();
            assert_eq!(budget.used().work, read + u64::from(NAMES) * search);
            assert!(looked() <= u64::from(NAMES) * search, "{}", looked());
            assert_eq!(looked() == 0, forwarders == 0);

            let listed = (NAMES - forwarders) as usize;
            let mut sorting = Budget::default();
            sorting.sort(listed).unwrap();
            let mut budget = Budget::default();
            forget_looks();
            let names = export_names_by_rva(&exports, &mut budget).unwrap();
            assert_eq!(names.len(), listed);
            let walk = u64::from(NAMES) * (1 + search);
            assert_eq!(budget.used().work, walk + sorting.used().work);
            // The names are in order, which takes one comparison for each pair.
            let searched = looked() - (listed as u64 - 1);
            assert!(searched <= u64::from(NAMES) * search, "{searched}");
            assert_eq!(searched == 0, forwarders == 0);

            if forwarders == 0 {
                continue;
            }
            // one unit short of what comes before the first search, none runs
            let first = classify_work(exports.names()[0].name);
            let mut short = Budget::new(Limits {
                work: first + search - 1,
                ..Limits::default()
            });
            assert!(collect(&mut short).is_err());
            assert_eq!(looked(), 0);
            let mut short = Budget::new(Limits {
                work: walk - 1,
                ..Limits::default()
            });
            forget_looks();
            assert!(export_names_by_rva(&exports, &mut short).is_err());
            assert_eq!(looked(), 0);
        }
    }

    /// A name with the prefix of the RTL routines is read for its routine
    /// whatever its kind, and paid for it. A data name can carry the prefix.
    #[test]
    fn a_data_name_with_the_routine_prefix_is_paid_before_it_is_read() {
        let collected = |name: &str| {
            let mut pe = Pe::new();
            pe.code(TEXT_RVA, &[0xc3]);
            pe.export(name, TEXT_RVA);
            let data = pe.build();
            let mut parse = Budget::default();
            let image = PeView::parse(&data, &mut parse).unwrap();
            let exports = ExportTable::parse(&image, &mut parse).unwrap();
            let imports = ImportTable::parse(&image, &mut parse).unwrap();
            let mut budget = Budget::default();
            let mut exported = Exported::default();
            forget_looks();
            collect_exports(
                &image,
                &exports,
                &imports,
                &mut budget,
                &mut StartSet::new(),
                &mut exported,
                &mut TargetCounts::default(),
            )
            .unwrap();
            assert_eq!(exported.functions[0].kind, ExportKind::Data);
            (budget.used().work, looked())
        };
        // names of one length, which differ only in having the prefix
        let (prefixed, read) = collected("@System@@RaiseExcept@");
        let (other, unread) = collected("@Systex@@RaiseExcept@");
        // the bytes after the prefix and the eight routines compared with them
        assert_eq!(prefixed - other, "RaiseExcept@".len() as u64 + 8);
        assert_eq!(unread, 0);
        assert!(read <= "RaiseExcept@".len() as u64, "{read}");
    }

    /// The bound of the sort of the starts is paid before the sort compares
    /// any of them.
    #[test]
    fn the_sort_of_the_starts_is_paid_before_it_compares() {
        const STARTS: u32 = 100;
        let bound = sort_bound(STARTS as usize).unwrap();
        let sorted = |work: u64| {
            let mut setup = Budget::default();
            let mut starts = StartSet::new();
            for index in 0..STARTS {
                starts
                    .insert(
                        &mut setup,
                        Va(u64::from(index) * 16),
                        StartEvidence::PROLOGUE,
                    )
                    .unwrap();
            }
            let mut budget = Budget::new(Limits {
                work,
                ..Limits::default()
            });
            forget_looks();
            (starts.into_sorted(&mut budget).is_ok(), looked())
        };
        // one unit per start copied, then the bound of the sort
        let whole = u64::from(STARTS) + bound;
        assert_eq!(sorted(whole - 1), (false, 0));
        let (done, compared) = sorted(whole);
        assert!(done);
        assert!(compared > 0 && compared <= bound, "{compared}");
    }

    #[test]
    fn evidence_flags_are_composable() {
        let mut evidence = StartEvidence(StartEvidence::EXPORT);
        evidence.insert(StartEvidence::DIRECT_CALL);
        assert!(evidence.is_metadata());
        assert!(evidence.is_candidate());
        assert!(evidence.contains(StartEvidence::EXPORT));
        assert!(evidence.contains(StartEvidence::DIRECT_CALL));
        assert_eq!(
            evidence,
            StartEvidence(StartEvidence::EXPORT).union(StartEvidence(StartEvidence::DIRECT_CALL))
        );
    }

    #[test]
    fn the_sort_bound_covers_every_order() {
        let mut seed = 0x2545_f491_4f6c_dd1du64;
        let mut next = move || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        for length in (0..130).chain([255, 256, 257, 1023, 1024, 4096]) {
            let ascending: Vec<u64> = (0..length as u64).collect();
            let descending: Vec<u64> = ascending.iter().rev().copied().collect();
            let mut orders = vec![ascending.clone(), descending];
            for _ in 0..64 {
                let mut shuffled = ascending.clone();
                for i in (1..shuffled.len()).rev() {
                    shuffled.swap(i, (next() % (i as u64 + 1)) as usize);
                }
                orders.push(shuffled);
            }
            for mut order in orders {
                let mut budget = Budget::default();
                let mut compared = 0u64;
                budgeted_sort(
                    &mut order,
                    &mut budget,
                    |_, _| 0,
                    |a, b| {
                        compared += 1;
                        a.cmp(b)
                    },
                )
                .unwrap();
                assert_eq!(order, ascending);
                assert!(
                    compared <= sort_bound(length).unwrap(),
                    "{length} {compared}"
                );
            }
        }
    }

    #[test]
    fn sorting_the_starts_charges_their_copy_and_the_bound_of_the_sort() {
        let mut budget = Budget::default();
        let mut starts = StartSet::new();
        for index in 0..100 {
            starts
                .insert(&mut budget, Va(index * 16), StartEvidence::PROLOGUE)
                .unwrap();
        }
        let before = budget.used().work;
        assert_eq!(starts.into_sorted(&mut budget).unwrap().len(), 100);
        // One unit per start copied and two comparisons per level of the sort,
        // 97 levels to build the heap of 100 starts and 474 to extract them.
        assert_eq!(budget.used().work - before, 100 + 2 * (97 + 474));
    }

    #[test]
    fn the_table_of_the_starts_is_charged_before_it_grows() {
        let mut budget = Budget::default();
        let mut starts = StartSet::new();
        crate::test_alloc::start_following_budget();
        for index in 0..crate::hash_bytes::TESTED_ENTRIES as u64 {
            starts
                .insert(&mut budget, Va(index * 16), StartEvidence::PROLOGUE)
                .unwrap();
        }
        let report = crate::test_alloc::stop();
        assert!(report.worst_excess <= 0, "{report:?}");
        assert_eq!(starts.entries.len(), crate::hash_bytes::TESTED_ENTRIES);
    }

    #[test]
    fn state_counts_cover_every_table_state() {
        let mut counts = StateCounts::default();
        for state in [
            TableState::Absent,
            TableState::Complete,
            TableState::Partial,
            TableState::Invalid,
        ] {
            counts.add(state);
        }
        assert_eq!(
            counts,
            StateCounts {
                absent: 1,
                complete: 1,
                partial: 1,
                invalid: 1,
            }
        );
    }

    /// Walking over the positions of the starts that need no caller, which the
    /// index keeps as those left by the ones that do, answers as reading them
    /// one by one.
    #[test]
    fn the_bounded_positions_are_those_that_no_caller_takes() {
        let mut state = 0x6270_6c2d_u64;
        let mut random = |below: u64| {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            (state >> 33) % below
        };
        for _ in 0..40 {
            let (mut callers, mut len) = (Vec::new(), 0u32);
            for _ in 0..12 {
                len += [0, 1, 1, 3, 9][random(5) as usize];
                let run = [0, 1, 4, 5, 4096][random(5) as usize];
                callers.extend(len..len + run);
                len += run;
            }
            let len = len as usize;
            let needs_none = |position: &usize| callers.binary_search(&(*position as u32)).is_err();
            let mut ends: Vec<usize> = (0..64).map(|_| random(len as u64 + 1) as usize).collect();
            ends.extend([0, 1.min(len), len]);
            for &at in callers.iter().step_by(511) {
                ends.extend([at as usize, at as usize + 1]);
            }
            for end in ends {
                let walked: Vec<usize> = bounded_before(&callers, end).take(6).collect();
                let read: Vec<usize> = (0..end).rev().filter(needs_none).take(6).collect();
                assert_eq!(walked, read, "{end}");
                let next = bounded_from(&callers, end).filter(|&position| position < len);
                assert_eq!(next, (end..len).find(needs_none), "{end}");
                assert_eq!(
                    end - callers_before(&callers, end),
                    (0..end).filter(needs_none).count(),
                    "{end}"
                );
            }
            // A walk that reached the start of the positions stays there.
            let mut walk = bounded_before(&callers, len);
            while walk.next().is_some() {}
            assert_eq!(walk.next(), None);
        }
    }

    /// A long run of starts that need their caller is passed by one search.
    #[test]
    fn a_run_of_starts_that_need_their_caller_is_not_walked() {
        for run in [5u32, 4096] {
            // Five positions that need none, each before a run.
            let callers: Vec<u32> = (0..5)
                .flat_map(|group| {
                    let first = group * (run + 1) + 1;
                    first..first + run
                })
                .collect();
            let end = 5 * (run as usize + 1);
            let before = crate::LOOKED.get();
            let walked: Vec<usize> = bounded_before(&callers, end).take(5).collect();
            let looks = crate::LOOKED.get() - before;
            let expected: Vec<usize> = (0..5)
                .rev()
                .map(|group| group * (run as usize + 1))
                .collect();
            assert_eq!(walked, expected);
            // One search for the end and one for each run.
            let searches = 6 * u64::from(callers.len().ilog2() + 1);
            assert!(looks <= searches, "{run}: {looks} looks");
        }
    }
}
