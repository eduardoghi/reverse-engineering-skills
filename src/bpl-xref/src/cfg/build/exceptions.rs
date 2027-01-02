//! Delphi exception frames.
//!
//! A frame opens with `push ebp; push H; push dword fs:[r]; mov fs:[r], esp`.
//! `H` is a stub that jumps to an RTL handler, and the identity of that
//! handler gives the kind of frame. Frames are recognized from the kept
//! instruction set of a recovery round and recomputed from scratch in every
//! round. Handler bodies become structural successors of the opening, and the
//! normal continuation of a finally body becomes a successor of its terminal.

use std::hash::{Hash, Hasher};

use super::rounds::{KeptScan, Resolution, StructureState};
use super::rtl::{self, Evidence, Mark, Routine};
use super::tables::{RelocationIndex, intersects_kept};
use super::*;
use crate::AddressRegion;

/// Byte form of an opening that starts at a `push ebp`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Opening {
    /// `H`, the immediate of `push H`, as a VA.
    pub handler_va: u32,
    /// Offset of `push dword fs:[r]` and of `mov fs:[r], esp`.
    push_offset: u32,
    link_offset: u32,
    /// Length of the whole opening.
    len: u32,
}

/// The opening whose `push ebp` is at `rva`, from the image bytes. The
/// segment register base is a 32-bit register other than `esp` and `ebp`, the
/// same in both instructions, or the absolute address 0.
pub(super) fn opening(image: &PeView<'_>, rva: u32) -> Option<Opening> {
    let bytes = image.tail(Rva(rva)).ok()?;
    let [0x55, 0x68, h0, h1, h2, h3, 0x64, 0xff, push, ..] = *bytes else {
        return None;
    };
    let handler_va = u32::from_le_bytes([h0, h1, h2, h3]);
    let base = push & 7;
    if push & 0xf8 == 0x30 && !matches!(base, 4 | 5) {
        return matches!(bytes.get(9..12), Some(&[0x64, 0x89, mov]) if mov == 0x20 | base)
            .then_some(Opening {
                handler_va,
                push_offset: 6,
                link_offset: 9,
                len: 12,
            });
    }
    let absolute = [0x35, 0, 0, 0, 0, 0x64, 0x89, 0x25, 0, 0, 0, 0];
    (bytes.get(8..20) == Some(&absolute[..])).then_some(Opening {
        handler_va,
        push_offset: 6,
        link_offset: 13,
        len: 20,
    })
}

/// The handler of the frame that the `mov fs:[r], esp` at `link` opens, when the bytes before it
/// are those of an opening.
pub(crate) fn opening_handler(image: &PeView<'_>, link: u32) -> Option<u32> {
    [9, 13].into_iter().find_map(|offset| {
        let form = opening(image, link.checked_sub(offset)?)?;
        if form.link_offset != offset {
            return None;
        }
        let handler = image.va_to_rva(Va(u64::from(form.handler_va)))?;
        Some(handler.0)
    })
}

/// Whether the bytes at `stub` jump to `@HandleFinally`, as the handler of a finally frame does.
pub(crate) fn is_finally_stub(
    image: &PeView<'_>,
    index: &CodeIndex<'_>,
    imports: &ImportTable<'_>,
    stub: u32,
) -> bool {
    image
        .tail(Rva(stub))
        .ok()
        .and_then(|bytes| direct_jump(bytes, stub))
        .and_then(|target| rtl::identify(image, index, imports, target))
        .is_some_and(|(routine, _)| routine == Routine::HandleFinally)
}

/// The body of the finally frame whose handler stub is at `handler`, which jumps to
/// `@HandleFinally` and then back to the body.
pub(crate) fn finally_body(
    image: &PeView<'_>,
    index: &CodeIndex<'_>,
    imports: &ImportTable<'_>,
    handler: u32,
) -> Option<u32> {
    if !matches!(image.tail(Rva(handler)).ok()?.first(), Some(0xe9))
        || !is_finally_stub(image, index, imports, handler)
    {
        return None;
    }
    let after = handler.checked_add(5)?;
    direct_jump(image.tail(Rva(after)).ok()?, after).filter(|&body| body < handler)
}

/// One recognized frame opening in a round.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) struct FrameRecord {
    /// `push ebp` of the opening.
    pub site: u32,
    /// `mov fs:[r], esp`. Handler edges leave from it.
    pub link: u32,
    /// First instruction after the opening.
    pub link_end: u32,
    /// Why the frame has no edges.
    pub reason: Option<UnresolvedReason>,
    /// The limit behind `reason`, which does not name it.
    pub limit: Option<CfgResource>,
    pub kind: Option<FrameKind>,
    /// `FRAME_*` flags of the descriptor.
    pub flags: u8,
    /// The continuation of a finally frame is missing or ambiguous.
    pub cont_issue: bool,
    /// The frame is rejected for a data conflict of its `on` table or of its
    /// handler targets, a structural conflict.
    pub table_overlap: bool,
    pub handler: u32,
    pub body: u32,
    pub cont: u32,
    pub terminal: u32,
    pub region_end: u32,
    /// End of the `on` table bytes, 0 without a table.
    pub table_end: u32,
    /// Distinct handler targets, `targets[first..first + count]`.
    pub first: u32,
    pub count: u32,
    /// `on` entries, `entries[entry_first..entry_first + entry_count]`.
    pub entry_first: u32,
    pub entry_count: u32,
}

impl FrameRecord {
    fn new(site: u32, form: Opening) -> Self {
        Self {
            site,
            link: site + form.link_offset,
            link_end: site + form.len,
            reason: None,
            limit: None,
            kind: None,
            flags: FRAME_REGION_APPROX,
            cont_issue: false,
            table_overlap: false,
            handler: 0,
            body: 0,
            cont: 0,
            terminal: 0,
            region_end: 0,
            table_end: 0,
            first: 0,
            count: 0,
            entry_first: 0,
            entry_count: 0,
        }
    }

    fn reject(&mut self, reason: UnresolvedReason) {
        self.reason = Some(reason);
        self.count = 0;
        self.entry_count = 0;
    }

    /// The finally continuation, when it is a successor of the terminal.
    pub fn continuation(&self) -> Option<(u32, u32)> {
        (self.reason.is_none()
            && self.kind == Some(FrameKind::Finally)
            && !self.cont_issue
            && self.flags & FRAME_CONT_UNREACHED == 0
            && self.cont != 0
            && self.terminal != 0)
            .then_some((self.terminal, self.cont))
    }

    /// Points of the frame in [`FramePoints`].
    pub fn points(&self) -> usize {
        1 + usize::from(self.terminal != 0) + self.count as usize
    }

    /// The bytes of an `on` table, while the frame is active.
    pub fn table_range(&self) -> Option<(u32, u32)> {
        (self.reason.is_none() && self.table_end != 0).then_some((self.body, self.table_end))
    }
}

/// Exception frames of a round. Two sets are equal when every record (site,
/// reason, kind, descriptor, targets and entries) is equal.
#[derive(Debug, Default)]
pub(super) struct FrameSet {
    pub records: Vec<FrameRecord>,
    pub targets: Vec<u32>,
    /// `(class cell, handler)` of the `on` entries.
    pub entries: Vec<(u32, u32)>,
    /// Temporary bytes charged for the three vectors.
    bytes: u64,
}

impl PartialEq for FrameSet {
    fn eq(&self, other: &Self) -> bool {
        self.records.len() == other.records.len()
            && self
                .records
                .iter()
                .zip(&other.records)
                .all(|(left, right)| self.same(left, other, right))
    }
}

impl Eq for FrameSet {}

/// Records are compared without their offsets into the shared vectors.
fn bare(record: &FrameRecord) -> FrameRecord {
    FrameRecord {
        first: 0,
        entry_first: 0,
        ..*record
    }
}

impl FrameSet {
    pub(super) fn same(&self, left: &FrameRecord, other: &Self, right: &FrameRecord) -> bool {
        bare(left) == bare(right)
            && self.targets(left) == other.targets(right)
            && self.entries(left) == other.entries(right)
    }

    pub fn targets(&self, record: &FrameRecord) -> &[u32] {
        let first = record.first as usize;
        self.targets
            .get(first..first + record.count as usize)
            .unwrap_or(&[])
    }

    pub fn entries(&self, record: &FrameRecord) -> &[(u32, u32)] {
        let first = record.entry_first as usize;
        self.entries
            .get(first..first + record.entry_count as usize)
            .unwrap_or(&[])
    }

    pub fn record(&self, site: u32) -> Option<&FrameRecord> {
        self.records
            .binary_search_by_key(&site, |record| record.site)
            .ok()
            .map(|index| &self.records[index])
    }

    pub fn active(&self) -> impl Iterator<Item = &FrameRecord> {
        self.records.iter().filter(|record| record.reason.is_none())
    }

    pub(super) fn hash_into(&self, hasher: &mut impl Hasher) {
        for record in &self.records {
            bare(record).hash(hasher);
            self.targets(record).hash(hasher);
            self.entries(record).hash(hasher);
        }
    }

    /// Appends the records present and equal in both sets.
    fn intersect_into(&self, other: &Self, result: &mut Self) {
        for record in &self.records {
            if let Some(peer) = other.record(record.site)
                && self.same(record, other, peer)
            {
                let first = result.targets.len() as u32;
                let entry_first = result.entries.len() as u32;
                result.targets.extend_from_slice(self.targets(record));
                result.entries.extend_from_slice(self.entries(record));
                result.records.push(FrameRecord {
                    first,
                    entry_first,
                    ..*record
                });
            }
        }
    }

    /// Records, targets and `on` entries, one unit each to read or to compare.
    pub(super) fn items(&self) -> u64 {
        (self.records.len() + self.targets.len() + self.entries.len()) as u64
    }

    /// Temporary bytes charged for the set.
    pub(super) fn bytes(&self) -> u64 {
        self.bytes
    }

    fn data_bytes(&self) -> u64 {
        self.records.capacity() as u64 * size_of::<FrameRecord>() as u64
            + self.targets.capacity() as u64 * 4
            + self.entries.capacity() as u64 * 8
    }
}

/// What frame recognition reads in one round.
#[derive(Clone, Copy)]
struct Round<'r> {
    resolution: &'r Resolution,
    /// Frames of the state the resolution used.
    current: &'r FrameSet,
}

/// How a recognized finally frame continues on its normal exit.
enum Continuation {
    /// The `push CONT` after the closing is kept.
    Kept { cont: u32, closing: u32 },
    /// The closing and `push CONT` exist in the bytes before the body, but the
    /// normal path does not reach them.
    Unreached { cont: u32 },
    /// No candidate, or several with different values.
    Missing,
}

/// Index of the kept candidate at `rva`.
fn kept_at(resolution: &Resolution, rva: u32) -> Option<usize> {
    resolution
        .keys
        .binary_search(&rva)
        .ok()
        .filter(|&index| resolution.kept[index])
}

/// Index of the kept candidate at `rva` with `len` bytes.
fn kept_len(resolution: &Resolution, rva: u32, len: u8) -> Option<usize> {
    kept_at(resolution, rva).filter(|&index| resolution.records[index].len == len)
}

/// `mov dword fs:[r1], r2` with a 32-bit base other than `esp` and `ebp`,
/// and a source other than `esp`.
fn closing_move(bytes: &[u8]) -> bool {
    match *bytes {
        [0x64, 0x89, modrm, ..] => {
            modrm >> 6 == 0 && !matches!(modrm & 7, 4 | 5) && (modrm >> 3) & 7 != 4
        }
        _ => false,
    }
}

/// `pop dword fs:[0]; add esp, 8`.
const CLOSING_POP: [u8; 10] = [0x64, 0x8f, 0x05, 0, 0, 0, 0, 0x83, 0xc4, 0x08];

/// Whether the bytes right before `at` close an exception frame.
pub(crate) fn closes_a_frame(image: &PeView<'_>, at: u32) -> bool {
    let bytes = |len: u32| {
        let first = at.checked_sub(len)?;
        image.tail(Rva(first)).ok()
    };
    bytes(3).is_some_and(closing_move)
        || bytes(CLOSING_POP.len() as u32).is_some_and(|bytes| bytes.starts_with(&CLOSING_POP))
}

/// Whether `bytes` start with the closing write of a frame, `mov fs:[r1], r2`
/// or `pop dword fs:[0]`.
pub(super) fn closing_write(bytes: &[u8]) -> bool {
    closing_move(bytes) || bytes.starts_with(&CLOSING_POP[..7])
}

/// Whether the bytes before the stub at `handler` hold a finally terminal,
/// `ret` or `pop reg; jmp reg`, kept or not.
fn terminal_form(builder: &Builder<'_, '_, '_>, handler: u32) -> bool {
    let ret = handler.checked_sub(1).map(|at| builder.bytes_at(at));
    let pop = handler.checked_sub(3).map(|at| builder.bytes_at(at));
    ret.is_some_and(|bytes| bytes.first() == Some(&0xc3))
        || pop.is_some_and(|bytes| {
            matches!(*bytes, [pop_byte, 0xff, modrm, ..]
                if modrm & 0xf8 == 0xe0 && modrm & 7 != 4 && pop_byte == 0x58 | (modrm & 7))
        })
}

impl<'a> Builder<'a, '_, '_> {
    pub(super) fn bytes_at(&self, rva: u32) -> &'a [u8] {
        self.image.tail(Rva(rva)).unwrap_or(&[])
    }

    fn rva_of(&self, va: u32) -> Option<u32> {
        self.image.va_to_rva(Va(u64::from(va))).map(|rva| rva.0)
    }

    /// Opening of the kept `push ebp` at `index`, when the other three
    /// instructions of the opening are kept too.
    fn kept_opening(&self, resolution: &Resolution, index: usize) -> Option<Opening> {
        if resolution.records[index].mark != Mark::FrameOpen {
            return None;
        }
        let site = resolution.keys[index];
        let form = opening(self.image, site)?;
        let push_len = (form.link_offset - form.push_offset) as u8;
        let link_len = (form.len - form.link_offset) as u8;
        (kept_len(resolution, site + 1, 5).is_some()
            && kept_len(resolution, site + form.push_offset, push_len).is_some()
            && kept_len(resolution, site + form.link_offset, link_len).is_some())
        .then_some(form)
    }

    /// Recognizes every kept frame opening of `scan` against the kept set.
    pub(super) fn recognize_frames(
        &mut self,
        resolution: &Resolution,
        current: &FrameSet,
        scan: &mut KeptScan,
    ) -> Result<FrameSet, CfgStop> {
        if scan.frames.is_empty() {
            return Ok(FrameSet::default());
        }
        self.recognize_frame_sites(resolution, current, &scan.frames, &mut scan.jumps)
    }

    fn recognize_frame_sites(
        &mut self,
        resolution: &Resolution,
        current: &FrameSet,
        sites: &[usize],
        jumps: &mut Vec<(u32, u32)>,
    ) -> Result<FrameSet, CfgStop> {
        let mut set = FrameSet::default();
        let mut relocations: Option<RelocationIndex> = None;
        let mut result = Ok(());
        for &index in sites {
            let site = resolution.keys[index];
            let Some(form) = self.kept_opening(resolution, index) else {
                // The bytes of an opening start at a kept `push ebp`, but
                // another of its instructions lost to an overlap or lies
                // outside the explored set.
                if let Some(form) = opening(self.image, site) {
                    let mut record = FrameRecord::new(site, form);
                    record.handler = self.rva_of(form.handler_va).unwrap_or(0);
                    record.reject(UnresolvedReason::ExceptionOpening);
                    record.first = set.targets.len() as u32;
                    record.entry_first = set.entries.len() as u32;
                    if let Err(stop) =
                        push_accounted(&mut set.records, record, self.budget, &mut self.temp_bytes)
                    {
                        result = Err(stop);
                        break;
                    }
                }
                continue;
            };
            let first = set.targets.len();
            let entry_first = set.entries.len();
            let round = Round {
                resolution,
                current,
            };
            let outcome = self.read_frame(
                round,
                FrameRecord::new(site, form),
                form,
                &mut relocations,
                &mut set,
            );
            let mut record = match outcome {
                Ok(record) => record,
                Err(stop) => {
                    result = Err(stop);
                    break;
                }
            };
            if record.reason.is_some() {
                set.targets.truncate(first);
                set.entries.truncate(entry_first);
                record.count = 0;
                record.entry_count = 0;
            }
            record.first = first as u32;
            record.entry_first = entry_first as u32;
            if let Err(stop) =
                push_accounted(&mut set.records, record, self.budget, &mut self.temp_bytes)
            {
                result = Err(stop);
                break;
            }
        }
        if let Some(relocations) = relocations {
            self.budget.return_relocations(relocations);
        }
        set.bytes = set.data_bytes();
        let result = result
            .and_then(|()| self.read_continuations(resolution, jumps, &mut set))
            .and_then(|()| self.limit_depth(&mut set));
        if let Err(stop) = result {
            self.drop_frame_set(set);
            return Err(stop);
        }
        Ok(set)
    }

    /// Reads the continuation of every active finally frame, once per body,
    /// since frames that share a body share its candidates. The work of each
    /// body is charged before its candidates are read. Only this pass needs
    /// `jumps` sorted by their targets, so it keeps the ones that go to where
    /// the bodies are and sorts them.
    pub(super) fn read_continuations(
        &mut self,
        resolution: &Resolution,
        jumps: &mut Vec<(u32, u32)>,
        set: &mut FrameSet,
    ) -> Result<(), CfgStop> {
        let count = set
            .records
            .iter()
            .filter(|record| record.reason.is_none() && record.kind == Some(FrameKind::Finally))
            .count();
        if count == 0 {
            return Ok(());
        }
        let bytes = (count * size_of::<(u32, usize)>()) as u64;
        self.temp_reserve(bytes)?;
        let mut bodies: Vec<(u32, usize)> = Vec::with_capacity(count);
        bodies.extend(
            set.records
                .iter()
                .enumerate()
                .filter_map(|(position, record)| {
                    (record.reason.is_none() && record.kind == Some(FrameKind::Finally))
                        .then_some((record.body, position))
                }),
        );
        let mut result = self
            .sort_counted(&mut bodies)
            .and_then(|()| self.budget.charge_reserved_work(jumps.len() as u64));
        if result.is_ok() {
            let (first, last) = (bodies[0].0, bodies[count - 1].0);
            jumps.retain(|&(target, _)| (first..=last).contains(&target));
            result = self.sort_counted(jumps);
        }
        let mut start = 0;
        while result.is_ok() && start < bodies.len() {
            let body = bodies[start].0;
            let end = start
                + bodies[start..]
                    .iter()
                    .take_while(|&&(other, _)| other == body)
                    .count();
            if let Err(stop) = self.budget.charge_reserved_work(search_work(jumps.len())) {
                result = Err(stop);
                break;
            }
            let first = jumps.partition_point(|&(target, _)| {
                crate::look();
                target < body
            });
            let last = first
                + jumps[first..]
                    .iter()
                    .take_while(|&&(target, _)| target == body)
                    .count();
            let work = (1 + (last - first) as u64).saturating_mul(CONTINUATION_PROBE_WORK);
            if let Err(stop) = self.budget.charge_reserved_work(work) {
                result = Err(stop);
                break;
            }
            let continuation = self.finally_continuation(resolution, body, &jumps[first..last]);
            for &(_, position) in &bodies[start..end] {
                let record = &mut set.records[position];
                match continuation {
                    Continuation::Kept { cont, closing } => {
                        record.cont = cont;
                        record.region_end = closing;
                        // Without a terminal form before the stub, the end of
                        // the body is unknown, which is not an unreached exit.
                        if record.terminal == 0 && !terminal_form(self, record.handler) {
                            record.cont_issue = true;
                        } else if record.terminal == 0 {
                            record.flags |= FRAME_CONT_UNREACHED;
                        }
                    }
                    Continuation::Unreached { cont } => {
                        record.cont = cont;
                        record.flags |= FRAME_CONT_UNREACHED;
                    }
                    Continuation::Missing => record.cont_issue = true,
                }
            }
            start = end;
        }
        drop(bodies);
        self.temp_release(bytes);
        result
    }

    /// Rejects frames nested deeper than `MAX_FRAME_DEPTH`. Nesting follows
    /// the approximate regions, in opening order.
    fn limit_depth(&mut self, set: &mut FrameSet) -> Result<(), CfgStop> {
        let bytes = (set.records.len() * size_of::<u32>()) as u64;
        self.temp_reserve(bytes)?;
        let mut stack: Vec<u32> = Vec::with_capacity(set.records.len());
        for record in &mut set.records {
            if record.kind.is_none() {
                continue;
            }
            while stack.last().is_some_and(|&end| end <= record.site) {
                stack.pop();
            }
            if stack.len() >= MAX_FRAME_DEPTH as usize && record.reason.is_none() {
                record.reject(UnresolvedReason::ExceptionDepth);
            }
            stack.push(record.region_end);
        }
        drop(stack);
        self.temp_release(bytes);
        Ok(())
    }

    pub(super) fn drop_frame_set(&mut self, set: FrameSet) {
        let bytes = set.bytes;
        drop(set);
        self.temp_release(bytes);
    }

    /// Records of `left` equal in `right`. The memory is charged before the
    /// vectors are built, from the size of `left`.
    pub(super) fn intersect_frames(
        &mut self,
        left: &FrameSet,
        right: &FrameSet,
    ) -> Result<FrameSet, CfgStop> {
        let searches = left.records.len() as u64 * search_work(right.records.len());
        self.budget.charge_reserved_work(searches + left.items())?;
        let bytes = (left.records.len() * size_of::<FrameRecord>()
            + left.targets.len() * 4
            + left.entries.len() * 8) as u64;
        self.temp_reserve(bytes)?;
        let mut result = FrameSet {
            records: Vec::with_capacity(left.records.len()),
            targets: Vec::with_capacity(left.targets.len()),
            entries: Vec::with_capacity(left.entries.len()),
            bytes,
        };
        left.intersect_into(right, &mut result);
        Ok(result)
    }

    /// Reads the stub, identifies its RTL handler and reads the parts of the
    /// frame that its kind requires. Handler targets and `on` entries are
    /// appended to `set`. A record with a reason has no edges.
    fn read_frame(
        &mut self,
        round: Round<'_>,
        mut record: FrameRecord,
        form: Opening,
        relocations: &mut Option<RelocationIndex>,
        set: &mut FrameSet,
    ) -> Result<FrameRecord, CfgStop> {
        let resolution = round.resolution;
        self.budget.charge_reserved_work(FRAME_RECOGNITION_WORK)?;
        let Some(handler) = self.rva_of(form.handler_va) else {
            record.reject(UnresolvedReason::ExceptionStub);
            return Ok(record);
        };
        record.handler = handler;
        let Some((routine, evidence, stub_len)) = self.stub_routine(handler) else {
            record.reject(UnresolvedReason::ExceptionStub);
            return Ok(record);
        };
        record.flags |= match evidence {
            Evidence::Name => FRAME_STUB_BY_NAME,
            Evidence::Signature => FRAME_STUB_BY_SIGNATURE,
        };
        let after_stub = handler.saturating_add(stub_len);
        let kind = match routine {
            Routine::HandleFinally => FrameKind::Finally,
            Routine::HandleAnyException => FrameKind::Except,
            Routine::HandleOnException => FrameKind::On,
            Routine::HandleAutoException => FrameKind::SafeCall,
            _ => {
                record.reject(UnresolvedReason::ExceptionStub);
                return Ok(record);
            }
        };
        // The stub follows the protected region, as the finally body does.
        if kind != FrameKind::Finally && handler < record.link_end {
            record.reject(UnresolvedReason::ExceptionStub);
            return Ok(record);
        }
        record.kind = Some(kind);
        record.region_end = handler;
        match kind {
            FrameKind::Finally => {
                // The second stub jump leads back to the finally body.
                let back = self.bytes_at(after_stub);
                if back.first() == Some(&0xeb) {
                    record.flags |= FRAME_SHORT_BACK;
                }
                let body = direct_jump(back, after_stub).unwrap_or(0);
                if body >= handler || body < record.link_end {
                    record.reject(UnresolvedReason::ExceptionStub);
                    return Ok(record);
                }
                record.body = body;
                record.region_end = body;
                push_accounted(&mut set.targets, body, self.budget, &mut self.temp_bytes)?;
                record.count = 1;
                if let Some((terminal, indirect)) = finally_terminal(self, resolution, handler) {
                    record.terminal = terminal;
                    if indirect {
                        record.flags |= FRAME_INDIRECT_TERMINAL;
                    }
                }
                // The continuation is read once per body, after every
                // opening of the round.
            }
            FrameKind::Except | FrameKind::SafeCall => {
                // A handler body that starts by jumping back before the stub
                // has the shape of a finally stub.
                if direct_jump(self.bytes_at(after_stub), after_stub)
                    .is_some_and(|target| target < handler)
                {
                    record.kind = None;
                    record.reject(UnresolvedReason::ExceptionStub);
                    return Ok(record);
                }
                record.body = after_stub;
                push_accounted(
                    &mut set.targets,
                    after_stub,
                    self.budget,
                    &mut self.temp_bytes,
                )?;
                record.count = 1;
                if kind == FrameKind::Except {
                    record.cont = construct_end(resolution, handler);
                }
            }
            FrameKind::On => {
                record.body = after_stub;
                record.cont = construct_end(resolution, handler);
                if let Err(reason) =
                    self.read_on_table(resolution, round.current, &mut record, relocations, set)?
                {
                    record.reject(reason);
                }
            }
        }
        Ok(record)
    }

    /// The RTL handler that the stub at `handler` jumps to, and the length of
    /// the stub. The stub is a direct `jmp rel32`, the only form found in the
    /// corpus. The target may be the routine or an import thunk to it.
    fn stub_routine(&self, handler: u32) -> Option<(Routine, Evidence, u32)> {
        let [0xe9, a, b, c, d, ..] = *self.bytes_at(handler) else {
            return None;
        };
        const STUB_LEN: u32 = 5;
        let target = handler
            .wrapping_add(STUB_LEN)
            .wrapping_add(u32::from_le_bytes([a, b, c, d]));
        let va = Va(self.image.image_base().0 + u64::from(target));
        if !matches!(self.image.code_class(va), crate::CodeClass::Code) {
            return None;
        }
        rtl::identify(self.image, self.index, self.imports, target)
            .map(|(routine, evidence)| (routine, evidence, STUB_LEN))
    }

    /// The `push CONT` that follows the closing of the frame and leads into
    /// the finally body at `body`, by fallthrough or by one of the direct
    /// jumps to it, `jumps`.
    fn finally_continuation(
        &mut self,
        resolution: &Resolution,
        body: u32,
        jumps: &[(u32, u32)],
    ) -> Continuation {
        let mut found: Option<(u32, u32)> = None;
        let mut ambiguous = false;
        let mut consider = |push: u32| {
            if let Some((cont, closing)) = self.kept_push_after_closing(resolution, push) {
                match found {
                    Some((value, _)) if value != cont => ambiguous = true,
                    Some(_) => {}
                    None => found = Some((cont, closing)),
                }
            }
        };
        if let Some(push) = body.checked_sub(5) {
            consider(push);
        }
        #[cfg(test)]
        let mut probes = 1;
        for &(_, jump) in jumps {
            #[cfg(test)]
            {
                probes += 1;
            }
            if let Some(push) = jump.checked_sub(5)
                && kept_len(resolution, push, 5)
                    .is_some_and(|index| resolution.records[index].end(push) == jump)
            {
                consider(push);
            }
        }
        #[cfg(test)]
        {
            self.continuation_probes += probes;
        }
        if ambiguous {
            return Continuation::Missing;
        }
        if let Some((cont, closing)) = found {
            return Continuation::Kept { cont, closing };
        }
        // Not reached by the kept set. The bytes before the body still show
        // the closing and the push, so the normal path is just not recovered.
        let Some(push) = body.checked_sub(5) else {
            return Continuation::Missing;
        };
        let closed = push
            .checked_sub(3)
            .is_some_and(|start| closing_move(self.bytes_at(start)))
            || push
                .checked_sub(CLOSING_POP.len() as u32)
                .is_some_and(|start| self.bytes_at(start).starts_with(&CLOSING_POP));
        match *self.bytes_at(push) {
            [0x68, a, b, c, d, ..] if closed => {
                match self.rva_of(u32::from_le_bytes([a, b, c, d])) {
                    Some(cont) => Continuation::Unreached { cont },
                    None => Continuation::Missing,
                }
            }
            _ => Continuation::Missing,
        }
    }

    /// `(CONT, closing)` of a kept `push imm32` at `push` whose previous kept
    /// instruction is a closing of the frame that falls into it.
    fn kept_push_after_closing(&self, resolution: &Resolution, push: u32) -> Option<(u32, u32)> {
        let index = kept_len(resolution, push, 5)?;
        let [0x68, a, b, c, d, ..] = *self.bytes_at(push) else {
            return None;
        };
        let cont = self.rva_of(u32::from_le_bytes([a, b, c, d]))?;
        let previous = resolution.previous_kept(index)?;
        let start = resolution.keys[previous];
        let record = resolution.records[previous];
        if record.end(start) != push || !record.falls_through() {
            return None;
        }
        if record.len == 3 && closing_move(self.bytes_at(start)) {
            return Some((cont, start));
        }
        let pop = push.checked_sub(CLOSING_POP.len() as u32)?;
        (record.len == 3
            && kept_len(resolution, pop, 7).is_some()
            && self.bytes_at(pop).starts_with(&CLOSING_POP))
        .then_some((cont, pop))
    }

    /// Reads the `on` table after the stub. Handlers become targets, entries
    /// become `(cell, handler)`. The outer error is a quota stop, the inner one
    /// the reason the table is rejected.
    fn read_on_table(
        &mut self,
        resolution: &Resolution,
        current: &FrameSet,
        record: &mut FrameRecord,
        relocations: &mut Option<RelocationIndex>,
        set: &mut FrameSet,
    ) -> Result<Result<(), UnresolvedReason>, CfgStop> {
        let table = record.body;
        let count = match *self.bytes_at(table) {
            [a, b, c, d, ..] => u32::from_le_bytes([a, b, c, d]),
            _ => return Ok(Err(UnresolvedReason::ExceptionTable)),
        };
        let region = self.image.region(Rva(table));
        let fits = |count: u32| {
            let size = 4 + 8 * u64::from(count);
            matches!(region, Some(AddressRegion::File { available, .. }) if u64::from(available) >= size)
        };
        if count > MAX_ON_ENTRIES && fits(count) {
            record.limit = Some(CfgResource::OnEntries);
        }
        if count == 0 || count > MAX_ON_ENTRIES {
            return Ok(Err(UnresolvedReason::ExceptionTable));
        }
        self.budget
            .charge_reserved_work(u64::from(count).saturating_mul(ON_ENTRY_WORK))?;
        let size = 4 + 8 * count;
        let section = self
            .image
            .section_at(Rva(record.handler))
            .map(|section| section.rva);
        if self.image.section_at(Rva(table)).map(|section| section.rva) != section
            || !matches!(self.image.region(Rva(table)), Some(AddressRegion::File { available, .. }) if available >= size)
        {
            return Ok(Err(UnresolvedReason::ExceptionTable));
        }
        let end = table + size;
        record.table_end = end;
        // The table of the previous state was a data range of this
        // resolution. A kept instruction still inside it means the opening
        // depends on that instruction. The same table rejected for that
        // reason had no range, so the instruction is still kept.
        let persisted = current.record(record.site).is_some_and(|previous| {
            (previous.reason.is_none() || previous.table_overlap)
                && previous.body == record.body
                && previous.table_end == end
        });
        if persisted && intersects_kept(resolution, table, end) {
            record.table_overlap = true;
            return Ok(Err(UnresolvedReason::ExceptionTable));
        }
        if relocations.is_none() {
            *relocations = Some(self.budget.take_relocations(self.image)?);
        }
        let Some(index) = relocations.as_ref() else {
            return Ok(Err(UnresolvedReason::ExceptionTable));
        };
        let Some(check_relocation) = index.required() else {
            return Ok(Err(UnresolvedReason::ExceptionTable));
        };
        let bytes = self.bytes_at(table);
        let first = set.targets.len();
        for entry in 0..count {
            let field = 4 + 8 * entry as usize;
            let read = |offset: usize| {
                u32::from_le_bytes([
                    bytes[offset],
                    bytes[offset + 1],
                    bytes[offset + 2],
                    bytes[offset + 3],
                ])
            };
            let (cell_va, handler_va) = (read(field), read(field + 4));
            let cell_field = table + field as u32;
            let last = entry + 1 == count;
            let cell = if cell_va == 0 {
                // A zero cell is the `else` clause, always the last one.
                if !last {
                    return Ok(Err(UnresolvedReason::ExceptionTable));
                }
                record.flags |= FRAME_HAS_ELSE;
                0
            } else {
                match self.rva_of(cell_va) {
                    Some(cell) if !check_relocation || index.relocated(cell_field) => cell,
                    _ => return Ok(Err(UnresolvedReason::ExceptionTable)),
                }
            };
            if check_relocation && !index.relocated(cell_field + 4) {
                return Ok(Err(UnresolvedReason::ExceptionTable));
            }
            let va = Va(u64::from(handler_va));
            let handler = match self.image.va_to_rva(va) {
                Some(rva) if matches!(self.image.code_class(va), crate::CodeClass::Code) => rva.0,
                _ => return Ok(Err(UnresolvedReason::ExceptionTable)),
            };
            if handler < end {
                return Ok(Err(UnresolvedReason::ExceptionTable));
            }
            push_accounted(
                &mut set.entries,
                (cell, handler),
                self.budget,
                &mut self.temp_bytes,
            )?;
            push_accounted(&mut set.targets, handler, self.budget, &mut self.temp_bytes)?;
        }
        self.sort_counted(&mut set.targets[first..])?;
        let mut write = first;
        for read in first..set.targets.len() {
            if write == first || set.targets[read] != set.targets[write - 1] {
                set.targets[write] = set.targets[read];
                write += 1;
            }
        }
        set.targets.truncate(write);
        record.count = (write - first) as u32;
        record.entry_count = count;
        record.table_end = end;
        Ok(Ok(()))
    }
}

/// Target of the direct `jmp` (E9 or EB) whose bytes start `bytes` at `rva`.
pub(super) fn direct_jump(bytes: &[u8], rva: u32) -> Option<u32> {
    match *bytes {
        [0xe9, a, b, c, d, ..] => Some(
            rva.wrapping_add(5)
                .wrapping_add(u32::from_le_bytes([a, b, c, d])),
        ),
        [0xeb, rel, ..] => Some(
            rva.wrapping_add(2)
                .wrapping_add(i32::from(rel as i8) as u32),
        ),
        _ => None,
    }
}

/// Terminal of the finally body that ends at the stub `handler`, `ret` or
/// `pop reg; jmp reg`, when it is kept. The flag tells the indirect form.
fn finally_terminal(
    builder: &Builder<'_, '_, '_>,
    resolution: &Resolution,
    handler: u32,
) -> Option<(u32, bool)> {
    let ret = handler.checked_sub(1)?;
    if kept_len(resolution, ret, 1).is_some() && builder.bytes_at(ret).first() == Some(&0xc3) {
        return Some((ret, false));
    }
    let jump = handler.checked_sub(2)?;
    let pop = handler.checked_sub(3)?;
    match (builder.bytes_at(pop), builder.bytes_at(jump)) {
        ([pop_byte, ..], [0xff, modrm, ..])
            if *modrm & 0xf8 == 0xe0
                && *modrm & 7 != 4
                && *pop_byte == 0x58 | (*modrm & 7)
                && kept_len(resolution, pop, 1).is_some()
                && kept_len(resolution, jump, 2).is_some() =>
        {
            Some((jump, true))
        }
        _ => None,
    }
}

/// Target of the kept direct jump that ends right before the stub and jumps
/// past it, the end of an except or `on` construct. 0 without one.
fn construct_end(resolution: &Resolution, handler: u32) -> u32 {
    [2u32, 5]
        .into_iter()
        .filter_map(|len| {
            let start = handler.checked_sub(len)?;
            let index = kept_len(resolution, start, len as u8)?;
            let record = resolution.records[index];
            (record.flow == FlowControl::UnconditionalBranch)
                .then_some(record.followed_branch())
                .flatten()
                .filter(|&target| target > handler)
        })
        .next()
        .unwrap_or(0)
}

impl Builder<'_, '_, '_> {
    /// Data conflicts that involve an `on` table, once both families are
    /// recognized. An `on` table that intersects a jump table, or another `on`
    /// table with other bytes, rejects both structures. A handler or table
    /// target inside the data of an `on` table, or a handler target inside a
    /// jump table, rejects its structure. The memory, the pass, the sorts and
    /// every search are charged before they are used.
    pub(super) fn structure_conflicts(
        &mut self,
        state: &mut StructureState,
    ) -> Result<(), CfgStop> {
        let on_tables = state
            .frames
            .active()
            .filter(|record| record.table_range().is_some())
            .count();
        if on_tables == 0 {
            return Ok(());
        }
        let table_ranges = 2 * state.tables.active().count();
        let ranges = on_tables + table_ranges;
        let bytes = (ranges * (size_of::<(u32, u32, usize)>() + size_of::<u32>())
            + state.frames.records.len()
            + state.tables.records.len()) as u64;
        self.temp_reserve(bytes)?;
        let result = self.find_structure_conflicts(state, on_tables, table_ranges);
        self.temp_release(bytes);
        result
    }

    fn find_structure_conflicts(
        &mut self,
        state: &mut StructureState,
        on_tables: usize,
        table_ranges: usize,
    ) -> Result<(), CfgStop> {
        let handlers = state.frames.targets.len() as u64;
        let targets = state.tables.targets.len() as u64;
        let ranges = (on_tables + table_ranges) as u64;
        let pass = (ranges + handlers + targets).saturating_mul(STRUCTURE_SCAN_WORK);
        // Each `on` table and each handler target is looked for among the jump
        // tables, and each jump table and each target among the `on` tables.
        let among_jump = (on_tables as u64 + handlers).saturating_mul(search_work(table_ranges));
        let among_on =
            (table_ranges as u64 + handlers + targets).saturating_mul(search_work(on_tables));
        let work = pass.saturating_add(among_jump).saturating_add(among_on);
        self.budget.charge_reserved_work(work)?;
        let mut on: Vec<(u32, u32, usize)> = Vec::with_capacity(on_tables);
        on.extend(
            (state.frames.records.iter().enumerate()).filter_map(|(position, record)| {
                record
                    .table_range()
                    .map(|(start, end)| (start, end, position))
            }),
        );
        let mut jump: Vec<(u32, u32, usize)> = Vec::with_capacity(table_ranges);
        jump.extend(
            (state.tables.records.iter().enumerate())
                .filter(|(_, record)| record.reason.is_none())
                .flat_map(|(position, record)| {
                    record
                        .ranges()
                        .into_iter()
                        .flatten()
                        .map(move |(start, end, _)| (start, end, position))
                }),
        );
        self.sort_counted(&mut on)?;
        self.sort_counted(&mut jump)?;
        mark_structure_conflicts(state, SortedRanges::new(on), SortedRanges::new(jump));
        Ok(())
    }
}

/// `(start, end, position)` sorted, and the running maximum of the ends.
struct SortedRanges {
    ranges: Vec<(u32, u32, usize)>,
    reach: Vec<u32>,
}

impl SortedRanges {
    /// The ranges of `ranges`, which is sorted.
    fn new(ranges: Vec<(u32, u32, usize)>) -> Self {
        let mut end = 0u32;
        let reach = ranges
            .iter()
            .map(|&(_, range_end, _)| {
                end = end.max(range_end);
                end
            })
            .collect();
        Self { ranges, reach }
    }

    /// Whether some range intersects `[start, end)`.
    fn intersects(&self, start: u32, end: u32) -> bool {
        let below = self.ranges.partition_point(|&(other, _, _)| {
            crate::look();
            other < end
        });
        below > 0 && self.reach[below - 1] > start
    }

    fn contains(&self, rva: u32) -> bool {
        self.intersects(rva, rva + 1)
    }
}

/// Rejects the structures whose data conflict, from the ranges of the `on`
/// tables and of the jump tables.
fn mark_structure_conflicts(state: &mut StructureState, on: SortedRanges, jump: SortedRanges) {
    let frames = &state.frames;
    let tables = &state.tables;
    let mut frame_conflict = vec![false; frames.records.len()];
    let mut table_conflict = vec![None; tables.records.len()];
    // Equal `on` ranges are one table shared by frames with the same stub.
    // Sorted by start and end, a different range that intersects is either an
    // earlier one that reaches past the start or the next different one.
    let mut index = 0;
    while index < on.ranges.len() {
        let (start, end, _) = on.ranges[index];
        let group_end = index
            + on.ranges[index..]
                .iter()
                .take_while(|&&(other, other_end, _)| (other, other_end) == (start, end))
                .count();
        let earlier = index > 0 && on.reach[index - 1] > start;
        let later = on
            .ranges
            .get(group_end)
            .is_some_and(|&(other, _, _)| other < end);
        let conflict = earlier || later || jump.intersects(start, end);
        for &(_, _, position) in &on.ranges[index..group_end] {
            frame_conflict[position] |= conflict;
        }
        index = group_end;
    }
    for &(start, end, position) in &jump.ranges {
        if on.intersects(start, end) {
            table_conflict[position] = Some(UnresolvedReason::JumpTableOverlap);
        }
    }
    for (position, record) in frames.records.iter().enumerate() {
        if record.reason.is_none()
            && frames
                .targets(record)
                .iter()
                .any(|&target| on.contains(target) || jump.contains(target))
        {
            frame_conflict[position] = true;
        }
    }
    for (position, record) in tables.records.iter().enumerate() {
        if record.reason.is_none()
            && table_conflict[position].is_none()
            && tables
                .targets(record)
                .iter()
                .any(|&target| on.contains(target))
        {
            table_conflict[position] = Some(UnresolvedReason::JumpTableTargetInvalid);
        }
    }
    for (record, conflict) in state.frames.records.iter_mut().zip(frame_conflict) {
        if conflict {
            record.reject(UnresolvedReason::ExceptionTable);
            record.table_overlap = true;
        }
    }
    for (record, conflict) in state.tables.records.iter_mut().zip(table_conflict) {
        if let Some(reason) = conflict {
            record.reject(reason);
        }
    }
}

impl StructureState {
    /// Handler targets and finally continuations of the active frames.
    pub(super) fn frame_targets(&self) -> impl Iterator<Item = u32> + '_ {
        self.frames.active().flat_map(|record| {
            self.frames
                .targets(record)
                .iter()
                .copied()
                .chain(record.continuation().map(|(_, cont)| cont))
        })
    }
}

/// Role of an address in a recognized frame, for `finish`.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum PointRole {
    /// The `mov fs:[r], esp` that ends the opening.
    Link,
    /// The terminal of a finally body.
    Terminal,
    /// A finally body.
    FinallyEntry,
    /// An except, `on` or safecall handler body.
    HandlerEntry,
}

/// Addresses of the active frames of the settled state, sorted, with the
/// position of their record.
pub(super) struct FramePoints {
    points: Vec<(u32, PointRole, u32)>,
    /// `(opening, largest stub, largest finally stub)` of the active frames
    /// in opening order, the largest stubs among the frames opened at or
    /// before that opening.
    spans: Vec<(u32, u32, u32)>,
    bytes: u64,
}

impl FramePoints {
    pub fn empty() -> Self {
        Self {
            points: Vec::new(),
            spans: Vec::new(),
            bytes: 0,
        }
    }

    /// Number of points and spans.
    pub fn len(&self) -> usize {
        self.points.len() + self.spans.len()
    }

    /// Whether `rva` lies between the opening and the stub of an active
    /// frame, of a finally frame when `finally`.
    pub fn inside_frame(&self, rva: u32, finally: bool) -> bool {
        let at = self.spans.partition_point(|&(site, _, _)| site <= rva);
        at.checked_sub(1).is_some_and(|at| {
            let (_, any, finally_stub) = self.spans[at];
            rva < if finally { finally_stub } else { any }
        })
    }

    /// Roles and record positions at `rva`.
    pub fn at(&self, rva: u32) -> impl Iterator<Item = (PointRole, usize)> + '_ {
        let first = self.points.partition_point(|&(point, _, _)| point < rva);
        self.points[first..]
            .iter()
            .take_while(move |&&(point, _, _)| point == rva)
            .map(|&(_, role, record)| (role, record as usize))
    }

    /// The points at `rva`, from `reached`, the first point that no earlier
    /// call passed. The calls give addresses that never go back, so together
    /// they pass each point once.
    pub fn seek(&self, reached: &mut usize, rva: u32) -> &[(u32, PointRole, u32)] {
        while self.points.get(*reached).is_some_and(|point| point.0 < rva) {
            crate::look();
            *reached += 1;
        }
        let rest = &self.points[*reached..];
        let count = rest.iter().take_while(|point| point.0 == rva).count();
        &rest[..count]
    }

    pub fn has(&self, rva: u32, role: PointRole) -> bool {
        self.at(rva).any(|(found, _)| found == role)
    }
}

impl Builder<'_, '_, '_> {
    /// Points of the active frames of the settled state. The memory and the
    /// work are charged before the vector is built.
    pub(super) fn frame_points(&mut self) -> Result<FramePoints, CfgStop> {
        let frames = &self.structures.frames;
        let count: usize = frames.active().map(FrameRecord::points).sum();
        if count == 0 {
            return Ok(FramePoints::empty());
        }
        let active = frames.active().count();
        let bytes = (count * size_of::<(u32, PointRole, u32)>()
            + active * size_of::<(u32, u32, u32)>()) as u64;
        // One pass lists the points and another walks them with the blocks.
        self.budget
            .charge_work(2 * count as u64, WorkKind::Construction)?;
        self.temp_reserve(bytes)?;
        let frames = &self.structures.frames;
        let mut points = Vec::with_capacity(count);
        for (position, record) in frames.records.iter().enumerate() {
            if record.reason.is_some() {
                continue;
            }
            let position = position as u32;
            points.push((record.link, PointRole::Link, position));
            if record.terminal != 0 {
                points.push((record.terminal, PointRole::Terminal, position));
            }
            let entry = if record.kind == Some(FrameKind::Finally) {
                PointRole::FinallyEntry
            } else {
                PointRole::HandlerEntry
            };
            for &target in frames.targets(record) {
                points.push((target, entry, position));
            }
        }
        if let Err(stop) = self.sort_counted(&mut points) {
            drop(points);
            self.temp_release(bytes);
            return Err(stop);
        }
        let frames = &self.structures.frames;
        // Records are in opening order.
        let mut spans = Vec::with_capacity(active);
        let (mut any, mut finally) = (0, 0);
        for record in frames.active() {
            any = record.handler.max(any);
            if record.kind == Some(FrameKind::Finally) {
                finally = record.handler.max(finally);
            }
            spans.push((record.site, any, finally));
        }
        Ok(FramePoints {
            points,
            spans,
            bytes,
        })
    }

    pub(super) fn release_points(&mut self, points: FramePoints) {
        let bytes = points.bytes;
        drop(points);
        self.temp_release(bytes);
    }

    /// Descriptors of the active frames whose opening survived
    /// normalization, their `on` entries and the bytes of their `on` tables.
    /// Parents follow the approximate regions.
    pub(super) fn frame_descriptors(
        &mut self,
        blocks: &[BasicBlock],
        block_index: &[u32],
        data_ranges: &mut Vec<DataRange>,
    ) -> Result<(Vec<ExceptionFrame>, Vec<OnEntry>), CfgStop> {
        let mut frames: Vec<ExceptionFrame> = Vec::new();
        let mut entries: Vec<OnEntry> = Vec::new();
        let mut stack: Vec<(u32, u16)> = Vec::new();
        for position in 0..self.structures.frames.records.len() {
            let record = self.structures.frames.records[position];
            let Some(kind) = record.kind.filter(|_| record.reason.is_none()) else {
                continue;
            };
            let kept = self.decoded.contains_key(&record.site)
                && site_in_block(block_index, record.site).is_some_and(|index| {
                    let block = blocks[index];
                    record.site < block.start_rva + u32::from(block.len)
                });
            if !kept {
                continue;
            }
            while stack.last().is_some_and(|&(end, _)| end <= record.site) {
                stack.pop();
            }
            let parent = stack.last().map_or(NO_PARENT, |&(_, parent)| parent);
            let entries_first = entries.len() as u32;
            for offset in 0..record.entry_count {
                let (class_cell_rva, handler_rva) =
                    self.structures.frames.entries[(record.entry_first + offset) as usize];
                let entry = OnEntry {
                    class_cell_rva,
                    handler_rva,
                };
                push_accounted(&mut entries, entry, self.budget, &mut self.temp_bytes)?;
            }
            let Ok(index) = u16::try_from(frames.len()) else {
                break;
            };
            let frame = ExceptionFrame {
                open_rva: record.site,
                handler_rva: record.handler,
                body_rva: record.body,
                cont_rva: if record.cont_issue { 0 } else { record.cont },
                terminal_rva: record.terminal,
                region_start: record.link_end,
                region_end: record.region_end,
                entries_first,
                parent,
                entries_len: record.entry_count as u16,
                kind,
                flags: record.flags,
            };
            push_accounted(&mut frames, frame, self.budget, &mut self.temp_bytes)?;
            push_accounted(
                &mut stack,
                (record.region_end, index),
                self.budget,
                &mut self.temp_bytes,
            )?;
            if let Some((start, end)) = record.table_range() {
                let range = DataRange {
                    start_rva: start,
                    len: end - start,
                    kind: DataKind::ExceptionTable,
                };
                push_accounted(data_ranges, range, self.budget, &mut self.temp_bytes)?;
            }
        }
        let stack_bytes = (stack.capacity() * size_of::<(u32, u16)>()) as u64;
        drop(stack);
        self.temp_release(stack_bytes);
        Ok((frames, entries))
    }
}

impl Builder<'_, '_, '_> {
    /// Unresolved reference and flow status of a kept opening whose frame
    /// is rejected, whose finally continuation is missing, or that recovery
    /// left unsettled.
    pub(super) fn frame_issue(&self, site: u32) -> Option<(UnresolvedEdge, PartialReason)> {
        let edge = |target: u32, reason| UnresolvedEdge {
            site_rva: site,
            target_rva: target,
            target_known: target != 0,
            reason,
            limit: reason.limit(),
        };
        match self.structures.frames.record(site) {
            Some(record) => match record.reason {
                Some(UnresolvedReason::ExceptionDepth) => Some((
                    edge(record.handler, UnresolvedReason::ExceptionDepth),
                    PartialReason::Resource(CfgResource::ExceptionDepth),
                )),
                Some(reason) if record.table_overlap => Some((
                    edge(record.handler, reason),
                    PartialReason::StructuralConflict,
                )),
                Some(reason) => Some((
                    UnresolvedEdge {
                        limit: record.limit,
                        ..edge(record.handler, reason)
                    },
                    PartialReason::UnresolvedTarget,
                )),
                None if record.cont_issue => Some((
                    edge(0, UnresolvedReason::FinallyContinuation),
                    PartialReason::UnresolvedTarget,
                )),
                None => None,
            },
            None if self.unsettled => {
                let form = opening(self.image, site)?;
                let kept = [site + 1, site + form.push_offset, site + form.link_offset]
                    .iter()
                    .all(|rva| self.decoded.contains_key(rva));
                let handler = self.rva_of(form.handler_va).unwrap_or(0);
                kept.then(|| {
                    (
                        edge(handler, UnresolvedReason::StructureUnsettled),
                        PartialReason::Resource(CfgResource::RecoveryRounds),
                    )
                })
            }
            None => None,
        }
    }
}
