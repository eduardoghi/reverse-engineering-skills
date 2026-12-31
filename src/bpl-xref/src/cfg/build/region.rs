//! The kept set of a round and what its instructions do, as `paths` needs them
//! to bound the selector of a table over a small region.

use iced_x86::{ConditionCode, FlowControl};

use super::paths::{
    self, Arc, Ceiling, Condition, Entry, Host as _, Region, State, Step, When, Width, Work,
};
use super::rounds::{KeptScan, MAX_INSTRUCTION_BYTES, Resolution, StructureState};
use super::tables::{Round, TableForm, table_bytes};
use super::*;
use crate::semantics::flags::{FlagEffect, flag_effect};
use crate::semantics::ops::{
    BinOp, ESP, GPRS, Gpr, NO_REG, NO_SUMMARY, Op, Part, ShiftOp, Src, UnOp, View, gpr, lower,
};
use crate::x86::Instruction;
use crate::{Rva, Va};

#[cfg(test)]
mod tests;

/// Work of listing the transfers of one instruction.
const SCAN_WORK: u64 = 2;
/// Work of the search for one site, besides its steps.
const SEARCH_WORK: u64 = 16;
/// Work of one instruction with one state, besides the states compared, and of
/// each fact that is read to know whether a state is possible. The facts are at
/// most [`paths::MAX_FACTS`], and one of them reads at most two arcs for each
/// fact before it.
const STEP_WORK: u64 = 24;
/// Work of one state compared.
const COMPARE_WORK: u64 = 4;
/// Work of the values that reach a site by one path, for each of the facts of
/// its state.
const ARRIVAL_WORK: u64 = 32;
/// Work that the search for one site may do in a round.
const MAX_SITE_WORK: u64 = 65_536;
/// Work that the searches of one flow may do in all its rounds.
pub(super) const MAX_FLOW_WORK: u64 = 524_288;
const LIMITS: paths::Limits = paths::Limits {
    nodes: MAX_BOUND_CHAIN as usize,
    steps: 1_024,
    states: 128,
    runs: 128,
    entries: MAX_TABLE_ENTRIES as u64,
};
/// Bytes that the search for one site holds, which are its states, the ones of
/// one step, what it reads of the instructions of its region and the runs of
/// values.
const SCRATCH_BYTES: u64 = (LIMITS.states * paths::STATE_BYTES
    + STEP_BYTES
    + LIMITS.nodes * (size_of::<(u32, Read)>() + size_of::<[u64; 8]>())
    + 2 * LIMITS.runs * size_of::<(u64, u64)>()) as u64;
/// Bytes of a step through a table. The runs of its entries are fewer than the
/// states of a look, each leaves one state on its edge, and one of them may
/// leave two. The states of one run are in a list of their own first.
const STEP_BYTES: usize =
    LIMITS.states * (size_of::<(u32, State)>() + size_of::<(u32, Arc)>()) + 4 * size_of::<State>();
const WIDTH: Width = Width(32);

/// How the kept instructions of a round are entered, besides the fall from
/// the one before.
#[derive(Default)]
pub(super) struct Transfers {
    /// `(target, position of the jump)` of branches and active tables, sorted.
    jumps: Vec<(u32, u32)>,
    /// Where something that is no edge may enter, which are the handlers, the
    /// normal continuations and the other addresses that the kept
    /// instructions hold ([`Decoded::other_entry`]). Sorted.
    entered: Vec<u32>,
}

impl Transfers {
    /// Temporary bytes charged for the lists and for the search for one site.
    pub(super) fn bytes(&self) -> u64 {
        let jumps = self.jumps.capacity() * size_of::<(u32, u32)>();
        SCRATCH_BYTES + (jumps + self.entered.capacity() * size_of::<u32>()) as u64
    }
}

/// The two lowest addresses where a region is left without the jump, zero
/// for none, and whether there are more.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct Exits {
    lowest: [u32; 2],
    more: bool,
}

impl Exits {
    fn add(&mut self, exit: u32) {
        let [first, second] = &mut self.lowest;
        if exit == *first || exit == *second {
            return;
        }
        self.more |= *second != 0;
        if *first == 0 {
            *first = exit;
        } else if exit < *first {
            *second = std::mem::replace(first, exit);
        } else if *second == 0 || exit < *second {
            *second = exit;
        }
    }
}

impl Builder<'_, '_, '_> {
    /// Lists the transfers of the kept instructions, with the structures of
    /// `current`, the same ones the kept set was resolved with. Only the
    /// second phase of an extended flow has regions to read them.
    pub(super) fn list_transfers(
        &mut self,
        scan: &mut KeptScan,
        resolution: &Resolution,
        current: &StructureState,
    ) -> Result<(), CfgStop> {
        if self.region_work.is_none() || scan.tables.is_empty() {
            return Ok(());
        }
        self.temp_reserve(SCRATCH_BYTES)?;
        let transfers = scan.transfers.insert(Transfers::default());
        self.fill_transfers(resolution, current, transfers)?;
        self.sort_paid(&mut transfers.jumps)?;
        self.sort_paid(&mut transfers.entered)
    }

    fn fill_transfers(
        &mut self,
        resolution: &Resolution,
        current: &StructureState,
        transfers: &mut Transfers,
    ) -> Result<(), CfgStop> {
        let count = resolution.keys.len();
        // The sites of the tables are looked for among the instructions.
        let sites = current.tables.records.len() as u64;
        self.budget.charge_reserved_work(
            (count as u64 + current.items())
                .saturating_mul(SCAN_WORK)
                .saturating_add(sites.saturating_mul(search_work(count))),
        )?;
        let Transfers { jumps, entered } = transfers;
        let within = self.start_rva..=resolution.keys.last().copied().unwrap_or(0);
        for (index, record) in resolution.records.iter().enumerate() {
            if !resolution.kept[index] {
                continue;
            }
            if let Some(target) = record.followed_branch() {
                let jump = (target, index as u32);
                push_accounted(jumps, jump, self.budget, &mut self.temp_bytes)?;
            }
            if let Some(entry) = record.other_entry()
                && within.contains(&entry)
            {
                push_accounted(entered, entry, self.budget, &mut self.temp_bytes)?;
            }
        }
        for record in current.tables.active() {
            let Some(from) = resolution.position(record.site) else {
                continue;
            };
            for &target in current.tables.targets(record) {
                let jump = (target, from as u32);
                push_accounted(jumps, jump, self.budget, &mut self.temp_bytes)?;
            }
        }
        for target in current.frame_targets() {
            push_accounted(entered, target, self.budget, &mut self.temp_bytes)?;
        }
        Ok(())
    }

    /// The bound of the selector of `site`, from the smallest region that
    /// proves one, and how many values it lets through.
    pub(super) fn region_bound(
        &mut self,
        round: Round<'_>,
        transfers: &Transfers,
        site: usize,
        form: TableForm,
        decoder: &mut Decoder<'_>,
    ) -> Result<Option<(u64, RegionBound)>, CfgStop> {
        let Some(selector) = gpr(form.index()) else {
            return Ok(None);
        };
        let left = MAX_SITE_WORK.min(self.region_work.unwrap_or(0));
        let mut machine = Machine {
            builder: self,
            round,
            transfers,
            decoder,
            code: Vec::with_capacity(LIMITS.nodes),
            left,
        };
        let proof = machine.search(site as u32, selector);
        let spent = left - machine.left;
        self.region_work = self.region_work.map(|work| work - spent);
        proof
    }
}

/// What the region follows of an instruction.
#[derive(Clone, Copy)]
struct Effect {
    op: Op,
    flags: FlagEffect,
    /// The access lists everything that changes.
    listed: bool,
    hands_over: bool,
}

impl Effect {
    fn of(instruction: &Instruction) -> Self {
        let op = lower(instruction, || NO_SUMMARY);
        Self {
            op,
            flags: flag_effect(instruction, &op),
            listed: instruction.lists_its_changes(),
            hands_over: instruction.hands_over(),
        }
    }

    /// Whether no register and no flag changes, as in a conditional branch
    /// other than `loop`, which counts down a register.
    fn keeps_all(&self) -> bool {
        self.listed && self.op.written() == 0 && self.flags == FlagEffect::Keeps
    }

    /// Applies an instruction that only falls through.
    fn apply(&self, state: &mut State) {
        if !self.listed {
            forget(state, u8::MAX);
            return state.forget_flags();
        }
        // The flags of a difference are the ones of the values from before
        // the write.
        match self.flags {
            FlagEffect::Keeps | FlagEffect::Result { .. } => {}
            FlagEffect::Compare {
                left: Src::Reg(left),
                right: Src::Imm(right),
            } => compare(state, left, right, false),
            FlagEffect::Subtract {
                left,
                right: Src::Imm(right),
            } if left.part == Part::Full => compare(state, left, right, false),
            FlagEffect::Test {
                left: Src::Reg(left),
                right: Src::Reg(right),
            } if left == right => compare(state, left, 0, false),
            FlagEffect::Compare { .. }
            | FlagEffect::Subtract { .. }
            | FlagEffect::Test { .. }
            | FlagEffect::Changes => state.forget_flags(),
        }
        if follow(state, &self.op).is_none() {
            forget(state, self.op.written());
        }
        match self.flags {
            FlagEffect::Result { of, whole } => compare(state, of, 0, !whole),
            // It leaves zero, whatever the register held.
            FlagEffect::Subtract {
                left,
                right: Src::Reg(right),
            } if left == right => compare(state, left, 0, false),
            _ => {}
        }
    }
}

/// Forgets the registers `written`, by the bits of [`Gpr`].
fn forget(state: &mut State, written: u8) {
    for register in 0..GPRS as Gpr {
        if written & (1 << register) != 0 {
            state.forget(register);
        }
    }
}

/// Sets the flags of comparing `view` with a constant.
fn compare(state: &mut State, view: View, with: u32, partial: bool) {
    match low(view) {
        Some((register, bits)) => state.compare(register, u64::from(with), bits, partial),
        None => state.forget_flags(),
    }
}

/// Register and width of a view of low bits. The low bits of the stack pointer
/// are not free, so it holds no selector.
fn low(view: View) -> Option<(Gpr, u8)> {
    let bits = match view.part {
        Part::Full => 32,
        Part::Low16 => 16,
        Part::Low8 => 8,
        Part::High8 => return None,
    };
    (view.reg != ESP).then_some((view.reg, bits))
}

/// Register of a view of 32 bits.
fn whole(view: View) -> Option<Gpr> {
    low(view)
        .filter(|&(_, bits)| bits == 32)
        .map(|(reg, _)| reg)
}

/// Applies the operations whose result is a function of what one register held
/// before. `None` leaves `state` as it was.
fn follow(state: &mut State, op: &Op) -> Option<()> {
    match *op {
        Op::Move {
            dst,
            src: Src::Imm(value),
        } => state.constant(whole(dst)?, u64::from(value)),
        Op::Move {
            dst,
            src: Src::Reg(from),
        } => state.copy(whole(dst)?, whole(from)?),
        Op::Extend {
            signed: false,
            dst,
            src: Src::Reg(from),
            ..
        } => {
            let (from, bits) = low(from)?;
            state.widen(whole(dst)?, from, bits);
        }
        Op::Lea {
            dst,
            base,
            index: NO_REG,
            disp,
            ..
        } if usize::from(base) < GPRS && base != ESP && dst != ESP => {
            state.copy(dst, base);
            state.add(dst, u64::from(disp));
        }
        Op::Binary { op, dst, src } => {
            let (to, bits) = low(dst)?;
            match (op, src) {
                (BinOp::And, Src::Imm(mask)) => {
                    state.and(to, u64::from(mask) & ((1 << bits) - 1), bits);
                }
                (BinOp::And | BinOp::Or, Src::Reg(from)) if from == dst && bits == 32 => {}
                (BinOp::Xor | BinOp::Sub, Src::Reg(from)) if from == dst && bits == 32 => {
                    state.constant(to, 0);
                }
                (BinOp::Add, Src::Imm(value)) if bits == 32 => state.add(to, u64::from(value)),
                (BinOp::Sub, Src::Imm(value)) if bits == 32 => {
                    state.add(to, u64::from(value).wrapping_neg());
                }
                _ => return None,
            }
        }
        Op::Unary { op: UnOp::Inc, dst } => state.add(whole(dst)?, 1),
        Op::Unary { op: UnOp::Dec, dst } => state.add(whole(dst)?, u64::MAX),
        Op::Shift {
            op: ShiftOp::Shr,
            dst,
            count: Src::Imm(count),
        } => {
            let to = whole(dst)?;
            // A count of zero leaves the register and the flags.
            if count & 0x1f != 0 {
                state.shift_right(to, (count & 0x1f) as u8);
            }
        }
        _ => return None,
    }
    Some(())
}

fn condition(code: ConditionCode) -> Option<Condition> {
    Some(match code {
        ConditionCode::e => Condition::Equal,
        ConditionCode::ne => Condition::NotEqual,
        ConditionCode::b => Condition::Below,
        ConditionCode::ae => Condition::AboveEqual,
        ConditionCode::be => Condition::BelowEqual,
        ConditionCode::a => Condition::Above,
        ConditionCode::l => Condition::Less,
        ConditionCode::ge => Condition::GreaterEqual,
        ConditionCode::le => Condition::LessEqual,
        ConditionCode::g => Condition::Greater,
        ConditionCode::s => Condition::Negative,
        ConditionCode::ns => Condition::NotNegative,
        ConditionCode::o
        | ConditionCode::no
        | ConditionCode::p
        | ConditionCode::np
        | ConditionCode::None => return None,
    })
}

/// Work of leaving `state` by as many `ways` of a branch or of a table. They
/// have no value in common, so only one can hold both ends of what the tested
/// value may be, and leave two states. Each state reads its facts, the one of
/// the way included.
fn ways_work(state: &State, ways: usize) -> u64 {
    let facts = (state.facts() + 1).min(paths::MAX_FACTS);
    ((ways + 1) * facts) as u64 * STEP_WORK
}

/// What a search reads of an instruction, once.
#[derive(Clone, Copy)]
struct Read {
    effect: Effect,
    /// Positions of the kept instructions that it goes to.
    next: Option<u32>,
    taken: Option<u32>,
}

/// The kept set of a round, as `paths` sees it.
struct Machine<'m, 'a, 'b, 'c, 'd> {
    builder: &'m mut Builder<'a, 'b, 'c>,
    round: Round<'m>,
    transfers: &'m Transfers,
    decoder: &'m mut Decoder<'d>,
    /// The instructions already read for this site.
    code: Vec<(u32, Read)>,
    /// Work that the search may still do.
    left: u64,
}

impl Machine<'_, '_, '_, '_, '_> {
    fn search(&mut self, site: u32, selector: Gpr) -> Result<Option<(u64, RegionBound)>, CfgStop> {
        if !self.charge(SEARCH_WORK)? {
            return Ok(None);
        }
        let Some(bound) = paths::bound(self, site, selector, WIDTH, LIMITS)? else {
            return Ok(None);
        };
        debug_assert!(bound.steps <= LIMITS.steps && bound.states <= LIMITS.states);
        let units = bound.nodes.len() as u64 * (search_work(bound.cut.len()) + 1);
        if !self.charge(units)? {
            return Ok(None);
        }
        let Some(exits) = self.exits(&bound.nodes, site)? else {
            return Ok(None);
        };
        let region = RegionBound {
            site_rva: self.rva(site),
            low: bound.values.low as u32 as i32,
            exits: exits.lowest,
            more_exits: exits.more,
            stretch: self.stretch(&bound.nodes, &bound.cut)?,
        };
        Ok(Some((bound.values.len, region)))
    }

    /// The bytes of `nodes` where who goes in may bring another value. At a node
    /// of the `cut` any value gives the ones of the bound, and past its first
    /// byte the bytes are another instruction. A jump by a table is in it whole,
    /// since its bound says which values its own table has. The memory stays
    /// charged with the one of the builder.
    fn stretch(&mut self, nodes: &[u32], cut: &[u32]) -> Result<Vec<(u32, u32)>, CfgStop> {
        let mut ranges = [(0, 0); LIMITS.nodes];
        let mut kept = 0;
        for &node in nodes {
            let rva = self.rva(node);
            let record = &self.round.resolution.records[node as usize];
            let end = record.end(rva);
            let any = cut.binary_search(&node).is_ok() && record.table().is_none();
            let from = rva + u32::from(any);
            if from == end {
                continue;
            }
            if kept > 0 && ranges[kept - 1].1 >= from {
                ranges[kept - 1].1 = end;
                continue;
            }
            ranges[kept] = (from, end);
            kept += 1;
        }
        let bytes = kept * size_of::<(u32, u32)>();
        self.builder.temp_reserve(bytes as u64)?;
        let mut stretch = Vec::with_capacity(kept);
        stretch.extend_from_slice(&ranges[..kept]);
        Ok(stretch)
    }

    /// Takes `units` from what the search may do. False, with nothing taken,
    /// when it has less.
    fn take(&mut self, units: u64) -> bool {
        let Some(left) = self.left.checked_sub(units) else {
            self.ended(Ceiling::Work);
            return false;
        };
        self.left = left;
        true
    }

    fn charge(&mut self, units: u64) -> Result<bool, CfgStop> {
        if !self.take(units) {
            return Ok(false);
        }
        self.builder.budget.charge_reserved_work(units)?;
        Ok(true)
    }

    fn rva(&self, node: u32) -> u32 {
        self.round.resolution.keys[node as usize]
    }

    fn read(&mut self, node: u32) -> Result<Option<Read>, CfgStop> {
        if let Some((_, read)) = self.code.iter().find(|(known, _)| *known == node) {
            return Ok(Some(*read));
        }
        let resolution = self.round.resolution;
        // The decoder charges the budget itself.
        if !self.charge(2 * search_work(resolution.keys.len()))? || !self.take(DECODE_WORK) {
            return Ok(None);
        }
        let rva = self.rva(node);
        let Some(instruction) = self.builder.redecode(self.decoder, rva)? else {
            return Ok(None);
        };
        let record = resolution.records[node as usize];
        let kept = |rva| resolution.position(rva).map(|index| index as u32);
        let read = Read {
            effect: Effect::of(&instruction),
            next: record
                .falls_through()
                .then(|| record.end(rva))
                .and_then(kept),
            taken: record.followed_branch().and_then(kept),
        };
        self.code.push((node, read));
        Ok(Some(read))
    }

    /// One state for each run of entries of an active table with the same
    /// target in the region, at most `room` of them. Nothing is known when the
    /// table or the selector is out of reach.
    fn table_edges(
        &mut self,
        node: u32,
        state: &State,
        region: &Region<'_>,
        room: usize,
    ) -> Result<Step, CfgStop> {
        let site = self.rva(node);
        let tables = self.round.current;
        let searches = search_work(tables.records.len()) + search_work(tables.bounds.len());
        if !self.charge(searches)? {
            return Ok(Step::Unknown);
        }
        let Some(record) = tables.record(site).filter(|record| record.reason.is_none()) else {
            // No active table, no edge.
            return Ok(Step::Next(Vec::new()));
        };
        let targets = tables.targets(record);
        let units = (LIMITS.nodes as u64).saturating_mul(search_work(targets.len()));
        if !self.charge(units)? {
            return Ok(Step::Unknown);
        }
        let base = self.builder.image.image_base().0 as u32;
        let inner: Vec<(u32, u32)> = region
            .inner()
            .map(|node| (self.rva(node), node))
            .filter(|(rva, _)| targets.binary_search(rva).is_ok())
            .map(|(rva, node)| (base.wrapping_add(rva), node))
            .collect();
        if inner.is_empty() {
            return Ok(Step::Next(Vec::new()));
        }
        let form = self.round.resolution.records[node as usize].table();
        let Some(selector) = form.and_then(|form| gpr(form.index())) else {
            return Ok(Step::Unknown);
        };
        if record.index_rva != 0
            || !self.charge(u64::from(record.entries).saturating_mul(TABLE_ENTRY_WORK))?
        {
            return Ok(Step::Unknown);
        }
        let image = self.builder.image;
        let section = image.section_at(Rva(site)).map(|section| section.rva);
        let Ok(bytes) = table_bytes(image, record.table_rva, record.entries * 4, section) else {
            return Ok(Step::Unknown);
        };
        let low = tables.low(site) as u32;
        let mut runs: Vec<(u32, Arc)> = Vec::new();
        let mut before = None;
        for (entry, chunk) in bytes.as_chunks::<4>().0.iter().enumerate() {
            let target = u32::from_le_bytes(*chunk);
            let to = inner
                .binary_search_by_key(&target, |&(va, _)| va)
                .ok()
                .map(|at| inner[at].1);
            if let Some(to) = to {
                if before != Some(to) {
                    if runs.len() == room {
                        return Ok(Step::Ended(Ceiling::States));
                    }
                    let low = u64::from(low.wrapping_add(entry as u32));
                    runs.push((to, Arc { low, len: 0 }));
                }
                if let Some((_, arc)) = runs.last_mut() {
                    arc.len += 1;
                }
            }
            before = to;
        }
        if !self.charge(ways_work(state, runs.len()))? {
            return Ok(Step::Unknown);
        }
        let mut edges = Vec::with_capacity(runs.len() + 1);
        for (to, arc) in runs {
            match state.within(selector, &[arc]) {
                When::States(states) => edges.extend(states.into_iter().map(|state| (to, state))),
                When::Above => return Ok(Step::Above),
                When::Unknown => return Ok(Step::Unknown),
                When::Full => return Ok(Step::Ended(Ceiling::Facts)),
            }
        }
        Ok(Step::Next(edges))
    }

    /// Where the region `nodes` is left without the jump at `site`, by
    /// address, whether the instruction there is kept or not. `None` when the
    /// search may not do more.
    fn exits(&mut self, nodes: &[u32], site: u32) -> Result<Option<Exits>, CfgStop> {
        let tables = self.round.current;
        let mut exits = Exits::default();
        for &node in nodes {
            if node == site {
                continue;
            }
            if !self.charge(search_work(tables.records.len()))? {
                return Ok(None);
            }
            let rva = self.rva(node);
            let table = tables.record(rva).filter(|record| record.reason.is_none());
            let targets = table.map_or(&[][..], |table| tables.targets(table));
            let units = (2 + targets.len() as u64).saturating_mul(search_work(nodes.len()));
            if !self.charge(units)? {
                return Ok(None);
            }
            let record = self.round.resolution.records[node as usize];
            let branch = matches!(
                record.flow,
                FlowControl::ConditionalBranch | FlowControl::UnconditionalBranch
            )
            .then_some(record.target)
            .flatten();
            let next = record.falls_through().then(|| record.end(rva));
            for to in branch
                .into_iter()
                .chain(next)
                .chain(targets.iter().copied())
            {
                let inside = nodes
                    .binary_search_by_key(&to, |&node| self.rva(node))
                    .is_ok();
                if !inside {
                    exits.add(to);
                }
            }
        }
        Ok(Some(exits))
    }
}

impl paths::Host for Machine<'_, '_, '_, '_, '_> {
    type Stop = CfgStop;

    fn ended(&mut self, ceiling: Ceiling) {
        self.builder.come_to(match ceiling {
            Ceiling::Entries => CfgResource::TableEntries,
            Ceiling::Nodes
            | Ceiling::Steps
            | Ceiling::States
            | Ceiling::Runs
            | Ceiling::Facts
            | Ceiling::Work => CfgResource::BoundSearch,
        });
    }

    fn entry(&mut self, node: u32) -> Result<Option<Entry>, CfgStop> {
        let rva = self.rva(node);
        let Transfers { entered, .. } = self.transfers;
        let index = self.builder.index;
        let units = search_work(entered.len()) + search_work(index.starts().len());
        if !self.charge(units)? {
            return Ok(None);
        }
        let va = Va(self.builder.image.image_base().0 + u64::from(rva));
        // A strong start is entered by the callers of another function, and the
        // entry point by the loader.
        let unseen = rva == self.builder.start_rva
            || self.builder.image.entry_point() == Some(va)
            || entered.binary_search(&rva).is_ok()
            || index
                .start(va)
                .is_some_and(|start| start.evidence.contains(STRONG_TRANSFER_EVIDENCE));
        Ok(Some(if unseen { Entry::Unseen } else { Entry::Edges }))
    }

    fn predecessors(&mut self, node: u32, most: usize) -> Result<Option<Vec<u32>>, CfgStop> {
        let Transfers { jumps, .. } = self.transfers;
        // The search, and the fall from the instruction before.
        let units = search_work(jumps.len()) + u64::from(MAX_INSTRUCTION_BYTES);
        if !self.charge(units)? {
            return Ok(None);
        }
        let rva = self.rva(node);
        let first = jumps.partition_point(|&(target, _)| target < rva);
        let into = jumps[first..].iter().take(most + 1);
        let count = into.take_while(|&&(target, _)| target == rva).count();
        if count > most {
            self.ended(Ceiling::Nodes);
            return Ok(None);
        }
        if !self.charge(2 * count as u64)? {
            return Ok(None);
        }
        let mut before: Vec<u32> = jumps[first..first + count]
            .iter()
            .map(|&(_, from)| from)
            .collect();
        let resolution = self.round.resolution;
        if let Some(previous) = resolution.previous_kept(node as usize) {
            let record = resolution.records[previous];
            let falls = record.falls_through() && record.end(resolution.keys[previous]) == rva;
            if falls && !before.contains(&(previous as u32)) {
                before.push(previous as u32);
            }
        }
        Ok(Some(before))
    }

    fn pay(&mut self, work: Work) -> Result<bool, CfgStop> {
        self.charge(match work {
            Work::Step => STEP_WORK,
            Work::Compare(states) => states as u64 * COMPARE_WORK,
            Work::Arrival(facts) => facts.max(1) as u64 * ARRIVAL_WORK,
        })
    }

    fn step(
        &mut self,
        node: u32,
        state: &State,
        region: &Region<'_>,
        room: usize,
    ) -> Result<Step, CfgStop> {
        let Some(read) = self.read(node)? else {
            return Ok(Step::Unknown);
        };
        let next = read.next.filter(|&to| region.goes_on(to));
        let taken = read.taken.filter(|&to| region.goes_on(to));
        let record = self.round.resolution.records[node as usize];
        match record.flow {
            FlowControl::ConditionalBranch => {
                let condition = condition(record.condition);
                let Some(condition) = condition.filter(|_| read.effect.keeps_all()) else {
                    return Ok(Step::Unknown);
                };
                let ways = usize::from(taken.is_some()) + usize::from(next.is_some());
                if !self.charge(ways_work(state, ways))? {
                    return Ok(Step::Unknown);
                }
                let mut edges = Vec::new();
                for (to, condition) in [(taken, condition), (next, condition.negated())] {
                    let Some(to) = to else {
                        continue;
                    };
                    match state.when(condition) {
                        When::States(states) => {
                            edges.extend(states.into_iter().map(|state| (to, state)));
                        }
                        When::Above => return Ok(Step::Above),
                        When::Unknown => return Ok(Step::Unknown),
                        When::Full => return Ok(Step::Ended(Ceiling::Facts)),
                    }
                }
                Ok(Step::Next(edges))
            }
            FlowControl::UnconditionalBranch => Ok(Step::Next(
                taken.map(|to| (to, *state)).into_iter().collect(),
            )),
            FlowControl::IndirectBranch => self.table_edges(node, state, region, room),
            FlowControl::Next if !read.effect.hands_over => {
                let Some(next) = next else {
                    return Ok(Step::Next(Vec::new()));
                };
                let mut after = *state;
                read.effect.apply(&mut after);
                Ok(Step::Next(vec![(next, after)]))
            }
            // A call may change every register, and it may have tested what it
            // returns. A bound that holds after it needs nothing from above.
            _ if next.is_some() => Ok(Step::Unknown),
            _ => Ok(Step::Next(Vec::new())),
        }
    }
}
