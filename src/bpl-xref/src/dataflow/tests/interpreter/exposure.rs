//! The classes and the exposure against concrete executions.
//!
//! The machine marks what is derived from the stack pointer of the function and did not leave.
//! When the function writes a marked value, puts it in another register or gives it to a
//! callee, the copy loses its mark and the value joins the ones that left, which the callees may
//! write through and give back. After each operation a marked register has a class that says so,
//! a marked place in the memory is one of a record that the flow knows, and what the addresses
//! that left reach is exposed.
//!
//! The machine also keeps for which offsets the stack stayed below them, but for what the
//! function itself raised. A push over one of those from an unknown stack pointer must find its
//! space given back.

use super::super::exposure::{Solution, random_positions, random_program};
use super::notes::string_instruction;
use super::*;
use crate::dataflow::frame::classes::{self, Class};
use crate::dataflow::frame::events::{EventKind, Spot};
use crate::dataflow::frame::exposure::{Exposed, Pass};
use crate::dataflow::frame::space::Space;
use crate::dataflow::transfer::Op;

/// The offsets of the stack that the ground truth follows.
const OFFSETS: std::ops::Range<i64> = -160..64;
/// The offset of the EBP that the function saves.
const SAVED: i64 = -4;

#[derive(Debug, Default)]
struct Seen {
    /// Marked registers of the function and leftovers, after an operation.
    own: u64,
    leftover: u64,
    /// Positions that an address reaches and others.
    reached: u64,
    spared: u64,
    /// Records that stayed out of the reach of the addresses that left.
    records: u64,
    /// Pushes from an unknown place over a position, by whether it was still the function's.
    over_given: u64,
    over_other: u64,
    handlers: u64,
    /// Records of constructors, and those that the function took out.
    constructors: u64,
    unlinked: u64,
    /// Paths that ended because a name of the answer was false.
    past: u64,
    excused: u64,
}

/// An execution, with what the function gave away.
struct Run {
    machine: Machine,
    /// The addresses of the frame that left, and whether each was the frame pointer.
    gone: Vec<(u32, bool)>,
    /// Something that is no whole address left.
    vague: bool,
    /// The registers that hold a frame address that the function did not put there for anyone,
    /// or that already left.
    idle: [bool; GPRS],
    /// By offset, whether the stack stayed below it, but for what the function raised.
    below: Vec<bool>,
    /// By offset, whether something of an unknown place was put above it for another reason.
    under: Vec<bool>,
    /// The places of the records that are open.
    records: HashSet<u32>,
}

impl Run {
    fn new(random: &mut Random) -> Self {
        let mut machine = Machine::new(random);
        machine.clean = true;
        machine.xmm.1 = false;
        machine.down = random.coin(2);
        machine.write(THREAD, 4, 0xffff_ffff, false, false);
        machine.write(THREAD + 0x18, 4, THREAD, false, false);
        Run {
            machine,
            gone: Vec::new(),
            vague: false,
            idle: [false; GPRS],
            below: vec![false; OFFSETS.count()],
            under: vec![false; OFFSETS.count()],
            records: HashSet::new(),
        }
    }

    fn offset(&self, address: u32) -> i64 {
        i64::from(address.wrapping_sub(self.machine.entry_esp()) as i32)
    }

    fn esp(&self) -> i64 {
        self.offset(self.machine.regs[usize::from(ESP)])
    }

    fn under(&self, offset: i64) -> bool {
        offset < OFFSETS.start
            || OFFSETS.contains(&offset) && self.under[(offset - OFFSETS.start) as usize]
    }

    /// `value` leaves while EBP is `frame`.
    fn leaves(&mut self, value: u32, frame: u32) {
        let left = (value, value == frame);
        if !self.gone.contains(&left) {
            self.gone.push(left);
        }
    }

    /// Whether the address that left at `from` reaches some of the bytes from `at` on.
    fn reaches(from: i64, at: i64, bytes: i64) -> bool {
        at + bytes > from && (from >= SAVED || at < SAVED)
    }

    /// Something is written from an unknown stack pointer at the offsets of `range`.
    fn cover(&mut self, range: std::ops::Range<i64>) {
        for offset in OFFSETS.filter(|&offset| offset < range.end) {
            let at = (offset - OFFSETS.start) as usize;
            if !self.below[at] {
                self.under[at] = true;
            }
            if offset + 3 >= range.start {
                self.below[at] = false;
            }
        }
    }

    /// Who is not the function raises the stack to the offset `to`.
    fn raised(&mut self, to: i64) {
        for offset in OFFSETS.filter(|&offset| offset < to) {
            self.below[(offset - OFFSETS.start) as usize] = false;
        }
    }

    /// `ClassCreate` puts the link, its handler, EBP and the object where ESP is, and `fs:[0]` has
    /// that place.
    fn links(&mut self, random: &mut Random) {
        let place = self.machine.regs[usize::from(ESP)];
        self.machine.in_callee = true;
        let (link, frame) = self.machine.read(THREAD, 4, random);
        let ebp = usize::from(EBP);
        let values = [
            (link, frame),
            (0x40_4000, false),
            (self.machine.regs[ebp], self.machine.frame[ebp]),
            (random.imm32(), false),
        ];
        for (at, (value, frame)) in (0..).zip(values) {
            let address = place.wrapping_add(4 * at);
            self.machine.write(address, 4, value, frame, true);
        }
        self.machine.write(THREAD, 4, place, true, false);
        self.machine.in_callee = false;
    }

    /// A callee that writes and gives back only what it got. `None` when the path ends.
    fn call(
        &mut self,
        summary: &CallSummary,
        given: [Class; GPRS],
        broken: HypothesisSet,
        random: &mut Random,
    ) -> Option<()> {
        for reg in [EAX, ECX, EDX].map(usize::from) {
            if self.machine.frame[reg] {
                let value = self.machine.regs[reg];
                if given[reg] == Class::Own {
                    self.leaves(value, self.machine.regs[usize::from(EBP)]);
                } else {
                    assert!(self.idle[reg], "a callee gets {value:#x} as a leftover");
                }
                self.idle[reg] = true;
            }
        }
        self.vague |= summary.caller_frame;
        let breaks = |set: HypothesisSet| set.iter().any(|one| broken.contains(one));
        let esp = self.machine.regs[usize::from(ESP)];
        self.machine.in_callee = true;
        for offset in 1..=10 {
            let value = random.imm32();
            self.machine
                .write(esp.wrapping_sub(4 * offset), 4, value, false, true);
        }
        for _ in 0..2 {
            let from = match self.gone.len() as u64 {
                _ if self.vague => self.machine.entry_esp().wrapping_sub(80),
                0 => break,
                count => self.gone[random.below(count) as usize].0,
            };
            let at = from.wrapping_add(random.below(48) as u32);
            if self.vague || Self::reaches(self.offset(from), self.offset(at), 1) {
                self.machine
                    .write(at, 1, random.next() as u32 & 0xff, false, true);
            }
        }
        self.machine.in_callee = false;
        if summary.flow != CallFlow::Returns && random.coin(8) {
            return None;
        }
        let destroyed = (summary.clobbers.0 | summary.result.0) as u8;
        for reg in (0..GPRS as Gpr).filter(|&reg| reg != ESP) {
            let mut kept = summary.preserved.iter().filter(|(one, _)| *one == reg);
            let result = match self.gone.len() as u64 {
                count if count > 0 && random.coin(2) => {
                    let from = self.gone[random.below(count) as usize].0;
                    from.wrapping_add(4 * random.below(4) as u32)
                }
                _ => random.imm32(),
            };
            let at = usize::from(reg);
            if destroyed & 1 << reg == 0
                && let Some(&(_, preservation)) = kept.next()
            {
                if breaks(preservation.hypotheses()) && random.coin(2) {
                    let delta = (4 * random.below(9) as u32).wrapping_sub(16);
                    self.machine.regs[at] = self.machine.regs[at].wrapping_add(delta);
                }
            } else if reg == EAX || random.coin(2) {
                self.machine.regs[at] = result;
                self.machine.frame[at] = false;
            }
        }
        let before = self.esp();
        let removed = match summary.stack {
            StackDelta::CalleePops(bytes) => {
                let extra = breaks(summary.stack_hypotheses) && random.coin(2);
                i64::from(bytes) + if extra { 4 } else { 0 }
            }
            StackDelta::Unknown => 4 * random.below(5) as i64,
            StackDelta::LinksFrame => {
                self.links(random);
                0
            }
        };
        self.raised(before + removed);
        let esp = &mut self.machine.regs[usize::from(ESP)];
        *esp = esp.wrapping_add(removed as u32);
        Some(())
    }

    /// The handler starts with what the RTL left.
    fn handle(&mut self, random: &mut Random) {
        let entry = self.machine.entry_esp();
        for reg in 0..GPRS {
            let frame = random.coin(2);
            self.machine.frame[reg] = frame;
            self.machine.regs[reg] = match frame {
                true => entry.wrapping_sub(4 * random.below(24) as u32),
                false => random.imm32(),
            };
        }
        for (reg, offset) in [(ESP, 64 + 4 * random.below(8) as u32), (EBP, 4)] {
            self.machine.frame[usize::from(reg)] = true;
            self.machine.regs[usize::from(reg)] = entry.wrapping_sub(offset);
        }
        self.idle = [true; GPRS];
        self.raised(OFFSETS.end);
    }

    /// What must hold after an operation, `None` when the path ends there.
    fn check(
        &mut self,
        after: &[Class; GPRS],
        exposed: &Exposed,
        positions: &[i32],
        through: bool,
        records: bool,
        seen: &mut Seen,
    ) -> Result<Option<()>, String> {
        let loads = self.machine.accesses.iter();
        let mut loads = loads.filter(|one| !one.write && one.frame).peekable();
        let loaded = loads.peek().is_some();
        // The stack went above the position that the function reads.
        let under = loads.any(|one| self.under(self.offset(one.address)));
        for reg in (0..GPRS).filter(|&reg| reg != usize::from(ESP)) {
            if !self.machine.frame[reg] {
                continue;
            }
            match after[reg] {
                Class::Own => seen.own += 1,
                Class::Leftover => seen.leftover += 1,
                // Who has everything has what the records keep.
                Class::Foreign if loaded && exposed.all => self.machine.frame[reg] = false,
                // A pointer that came back was moved out of the block that it is in.
                Class::Foreign if loaded && (through || under) => {
                    seen.past += 1;
                    return Ok(None);
                }
                Class::Foreign => return Err(format!("register {reg} has a frame address")),
            }
        }
        if exposed.all {
            return Ok(Some(()));
        }
        if self.vague {
            return Err("something of the frame left".into());
        }
        let entry = self.machine.entry_esp();
        let kept = |at: &i64| {
            let byte = self.machine.memory.get(&entry.wrapping_add(*at as u32));
            byte.is_some_and(|byte| byte.frame)
        };
        let kept: Vec<i64> = match records {
            true => OFFSETS.filter(kept).collect(),
            false => Vec::new(),
        };
        for &(value, frame) in &self.gone {
            let from = self.offset(value);
            if frame {
                return Err("the frame pointer left".into());
            }
            if kept.iter().any(|&at| Self::reaches(from, at, 1)) {
                if self.under(from) {
                    seen.past += 1;
                    return Ok(None);
                }
                return Err(format!("a record is in the reach of {from}"));
            }
            for (at, &position) in positions.iter().enumerate() {
                let bit = |bits: u64| bits & 1 << at != 0;
                if Self::reaches(from, position.into(), 4) {
                    seen.reached += 1;
                    if !bit(exposed.positions) {
                        return Err(format!("{from} reaches {position}"));
                    }
                } else if !bit(exposed.positions) {
                    seen.spared += 1;
                    if !bit(exposed.spared) {
                        return Err(format!("nothing tells that {from} spares {position}"));
                    }
                }
            }
        }
        seen.records += u64::from(!kept.is_empty() && !self.gone.is_empty());
        Ok(Some(()))
    }
}

/// Runs `sample` along random paths.
fn check_paths(
    sample: &Sample,
    paths: u32,
    broken: HypothesisSet,
    random: &mut Random,
    seen: &mut Seen,
) -> Result<(), String> {
    let program = &sample.program;
    let solution = Solution::of(sample);
    let code = solution.code();
    let space = Space::of(code, &mut Unmetered).unwrap();
    let classes = classes::classes(code, &space, &mut Unmetered).unwrap();
    let pass = Pass::new(code, &space, &classes, &mut Unmetered).unwrap();
    let positions = random_positions(random, 12);
    let exposure = pass.expose(&positions, &mut Unmetered).unwrap();
    let openings: HashSet<u32> = solution.frames.iter().map(|frame| frame.open_rva).collect();
    // The four operations of each opening leave nothing out.
    let opens =
        |op: usize| (0..4).any(|back| back <= op && openings.contains(&program.sites[op - back]));
    let calls = |op: &Op| matches!(op, Op::Call { .. });
    let steps = |block| {
        let mut steps = Vec::new();
        pass.walk(&exposure, block, &positions, |step, exposed, given| {
            steps.push((
                step.events.to_vec(),
                step.before,
                step.after,
                *exposed,
                given,
            ));
        });
        steps
    };
    let steps: Vec<_> = (0..program.blocks.len()).map(steps).collect();
    for _ in 0..paths {
        let mut run = Run::new(random);
        let mut at = program.entry as usize;
        'path: for _ in 0..12 {
            let block = &program.blocks[at];
            let steps = &steps[at];
            // Where the stack was the last time that the offsets above it were its own.
            let mut lowest = i32::MAX;
            let mut last = space.entry(at);
            let state = &code.solved.states[at];
            let mut known = match state.reg(ESP).kind() {
                Kind::Entry { reg: ESP, delta } => Some(delta),
                _ => None,
            };
            for (index, instruction) in sample.code[at].iter().enumerate() {
                let op = block.first_op as usize + index;
                let (events, before, after, exposed, given) = &steps[index];
                let frame = run.machine.regs[usize::from(EBP)];
                let excused = exposed.hypotheses.iter().any(|one| broken.contains(one));
                let context = |error| {
                    format!(
                        "{error}, operation {op}, {:?}, broken {broken:?}, positions \
                         {positions:?}, {exposed:?}, before {before:?}, after {after:?}",
                        instruction.code
                    )
                };
                // What an unknown stack pointer puts over a position of the function.
                let covered = |run: &mut Run, range: std::ops::Range<i64>, seen: &mut Seen| {
                    for position in positions.iter().map(|&position| i64::from(position)) {
                        if position + 3 < range.start || position >= range.end {
                            continue;
                        }
                        let given = position < last;
                        let below = run.below[(position - OFFSETS.start) as usize];
                        seen.over_given += u64::from(below && given);
                        seen.over_other += u64::from(!below);
                        if below && !given && broken.is_empty() {
                            return Err(format!("a push is over {position}"));
                        }
                    }
                    run.cover(range);
                    Ok(())
                };
                run.machine.accesses.clear();
                match program.ops[op] {
                    Op::Call { summary } => {
                        let summary = &program.summaries[summary as usize];
                        if known.is_none() {
                            let esp = run.esp();
                            let record = match summary.stack {
                                StackDelta::LinksFrame => 16,
                                _ => 0,
                            };
                            covered(&mut run, esp - 40..esp + record, seen).map_err(context)?;
                        }
                        if run.call(summary, *before, broken, random).is_none() {
                            break 'path;
                        }
                    }
                    Op::Ret { pop } => {
                        // No variable is where the function put the address that it goes to.
                        let esp = run.esp();
                        for offset in esp..esp + 4 {
                            if OFFSETS.contains(&offset) {
                                run.below[(offset - OFFSETS.start) as usize] = false;
                            }
                        }
                        let esp = &mut run.machine.regs[usize::from(ESP)];
                        *esp = esp.wrapping_add(4 + u32::from(pop));
                    }
                    _ => {
                        let mut call = 0;
                        run.machine
                            .step(instruction, &[], &mut call, broken, random);
                    }
                }
                // Elsewhere is memory that other registers may point to.
                if !(-4096..=i64::from(ARGS)).contains(&run.esp()) {
                    break 'path;
                }
                let mut through = false;
                for event in events {
                    match event.kind {
                        EventKind::Read {
                            spot: Spot::Through { regs, .. },
                            ..
                        } => {
                            let mut used = (0..GPRS).filter(|&reg| regs & 1 << reg != 0);
                            through |= used.all(|reg| before[reg] == Class::Foreign);
                        }
                        EventKind::Write {
                            spot, pushed: true, ..
                        } if !matches!(spot, Spot::At(_)) => {
                            let writes = run.machine.accesses.iter().filter(|one| one.write);
                            let writes: Vec<i64> =
                                writes.map(|one| run.offset(one.address)).collect();
                            for at in writes {
                                covered(&mut run, at..at + 4, seen).map_err(context)?;
                            }
                        }
                        EventKind::Open { frame, .. } => {
                            seen.constructors += u64::from(frame.is_none());
                            run.records.insert(run.machine.regs[usize::from(ESP)]);
                        }
                        EventKind::Close { at } => {
                            let place = run.machine.regs[usize::from(ESP)].wrapping_sub(12);
                            // The three pops found no record.
                            if !run.records.remove(&place) && at.is_none() && space.only_records() {
                                seen.past += 1;
                                break 'path;
                            }
                        }
                        EventKind::Stack { to, .. } => known = to,
                        _ => {}
                    }
                }
                // The constructor takes its record out.
                if matches!(program.ops[op], Op::Pop { dst: None, .. })
                    && run.machine.accesses.iter().any(|one| one.address == THREAD)
                {
                    let place = run.machine.regs[usize::from(ESP)].wrapping_sub(4);
                    seen.unlinked += u64::from(run.records.remove(&place));
                }
                let closes = events
                    .iter()
                    .any(|event| matches!(event.kind, EventKind::Close { .. }));
                if !closes && !opens(op) && !calls(&program.ops[op]) {
                    for access in run
                        .machine
                        .accesses
                        .clone()
                        .iter()
                        .filter(|one| one.write && one.frame)
                    {
                        if access.size == 4 {
                            run.leaves(access.value, frame);
                        } else {
                            run.vague = true;
                        }
                        for byte in 0..access.size {
                            let address = access.address.wrapping_add(byte);
                            if let Some(byte) = run.machine.memory.get_mut(&address) {
                                byte.frame = false;
                            }
                        }
                    }
                    if std::mem::take(&mut run.machine.xmm.1) {
                        run.leaves(run.machine.xmm.0, frame);
                    }
                    for reg in 0..GPRS {
                        // Setting one byte of it for the callee keeps the rest as it was.
                        run.idle[reg] &= [before, after].map(|of| of[reg]) == [Class::Leftover; 2];
                    }
                }
                if closes {
                    for reg in [ECX, EDX] {
                        run.idle[usize::from(reg)] = true;
                    }
                }
                if known.is_none() {
                    lowest = i32::MAX;
                }
                if let Some(known) = known
                    && known != lowest
                {
                    lowest = known;
                    for offset in OFFSETS.filter(|&offset| offset >= i64::from(known)) {
                        run.below[(offset - OFFSETS.start) as usize] = true;
                    }
                }
                if excused {
                    seen.excused += 1;
                    break 'path;
                }
                // An opening is done with its last operation.
                let done = !opens(op)
                    || events
                        .iter()
                        .any(|event| matches!(event.kind, EventKind::Open { .. }));
                let checked = run.check(after, exposed, &positions, through, done, seen);
                let checked = checked.map_err(|error| {
                    let (accesses, entry) = (&run.machine.accesses, run.machine.entry_esp());
                    format!("{error}, {events:?}, {accesses:x?} from {entry:#x}")
                });
                if checked.map_err(context)?.is_none() {
                    break 'path;
                }
                last = *given;
            }
            let succs = program.succs(block);
            if succs.is_empty() {
                break;
            }
            let succ = succs[random.below(succs.len() as u64) as usize];
            if succ.exceptional {
                seen.handlers += 1;
                run.handle(random);
            }
            at = succ.target as usize;
        }
    }
    Ok(())
}

/// A program of any instruction after a frame, with some records.
fn other_program(random: &mut Random) -> Sample {
    let (mut blocks, succs, summaries) = random_blocks(random);
    let open: [&[u8]; 5] = [
        &[0x31, 0xc0],
        &[0x55],
        &[0x68, 0, 0x40, 0x40, 0],
        &[0x64, 0xff, 0x30],
        &[0x64, 0x89, 0x20],
    ];
    let close: [&[u8]; 5] = [
        &[0x31, 0xc0],
        &[0x5a],
        &[0x59],
        &[0x59],
        &[0x64, 0x89, 0x10],
    ];
    for block in &mut blocks {
        for piece in [open, close] {
            if random.coin(3) {
                let at = random.below(block.len() as u64 + 1) as usize;
                block.splice(at..at, piece.map(<[u8]>::to_vec));
            }
        }
        for _ in 0..random.below(3) {
            let at = random.below(block.len() as u64 + 1) as usize;
            block.insert(at, string_instruction(random));
        }
    }
    // A constructor makes room for its record right before the call.
    let mut calls = summaries.iter();
    for block in &mut blocks {
        for at in (0..block.len()).rev() {
            if block[at][0] == 0xe8 && calls.next_back().unwrap().stack == StackDelta::LinksFrame {
                block.insert(at, vec![0x83, 0xc4, 0xf0]);
            }
        }
    }
    let start: [&[u8]; 3] = [&[0x55], &[0x89, 0xe5], &[0x83, 0xec, 32]];
    blocks[0].splice(0..0, start.map(<[u8]>::to_vec));
    build(&blocks, &succs, summaries)
}

#[test]
fn the_classes_and_the_exposure_hold_on_concrete_executions() {
    let mut random = Random(0x2c71_9ae5_60d3_4b8f);
    let mut seen = Seen::default();
    for program in 0..3_000 {
        let sample = if random.coin(2) {
            random_program(&mut random)
        } else {
            other_program(&mut random)
        };
        if Solution::of(&sample).events.segments_change() {
            continue;
        }
        for broken in [
            HypothesisSet::EMPTY,
            HypothesisSet::of(Hypothesis::AbiAssumed),
            HypothesisSet::of(Hypothesis::RtlMeasured),
            HypothesisSet::ALL,
        ] {
            if let Err(error) = check_paths(&sample, 3, broken, &mut random, &mut seen) {
                panic!(
                    "program {program}: {error}\n{}",
                    super::frame::listing(&sample)
                );
            }
        }
    }
    eprintln!("classes and exposure on concrete executions: {seen:?}");
    let counts = [
        seen.own,
        seen.leftover,
        seen.reached,
        seen.spared,
        seen.records,
        seen.over_given,
        seen.over_other,
        seen.handlers,
        seen.constructors,
        seen.unlinked,
        seen.past,
        seen.excused,
    ];
    assert!(counts.iter().all(|&count| count > 300), "{seen:?}");
}
