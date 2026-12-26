//! The classes and the exposure against concrete executions.
//!
//! The machine marks what is derived from the stack pointer of the function and did not leave.
//! When the function writes a marked value, puts it in another register or gives it to a
//! callee, the copy loses its mark and the value joins the ones that left, which the callees may
//! write through and give back. After each operation a marked register has a class that says so,
//! a marked place in the memory is one of a record that the flow knows, and what the addresses
//! that left reach is exposed.
//!
//! What the pass says rests on the phrases of its names and on one condition. The machine keeps
//! who last wrote each offset ([`Writer`]) and which records are linked. A path may end before the
//! program does only where that shows which of them it broke ([`Lapse`]), or which hypothesis, and
//! only where the answer lists it. The test counts each.

use super::super::exposure::{Solution, blocks, random_positions, random_program};
use super::notes::string_instruction;
use super::*;
use crate::dataflow::domain::{EBX, EDI, ESI};
use crate::dataflow::frame::classes::{self, Class};
use crate::dataflow::frame::events::{EventKind, PUSHED, Spot};
use crate::dataflow::frame::exposure::{Exposed, Pass};
use crate::dataflow::frame::space::Space;
use crate::dataflow::transfer::Op;

/// The offsets of the stack that the ground truth follows. A path ends before it leaves them.
const OFFSETS: std::ops::Range<i64> = -768..64;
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
    handlers: u64,
    /// Records of constructors, and those that the function took out.
    constructors: u64,
    unlinked: u64,
    /// Paths that ended because a hypothesis of the answer was false.
    excused: u64,
    /// Paths that ended because of each [`Lapse`].
    lapses: [u64; 3],
    /// Handlers that no linked record leads to.
    impossible: u64,
}

/// Who last wrote a byte.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Writer {
    Function,
    /// The pushes of a record, with ESP known or not.
    Record {
        placed: bool,
    },
    /// A callee or the RTL, in stack of its own, while the function knows ESP or not.
    Callee {
        placed: bool,
    },
}

/// What an execution broke of what the pass supposes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Lapse {
    /// `StackBelowLocals`. While ESP is not known, the function reads what a push, a callee or the
    /// RTL left, gives away the address of a linked record, or closes what is not one.
    Below,
    /// `UpwardBlocks`. A pointer that came back was moved out of its block.
    Block,
    /// The condition of every answer. What a callee or a record left in a position is used as an
    /// address.
    Stale,
}

struct Record {
    /// `ClassCreate` linked it for a constructor, with one dword more.
    constructor: bool,
    place: u32,
}

/// An execution, with what the function gave away.
struct Run {
    machine: Machine,
    /// The addresses of the frame that left.
    gone: Vec<u32>,
    /// Something that is no whole address left.
    vague: bool,
    /// The registers that hold a frame address that the function did not put there for anyone,
    /// or that already left.
    idle: [bool; GPRS],
    writers: Vec<Option<Writer>>,
    /// The records that are linked, the newest one last.
    records: Vec<Record>,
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
            writers: OFFSETS.map(|_| None).collect(),
            records: Vec::new(),
        }
    }

    fn offset(&self, address: u32) -> i64 {
        i64::from(address.wrapping_sub(self.machine.entry_esp()) as i32)
    }

    fn esp(&self) -> i64 {
        self.offset(self.machine.regs[usize::from(ESP)])
    }

    /// `value` leaves.
    fn leaves(&mut self, value: u32) {
        if !self.gone.contains(&value) {
            self.gone.push(value);
        }
    }

    /// Whether the address that left at `from` reaches some of the bytes from `at` on.
    fn reaches(from: i64, at: i64, bytes: i64) -> bool {
        at + bytes > from && (from >= SAVED || at < SAVED)
    }

    /// Whether some address that left reaches the bytes.
    fn left(&self, at: i64, bytes: i64) -> bool {
        let mut gone = self.gone.iter();
        gone.any(|&value| Self::reaches(self.offset(value), at, bytes))
    }

    /// Someone writes the bytes from `offset` on.
    fn writes(&mut self, offset: i64, bytes: u32, by: Writer) {
        for offset in offset..offset + i64::from(bytes) {
            let at = usize::try_from(offset - OFFSETS.start).ok();
            if let Some(writer) = at.and_then(|at| self.writers.get_mut(at)) {
                *writer = Some(by);
            }
        }
    }

    /// Leaves in `records` those that the last operation of the function left linked. `pop` when
    /// it is one to the memory.
    fn unlink(&mut self, pop: bool, seen: &mut Seen) {
        let mut writes = self.machine.accesses.iter();
        let Some(head) = writes.find(|one| one.write && one.address == THREAD) else {
            return;
        };
        let newest = self.records.iter().rposition(|one| one.place == head.value);
        let left = newest.map_or(0, |at| at + 1);
        let constructors = self.records[left..].iter().filter(|one| one.constructor);
        seen.unlinked += if pop { constructors.count() as u64 } else { 0 };
        self.records.truncate(left);
    }

    /// Whether the byte at `offset` is of a record that is linked.
    fn linked(&self, offset: i64) -> bool {
        self.records.iter().any(|record| {
            let bytes = if record.constructor { 16 } else { 12 };
            (0..bytes).contains(&(offset - self.offset(record.place)))
        })
    }

    /// What was broken for the byte at `offset` to hold an address of the frame that nothing
    /// tells of, when the function reads the byte or gave its address away.
    fn lapse(&self, offset: i64, read: bool) -> Option<Lapse> {
        let at = usize::try_from(offset - OFFSETS.start).ok()?;
        let below = match (*self.writers.get(at)?)? {
            Writer::Function | Writer::Record { placed: true } => return None,
            Writer::Record { placed: false } => read || self.linked(offset),
            Writer::Callee { placed } => read && !placed,
        };
        Some(match below {
            true => Lapse::Below,
            false => Lapse::Stale,
        })
    }

    /// The stack below `esp` gets what a callee or the RTL keeps there, the registers of the
    /// function too.
    fn stores(&mut self, esp: u32, placed: bool, random: &mut Random) {
        self.machine.in_callee = true;
        for offset in 1..=10 {
            let reg = usize::from([EBP, EBX, ESI, EDI][random.below(4) as usize]);
            let (value, frame) = match random.coin(3) {
                true => (self.machine.regs[reg], self.machine.frame[reg]),
                false => (random.imm32(), false),
            };
            let address = esp.wrapping_sub(4 * offset);
            self.machine.write(address, 4, value, frame, true);
            self.writes(self.offset(address), 4, Writer::Callee { placed });
        }
        self.machine.in_callee = false;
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
        placed: bool,
        broken: HypothesisSet,
        random: &mut Random,
    ) -> Option<()> {
        for reg in [EAX, ECX, EDX].map(usize::from) {
            if self.machine.frame[reg] {
                let value = self.machine.regs[reg];
                if given[reg] == Class::Own {
                    self.leaves(value);
                } else {
                    assert!(self.idle[reg], "a callee gets {value:#x} as a leftover");
                }
                self.idle[reg] = true;
            }
        }
        self.vague |= summary.caller_frame;
        let breaks = |set: HypothesisSet| set.iter().any(|one| broken.contains(one));
        let esp = self.machine.regs[usize::from(ESP)];
        self.stores(esp, placed, random);
        self.machine.in_callee = true;
        for _ in 0..2 {
            let from = match self.gone.len() as u64 {
                _ if self.vague => self.machine.entry_esp().wrapping_sub(80),
                0 => break,
                count => self.gone[random.below(count) as usize],
            };
            let at = from.wrapping_add(random.below(48) as u32);
            if self.vague || Self::reaches(self.offset(from), self.offset(at), 1) {
                self.machine
                    .write(at, 1, random.next() as u32 & 0xff, false, true);
                self.writes(self.offset(at), 1, Writer::Function);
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
                    let from = self.gone[random.below(count) as usize];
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
        let esp = &mut self.machine.regs[usize::from(ESP)];
        *esp = esp.wrapping_add(removed as u32);
        Some(())
    }

    /// The handler starts with what the RTL left, below one of the records. `None` without one.
    fn handle(&mut self, random: &mut Random) -> Option<()> {
        let inner = if random.coin(4) { random.below(3) } else { 0 };
        // The handler of the one of a constructor is of the RTL.
        let records = self.records.iter().enumerate();
        let mut own = records.filter(|(_, record)| !record.constructor);
        let newest = own.clone().count().checked_sub(1)?;
        let (record, _) = own.nth(newest.saturating_sub(inner as usize))?;
        let place = self.records[record].place;
        self.records.truncate(record);
        let (outer, linked) = match self.records.last() {
            Some(record) => (record.place, true),
            None => (0xffff_ffff, false),
        };
        self.machine.write(THREAD, 4, outer, linked, false);
        self.stores(place, false, random);
        let entry = self.machine.entry_esp();
        for reg in 0..GPRS {
            let frame = random.coin(2);
            self.machine.frame[reg] = frame;
            self.machine.regs[reg] = match frame {
                true => entry.wrapping_sub(4 * random.below(24) as u32),
                false => random.imm32(),
            };
        }
        let esp = place.wrapping_sub(4 * random.below(8) as u32);
        for (reg, value) in [(ESP, esp), (EBP, entry.wrapping_add_signed(SAVED as i32))] {
            self.machine.frame[usize::from(reg)] = true;
            self.machine.regs[usize::from(reg)] = value;
        }
        self.idle = [true; GPRS];
        Some(())
    }

    /// What was broken for the operation that just ran to load addresses of the frame that
    /// nothing tells of, when that explains each of the `loads`. `through` is a pointer that
    /// nothing places. Its own writes have no [`Writer`] yet.
    fn broke(&self, through: bool, loads: &[Access]) -> Option<Lapse> {
        let accesses = &self.machine.accesses;
        let rewritten = |address: u32| {
            let mut writes = accesses.iter().filter(|one| one.write);
            writes.any(|one| address.wrapping_sub(one.address) < one.size)
        };
        let loads = loads.iter().filter(|one| !one.write && one.frame);
        let broke = loads.map(|one| {
            let mut bytes = (0..one.size)
                .map(|byte| one.address.wrapping_add(byte))
                .filter(|&at| {
                    let byte = self.machine.memory.get(&at);
                    rewritten(at) || byte.is_some_and(|byte| byte.frame)
                });
            let moved = through && !self.left(self.offset(one.address), one.size.into());
            let broke = bytes.find_map(|at| self.lapse(self.offset(at), true));
            broke.or(moved.then_some(Lapse::Block))
        });
        broke.reduce(|one, other| one.and(other)).flatten()
    }

    /// What must hold after an operation, or what the path broke.
    fn check(
        &mut self,
        read: Option<Class>,
        after: &[Class; GPRS],
        (exposed, positions): (&Exposed, &[i32]),
        broke: [Option<Lapse>; GPRS],
        records: bool,
        seen: &mut Seen,
    ) -> Result<Option<Lapse>, String> {
        let mut loads = self.machine.accesses.iter();
        let loaded = loads.any(|one| !one.write && one.frame);
        if loaded && read == Some(Class::Foreign) && !exposed.all {
            // Only `popad` has more than one answer, and it comes without a class.
            return match broke[0] {
                None => Err("the memory gives a frame address".into()),
                broke => Ok(broke),
            };
        }
        for reg in (0..GPRS).filter(|&reg| reg != usize::from(ESP)) {
            if !self.machine.frame[reg] {
                continue;
            }
            match after[reg] {
                Class::Own => seen.own += 1,
                // Who has everything has what the records keep, and part of a register may get
                // it over a leftover.
                _ if loaded && exposed.all && !self.idle[reg] => self.machine.frame[reg] = false,
                Class::Leftover => seen.leftover += 1,
                Class::Foreign if broke[reg].is_some() => return Ok(broke[reg]),
                Class::Foreign => return Err(format!("register {reg} has a frame address")),
            }
        }
        if exposed.all {
            return Ok(None);
        }
        if self.vague {
            return Err("something of the frame left".into());
        }
        let kept: Vec<i64> = match records {
            true => {
                let marked = self.machine.memory.iter().filter(|(_, byte)| byte.frame);
                let marked = marked.map(|(&address, _)| self.offset(address));
                marked.filter(|at| OFFSETS.contains(at)).collect()
            }
            false => Vec::new(),
        };
        for &value in &self.gone {
            let from = self.offset(value);
            if from == SAVED {
                return Err("the frame pointer left".into());
            }
            let reached = kept.iter().filter(|&&at| Self::reaches(from, at, 1));
            let broke: Vec<_> = reached.map(|&at| (at, self.lapse(at, false))).collect();
            if let Some((at, _)) = broke.iter().find(|(_, lapse)| lapse.is_none()) {
                return Err(format!(
                    "the frame address at {at} is in the reach of {from}"
                ));
            }
            if let Some(&(_, broke)) = broke.iter().min_by_key(|(at, _)| *at) {
                return Ok(broke);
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
        Ok(None)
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
        pass.walk(&exposure, block, &positions, |step, exposed, _| {
            steps.push((
                step.events.to_vec(),
                step.before,
                step.after,
                step.loaded,
                *exposed,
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
            let state = &code.solved.states[at];
            let mut known = match state.reg(ESP).kind() {
                Kind::Entry { reg: ESP, delta } => Some(delta),
                _ => None,
            };
            for (index, instruction) in sample.code[at].iter().enumerate() {
                let op = block.first_op as usize + index;
                let (events, before, after, loaded, exposed) = &steps[index];
                let excused = exposed.hypotheses.iter().any(|one| broken.contains(one));
                let context = |error| {
                    format!(
                        "{error}, operation {op}, {:?}, broken {broken:?}, positions \
                         {positions:?}, {exposed:?}, before {before:?}, after {after:?}",
                        instruction.code
                    )
                };
                run.machine.accesses.clear();
                match program.ops[op] {
                    Op::Call { summary } => {
                        let summary = &program.summaries[summary as usize];
                        let called = run.call(summary, *before, known.is_some(), broken, random);
                        if called.is_none() {
                            break 'path;
                        }
                    }
                    Op::Ret { pop } => {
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
                if !(OFFSETS.start + 64..=i64::from(ARGS)).contains(&run.esp()) {
                    break 'path;
                }
                let (mut through, mut closed) = (false, None);
                for event in events {
                    match event.kind {
                        EventKind::Read {
                            spot: Spot::Through { regs, .. },
                            ..
                        } => {
                            let mut used = (0..GPRS).filter(|&reg| regs & 1 << reg != 0);
                            through |= used.all(|reg| before[reg] == Class::Foreign);
                        }
                        EventKind::Open { frame, at } => {
                            let constructor = frame.is_none();
                            seen.constructors += u64::from(constructor);
                            let by = Writer::Record {
                                placed: at.is_some(),
                            };
                            let esp = run.esp();
                            run.writes(esp, if constructor { 16 } else { 12 }, by);
                            run.records.push(Record {
                                constructor,
                                place: run.machine.regs[usize::from(ESP)],
                            });
                        }
                        EventKind::Close { at } => {
                            let place = run.machine.regs[usize::from(ESP)].wrapping_sub(12);
                            // `fs:[0]` may have the link to another record, and no other address.
                            let mut writes = run.machine.accesses.iter();
                            let link = writes.find(|one| one.write && one.frame);
                            let known = |one: &Access| {
                                run.records.iter().any(|record| record.place == one.value)
                            };
                            if link.is_some_and(|one| !known(one)) && !exposed.all {
                                closed = match at {
                                    None => Some(Lapse::Below),
                                    Some(_) => run.lapse(run.offset(place), true),
                                };
                                if closed.is_none() {
                                    return Err(context("fs:[0] has a frame address".into()));
                                }
                            }
                        }
                        EventKind::Stack { to, .. } => known = to,
                        _ => {}
                    }
                }
                run.unlink(matches!(program.ops[op], Op::Pop { dst: None, .. }), seen);
                // `popad` loads the last register that `pushad` pushes first.
                let popad = matches!(program.ops[op], Op::PopAll { .. });
                let broke = std::array::from_fn(|reg| {
                    let loads = &run.machine.accesses;
                    let pushed = PUSHED.iter().position(|&one| usize::from(one) == reg);
                    let own = GPRS - 1 - pushed.unwrap();
                    run.broke(through, if popad { &loads[own..=own] } else { loads })
                });
                let accesses = run.machine.accesses.clone();
                if !calls(&program.ops[op]) {
                    for access in accesses.iter().filter(|one| one.write) {
                        let offset = run.offset(access.address);
                        run.writes(offset, access.size, Writer::Function);
                    }
                }
                let closes = events
                    .iter()
                    .any(|event| matches!(event.kind, EventKind::Close { .. }));
                if !closes && !opens(op) && !calls(&program.ops[op]) {
                    for access in accesses.iter().filter(|one| one.write && one.frame) {
                        if access.size == 4 {
                            run.leaves(access.value);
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
                        run.leaves(run.machine.xmm.0);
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
                if excused {
                    seen.excused += 1;
                    break 'path;
                }
                // An opening is done with its last operation.
                let done = !opens(op)
                    || events
                        .iter()
                        .any(|event| matches!(event.kind, EventKind::Open { .. }));
                // Each register that `popad` loads has a class of its own.
                let mut reads = events.iter();
                let reads = reads.any(|event| matches!(event.kind, EventKind::Read { .. }));
                let reads = reads && !popad;
                let checked = run.check(
                    reads.then_some(*loaded),
                    after,
                    (exposed, &positions),
                    broke,
                    done,
                    seen,
                );
                let checked = checked.map_err(|error| {
                    let (accesses, entry) = (&run.machine.accesses, run.machine.entry_esp());
                    format!("{error}, {events:?}, {accesses:x?} from {entry:#x}")
                });
                if let Some(broke) = checked.map_err(context)?.or(closed) {
                    // The answer lists the phrase, wherever the wrong part of it is.
                    if broke == Lapse::Below && !exposed.lost {
                        return Err(context("nothing tells that the stack may be above".into()));
                    }
                    seen.lapses[broke as usize] += 1;
                    break 'path;
                }
            }
            let succs = program.succs(block);
            if succs.is_empty() {
                break;
            }
            let succ = succs[random.below(succs.len() as u64) as usize];
            if succ.exceptional {
                if run.handle(random).is_none() {
                    seen.impossible += 1;
                    break;
                }
                seen.handlers += 1;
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
    assert!(seen.lapses.iter().all(|&count| count > 20), "{seen:?}");
    let counts = [
        seen.own,
        seen.leftover,
        seen.reached,
        seen.spared,
        seen.records,
        seen.handlers,
        seen.constructors,
        seen.unlinked,
        seen.excused,
    ];
    assert!(counts.iter().all(|&count| count > 300), "{seen:?}");
}

/// Where each block goes on, and whether that is a handler.
type Succs = Vec<(u32, bool)>;

/// For each phrase that may end a path, a program whose paths end mostly for it.
#[test]
fn each_lapse_has_a_program_that_shows_it() {
    let one = [vec![]];
    let two = [vec![(1, false)], vec![]];
    let cases: [(Lapse, &[&str], &[Succs]); 8] = [
        // The callee leaves the stack above [ebp-28], and the record puts EBP there.
        (Lapse::Below, &["FRAME lost OPEN 8b5de4"], &one),
        // EBP is at [ebp-32] in the record.
        (Lapse::Below, &["FRAME lost OPEN 8b5de0"], &one),
        // The one that a constructor links, with EBP there too.
        (Lapse::Below, &["FRAME lost CREATE 8b5de0"], &one),
        // The address of the continuation is at [ebp-32], and then a record is there.
        (
            Lapse::Below,
            &["FRAME lost 6800404000 c3", "OPEN 8b5de0"],
            &two,
        ),
        // 36. The function removes what it pushed and writes at [ebp-32], in the first record.
        // The second one is in the same place.
        (
            Lapse::Below,
            &["FRAME 6a00 6a00 lost 83c408 OPEN 8d65d8 c745e005000000 lost CLOSE OPEN 8b5de0"],
            &one,
        ),
        // 61. add esp, 8 after a call that keeps the stack, and the closing pops EBP to fs:[0].
        (Lapse::Below, &["FRAME OPEN lost 83c408 CLOSE"], &one),
        // lea eax, [ebp-16], a call that may give it back, mov ebx, eax, and mov ecx, [ebx-16].
        (Lapse::Block, &["FRAME 8d45f0 known 89c3 OPEN 8b4bf0"], &one),
        // A callee kept EBP below the stack, and sub esp, 40 takes that.
        (Lapse::Stale, &["FRAME known 83ec28 8b5dd8"], &one),
    ];
    for (lapse, texts, succs) in cases {
        let sample = blocks(texts, succs);
        let mut random = Random(0x71c4_0e5d_983a_b62f);
        let mut seen = Seen::default();
        check_paths(&sample, 400, HypothesisSet::EMPTY, &mut random, &mut seen).unwrap();
        let most = seen.lapses.iter().max().unwrap();
        assert_eq!(&seen.lapses[lapse as usize], most, "{lapse:?}, {seen:?}");
        assert!(*most > 5, "{lapse:?}, {seen:?}");
    }
}
