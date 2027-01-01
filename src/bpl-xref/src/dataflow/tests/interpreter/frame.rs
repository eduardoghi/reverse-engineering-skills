//! The events of the frame against concrete executions. Everything that an instruction reads,
//! writes or gives away on a path has an event that tells it, and what an event tells exactly is
//! what happened, or lists a broken hypothesis.

use super::notes::string_instruction;
use super::*;
use crate::dataflow::frame::events::{
    self, Event, EventKind, Events, Mover, Received, Solved, Spot, Way, Written,
};
use crate::semantics::notes::{Note, note};
use crate::semantics::ops::{EDI, ESI};

/// What the events said, by kind.
#[derive(Debug, Default)]
struct Seen {
    at: u64,
    either: u64,
    /// Writes to each side of the start of a run of string instructions.
    sides: [u64; 2],
    outside: u64,
    through: u64,
    thread: u64,
    exact: u64,
    anywhere: u64,
    proven: u64,
    state: u64,
    calls: u64,
    stack: u64,
    /// Moves by a known amount from an unknown place.
    lost_steps: u64,
    saved: u64,
    records: u64,
    /// What a broken hypothesis falsified.
    falsified: u64,
}

pub(in crate::dataflow::tests) fn notes_of(sample: &Sample) -> Vec<Note> {
    sample.code.iter().flatten().map(note).collect()
}

/// An instruction that the pass treats apart, or any one of the subset.
fn frame_instruction(random: &mut Random) -> Vec<u8> {
    let disp = (4 * random.below(8) as i32 - 32) as i8;
    let reg = random.reg();
    match random.below(20) {
        0..=5 => string_instruction(random),
        // lea edi, [ebp+disp] and lea esi, [ebp+disp].
        6 | 7 => vec![0x8d, 0x7d, disp as u8],
        8 | 9 => vec![0x8d, 0x75, disp as u8],
        10 => vec![if random.coin(2) { 0xfd } else { 0xfc }],
        11 => [vec![0x0f, 0xc1], memory(reg, 5, disp)].concat(),
        12 => [vec![0x0f, 0xb1], memory(reg, 5, disp)].concat(),
        // push [ebp+disp] and pop [ebp+disp].
        13 => vec![0xff, 0x75, disp as u8],
        14 => vec![0x8f, 0x45, disp as u8],
        15 => vec![0x8d, 0x45 | (random.below(4) as u8) << 3, disp as u8],
        _ => instruction(random),
    }
}

/// Programs that open a frame and use it with the instructions that the pass treats apart.
fn frame_sample(random: &mut Random) -> Sample {
    let count = 1 + random.below(5) as usize;
    let (mut blocks, mut succs, mut summaries) = (Vec::new(), Vec::new(), Vec::new());
    for _ in 0..count {
        let mut block = Vec::new();
        for _ in 0..1 + random.below(9) {
            let bytes = frame_instruction(random);
            if bytes[0] == 0xe8 {
                summaries.push(summary(random));
                if random.coin(2) {
                    block.extend([vec![0x31, 0xc0], vec![0x31, 0xc9], vec![0x31, 0xd2]]);
                }
            }
            block.push(bytes);
        }
        blocks.push(block);
        let targets = 0..random.below(3);
        succs.push(
            targets
                .map(|_| (random.below(count as u64) as u32, random.coin(10)))
                .collect(),
        );
    }
    blocks[0].splice(0..0, [vec![0x55], vec![0x89, 0xe5], vec![0x83, 0xec, 32]]);
    build(&blocks, &succs, summaries)
}

fn events_of(sample: &Sample, fixpoint: &Fixpoint, sets: &Sets) -> Events {
    let solved = Solved {
        summaries: &sample.program.summaries,
        writes: &sample.program.writes,
        changed: fixpoint.changed(),
        changes: &sample.program.changes,
        states: &fixpoint.entry,
        keys: &fixpoint.keys,
        sets,
    };
    events::read(
        &sample.program,
        solved,
        &notes_of(sample),
        &[],
        &[],
        &mut Unmetered,
    )
    .expect("unmetered")
}

/// The machine before and after one instruction, and its events.
struct Step<'a> {
    before: &'a [u32; GPRS],
    marks: &'a [bool; GPRS],
    machine: &'a Machine,
    events: &'a [Event],
    broken: HypothesisSet,
}

impl Step<'_> {
    fn entry(&self, offset: i32) -> u32 {
        self.machine.entry_esp().wrapping_add(offset as u32)
    }

    fn excused(&self, hypotheses: HypothesisSet) -> bool {
        hypotheses.iter().any(|one| self.broken.contains(one))
    }

    /// Whether `spot` tells where `access` was.
    fn covers(&self, spot: Spot, size: u8, access: &Access) -> bool {
        let at = |offset| {
            let from = access.address.wrapping_sub(self.entry(offset));
            u64::from(from) + u64::from(access.size) <= u64::from(size)
        };
        match spot {
            Spot::At(offset) => at(offset),
            Spot::Between(start, end) => {
                access.address >= self.entry(start) && access.address < self.entry(end)
            }
            Spot::Either(low, high) => at(low) || at(high),
            Spot::Through {
                regs,
                outside,
                from,
            } => {
                let mut one = (0..GPRS).filter(|&reg| regs & 1 << reg != 0);
                let starts = match (one.next(), one.next(), from) {
                    (Some(reg), None, Some(from)) => {
                        access.address == self.before[reg].wrapping_add(from as u32)
                    }
                    _ => true,
                };
                !(outside && access.write && access.in_frame) && starts
            }
            Spot::Thread(offset) => {
                let from = access.address.wrapping_sub(THREAD);
                offset.is_none_or(|offset| offset == from)
            }
            // `gs:` may be the segment of all memory.
            Spot::OtherSegment | Spot::Unknown => true,
        }
    }

    fn check(&self, seen: &mut Seen) -> Result<(), String> {
        // Anything may happen, as after a write to a segment register.
        let handover = |event: &Event| matches!(event.kind, EventKind::Handover);
        if self.events.iter().any(handover) {
            return Ok(());
        }
        for access in &self.machine.accesses {
            self.access(access, seen)?;
        }
        for event in self.events {
            if let Err(error) = self.event(event, seen) {
                if !self.excused(event.hypotheses) {
                    return Err(format!("{error}, {event:?}"));
                }
                seen.falsified += 1;
            }
        }
        let xmm = |event: &&Event| {
            let exit = matches!(
                event.kind,
                EventKind::Exit {
                    way: Way::State,
                    ..
                }
            );
            exit.then_some(())
        };
        seen.state += self.events.iter().filter_map(|event| xmm(&event)).count() as u64;
        let last = self
            .events
            .iter()
            .position(|event| matches!(event.kind, EventKind::Stack { .. }));
        let esp = usize::from(ESP);
        // The event of the call tells under what it keeps ESP.
        let excused = self.events.iter().any(|one| self.excused(one.hypotheses));
        if last.is_none() && !excused && self.before[esp] != self.machine.regs[esp] {
            return Err("no event tells that ESP moves".into());
        }
        if last.is_some_and(|last| last + 1 != self.events.len()) {
            return Err("ESP moves before the end".into());
        }
        Ok(())
    }

    /// Some event tells the access, and some exit tells the frame address that a write leaves.
    fn access(&self, access: &Access, seen: &mut Seen) -> Result<(), String> {
        let mut excused = false;
        let mut told = false;
        for event in self.events {
            let (spot, size) = match event.kind {
                EventKind::Read { spot, size } if !access.write => (spot, size),
                EventKind::Write { spot, size, .. } if access.write => (spot, size),
                _ => continue,
            };
            excused |= self.excused(event.hypotheses);
            told |= self.covers(spot, size, access);
            if let (true, Spot::Either(low, high)) = (access.write, spot) {
                seen.sides[0] += u64::from(access.address == self.entry(low));
                seen.sides[1] += u64::from(access.address == self.entry(high));
            }
        }
        if !told && !excused {
            return Err(format!("no event tells {access:?}"));
        }
        // The four instructions that close a record give nothing away.
        let close = |event: &Event| matches!(event.kind, EventKind::Close { .. });
        if access.write && access.frame && !self.events.iter().any(close) {
            self.leaves(access.value, |way| way == Way::Memory)?;
        }
        Ok(())
    }

    /// Some exit tells a frame address that went by a way that `wanted` accepts.
    fn leaves(&self, value: u32, wanted: impl Fn(Way) -> bool) -> Result<(), String> {
        let loaded = self.machine.accesses.iter();
        let loaded = loaded
            .filter(|access| !access.write)
            .any(|access| access.frame);
        let told = self.events.iter().any(|event| {
            let EventKind::Exit {
                way,
                source,
                value: received,
            } = event.kind
            else {
                return false;
            };
            let held = (0..GPRS).any(|reg| source.regs & 1 << reg != 0 && self.marks[reg]);
            let right = match received {
                Received::Exact(offset) => self.entry(offset) == value,
                Received::Anywhere => true,
                Received::NotFrame => false,
            };
            let from = held || source.load && loaded || source.own;
            wanted(way) && (right && from || self.excused(event.hypotheses))
        });
        if told {
            return Ok(());
        }
        Err(format!(
            "no event of {:?} tells that {value:#x} leaves, frame addresses {:?}, {:?}",
            self.events, self.marks, self.machine.accesses
        ))
    }

    /// What an event tells exactly is what the machine did.
    fn event(&self, event: &Event, seen: &mut Seen) -> Result<(), String> {
        let accesses = &self.machine.accesses;
        let same = |right: bool, what: &str| if right { Ok(()) } else { Err(what.to_string()) };
        let esp = |offset: Option<i32>, held: u32| offset.is_none_or(|at| self.entry(at) == held);
        let links = |event: &Event| matches!(event.kind, EventKind::Open { frame: None, .. });
        match event.kind {
            // The callee links the record where ESP is, and the accesses have none of a callee.
            EventKind::Open { frame: None, at } => {
                seen.records += 1;
                let place = self.before[usize::from(ESP)];
                same(esp(at, place), "another place of the record")?;
                let written = (0..16).all(|byte| {
                    let byte = self.machine.memory.get(&place.wrapping_add(byte));
                    byte.is_some_and(|byte| !byte.own)
                });
                same(written, "a record that is not there")
            }
            EventKind::Write { spot, size, .. } if self.events.iter().any(links) => {
                let at = match spot {
                    Spot::At(offset) => Some(offset),
                    _ => None,
                };
                let place = self.before[usize::from(ESP)];
                same(size == 16 && esp(at, place), "another write of the record")
            }
            EventKind::Read { spot, .. } | EventKind::Write { spot, .. } => {
                let write = matches!(event.kind, EventKind::Write { .. });
                match spot {
                    Spot::At(_) => seen.at += 1,
                    Spot::Either(..) => seen.either += 1,
                    Spot::Through { outside: true, .. } => seen.outside += 1,
                    Spot::Through { .. } => seen.through += 1,
                    Spot::Thread(_) => seen.thread += 1,
                    Spot::Between(..) | Spot::OtherSegment | Spot::Unknown => {}
                }
                if let Spot::At(offset) = spot {
                    let mut here = accesses.iter().filter(|access| access.write == write);
                    let there = here.any(|access| access.address == self.entry(offset));
                    same(there, "nothing at the offset")?;
                }
                let EventKind::Write {
                    value, saves_frame, ..
                } = event.kind
                else {
                    return Ok(());
                };
                let mut written = accesses.iter().filter(|access| access.write);
                let read = accesses.iter().find(|access| !access.write);
                let right = match value {
                    Written::Register(reg) => {
                        written.all(|one| one.value == self.before[usize::from(reg)])
                    }
                    Written::Constant(number) => written.all(|one| one.value == number),
                    Written::Loaded => {
                        read.is_some_and(|read| written.all(|one| one.value == read.value))
                    }
                    Written::Changed => true,
                };
                // `pushad` writes one register after another.
                let several = accesses.iter().filter(|access| access.write).count() > 1;
                same(right || several, "another value")?;
                if saves_frame {
                    seen.saved += 1;
                    let ebp = usize::from(EBP);
                    same(self.before[ebp] == self.machine.entry[ebp], "another frame")?;
                }
                Ok(())
            }
            EventKind::Exit { way, source, value } => {
                let whole = match value {
                    Received::Exact(offset) => {
                        seen.exact += 1;
                        Some(self.entry(offset))
                    }
                    Received::Anywhere => {
                        seen.anywhere += 1;
                        None
                    }
                    Received::NotFrame => {
                        seen.proven += 1;
                        None
                    }
                };
                let mut held = (0..GPRS).filter(|&reg| source.regs & 1 << reg != 0);
                if let (Some(whole), Some(reg)) = (whole, held.next()) {
                    same(self.before[reg] == whole, "another address")?;
                }
                if let Way::Callee(reg) = way {
                    same(source.regs == 1 << reg, "another register")?;
                }
                if value == Received::NotFrame {
                    let marked =
                        (0..GPRS).any(|reg| source.regs & 1 << reg != 0 && self.marks[reg]);
                    same(!marked, "a frame address")?;
                }
                Ok(())
            }
            EventKind::Call { esp: at, pops, .. } => {
                seen.calls += 1;
                same(esp(at, self.before[usize::from(ESP)]), "another ESP")?;
                let after = self.machine.regs[usize::from(ESP)];
                let removed = after.wrapping_sub(self.before[usize::from(ESP)]);
                same(
                    pops.is_none_or(|pops| removed == u32::from(pops)),
                    "another count",
                )
            }
            EventKind::Stack { from, to, by } => {
                seen.stack += 1;
                let [before, after] =
                    [self.before, &self.machine.regs].map(|regs| regs[usize::from(ESP)]);
                same(esp(from, before), "another ESP before")?;
                same(esp(to, after), "another ESP after")?;
                if let Mover::Step(amount) = by {
                    seen.lost_steps += u64::from(from.is_none());
                    same(
                        after.wrapping_sub(before) == amount as u32,
                        "another amount",
                    )?;
                }
                Ok(())
            }
            EventKind::Handover | EventKind::Open { .. } | EventKind::Close { .. } => {
                Err("the machine has no such step".into())
            }
        }
    }
}

fn check_events(
    sample: &Sample,
    paths: u32,
    broken: HypothesisSet,
    random: &mut Random,
    seen: &mut Seen,
) -> Result<(), String> {
    let program = &sample.program;
    let mut sets = Sets::default();
    let order = VisitOrder::ReversePostorder;
    let fixpoint = solve::solve(program, order, &mut Unmetered, &mut sets).expect("unmetered");
    let events = events_of(sample, &fixpoint, &sets);
    for _ in 0..paths {
        let mut machine = Machine::new(random);
        machine.down = random.coin(2);
        let mut at = program.entry as usize;
        'path: for _ in 0..40 {
            let block = &program.blocks[at];
            let first = block.first_op as usize;
            let mut call = program.ops[..first]
                .iter()
                .filter(|op| matches!(op, transfer::Op::Call { .. }))
                .count();
            let mut left = events.of(at);
            for (index, instruction) in sample.code[at].iter().enumerate() {
                let op = first + index;
                let (here, rest) = left.split_at(left.partition_point(|one| one.op <= op as u32));
                left = rest;
                assert!(here.len() <= events::most(&program.ops[op], &program.summaries));
                let (before, marks, held) = (machine.regs, machine.frame, machine.xmm);
                let called = matches!(program.ops[op], transfer::Op::Call { .. });
                let returned =
                    machine.step(instruction, &program.summaries, &mut call, broken, random);
                let step = Step {
                    before: &before,
                    marks: &marks,
                    machine: &machine,
                    events: here,
                    broken,
                };
                let context = |error| {
                    format!(
                        "{error}, operation {op}, {:?}, broken {broken:?}",
                        instruction.code
                    )
                };
                if called {
                    for reg in [EAX, EDX, ECX]
                        .into_iter()
                        .filter(|&reg| marks[usize::from(reg)])
                    {
                        step.leaves(before[usize::from(reg)], |way| way == Way::Callee(reg))
                            .map_err(context)?;
                    }
                    if here
                        .iter()
                        .all(|one| !matches!(one.kind, EventKind::Call { .. }))
                    {
                        return Err(context("no event of the call".into()));
                    }
                }
                if !returned {
                    break 'path;
                }
                if machine.xmm != held && machine.xmm.1 {
                    step.leaves(machine.xmm.0, |way| way == Way::State)
                        .map_err(context)?;
                }
                step.check(seen).map_err(context)?;
            }
            let succs = program.succs(block);
            if succs.is_empty() {
                break;
            }
            let succ = succs[random.below(succs.len() as u64) as usize];
            if succ.exceptional {
                for reg in 0..GPRS {
                    machine.regs[reg] = random.imm32();
                    machine.frame[reg] = random.coin(2);
                }
            }
            at = succ.target as usize;
        }
    }
    Ok(())
}

#[test]
fn the_events_tell_what_concrete_executions_do() {
    let mut random = Random(0x9b05_688c_2b3e_6c1f);
    let mut seen = Seen::default();
    for program in 0..1_500 {
        let sample = if random.coin(4) {
            random_sample(&mut random)
        } else {
            frame_sample(&mut random)
        };
        for broken in [
            HypothesisSet::EMPTY,
            HypothesisSet::of(Hypothesis::AbiAssumed),
            HypothesisSet::of(Hypothesis::RtlMeasured),
            HypothesisSet::ALL,
        ] {
            let before = seen.falsified;
            if let Err(error) = check_events(&sample, 6, broken, &mut random, &mut seen) {
                panic!("program {program}: {error}\n{:?}", codes(&sample));
            }
            assert!(!broken.is_empty() || seen.falsified == before);
        }
    }
    eprintln!("events on concrete executions: {seen:?}");
    let counts = [
        seen.at,
        seen.either,
        seen.sides[0],
        seen.sides[1],
        seen.outside,
        seen.through,
        seen.thread,
        seen.exact,
        seen.anywhere,
        seen.proven,
        seen.state,
        seen.calls,
        seen.stack,
        seen.lost_steps,
        seen.saved,
        seen.records,
        seen.falsified,
    ];
    assert!(counts.iter().all(|&count| count > 100), "{seen:?}");
}

fn codes(sample: &Sample) -> Vec<Vec<crate::x86::Code>> {
    let codes = |block: &Vec<Instruction>| block.iter().map(|one| one.code).collect();
    sample.code.iter().map(codes).collect()
}

/// The programs of the tests, one block in each line.
pub(super) fn listing(sample: &Sample) -> String {
    let codes = codes(sample);
    let blocks = sample.program.blocks.iter().zip(codes);
    let line = |(block, codes)| format!("{codes:?} -> {:?}\n", sample.program.succs(block));
    blocks.map(line).collect()
}

/// Whether `kind` tells that the dword at `key` may change.
fn touches(kind: EventKind, key: i32) -> bool {
    let over = |offset: i32, size: u8| {
        let from = i64::from(key) - i64::from(offset);
        from > -4 && from < i64::from(size)
    };
    match kind {
        EventKind::Write { spot, size, .. } => match spot {
            Spot::At(offset) => over(offset, size),
            Spot::Between(start, end) => i64::from(start) < i64::from(key) + 4 && key < end,
            // The dataflow does not know the two offsets.
            Spot::Either(..) => true,
            Spot::Through { outside, .. } => !outside,
            Spot::Thread(_) => false,
            Spot::OtherSegment | Spot::Unknown => true,
        },
        EventKind::Call { .. } | EventKind::Handover => true,
        EventKind::Stack { from, to, .. } => match (from, to) {
            (Some(from), Some(to)) => key >= from && key < to,
            (None, Some(to)) => key < to,
            (_, None) => true,
        },
        _ => false,
    }
}

/// The transfer of the dataflow changes a position only where an event says so, and leaves in a
/// position that an event says it replaces the value that the event names.
#[test]
fn the_events_tell_what_the_transfer_does_to_the_positions() {
    let mut random = Random(0x1f3d_5b79_a86c_e402);
    let (mut changed, mut replaced, mut kept) = (0u64, 0u64, 0u64);
    for _ in 0..6_000 {
        let sample = frame_sample(&mut random);
        let program = &sample.program;
        let mut sets = Sets::default();
        let order = VisitOrder::ReversePostorder;
        let fixpoint = solve::solve(program, order, &mut Unmetered, &mut sets).expect("unmetered");
        let events = events_of(&sample, &fixpoint, &sets);
        let keys = &fixpoint.keys;
        let mut cx = Cx {
            summaries: &program.summaries,
            writes: &program.writes,
            changed: 0,
            changes: &program.changes,
            keys,
            arena: Arena::Reading(&sets),
            pay: &mut |_| Ok(()),
            ranks: None,
        };
        for (at, block) in program.blocks.iter().enumerate() {
            let mut state = fixpoint.entry[at].clone();
            if !state.reached() {
                assert!(events.of(at).is_empty());
                continue;
            }
            for op in block.first_op..block.first_op + block.ops {
                let here: Vec<_> = events.of(at).iter().filter(|one| one.op == op).collect();
                let before = state.clone();
                let site = program.sites[op as usize];
                transfer::apply(&mut state, &program.ops[op as usize], site, &mut cx).unwrap();
                for (index, &key) in keys.iter().enumerate() {
                    let (old, new) = (before.slot(index, keys), state.slot(index, keys));
                    let told = here.iter().any(|one| touches(one.kind, key));
                    // Without a known ESP the dataflow keeps no position.
                    let lost = !matches!(state.reg(ESP).kind(), Kind::Entry { reg: ESP, .. });
                    assert!(
                        old.kind() == new.kind() || told || lost,
                        "position {key} went from {old:?} to {new:?}, {:?}",
                        sample.code[at][(op - block.first_op) as usize]
                    );
                    changed += u64::from(old.kind() != new.kind());
                    kept += u64::from(!told);
                    let mut writes = here.iter().filter_map(|one| match one.kind {
                        EventKind::Write { spot, value, .. } if spot == Spot::At(key) => {
                            Some(value)
                        }
                        _ => None,
                    });
                    let dead = here.iter().any(|one| {
                        matches!(one.kind, EventKind::Stack { .. }) && touches(one.kind, key)
                    });
                    let expected = match writes.next() {
                        Some(Written::Register(reg)) => before.reg(reg).kind(),
                        Some(Written::Constant(number)) => Kind::Const(number),
                        _ => continue,
                    };
                    if !dead && !lost {
                        assert_eq!(new.kind(), expected, "position {key}");
                        replaced += 1;
                    }
                }
            }
        }
    }
    eprintln!("positions changed {changed}, replaced {replaced}, kept {kept}");
    assert!(changed > 2_000 && replaced > 2_000 && kept > 10_000);
}

/// ESI and EDI are the registers that string instructions move.
#[test]
fn the_machine_moves_the_string_registers_both_ways() {
    for (down, expected) in [(false, 4), (true, 4u32.wrapping_neg())] {
        let mut random = Random(5);
        let mut machine = Machine::new(&mut random);
        machine.down = down;
        let before = machine.regs;
        let instruction = decode_bytes(&[0xa5], Va(0x40_1000)).unwrap();
        machine.step(&instruction, &[], &mut 0, HypothesisSet::EMPTY, &mut random);
        for reg in [ESI, EDI] {
            let reg = usize::from(reg);
            assert_eq!(machine.regs[reg].wrapping_sub(before[reg]), expected);
        }
    }
}
