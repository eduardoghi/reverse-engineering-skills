//! The definitions of the registers against concrete executions. The value of each definition is
//! noted when the machine passes it, apart from the pass.

use std::collections::{HashMap, HashSet};

use super::*;
use crate::dataflow::defs::{
    Asked, DefSite, Defined, Definitions, Loaded, follow_loads, solve_definitions,
};

/// Definitions checked, by what they say.
#[derive(Debug, Default)]
struct Seen {
    entry: u64,
    handler: u64,
    operation: u64,
    /// The register holds what another one was given.
    moved: u64,
    few: u64,
    unknown: u64,
    /// Definitions that a broken hypothesis falsified.
    falsified: u64,
    /// Definitions that rest on some hypothesis.
    supposed: u64,
    /// Registers of two points that hold the same value by their definitions.
    pairs: u64,
}

/// The definitions of every register before and after every operation of `program`, by the
/// operation, the side and the register.
fn definitions_of(program: &Program, order: VisitOrder) -> Vec<Option<Defined>> {
    definitions_and_loads(program, order).0
}

fn definitions_and_loads(
    program: &Program,
    order: VisitOrder,
) -> (Vec<Option<Defined>>, Vec<Loaded>) {
    let mut located = Vec::new();
    for (at, block) in program.blocks.iter().enumerate() {
        for op in 0..block.ops {
            located.push(points::Located::Start {
                block: at as u32,
                op,
                control: crate::x86::FlowControl::Next,
            });
        }
    }
    let mut asked = Vec::new();
    for point in 0..located.len() as u32 {
        for after in [false, true] {
            asked.extend((0..GPRS as Gpr).map(|reg| Asked { point, after, reg }));
        }
    }
    let mut out = vec![None; asked.len()];
    let solved = solve_definitions(
        program,
        &program.summaries,
        0,
        order,
        &located,
        &asked,
        &mut out,
        &mut Unmetered,
    )
    .expect("unmetered");
    let mut loads = Vec::new();
    follow_loads(
        program,
        &program.summaries,
        0,
        &solved,
        &out,
        &mut loads,
        &mut Unmetered,
    )
    .expect("unmetered");
    (out, loads)
}

/// What each definition left so far on one path, its last value and every one.
#[derive(Default)]
struct Trace {
    last: HashMap<DefSite, u32>,
    all: HashSet<(DefSite, u32)>,
    /// The registers right before the last execution of each operation.
    before: HashMap<DefSite, [u32; GPRS]>,
}

impl Trace {
    fn define(&mut self, regs: &[u32; GPRS], site: impl Fn(Gpr) -> DefSite) {
        for (reg, &value) in regs.iter().enumerate() {
            let site = site(reg as Gpr);
            self.last.insert(site, value);
            self.all.insert((site, value));
        }
    }
}

/// The definition of a register holds on the path, or lists a hypothesis of `broken`.
fn holds(
    found: Option<Defined>,
    reg: Gpr,
    machine: &Machine,
    trace: &Trace,
    broken: HypothesisSet,
    seen: &mut Seen,
) -> Result<(), String> {
    let found = found.ok_or("a point that the path reached has no answer")?;
    if found.needs_return && !machine.crossed {
        return Err("the path went past no call that may not return".into());
    }
    let value = machine.regs[usize::from(reg)];
    let right = match &found.definitions {
        Definitions::One(site) => {
            let from = match *site {
                DefSite::Entry(from) => {
                    seen.entry += 1;
                    from
                }
                DefSite::HandlerEntry(_, from) => {
                    seen.handler += 1;
                    from
                }
                DefSite::Operation(_, from) => {
                    seen.operation += 1;
                    from
                }
            };
            seen.moved += u64::from(from != reg);
            trace.last.get(site) == Some(&value)
        }
        Definitions::Few(sites) => {
            seen.few += 1;
            assert!(sites.as_slice().is_sorted() && sites.as_slice().len() > 1);
            let mut sites = sites.as_slice().iter();
            sites.any(|&site| trace.all.contains(&(site, value)))
        }
        Definitions::Unknown => {
            seen.unknown += 1;
            assert!(found.values.is_empty());
            true
        }
    };
    seen.supposed += u64::from(!found.values.is_empty());
    if right {
        return Ok(());
    }
    if found
        .values
        .iter()
        .any(|hypothesis| broken.contains(hypothesis))
    {
        seen.falsified += 1;
        return Ok(());
    }
    Err(format!(
        "{reg} holds {value:#x} and not what {found:?} left"
    ))
}

/// The registers of an operation that defines alone a register of a point, and those of the point,
/// `found` being the definitions at both. Those with the same single definition hold the same
/// value, or one of the three answers lists a hypothesis of `broken`.
fn same_across(
    definition: &Defined,
    found: [&[Option<Defined>]; 2],
    held: [&[u32; GPRS]; 2],
    broken: HypothesisSet,
    seen: &mut Seen,
) -> Result<(), String> {
    let single = |found: &Option<Defined>| {
        let found = found.as_ref()?;
        Some((found.definitions.single()?, found.values))
    };
    for (one, (there, first)) in found[0].iter().zip(held[0]).enumerate() {
        for (other, (here, second)) in found[1].iter().zip(held[1]).enumerate() {
            let (Some((there, some)), Some((here, more))) = (single(there), single(here)) else {
                continue;
            };
            let values = definition.values.union(some).union(more);
            if there != here || values.iter().any(|value| broken.contains(value)) {
                continue;
            }
            seen.pairs += 1;
            if first != second {
                return Err(format!(
                    "{one} held {first:#x} and {other} holds {second:#x}"
                ));
            }
        }
    }
    Ok(())
}

fn check_definitions(
    sample: &Sample,
    paths: u32,
    broken: HypothesisSet,
    random: &mut Random,
    seen: &mut Seen,
) -> Result<(), String> {
    let program = &sample.program;
    let all = definitions_of(program, VisitOrder::ReversePostorder);
    let site = |op: usize| Va(u64::from(program.sites[op]));
    for _ in 0..paths {
        let mut machine = Machine::new(random);
        let mut trace = Trace::default();
        trace.define(&machine.regs, DefSite::Entry);
        let mut at = program.entry as usize;
        'path: for _ in 0..40 {
            let block = &program.blocks[at];
            let first = block.first_op as usize;
            let mut call = program.ops[..first]
                .iter()
                .filter(|op| matches!(op, transfer::Op::Call { .. }))
                .count();
            for (index, instruction) in sample.code[at].iter().enumerate() {
                let op = first + index;
                for after in [false, true] {
                    if after {
                        for reg in 0..GPRS as Gpr {
                            let site = DefSite::Operation(site(op), reg);
                            trace.before.insert(site, machine.regs);
                        }
                        machine.site = program.sites[op];
                        if !machine.step(instruction, &program.summaries, &mut call, broken, random)
                        {
                            break 'path;
                        }
                        trace.define(&machine.regs, |reg| DefSite::Operation(site(op), reg));
                    }
                    for reg in 0..GPRS as Gpr {
                        let found = all[(2 * op + usize::from(after)) * GPRS + usize::from(reg)];
                        holds(found, reg, &machine, &trace, broken, seen).map_err(|error| {
                            format!("{error}, operation {op}, after {after}, broken {broken:?}")
                        })?;
                        let definition = found.as_ref().and_then(|one| one.definitions.single());
                        let Some(definition @ DefSite::Operation(va, _)) = definition else {
                            continue;
                        };
                        let at = |op, after| &all[(2 * op + usize::from(after)) * GPRS..][..GPRS];
                        let place = program.sites.iter().position(|&site| va.0 == site.into());
                        same_across(
                            &found.unwrap(),
                            [at(place.unwrap(), false), at(op, after)],
                            [&trace.before[&definition], &machine.regs],
                            broken,
                            seen,
                        )
                        .map_err(|error| format!("{error}, operation {op}, after {after}"))?;
                    }
                }
            }
            let succs = program.succs(block);
            if succs.is_empty() {
                break;
            }
            let succ = succs[random.below(succs.len() as u64) as usize];
            at = succ.target as usize;
            if succ.exceptional {
                machine.regs = std::array::from_fn(|_| random.imm32());
                let start = site(program.blocks[at].first_op as usize);
                trace.define(&machine.regs, |reg| DefSite::HandlerEntry(start, reg));
            }
        }
    }
    Ok(())
}

/// Every single definition is the last one that the path passed, and every other answer lists
/// one that it passed. A callee that breaks a hypothesis only falsifies the answers that list it.
#[test]
fn the_definitions_hold_on_concrete_executions() {
    let mut random = Random(0x3c6e_f372_fe94_f82b);
    let mut seen = Seen::default();
    for program in 0..1_000 {
        let sample = random_sample(&mut random);
        for broken in [
            HypothesisSet::EMPTY,
            HypothesisSet::of(Hypothesis::AbiAssumed),
            HypothesisSet::of(Hypothesis::AbiBodyUnderAbi),
            HypothesisSet::of(Hypothesis::RtlMeasured),
            HypothesisSet::ALL,
        ] {
            let before = seen.falsified;
            if let Err(error) = check_definitions(&sample, 6, broken, &mut random, &mut seen) {
                panic!("program {program}: {error}\n{:?}", sample.code);
            }
            assert!(!broken.is_empty() || seen.falsified == before);
        }
    }
    eprintln!("definitions on concrete executions: {seen:?}");
    assert!(seen.entry > 0 && seen.handler > 0 && seen.operation > 0 && seen.moved > 0);
    assert!(seen.few > 0 && seen.unknown > 0 && seen.falsified > 0 && seen.supposed > 0);
    assert!(seen.pairs > 1_000);
}

/// The answers are the same in every order of the visits.
#[test]
fn the_definitions_do_not_depend_on_the_order() {
    let mut random = Random(0xa54f_f53a_5f1d_36f1);
    for _ in 0..1_500 {
        let sample = random_sample(&mut random);
        let first = definitions_of(&sample.program, VisitOrder::ReversePostorder);
        for order in [
            VisitOrder::Postorder,
            VisitOrder::Shuffled(random.next()),
            VisitOrder::Shuffled(random.next()),
        ] {
            assert_eq!(definitions_of(&sample.program, order), first, "{order:?}");
        }
    }
}

/// Each load has the definitions that its register has when they are asked before the load, with
/// their hypotheses and their reach, and no load of the answers is missing.
#[test]
fn the_loads_have_the_definitions_asked_before_them() {
    let mut random = Random(0x1f83_d9ab_fb41_bd6b);
    let (mut seen, mut supposed, mut needs_return) = (0, 0, 0);
    for _ in 0..6_000 {
        let sample = random_sample(&mut random);
        let program = &sample.program;
        let (found, loads) = definitions_and_loads(program, VisitOrder::ReversePostorder);
        assert!(loads.is_sorted_by_key(|load| load.site));
        let defined: HashSet<Va> = found
            .iter()
            .flatten()
            .flat_map(|found| found.definitions.sites())
            .filter_map(|site| match *site {
                DefSite::Operation(va, _) => Some(va),
                _ => None,
            })
            .collect();
        let mut expected = 0;
        for (op, (&site, code)) in program
            .sites
            .iter()
            .zip(sample.code.iter().flatten())
            .enumerate()
        {
            let transfer::Op::Move {
                src: transfer::Src::Load(mem),
                dst,
            } = program.ops[op]
            else {
                continue;
            };
            let simple = dst.part == Part::Full
                && mem.size == 4
                && mem.index == transfer::NO_REG
                && mem.segment == transfer::Segment::Flat
                && usize::from(mem.base) < GPRS
                && ![ESP, EBP].contains(&mem.base);
            if !simple || !defined.contains(&Va(site.into())) {
                continue;
            }
            expected += 1;
            let load = loads.iter().find(|load| load.site.0 == u64::from(site));
            let load = load.unwrap_or_else(|| panic!("{code:?}"));
            assert_eq!((load.base, load.offset), (mem.base, mem.disp as i32));
            let before = found[2 * op * GPRS + usize::from(mem.base)];
            assert_eq!(Some(load.found), before);
            supposed += u32::from(!load.found.values.is_empty());
            needs_return += u32::from(load.found.needs_return);
        }
        assert_eq!(loads.len(), expected);
        seen += expected;
    }
    eprintln!("loads {seen}, {supposed} with hypotheses, {needs_return} past a call");
    assert!(seen > 400 && supposed > 0 && needs_return > 0);
}

/// The pass reaches the points that the dataflow reaches, and says of the calls that may not
/// return what the dataflow says.
#[test]
fn the_definitions_exist_where_the_dataflow_arrives() {
    let mut random = Random(0x510e_527f_ade6_82d1);
    let (mut returns, mut unreached) = (0, 0);
    for _ in 0..1_500 {
        let sample = random_sample(&mut random);
        let program = &sample.program;
        let found = definitions_of(program, VisitOrder::ReversePostorder);
        let mut sets = Sets::default();
        let order = VisitOrder::ReversePostorder;
        let fixpoint = solve::solve(program, order, &mut Unmetered, &mut sets).unwrap();
        for (at, block) in program.blocks.iter().enumerate() {
            let entry = &fixpoint.entry[at];
            let found = &found[2 * GPRS * block.first_op as usize];
            assert_eq!(found.is_some(), entry.reached());
            match found {
                Some(found) => {
                    assert_eq!(found.needs_return, entry.needs_return);
                    returns += u32::from(found.needs_return);
                }
                None => unreached += 1,
            }
        }
    }
    assert!(returns > 0 && unreached > 0);
}
