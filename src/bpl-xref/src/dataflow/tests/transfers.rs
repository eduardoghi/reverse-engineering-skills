//! The transfers on the lists of positions give the states that the transfers of
//! [`super::reference`] give, which read and set one position at a time, and every step on the
//! positions is paid before it runs.

use super::super::domain::{self, EAX, EBP, EBX, ECX, ESP, GPRS, Part, Value};
use super::super::effects::{CallFlow, CallSummary, ConservativeEffects, StackDelta};
use super::super::hypotheses::HypothesisSet;
use super::super::sample;
use super::super::solve::xorshift;
use super::super::state::{MAX_KEYS, SPENT, State};
use super::super::transfer::{self, BinOp, Cx, Mem, NO_REG, Op, Ranks, Segment, Src, View};
use super::lattice::{KEYS, layouts, summaries};
use super::reference;
use crate::locate::Exhaustion;

/// The summaries of the calls, those of the lattice, a callee that removes nothing, one that
/// removes an unknown amount, one that links an exception frame, and ones that remove some
/// arguments.
pub(super) fn callees() -> Vec<CallSummary> {
    let mut callees = summaries();
    for (stack, flow) in [
        (StackDelta::CalleePops(0), CallFlow::Returns),
        (StackDelta::Unknown, CallFlow::MayNotReturn),
        (StackDelta::LinksFrame, CallFlow::MayNotReturn),
        (StackDelta::CalleePops(4), CallFlow::Returns),
        (StackDelta::CalleePops(12), CallFlow::NoReturn),
        (StackDelta::CalleePops(64), CallFlow::Returns),
    ] {
        callees.push(CallSummary {
            stack,
            flow,
            ..ConservativeEffects::SUMMARY
        });
    }
    callees
}

fn below(random: &mut u64, n: u64) -> u64 {
    xorshift(random) % n
}

fn hypotheses(random: &mut u64) -> HypothesisSet {
    HypothesisSet::from_bits((xorshift(random) >> 7) as u8)
}

/// An offset at or next to a random key, or anywhere near the keys.
fn target(random: &mut u64, keys: &[i32]) -> i32 {
    match (keys.is_empty(), below(random, 4)) {
        (false, 0..=2) => {
            keys[below(random, keys.len() as u64) as usize] + below(random, 9) as i32 - 4
        }
        _ => 4 * below(random, 80) as i32 - 200,
    }
}

/// A random reached state over `keys`. ESP and EBP are mostly frame addresses at or next to a
/// key, and the list holds none, some, half or every key, with values of every kind, mostly
/// `Top` and `TopF` when it is full, as after a write at an unknown place.
pub(super) fn state_on(random: &mut u64, keys: &[i32]) -> State {
    let mut state = State::entry();
    for reg in 0..GPRS {
        if xorshift(random).is_multiple_of(2) {
            state.regs[reg] = sample::value(random);
        }
        if state.regs[reg].is_bot() {
            state.regs[reg] = Value::constant(reg as u32);
        }
    }
    for reg in [ESP, EBP] {
        if below(random, 5) != 0 {
            let at = target(random, keys);
            state.regs[usize::from(reg)] = Value::entry(ESP, at);
        }
    }
    if below(random, 3) == 0 {
        state.forget(keys, hypotheses(random), hypotheses(random));
    }
    let (density, tops) = [
        (0, false),
        (8, false),
        (50, false),
        (100, false),
        (100, true),
    ][below(random, 5) as usize];
    let common = hypotheses(random);
    for index in 0..keys.len() {
        if below(random, 100) < density {
            let value = if tops {
                let more = if below(random, 4) == 0 {
                    hypotheses(random)
                } else {
                    HypothesisSet::EMPTY
                };
                let hypotheses = common.union(more);
                if below(random, 2) == 0 {
                    Value::top(hypotheses)
                } else {
                    Value::top_f(hypotheses)
                }
            } else {
                sample::value(random)
            };
            if !value.is_bot() {
                state.set_slot(index, value, keys);
            }
        }
    }
    state.escaped = below(random, 3) == 0;
    state.memory = hypotheses(random);
    state
}

fn view(reg: u8) -> View {
    View {
        reg,
        part: Part::Full,
    }
}

fn mem(base: u8, disp: i32, size: u8) -> Mem {
    Mem {
        base,
        index: NO_REG,
        scale: 1,
        size,
        bit: NO_REG,
        segment: Segment::Flat,
        prefixed: false,
        disp: disp as u32,
    }
}

/// A random operation on `state`, which mostly reads or writes the stack at or next to a key,
/// through ESP, through EBP or through another register, of every size, or moves ESP, or
/// calls.
pub(super) fn op_on(random: &mut u64, state: &State, keys: &[i32], callees: usize) -> Op {
    let base = [ESP, ESP, EBP, EBX][below(random, 4) as usize];
    let at = match state.reg(base).kind() {
        domain::Kind::Entry { reg: ESP, delta } => delta,
        _ => 0,
    };
    let size = [4, 4, 4, 2, 1, 8, 10, 0][below(random, 8) as usize];
    let place = mem(base, target(random, keys).wrapping_sub(at), size);
    // Sometimes in the block of the thread, mostly at a known offset, or through `gs:`.
    let place = match below(random, 12) {
        0 => Mem {
            base: [NO_REG, NO_REG, EBX, EAX][below(random, 4) as usize],
            segment: Segment::Fs,
            disp: [0, 4, 0x2c, 0x2e, 0x2f, 0xffc, 0xfff, 0x1000][below(random, 8) as usize],
            ..place
        },
        1 => Mem {
            segment: Segment::Gs,
            ..place
        },
        _ => place,
    };
    let src = if below(random, 3) == 0 {
        Src::Imm(below(random, 9) as u32)
    } else {
        Src::Reg(view(below(random, 8) as u8))
    };
    let delta = |random: &mut u64| 4 * (below(random, 160) as i32 - 40);
    // Sometimes moved away by a bit offset in a register.
    let moved = |random: &mut u64, place: Mem| match below(random, 4) {
        0 => Mem {
            bit: below(random, 8) as u8,
            size: 0,
            ..place
        },
        _ => place,
    };
    // A register that holds an origin which may be a frame address, whose loads keep their site.
    let marked = (0..8u8).find(|&reg| {
        matches!(
            state.reg(reg).kind(),
            domain::Kind::Origin { frame: true, .. }
        )
    });
    match below(random, 17) {
        0 | 1 => Op::Store { mem: place, src },
        2 | 3 => Op::Move {
            dst: view(EAX),
            src: Src::Load(place),
        },
        4 => Op::Generic {
            reads: below(random, 256) as u8,
            writes: 1 << below(random, 8),
            partial: 0,
            conditional: 0,
            untracked: below(random, 3) == 0,
            also: transfer::Also::Nothing,
            incomplete: below(random, 20) == 0,
            adds: [0, 5, -4][below(random, 3) as usize],
            load: (below(random, 2) == 0).then(|| {
                let base = marked.filter(|_| below(random, 2) == 0).unwrap_or(base);
                moved(random, Mem { base, ..place })
            }),
            store: (below(random, 2) == 0).then(|| {
                let place = mem(base, target(random, keys).wrapping_sub(at), size);
                moved(random, place)
            }),
        },
        5 => Op::Push {
            delta: if below(random, 4) == 0 { -2 } else { -4 },
            src: Some(src),
        },
        6 => Op::Pop {
            dst: Some(view(ECX)),
            store: (below(random, 4) == 0).then_some(place),
            delta: 4,
        },
        7 => Op::PushAll {
            delta: if below(random, 3) == 0 { -16 } else { -32 },
        },
        8 => Op::PopAll { delta: 32 },
        9 => Op::Leave,
        10 | 11 => Op::Call {
            summary: below(random, callees as u64 + 1) as u32,
        },
        12 => Op::Ret {
            pop: 4 * below(random, 4) as u16,
        },
        13 => Op::Binary {
            op: BinOp::Add,
            dst: view(ESP),
            src: Src::Imm(delta(random) as u32),
        },
        14 => Op::Move {
            dst: view(ESP),
            src: Src::Reg(view([EBP, EAX][below(random, 2) as usize])),
        },
        15 => Op::XchgMem {
            reg: view(EAX),
            mem: place,
        },
        _ => Op::Store {
            mem: mem(EBX, 0, 4),
            src,
        },
    }
}

/// Applies `op` with the transfers on the lists, without ranks or with them, paying to `pay`.
pub(super) fn apply(
    state: &mut State,
    op: &Op,
    keys: &[i32],
    callees: &[CallSummary],
    ranks: Option<&Ranks>,
    pay: &mut dyn FnMut(u64) -> Result<(), Exhaustion>,
) {
    domain::with_test_sets(|sets| {
        let mut cx = Cx {
            summaries: callees,
            writes: &[],
            changed: 0,
            changes: &[],
            keys,
            arena: domain::Arena::Building(sets),
            pay,
            ranks,
        };
        transfer::apply(state, op, 0x1000, &mut cx).expect("no quota");
    });
}

/// [`reference::apply`] in the arena of the tests.
fn apply_reference(state: &mut State, op: &Op, keys: &[i32], callees: &[CallSummary]) {
    domain::with_test_sets(|sets| {
        let mut cx = Cx {
            summaries: callees,
            writes: &[],
            changed: 0,
            changes: &[],
            keys,
            arena: domain::Arena::Building(sets),
            pay: &mut |_| Ok(()),
            ranks: None,
        };
        reference::apply(state, op, 0x1000, &mut cx);
    });
}

/// The ranks of `keys` with their table, when they span few enough offsets.
fn ranks_of(keys: &[i32]) -> Option<Ranks> {
    let mut ranks = Ranks::of(keys)?;
    if Ranks::table_work(keys) > 0 {
        ranks.build(keys);
    }
    Some(ranks)
}

/// Every transfer over the lists, with and without the ranks of the keys, gives the state
/// that setting one position at a time gives, over runs of operations from random states on
/// every layout, [`MAX_KEYS`] positions included, and keeps the counts of the list and its
/// form.
#[test]
fn the_transfers_on_the_lists_equal_those_one_position_at_a_time() {
    let callees = callees();
    let mut random = 0x7a5f_e125;
    let mut seen = [0usize; 13];
    for keys in layouts() {
        let ranks = ranks_of(&keys);
        let rounds = if keys == KEYS { 3000 } else { 400 };
        for _ in 0..rounds {
            let start = state_on(&mut random, &keys);
            let (mut fast, mut ranked, mut slow) = (start.clone(), start.clone(), start);
            for _ in 0..8 {
                if !slow.reached() {
                    break;
                }
                let op = op_on(&mut random, &slow, &keys, callees.len());
                let before = slow.clone();
                apply(&mut fast, &op, &keys, &callees, None, &mut |_| Ok(()));
                apply(
                    &mut ranked,
                    &op,
                    &keys,
                    &callees,
                    ranks.as_ref(),
                    &mut |_| Ok(()),
                );
                apply_reference(&mut slow, &op, &keys, &callees);
                assert_eq!(fast, slow, "{op:?}\n{before:?}");
                assert_eq!(ranked, slow, "{op:?}\n{before:?}");
                assert_eq!(fast.hypotheses(), slow.hypotheses());
                assert!(fast.slots_are_counted(&keys), "{fast:?}");
                assert!(ranked.slots_are_counted(&keys), "{ranked:?}");
                seen[kind(&op)] += 1;
            }
        }
    }
    assert!(seen.iter().all(|&count| count > 100), "{seen:?}");
}

/// The variant of an operation, for the counts of the tests.
fn kind(op: &Op) -> usize {
    match op {
        Op::Store { .. } => 0,
        Op::Move {
            src: Src::Load(_), ..
        } => 1,
        Op::Generic { .. } => 2,
        Op::Push { .. } => 3,
        Op::Pop { .. } => 4,
        Op::PushAll { .. } => 5,
        Op::PopAll { .. } => 6,
        Op::Leave => 7,
        Op::Call { .. } => 8,
        Op::Ret { .. } => 9,
        Op::Binary { .. } => 10,
        Op::Move { .. } => 11,
        Op::XchgMem { .. } => 12,
        _ => 13,
    }
}

/// Before each payment the work done since the transfer began, counted apart, is at most
/// what was paid before it, so every step on the positions is paid before it runs, on every
/// layout and up to [`MAX_KEYS`] listed positions, with the ranks and without them, and the
/// ranks themselves cost what [`Ranks`] charges.
#[test]
fn every_step_of_a_transfer_is_paid_before_it_runs() {
    let spent = || SPENT.with(|spent| spent.get());
    let callees = callees();
    let mut random = 0x0c4a_57ed;
    let mut most = (0u64, 0u64);
    for keys in layouts() {
        SPENT.with(|spent| spent.set(0));
        let ranks = ranks_of(&keys);
        let table = Ranks::table_work(&keys);
        assert!(
            spent() <= transfer_search(&keys) + table,
            "{} > {}",
            spent(),
            transfer_search(&keys) + table
        );
        let rounds = if keys == KEYS { 3000 } else { 400 };
        for _ in 0..rounds {
            let mut state = state_on(&mut random, &keys);
            for _ in 0..8 {
                if !state.reached() {
                    break;
                }
                let op = op_on(&mut random, &state, &keys, callees.len());
                for ranks in [None, ranks.as_ref()] {
                    let mut copy = state.clone();
                    SPENT.with(|spent| spent.set(0));
                    let mut paid = 0;
                    let before = copy.clone();
                    apply(&mut copy, &op, &keys, &callees, ranks, &mut |units| {
                        assert!(spent() <= paid, "{} > {paid} {op:?}\n{before:?}", spent());
                        paid += units;
                        Ok(())
                    });
                    assert!(spent() <= paid, "{} > {paid} {op:?}\n{before:?}", spent());
                    if spent() > most.0 {
                        most = (spent(), paid);
                    }
                }
                apply(
                    &mut state,
                    &op,
                    &keys,
                    &callees,
                    ranks.as_ref(),
                    &mut |_| Ok(()),
                );
            }
        }
    }
    assert!(most.0 > 4 * MAX_KEYS as u64, "{most:?}");
}

/// Work of the search of the local keys of [`Ranks::of`].
fn transfer_search(keys: &[i32]) -> u64 {
    super::super::state::search_work(keys.len())
}

/// A refused payment stops the transfer at the step it would pay, so no step runs unpaid,
/// and an analysis that stops sees the state partly changed.
#[test]
fn a_refused_payment_stops_the_transfer() {
    let callees = callees();
    let keys: Vec<i32> = (0..MAX_KEYS as i32).map(|index| 4 * (index - 64)).collect();
    let mut random = 0x5709_ca11;
    let mut stopped = 0;
    for _ in 0..2000 {
        let state = state_on(&mut random, &keys);
        let op = op_on(&mut random, &state, &keys, callees.len());
        let mut first = state.clone();
        let mut payments = 0u32;
        apply(&mut first, &op, &keys, &callees, None, &mut |_| {
            payments += 1;
            Ok(())
        });
        if payments == 0 {
            continue;
        }
        let refuse = below(&mut random, u64::from(payments)) as u32;
        let mut copy = state.clone();
        let mut calls = 0;
        SPENT.with(|spent| spent.set(0));
        let mut paid = 0;
        let result = domain::with_test_sets(|sets| {
            let mut cx = Cx {
                summaries: &callees,
                writes: &[],
                changed: 0,
                changes: &[],
                keys: &keys,
                arena: domain::Arena::Building(sets),
                pay: &mut |units| {
                    if calls == refuse {
                        return Err(Exhaustion::Cfg(crate::cfg::CfgResource::Dataflow));
                    }
                    calls += 1;
                    paid += units;
                    Ok(())
                },
                ranks: None,
            };
            transfer::apply(&mut copy, &op, 0x1000, &mut cx)
        });
        assert!(result.is_err());
        assert!(SPENT.with(|spent| spent.get()) <= paid);
        stopped += 1;
    }
    assert!(stopped > 1000, "{stopped}");
}

/// The table of the ranks gives, for every offset, the number of keys below it, as a search
/// of the keys does, before and after it is built, and its walk costs what
/// [`Ranks::table_work`] charges.
#[test]
fn the_ranks_give_what_a_search_of_the_keys_gives() {
    let mut layouts = layouts();
    layouts.push(vec![-9, -7, -6, -1, 0, 3, 5, 12]);
    layouts.push(vec![-4000, -8, 4, 90]);
    for keys in layouts {
        let Some(mut ranks) = Ranks::of(&keys) else {
            assert!(keys.is_empty());
            continue;
        };
        let (first, last) = (i64::from(keys[0]), i64::from(*keys.last().unwrap()));
        let check = |ranks: &Ranks| {
            for bound in first - 9..=last + 9 {
                let expected = keys.partition_point(|&key| i64::from(key) < bound);
                assert_eq!(
                    transfer::below(&keys, Some(ranks), bound),
                    expected,
                    "{bound}"
                );
                assert_eq!(transfer::below(&keys, None, bound), expected, "{bound}");
            }
        };
        check(&ranks);
        SPENT.with(|spent| spent.set(0));
        ranks.build(&keys);
        assert!(SPENT.with(|spent| spent.get()) <= Ranks::table_work(&keys));
        check(&ranks);
    }
}

/// The copy of the entry state of a block pays its listed positions before it runs, and the
/// copy equals the entry.
#[test]
fn the_copy_of_an_entry_state_is_paid_before_it_runs() {
    let mut random = 0x0c0f_e5ed;
    let mut most = 0;
    for keys in layouts() {
        for _ in 0..200 {
            let entry = state_on(&mut random, &keys);
            SPENT.with(|spent| spent.set(0));
            let mut paid = 0;
            let copy = domain::with_test_sets(|sets| {
                let mut cx = Cx {
                    summaries: &[],
                    writes: &[],
                    changed: 0,
                    changes: &[],
                    keys: &keys,
                    arena: domain::Arena::Building(sets),
                    pay: &mut |units| {
                        assert_eq!(SPENT.with(|spent| spent.get()), 0);
                        paid += units;
                        Ok(())
                    },
                    ranks: None,
                };
                transfer::start(&entry, &mut cx).expect("no quota")
            });
            let spent = SPENT.with(|spent| spent.get());
            assert!(spent <= paid, "{spent} > {paid}");
            assert_eq!(copy, entry);
            most = most.max(spent);
        }
    }
    assert_eq!(most, MAX_KEYS as u64);
}

/// A read of a stack position pays its searches before it runs, gives the value of the position
/// or any value off the keys, reads a position of the frame at EBP plus its offset only where EBP
/// is an address of the frame, and reads nothing in a state no execution reaches.
#[test]
fn a_read_of_a_position_is_paid_before_it_runs_and_gives_the_position() {
    use super::super::points::{self, Position, Read};
    let mut random = 0x0004_c2ad;
    let mut most = 0;
    let (mut keyed, mut off, mut frames, mut no_frame) = (0, 0, 0, 0);
    for keys in layouts() {
        for _ in 0..200 {
            let state = state_on(&mut random, &keys);
            let offset = target(&mut random, &keys);
            for position in [Position::Stack(offset), Position::Frame(offset)] {
                SPENT.with(|spent| spent.set(0));
                let mut paid = 0;
                let read = domain::with_test_sets(|sets| {
                    points::read(&state, position, &keys, sets, &mut |units| {
                        assert_eq!(SPENT.with(|spent| spent.get()), 0);
                        paid += units;
                        Ok::<(), Exhaustion>(())
                    })
                })
                .expect("no quota");
                let spent = SPENT.with(|spent| spent.get());
                assert!(spent <= paid, "{spent} > {paid}");
                assert_eq!(paid, points::read_work(keys.len(), state.listed()));
                most = most.max(spent);
                let at = match position {
                    Position::Stack(offset) => Some(offset),
                    Position::Frame(offset) => match state.regs[usize::from(EBP)].kind() {
                        domain::Kind::Entry { reg: ESP, delta } => Some(delta.wrapping_add(offset)),
                        _ => None,
                    },
                };
                let expected = match at {
                    None => {
                        no_frame += 1;
                        Read::NoFrame
                    }
                    Some(at) => {
                        frames += usize::from(matches!(position, Position::Frame(_)));
                        let value = match keys.iter().position(|&key| key == at) {
                            Some(index) => {
                                keyed += 1;
                                state.slot(index, &keys)
                            }
                            None => {
                                off += 1;
                                Value::top_f(HypothesisSet::EMPTY)
                            }
                        };
                        Read::Slot {
                            value,
                            atoms: domain::with_test_sets(|sets| points::atoms_of(value, sets)),
                        }
                    }
                };
                assert_eq!(read, expected, "{position:?} {keys:?}");
            }
        }
    }
    assert!(keyed > 0 && off > 0 && frames > 0 && no_frame > 0);
    assert!(most > 2, "{most}");
    // a state no execution reaches is not read, and pays nothing
    let mut paid = 0;
    let read = domain::with_test_sets(|sets| {
        points::read(
            &State::UNREACHED,
            Position::Stack(0),
            &KEYS[..],
            sets,
            &mut |units| {
                paid += units;
                Ok::<(), Exhaustion>(())
            },
        )
    });
    assert_eq!(read, Ok(Read::Absent));
    assert_eq!(paid, 0);
}
