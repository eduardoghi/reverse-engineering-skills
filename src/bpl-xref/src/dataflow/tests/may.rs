//! What a body may write in what it received, by its instructions.

use super::super::domain::{EAX, ECX, EDX, Sets};
use super::super::effects::{CallSummary, ConservativeEffects};
use super::super::left;
use super::super::may::{Base, Extent, MayLeave, MayWrite, Put, Writes};
use super::super::solve::{self, Unmetered, VisitOrder};
use super::super::{FlowMeter, lists};
use super::interpreter::{Random, Sample, build};
use crate::Budget;
use crate::cfg::{CfgBudget, CfgLimits};

const RET: &[u8] = &[0xc3];
/// `mov [eax], edx`, `mov [eax], ecx` and `mov ecx, [eax]`.
const PUT: &[u8] = &[0x89, 0x10];
const GIVE_BACK: &[u8] = &[0x89, 0x08];
const TAKE: &[u8] = &[0x8b, 0x08];
/// `mov dword [eax], 5`.
const NUMBER: &[u8] = &[0xc7, 0x00, 5, 0, 0, 0];

type Succs<'a> = &'a [&'a [(u32, bool)]];

/// The list of a body whose blocks without successors return, with the work of making it.
fn listed(blocks: &[&[&[u8]]], succs: Succs<'_>) -> (Vec<MayWrite>, u64) {
    let code: Vec<Vec<Vec<u8>>> = blocks
        .iter()
        .map(|block| block.iter().map(|bytes| bytes.to_vec()).collect())
        .collect();
    let succs: Vec<_> = succs.iter().map(|succs| succs.to_vec()).collect();
    let Sample { mut program, .. } = build(&code, &succs, vec![]);
    for (block, succs) in program.blocks.iter_mut().zip(&succs) {
        block.return_pop = succs.is_empty().then_some(0);
    }
    let mut sets = Sets::default();
    let order = VisitOrder::ReversePostorder;
    let fixpoint = solve::solve(&program, order, &mut Unmetered, &mut sets).unwrap();
    let mut parent = Budget::default();
    let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
    let (states, keys) = (&fixpoint.entry, &fixpoint.keys);
    let mut list = Writes::default();
    left::left(&mut budget, &program, states, keys, &sets, &[], &mut list).unwrap();
    drop(budget);
    (list.all().to_vec(), parent.used().work)
}

/// The place, the extent, the value and whether it is always made, of each write of one block.
fn line(code: &[&[u8]]) -> Vec<(Base, Option<i32>, i32, Extent, Put, bool)> {
    told(&listed(&[&[code, &[RET]].concat()], &[&[]]).0)
}

fn told(list: &[MayWrite]) -> Vec<(Base, Option<i32>, i32, Extent, Put, bool)> {
    let told = |one: &MayWrite| {
        (
            one.base, one.via, one.disp, one.extent, one.value, one.always,
        )
    };
    list.iter().map(told).collect()
}

const IN_EAX: Base = Base::Register(EAX);
const WHOLE: Extent = Extent::Bytes(4);
const EDX_THERE: Put = Put::Received(Base::Register(EDX), 0);

/// Each write is told by what the routine received, with what it puts there.
#[test]
fn a_write_is_told_by_what_the_routine_received() {
    let one = |code: &[&[u8]], place, extent, value, always| {
        let (base, via, disp) = place;
        assert_eq!(
            line(code),
            [(base, via, disp, extent, value, always)],
            "{code:02x?}"
        );
    };
    one(&[PUT], (IN_EAX, None, 0), WHOLE, EDX_THERE, true);
    one(&[NUMBER], (IN_EAX, None, 0), WHOLE, Put::Number(5), true);
    // mov [eax+4], dl; or dword [eax], 1; add edx, edx and mov [eax], edx
    let part: &[u8] = &[0x88, 0x50, 4];
    one(
        &[part],
        (IN_EAX, None, 4),
        Extent::Bytes(1),
        Put::Made,
        false,
    );
    one(
        &[&[0x83, 0x08, 1]],
        (IN_EAX, None, 0),
        WHOLE,
        Put::Made,
        false,
    );
    // mov [esp+8], edx, over the second argument, and mov ecx, [esp+4]; mov [ecx+8], edx
    one(
        &[&[0x89, 0x54, 0x24, 8]],
        (Base::Frame, None, 8),
        WHOLE,
        EDX_THERE,
        true,
    );
    let argument: &[&[u8]] = &[&[0x8b, 0x4c, 0x24, 4], &[0x89, 0x51, 8]];
    one(
        argument,
        (Base::Argument(4), None, 8),
        WHOLE,
        EDX_THERE,
        true,
    );
    // mov ecx, [eax+4]; mov [ecx+8], edx
    let through: &[&[u8]] = &[&[0x8b, 0x48, 4], &[0x89, 0x51, 8]];
    one(through, (IN_EAX, Some(4), 8), WHOLE, EDX_THERE, false);
    // mov [eax+ecx*4+8], edx, and the same after and ecx, 3
    let any: &[u8] = &[0x89, 0x54, 0x88, 8];
    one(
        &[any],
        (IN_EAX, None, 8),
        Extent::Anywhere,
        EDX_THERE,
        false,
    );
    let few: &[&[u8]] = &[&[0x83, 0xe1, 3], any];
    one(few, (IN_EAX, None, 8), Extent::Bytes(16), EDX_THERE, false);
}

/// An index that may leave parts of the value in two dwords puts there what nobody knows, and one that
/// goes past the bytes that a size tells has none.
#[test]
fn an_index_says_what_it_leaves_and_how_far() {
    let put = |index: &[&[u8]], store: &[u8]| {
        let [(IN_EAX, None, 8, extent, value, false)] = line(&[index, &[store]].concat())[..]
        else {
            panic!("{index:02x?}");
        };
        (extent, value)
    };
    // mov [eax+ecx*scale+8], edx
    let [by_1, by_2, by_4] = [0x08, 0x48, 0x88].map(|sib| [0x89, 0x54, sib, 8]);
    // and ecx, 3Fh; and ecx, 3Eh; and ecx, 3Ch; movzx ecx, cl
    let [any, twos, fours] = [0x3f, 0x3e, 0x3c].map(|mask| [0x83, 0xe1, mask]);
    let byte: &[u8] = &[0x0f, 0xb6, 0xc9];
    assert_eq!(put(&[&any], &by_1), (Extent::Bytes(67), Put::Made));
    assert_eq!(put(&[&any], &by_2), (Extent::Bytes(130), Put::Made));
    assert_eq!(put(&[&twos], &by_1), (Extent::Bytes(66), Put::Made));
    assert_eq!(put(&[&twos], &by_2), (Extent::Bytes(128), EDX_THERE));
    assert_eq!(put(&[&fours], &by_1), (Extent::Bytes(64), EDX_THERE));
    assert_eq!(put(&[byte], &by_1), (Extent::Past, Put::Made));
    assert_eq!(put(&[byte], &by_4), (Extent::Past, EDX_THERE));
    assert_eq!(put(&[], &by_2), (Extent::Anywhere, Put::Made));
    assert_eq!(put(&[], &by_4), (Extent::Anywhere, EDX_THERE));
    // mov ecx, 4; test esi, esi; je over mov ecx, number
    let one_of = |number: u8| {
        let first: &[&[u8]] = &[&[0xb9, 4, 0, 0, 0], &[0x85, 0xf6], &[0x74, 5]];
        let other = [0xb9, number, 0, 0, 0];
        let succs: Succs<'_> = &[&[(1, false), (2, false)], &[(2, false)], &[]];
        let list = listed(&[first, &[&other], &[&by_1, RET]], succs);
        let values = told(&list.0).into_iter();
        values.map(|one| (one.3, one.4)).collect::<Vec<_>>()
    };
    assert_eq!(one_of(12), [(Extent::Bytes(12), EDX_THERE)]);
    assert_eq!(one_of(13), [(Extent::Bytes(13), Put::Made)]);
}

/// A write by an index in the frame of the routine is of its caller when it may get there.
#[test]
fn an_index_in_the_routine_may_get_to_its_caller() {
    // and ecx, 7Fh; mov [esp+ecx*4+disp], edx
    let from = |disp: i32| {
        let store = [&[0x89, 0x94, 0x8c][..], &disp.to_le_bytes()].concat();
        line(&[&[0x83, 0xe1, 0x7f], &store])
    };
    assert_eq!(from(-0x1fc), []);
    let past = (Base::Frame, None, -0x1f8, Extent::Past, EDX_THERE, false);
    assert_eq!(from(-0x1f8), [past]);
    // mov [esp+ecx*4-1F8h], edx, when nothing is known of the index
    assert_eq!(line(&[&[0x89, 0x94, 0x8c, 8, 0xfe, 0xff, 0xff]]), []);
}

/// The frame of the routine is not of who calls it, and a place of the image is only when it is known.
#[test]
fn a_write_in_the_routine_or_anywhere_in_the_image_is_not_told() {
    // push edx; mov [esp-8], edx; mov [ecx*4+401000h], edx
    let own: [&[&[u8]]; 3] = [
        &[&[0x52], &[0x5a]],
        &[&[0x89, 0x54, 0x24, 0xf8]],
        &[&[0x89, 0x14, 0x8d, 0, 0x10, 0x40, 0]],
    ];
    for code in own {
        assert_eq!(line(code), [], "{code:02x?}");
    }
    // mov [401000h], edx, and mov ecx, 401000h; mov [ecx], edx
    let fixed: [&[&[u8]]; 2] = [
        &[&[0x89, 0x15, 0, 0x10, 0x40, 0]],
        &[&[0xb9, 0, 0x10, 0x40, 0], &[0x89, 0x11]],
    ];
    for code in fixed {
        let place = (Base::Fixed, None, 0x0040_1000, WHOLE, EDX_THERE, true);
        assert_eq!(line(code), [place], "{code:02x?}");
    }
}

/// A write that puts back what was there is not told, and it hides the ones since the load alone.
#[test]
fn a_write_that_puts_back_what_was_there_is_not_told() {
    assert_eq!(line(&[TAKE, GIVE_BACK]), []);
    assert_eq!(line(&[TAKE, PUT, GIVE_BACK]), []);
    // mov ecx, [eax]; mov [eax], edx; test esi, esi; je over mov [eax], ecx
    let first: &[&[u8]] = &[TAKE, PUT, &[0x85, 0xf6], &[0x74, 2]];
    let succs: Succs<'_> = &[&[(1, false), (2, false)], &[(2, false)], &[]];
    let some = listed(&[first, &[GIVE_BACK], &[RET]], succs);
    assert_eq!(told(&some.0), [(IN_EAX, None, 0, WHOLE, EDX_THERE, false)]);
    let before = line(&[PUT, TAKE, GIVE_BACK]);
    assert_eq!(before, [(IN_EAX, None, 0, WHOLE, EDX_THERE, false)]);
}

/// A certain write hides the ones before it on every path, and an exception may leave between them.
#[test]
fn a_certain_write_hides_the_ones_before_it() {
    assert_eq!(
        line(&[PUT, NUMBER]),
        [(IN_EAX, None, 0, WHOLE, Put::Number(5), true)]
    );
    // two bytes are not the whole of it. mov [eax], dx
    let half: &[u8] = &[0x66, 0x89, 0x10];
    assert_eq!(line(&[NUMBER, half]).len(), 2);
    // test ecx, ecx; je over the last write
    let branch: &[&[u8]] = &[PUT, &[0x85, 0xc9], &[0x74, 6]];
    let some = listed(
        &[branch, &[NUMBER], &[RET]],
        &[&[(1, false), (2, false)], &[(2, false)], &[]],
    );
    assert_eq!(
        told(&some.0),
        [
            (IN_EAX, None, 0, WHOLE, Put::Number(5), false),
            (IN_EAX, None, 0, WHOLE, EDX_THERE, false),
        ]
    );
    let handler = listed(&[&[PUT, NUMBER, RET], &[RET]], &[&[(1, true)], &[]]);
    assert_eq!(handler.0.len(), 2, "{:?}", handler.0);
}

/// Only the bytes at each end of a write are left out when they are written again.
#[test]
fn a_write_is_told_without_the_ends_that_are_written_again() {
    // movups [eax], xmm0, and mov [eax+at], edx
    const WIDE: &[u8] = &[0x0f, 0x11, 0x00];
    let rest = |places: &[u8]| {
        let stores: Vec<[u8; 3]> = places.iter().map(|&at| [0x89, 0x50, at]).collect();
        let code: Vec<&[u8]> = [WIDE]
            .into_iter()
            .chain(stores.iter().map(|store| &store[..]))
            .collect();
        let wide = line(&code).into_iter().filter(|one| one.4 == Put::Made);
        let wide = wide.map(|(.., disp, extent, _, _)| (disp, extent));
        wide.collect::<Vec<_>>()
    };
    assert_eq!(rest(&[]), [(0, Extent::Bytes(16))]);
    assert_eq!(rest(&[0]), [(4, Extent::Bytes(12))]);
    assert_eq!(rest(&[12]), [(0, Extent::Bytes(12))]);
    assert_eq!(rest(&[13]), [(0, Extent::Bytes(13))]);
    assert_eq!(rest(&[0, 8, 12]), [(4, Extent::Bytes(4))]);
    assert_eq!(rest(&[4, 8]), [(0, Extent::Bytes(16))]);
    assert_eq!(rest(&[0, 4, 8, 12]), []);
    // mov dword [eax], 5; mov [eax+2], edx
    let part = line(&[NUMBER, &[0x89, 0x50, 2]])[0];
    assert_eq!(part, (IN_EAX, None, 0, Extent::Bytes(2), Put::Made, true));
}

/// What the routine writes on a way that never returns is not told.
#[test]
fn a_write_that_no_return_follows_is_not_told() {
    // test ecx, ecx; je to the return, or a loop that never ends
    let branch: &[&[u8]] = &[&[0x85, 0xc9], &[0x74, 6]];
    for (after, count) in [(1, 0), (2, 1)] {
        let succs: Succs<'_> = &[&[(1, false), (2, false)], &[(after, false)], &[]];
        let found = listed(&[branch, &[NUMBER], &[RET]], succs);
        assert_eq!(found.0.len(), count, "{after}");
    }
}

/// A string instruction is told however the direction flag is, by as much as the ones before it
/// moved EDI.
/// A bit offset goes on in the dwords after the address, up to the one of the most that it can be,
/// and in the ones before it unless a mask leaves it no sign.
#[test]
fn a_write_of_a_bit_is_told_by_the_most_that_its_offset_can_be() {
    // btr [eax+4], edx
    const BTR: &[u8] = &[0x0f, 0xb3, 0x50, 4];
    let told = |before: &[&[u8]], write| {
        let found = line(&[before, &[write]].concat());
        assert!(found.len() == 1, "{found:?}");
        assert_eq!(found[0].0, IN_EAX);
        (found[0].2, found[0].3)
    };
    for (before, expected) in [
        (&[][..], (4, Extent::Anywhere)),
        // and edx, 0xff, 0x1f and 0x7fff
        (&[&[0x81, 0xe2, 0xff, 0, 0, 0][..]], (4, Extent::Bytes(32))),
        (&[&[0x83, 0xe2, 0x1f]], (4, Extent::Bytes(4))),
        (&[&[0x81, 0xe2, 0xff, 0x7f, 0, 0]], (4, Extent::Past)),
        // and edx, 0xffff, which is a negative number for an operand of 16 bits
        (&[&[0x81, 0xe2, 0xff, 0xff, 0, 0]], (4, Extent::Anywhere)),
        // mov edx, 69 and mov edx, -1
        (&[&[0xba, 69, 0, 0, 0]], (12, Extent::Bytes(4))),
        (&[&[0xba, 0xff, 0xff, 0xff, 0xff]], (4, Extent::Anywhere)),
        // mov edx, esp; and edx, 0xff
        (
            &[&[0x8b, 0xd4], &[0x81, 0xe2, 0xff, 0, 0, 0]],
            (4, Extent::Bytes(32)),
        ),
    ] {
        assert_eq!(told(before, BTR), expected, "{before:02x?}");
    }
    // and ecx, 3; and edx, 0xff; btr [eax+4*ecx+4], edx
    let indexed: [&[u8]; 2] = [&[0x83, 0xe1, 3], &[0x81, 0xe2, 0xff, 0, 0, 0]];
    let write = &[0x0f, 0xb3, 0x54, 0x88, 4];
    assert_eq!(told(&indexed, write), (4, Extent::Bytes(44)));
}

/// A byte that may be a part of an address of the frame bounds a bit offset. As a count or an index
/// of a write that starts in the frame of the routine it is as one of no known bits, which stays there.
#[test]
fn a_count_or_an_index_of_a_byte_stays_in_the_frame_it_starts_in() {
    // mov ecx, esp; and ecx, 0xff
    let byte: [&[u8]; 2] = [&[0x8b, 0xcc], &[0x81, 0xe1, 0xff, 0, 0, 0]];
    for (write, count) in [
        // lea edi, [esp-32]; rep stosb
        (&[&[0x8d, 0x7c, 0x24, 0xe0][..], &[0xf3, 0xaa]][..], 0),
        // mov [esp+ecx-32], al
        (&[&[0x88, 0x44, 0x0c, 0xe0]], 0),
        // bts [esp-32], ecx and bts [esp-16], ecx
        (&[&[0x0f, 0xab, 0x4c, 0x24, 0xe0]], 0),
        (&[&[0x0f, 0xab, 0x4c, 0x24, 0xf0]], 1),
        // mov edi, eax; rep stosb
        (&[&[0x8b, 0xf8], &[0xf3, 0xaa]], 1),
    ] {
        let list = line(&[&byte, write].concat());
        assert_eq!(list.len(), count, "{write:02x?}: {list:?}");
    }
}

#[test]
fn a_string_instruction_goes_either_way() {
    // lea edi, [eax+16]; movsd four times
    const MOVSD: &[u8] = &[0xa5];
    let found = line(&[&[0x8d, 0x78, 16], MOVSD, MOVSD, MOVSD, MOVSD]);
    let reach = found.iter().map(|&(base, _, disp, extent, ..)| {
        let Extent::Bytes(size) = extent else {
            panic!("{found:?}");
        };
        assert_eq!(base, IN_EAX);
        (disp, disp + i32::from(size))
    });
    let (from, to) = reach.fold((i32::MAX, i32::MIN), |all, one| {
        (all.0.min(one.0), all.1.max(one.1))
    });
    assert_eq!((from, to), (4, 32));
}

/// The write of a block may be the last one when the next block is left by an exception, whose handler
/// writes nothing.
#[test]
fn a_write_is_told_when_an_exception_leaves_the_block_after_it() {
    let blocks: &[&[&[u8]]] = &[&[PUT], &[&[0x90]], &[NUMBER, RET], &[RET]];
    for (handled, count) in [(true, 2), (false, 1)] {
        let next: &[(u32, bool)] = if handled {
            &[(2, false), (3, true)]
        } else {
            &[(2, false)]
        };
        let (list, _) = listed(blocks, &[&[(1, false)], next, &[], &[]]);
        assert_eq!(list.len(), count, "{list:?}");
    }
}

/// Nothing is certain of a place when an index that is not known may have written over it.
#[test]
fn a_write_anywhere_leaves_no_other_one_certain() {
    // mov [ecx+edx*4], edx or mov [eax+edx*4], edx, and mov dword [eax], 5
    for (any, always) in [([0x89, 0x14, 0x91], true), ([0x89, 0x14, 0x90], false)] {
        let list = line(&[&any, NUMBER]);
        let found = list.iter().find(|one| one.4 == Put::Number(5));
        assert_eq!(found.map(|one| one.5), Some(always), "{list:?}");
    }
    // movzx ecx, cl; mov [eax+ecx*4-100h], edx, which goes on over it, and one that starts after it
    for (from, always) in [(-0x100i32, false), (4, true)] {
        let past = [&[0x89, 0x94, 0x88][..], &from.to_le_bytes()].concat();
        let list = line(&[&[0x0f, 0xb6, 0xc9], &past, NUMBER]);
        let found = list.iter().find(|one| one.4 == Put::Number(5));
        assert_eq!(found.map(|one| one.5), Some(always), "{list:?}");
    }
    // The same over two that start before it, mov [eax-8], edx and mov [eax-4], edx
    let list = line(&[
        &[0x89, 0x14, 0x90],
        &[0x89, 0x50, 0xf8],
        &[0x89, 0x50, 0xfc],
    ]);
    assert!(list.len() == 3 && list.iter().all(|one| !one.5), "{list:?}");
}

/// The places over the limit hide nothing, and the work grows with the writes and not with their
/// square, as the looks at the marks do.
#[test]
fn the_cost_of_the_list() {
    let work = |count: u32| {
        // mov dword [eax+disp], 5
        let store = |at: u32| [&[0xc7, 0x80][..], &(4 * at).to_le_bytes(), &[5, 0, 0, 0]].concat();
        let stores: Vec<Vec<u8>> = (0..count).chain(0..count).map(store).collect();
        let code: Vec<&[u8]> = stores.iter().map(Vec::as_slice).chain([RET]).collect();
        let before = crate::LOOKED.get();
        let (list, work) = listed(&[&code], &[&[]]);
        assert_eq!(list.len(), count as usize);
        let looks = crate::LOOKED.get() - before;
        assert!(looks <= work, "{looks} of {work}");
        [work, looks]
    };
    let costs = [64, 128, 256, 512].map(work);
    for pair in costs.windows(2) {
        for (one, next) in pair[0].iter().zip(pair[1]) {
            assert!(next < 5 * one / 2, "{costs:?}");
        }
    }
}

/// A step of a random body over the 12 bytes that EAX and ECX point to.
#[derive(Clone, Copy, Debug)]
enum Step {
    /// Puts a number of its own, of one byte or of four.
    Number(usize, usize, usize),
    /// Puts what a register has, EDX or one that a load may have changed.
    Register(usize, usize, usize),
    Load(usize, usize, usize),
}

/// EDX, EBX and ESI.
const REGS: [u8; 3] = [2, 3, 6];

impl Step {
    fn random(random: &mut Random) -> Self {
        let mut pick = |of: u64| random.below(of) as usize;
        let (base, disp) = (pick(2), 4 * pick(2));
        match pick(5) {
            0 => Step::Number(base, disp + pick(4), 1),
            1 => Step::Number(base, disp, 4),
            2 => Step::Load(1 + pick(2), base, disp),
            _ => Step::Register(pick(3), base, disp),
        }
    }

    /// The instruction, whose number is `own`.
    fn code(self, own: u8) -> Vec<u8> {
        let place = |reg: u8, base: usize, disp: usize| [0x40 | reg << 3 | base as u8, disp as u8];
        match self {
            Step::Number(base, disp, 1) => [&[0xc6][..], &place(0, base, disp), &[own]].concat(),
            Step::Number(base, disp, _) => [&[0xc7][..], &place(0, base, disp), &[own; 4]].concat(),
            Step::Register(reg, base, disp) => {
                [&[0x89][..], &place(REGS[reg], base, disp)].concat()
            }
            Step::Load(reg, base, disp) => [&[0x8b][..], &place(REGS[reg], base, disp)].concat(),
        }
    }

    fn run(self, own: u8, bytes: &mut [[u8; 8]; 2], regs: &mut [[u8; 4]; 3]) {
        match self {
            Step::Number(base, disp, size) => bytes[base][disp..disp + size].fill(own),
            Step::Register(reg, base, disp) => {
                bytes[base][disp..disp + 4].copy_from_slice(&regs[reg])
            }
            Step::Load(reg, base, disp) => {
                regs[reg].copy_from_slice(&bytes[base][disp..disp + 4]);
            }
        }
    }
}

/// On every path of a random body, each byte that it leaves changed is of a write of the list, and
/// what the list says that is always there is there.
#[test]
fn what_a_random_body_changes_is_in_the_list() {
    let mut random = Random(0x9e37_79b9_7f4a_7c15);
    // the blocks go down, and the last one returns
    let shapes: [Succs<'_>; 3] = [
        &[&[(1, false)], &[]],
        &[&[(1, false), (2, false)], &[(2, false)], &[]],
        &[&[(1, false), (2, false)], &[(3, false)], &[(3, false)], &[]],
    ];
    let (mut told, mut always, mut idle) = (0, 0, 0);
    for round in 0..3000 {
        let succs = shapes[round % shapes.len()];
        let blocks: Vec<Vec<Step>> = succs
            .iter()
            .map(|_| {
                (0..random.below(4))
                    .map(|_| Step::random(&mut random))
                    .collect()
            })
            .collect();
        let number = |block: usize, at: usize| (1 + 8 * block + at) as u8;
        let code: Vec<Vec<Vec<u8>>> = blocks
            .iter()
            .enumerate()
            .map(|(block, steps)| {
                let steps = steps.iter().enumerate();
                let code = steps.map(|(at, step)| step.code(number(block, at)));
                code.chain([RET.to_vec()]).collect()
            })
            .collect();
        let slices: Vec<Vec<&[u8]>> = code
            .iter()
            .enumerate()
            .map(|(at, block)| {
                let count = block.len() - usize::from(!succs[at].is_empty());
                block[..count].iter().map(Vec::as_slice).collect()
            })
            .collect();
        let slices: Vec<&[&[u8]]> = slices.iter().map(Vec::as_slice).collect();
        let (list, _) = listed(&slices, succs);
        let first = [0x80, 0x90].map(|from| std::array::from_fn(|at| from + at as u8));
        let edx = [0xa0, 0xa1, 0xa2, 0xa3];
        let regs = [edx, [0xb0; 4], [0xc0; 4]];
        let mut seen = vec![false; list.len()];
        let mut pending = vec![(0, first, regs)];
        while let Some((block, mut bytes, mut regs)) = pending.pop() {
            for (at, step) in blocks[block].iter().enumerate() {
                step.run(number(block, at), &mut bytes, &mut regs);
            }
            pending.extend(
                succs[block]
                    .iter()
                    .map(|&(to, _)| (to as usize, bytes, regs)),
            );
            if !succs[block].is_empty() {
                continue;
            }
            for (base, disp) in (0..2).flat_map(|base| (0..8).map(move |disp| (base, disp))) {
                let is_changed = bytes[base][disp] != first[base][disp];
                let mut covers = false;
                for (one, seen) in list.iter().zip(&mut seen) {
                    let Extent::Bytes(size) = one.extent else {
                        panic!("{one:?}");
                    };
                    let from = one.disp as usize;
                    if one.base != Base::Register([EAX, ECX][base])
                        || !(from..from + usize::from(size)).contains(&disp)
                    {
                        continue;
                    }
                    covers = true;
                    *seen |= is_changed;
                    let there = match one.value {
                        Put::Number(number) => Some(number.to_le_bytes()),
                        Put::Received(Base::Register(EDX), 0) => Some(edx),
                        _ => None,
                    };
                    if let Some(there) = there.filter(|_| one.always) {
                        always += 1;
                        assert_eq!(bytes[base][disp], there[disp - from], "{blocks:?} {list:?}");
                    }
                }
                assert!(covers || !is_changed, "{base} {disp} {blocks:?} {list:?}");
            }
        }
        told += list.len();
        idle += seen.iter().filter(|seen| !**seen).count();
    }
    // a load may bring back the value that a register had, so some change nothing
    assert!(always > 1000 && idle * 50 < told, "{always} {idle} {told}");
}

/// A program holds each list that its calls have once, where the calls find it, and its bytes are
/// told to who releases them.
#[test]
fn a_program_holds_each_list_once() {
    let write = |site: u32| MayWrite {
        base: IN_EAX,
        via: None,
        disp: 0,
        extent: WHOLE,
        value: Put::Unknown,
        always: false,
        image: 0,
        site,
    };
    let all: Vec<MayWrite> = (0..9).map(write).collect();
    let spans = [(6, 2), (1, 3), (0, 0), (6, 2)];
    let mut summaries = spans.map(|(first, count)| CallSummary {
        may: MayLeave { first, count },
        ..ConservativeEffects::SUMMARY
    });
    let mut parent = Budget::default();
    let mut budget = CfgBudget::new(&mut parent, CfgLimits::default());
    let mut meter = FlowMeter {
        budget: &mut budget,
        ceiling: 1 << 20,
        spent: 0,
        memory: 0,
    };
    let mut temp = 0;
    let Ok(own) = lists(&mut meter, &mut summaries, &all, &mut temp) else {
        panic!("a quota");
    };
    let sites = |may: MayLeave| may.of(&own).iter().map(|one| one.site).collect::<Vec<_>>();
    let found = summaries.map(|one| sites(one.may));
    assert_eq!(found, [vec![6, 7], vec![1, 2, 3], vec![], vec![6, 7]]);
    assert_eq!(own.len(), 5);
    assert_eq!(temp, budget.temp_bytes());
    assert!(temp as usize >= own.capacity() * size_of::<MayWrite>());
}
