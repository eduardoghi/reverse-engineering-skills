//! The states at points of a kept solution against an oracle that decodes
//! the code apart. The state after an instruction is the transfer of the
//! state before it, the state before the next instruction of a block is the
//! state after the previous one, and the merge, the replay and the decoding
//! are charged by the instructions, steps and addresses they go through.

use super::super::domain::Arena;
use super::super::points::{Buffers, Located, Registers};
use super::super::solve::STEP_WORK;
use super::super::*;
use crate::cfg::{BuildKind, CfgLimits, FlowOptions, search_work};
use crate::x86::decode_bytes;
use crate::{Budget, ClassIndex, CodeIndex, ExportTable, ImportTable};

#[allow(clippy::duplicate_mod)]
#[path = "../../../tests/support/table_images.rs"]
mod table_images;

use table_images as tab;

const BASE: u64 = 0x40_0000;

fn rel32(from: u32, opcode: &[u8], target: u32) -> Vec<u8> {
    let end = from + opcode.len() as u32 + 4;
    let mut bytes = opcode.to_vec();
    bytes.extend_from_slice(&target.wrapping_sub(end).to_le_bytes());
    bytes
}

/// A frame, a call, a branch over an increment and a long straight block.
fn code() -> Vec<(u32, Vec<u8>)> {
    let mut code: Vec<(u32, Vec<u8>)> = vec![
        (0x1000, vec![0x55]),             // push ebp
        (0x1001, vec![0x89, 0xe5]),       // mov ebp, esp
        (0x1003, vec![0x83, 0xec, 0x08]), // sub esp, 8
        (0x1006, vec![0x53]),             // push ebx
        (0x1007, vec![0xb8, 5, 0, 0, 0]), // mov eax, 5
        (0x100c, rel32(0x100c, &[0xe8], 0x1100)),
        (0x1011, vec![0x89, 0xc1]), // mov ecx, eax
        (0x1013, vec![0x85, 0xc9]), // test ecx, ecx
        (0x1015, vec![0x74, 0x01]), // jz +1
        (0x1017, vec![0x41]),       // inc ecx
    ];
    // 40 times add edx, ecx
    for step in 0..40 {
        code.push((0x1018 + 2 * step, vec![0x01, 0xca]));
    }
    code.extend([
        (0x1068, vec![0x5b]),       // pop ebx
        (0x1069, vec![0x89, 0xec]), // mov esp, ebp
        (0x106b, vec![0x5d]),       // pop ebp
        (0x106c, vec![0xc3]),       // ret
        (0x1100, vec![0xc3]),
    ]);
    code
}

fn image() -> Vec<u8> {
    let mut text = tab::Text::new();
    for (rva, bytes) in code() {
        text.at(rva, &bytes);
    }
    tab::image(&text, None)
}

/// The instructions of the function at 0x1000, decoded apart from the flow.
fn instructions() -> Vec<crate::x86::Instruction> {
    code()
        .into_iter()
        .filter(|&(rva, _)| rva < 0x1100)
        .map(|(rva, bytes)| decode_bytes(&bytes, Va(BASE + u64::from(rva))).unwrap())
        .collect()
}

fn large() -> CfgLimits {
    CfgLimits {
        session_work: 1 << 40,
        flow_work: 1 << 40,
        redecode_work: 1 << 40,
        ..CfgLimits::default()
    }
}

/// The flow of the function, its exact solution and a session for the
/// points, given to `check`.
fn with_solution(check: impl FnOnce(&PeView<'_>, &Flow, &Solution, &mut CfgBudget<'_>)) {
    let data = image();
    let mut parent = Budget::default();
    let view = PeView::parse(&data, &mut parent).unwrap();
    let exports = ExportTable::parse(&view, &mut parent).unwrap();
    let imports = ImportTable::parse(&view, &mut parent).unwrap();
    let classes = ClassIndex::discover(&view, &mut parent).unwrap();
    let index = CodeIndex::build(&view, &exports, &imports, &classes, &mut parent).unwrap();
    let mut budget = CfgBudget::new(&mut parent, large());
    let flow = budget
        .build_flow(
            &view,
            &index,
            &imports,
            Va(BASE + 0x1000),
            FlowOptions::LOCATE,
            BuildKind::InitialDecode,
        )
        .unwrap();
    let result = analyse(
        &mut budget,
        &view,
        &flow,
        &ConservativeEffects,
        DataflowOptions {
            diagnostics: false,
            order: VisitOrder::ReversePostorder,
        },
    )
    .unwrap();
    let DataflowResult::Exact(solution) = result else {
        panic!("not exact");
    };
    check(&view, &flow, &solution, &mut budget);
    drop(solution);
    drop(flow);
    assert_eq!(budget.temp_bytes(), 0);
    assert!(budget.accounting_consistent());
}

fn buffers(vas: &[Va]) -> Buffers {
    Buffers {
        vas: vas.to_vec(),
        located: vec![Located::Absent; vas.len()],
        states: vec![None; vas.len()],
        scratch: Vec::with_capacity(vas.len()),
        ..Buffers::default()
    }
}

#[test]
fn after_an_instruction_is_the_transfer_of_before_it() {
    with_solution(|view, flow, solution, budget| {
        let decoded = instructions();
        let vas: Vec<Va> = decoded
            .iter()
            .map(|instruction| instruction.address)
            .collect();
        let mut points = buffers(&vas);
        solution
            .states_at(budget, view, flow, &mut points)
            .unwrap()
            .unwrap();
        let base = view.image_base().0;
        for (at, instruction) in decoded.iter().enumerate() {
            let point = points.states[at].unwrap();
            assert!(point.before.reached(), "{:?}", instruction.address);
            assert_eq!(point.control, instruction.flow);
            let op = transfer::lower(instruction, || {
                summary_index(flow, base, instruction.address)
            });
            let before = solution
                .state_before(budget, view, flow, instruction.address)
                .unwrap();
            assert_eq!(
                point.before,
                Registers::of(before.state(), solution.sets()),
                "{:?}",
                instruction.address
            );
            let mut after = before.state().clone();
            let mut cx = transfer::Cx {
                summaries: &solution.summaries,
                writes: &solution.writes,
                changed: 0,
                changes: &solution.changes,
                keys: solution.keys(),
                arena: Arena::Reading(solution.sets()),
                pay: &mut |_| Ok(()),
                ranks: None,
            };
            let site = (instruction.address.0 - base) as u32;
            transfer::apply(&mut after, &op, site, &mut cx).expect("no quota");
            assert_eq!(
                point.after,
                Registers::of(&after, solution.sets()),
                "{:?}",
                instruction.address
            );
            // inside a block the next instruction starts where this one ends
            let Some(next) = decoded.get(at + 1) else {
                continue;
            };
            let same_block = matches!(
                (points.located[at], points.located[at + 1]),
                (Located::Start { block: a, .. }, Located::Start { block: b, .. }) if a == b
            );
            if same_block {
                assert_eq!(points.states[at + 1].unwrap().before, point.after);
            }
            assert_eq!(
                next.address.0,
                instruction.address.0 + u64::from(instruction.len)
            );
        }
    });
}

#[test]
fn the_points_charge_the_instructions_steps_and_addresses_they_go_through() {
    let decoded = instructions();
    // sets of points, sorted, each with addresses outside any instruction
    let sets: [&[u64]; 4] = [
        &[0x1007],
        &[0x1001, 0x1002, 0x1015],
        &[0x1017, 0x1030, 0x1031, 0x1066],
        &[0x1000, 0x100c, 0x1018, 0x1050, 0x106c, 0x2000],
    ];
    for set in sets {
        with_solution(|view, flow, solution, budget| {
            let vas: Vec<Va> = set.iter().map(|&rva| Va(BASE + rva)).collect();
            // the oracle, from the blocks of the flow and the instructions
            // decoded apart
            let block_of = |va: Va| {
                flow.blocks.iter().position(|block| {
                    let start = BASE + u64::from(block.start_rva);
                    va.0 >= start && va.0 < start + u64::from(block.len)
                })
            };
            let in_block = |block: usize| {
                let block = flow.blocks[block];
                let start = BASE + u64::from(block.start_rva);
                decoded
                    .iter()
                    .filter(|instruction| {
                        instruction.address.0 >= start
                            && instruction.address.0 < start + u64::from(block.len)
                    })
                    .collect::<Vec<_>>()
            };
            let mut blocks: Vec<usize> = vas.iter().filter_map(|&va| block_of(va)).collect();
            blocks.dedup();
            let mut instructions = 0u64;
            let mut steps = 0u64;
            for &block in &blocks {
                let list = in_block(block);
                instructions += list.len() as u64;
                let last = vas
                    .iter()
                    .filter_map(|&va| {
                        list.iter()
                            .position(|instruction| instruction.address == va)
                    })
                    .max();
                steps += last.map_or(0, |last| last as u64 + 1);
            }
            let query = 2 * search_work(flow.blocks.len()) * vas.len() as u64
                + instructions
                + vas.len() as u64;

            let before = budget.stats();
            let redecode = budget.redecode_work();
            let start = replayed();
            let mut points = buffers(&vas);
            solution
                .states_at(budget, view, flow, &mut points)
                .unwrap()
                .unwrap();
            let after = budget.stats();
            assert_eq!(after.query_work - before.query_work, query, "{set:x?}");
            assert_eq!(
                after.dataflow_work - before.dataflow_work,
                steps * STEP_WORK + replayed() - start,
                "{set:x?}"
            );
            assert_eq!(
                after.redecoded_instructions - before.redecoded_instructions,
                instructions,
                "{set:x?}"
            );
            assert!(budget.redecode_work() > redecode || instructions == 0);
            assert_eq!(budget.temp_bytes(), 0);
        });
    }
}
