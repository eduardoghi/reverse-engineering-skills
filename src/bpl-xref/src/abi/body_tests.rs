//! What the reading of a body looks at, over routines assembled here.

use super::*;
use crate::cfg::{CfgLimits, FlowCache, FlowOptions};
use crate::code_index::CodeIndex;
use crate::symbols::ImportTable;
use crate::{Budget, ClassIndex, ExportTable, Va};

#[allow(clippy::duplicate_mod)]
#[path = "../../tests/support/locate_images.rs"]
mod locate_images;

use locate_images::{BASE, Pe, TEXT_RVA};

/// The facts of the routine `code`, with another one at the offset `other`, and the looks that they
/// took.
fn facts_of(code: &[u8], other: u32) -> (BodyFacts, u64) {
    let mut pe = Pe::new();
    pe.code(TEXT_RVA, code);
    pe.export("@Unit1@Start$qqrv", TEXT_RVA);
    pe.export("@Unit1@Other$qqrv", TEXT_RVA + other);
    let data = pe.build();
    let mut budget = Budget::default();
    let image = PeView::parse(&data, &mut budget).unwrap();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let classes = ClassIndex::discover(&image, &mut budget).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    let mut cfg = CfgBudget::new(&mut budget, CfgLimits::default());
    let mut flows = FlowCache::new();
    let start = Va(BASE + u64::from(TEXT_RVA));
    let options = FlowOptions::LOCATE;
    let flow = flows
        .get(&image, &index, &imports, start, options, &mut cfg)
        .unwrap();
    crate::LOOKED.set(0);
    let facts = read_facts(&mut cfg, &image, flow).unwrap().unwrap();
    (facts, crate::LOOKED.get())
}

/// `jmp` from the offset `at` to the offset `to`.
fn jump(at: usize, to: u32) -> Vec<u8> {
    let next = at as u32 + 5;
    [&[0xe9][..], &(to - next).to_le_bytes()].concat()
}

/// The facts of a routine that jumps to another one from `count` places, and the looks that they
/// took.
fn with_tails(count: usize) -> (BodyFacts, u64) {
    let other = 9 * count as u32 + 1;
    let mut code = Vec::new();
    for _ in 0..count {
        // dec ecx; jnz past the jump; nop; jmp to the other
        code.extend([0x49, 0x75, 0x06, 0x90]);
        code.extend(jump(code.len(), other));
    }
    code.extend([0xc3, 0xc3]);
    facts_of(&code, other)
}

/// Each block that ends the routine is looked for among the references of the flow by a search, so
/// four times the jumps take little more than four times the looks.
#[test]
fn the_jumps_out_of_a_routine_are_searched() {
    let looks = [32, 128, 512].map(|count| {
        let (facts, looks) = with_tails(count);
        assert_eq!((facts.tails, facts.other_exits), (count as u32, 0));
        looks
    });
    for pair in looks.windows(2) {
        assert!(pair[1] < 5 * pair[0], "{looks:?}");
    }
}

/// Only the block that ends with a jump to other code is one, whatever the blocks around it end with.
#[test]
fn a_jump_out_of_a_routine_is_the_one_of_its_block() {
    // jmp eax, and ud2
    let others: [&[u8]; 2] = [&[0xff, 0xe0], &[0x0f, 0x0b]];
    for end in others {
        let other = 3 + 5 + 3 + end.len() as u32 + 5;
        let mut code = vec![0x49, 0x75, 0x05];
        // The jump is all of its block, and the block after it starts with dec ecx; jnz past `end`.
        code.extend(jump(code.len(), other));
        code.extend([0x49, 0x75, end.len() as u8]);
        code.extend(end);
        // The other end is next to this jump.
        code.extend(jump(code.len(), other));
        code.push(0xc3);
        let (facts, _) = facts_of(&code, other);
        assert_eq!((facts.tails, facts.other_exits), (2, 1), "{end:x?}");
    }
}
