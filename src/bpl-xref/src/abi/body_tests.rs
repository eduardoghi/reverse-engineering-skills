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

/// The facts of a routine that jumps to another one from `count` places, and the looks that they
/// took.
fn with_tails(count: usize) -> (BodyFacts, u64) {
    let other = 9 * count as u32 + 1;
    let mut code = Vec::new();
    for at in 0..count as u32 {
        // dec ecx; jnz past the jump; nop; jmp to the other
        code.extend([0x49, 0x75, 0x06, 0x90, 0xe9]);
        let next = 9 * at + 9;
        code.extend((other - next).to_le_bytes());
    }
    code.extend([0xc3, 0xc3]);
    let mut pe = Pe::new();
    pe.code(TEXT_RVA, &code);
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
