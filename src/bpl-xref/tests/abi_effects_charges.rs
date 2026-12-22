#![forbid(unsafe_code)]
//! The effects of a call pay for every export name at its target that they
//! walk, the names that say nothing included.

use bpl_xref::abi::{CallEffect, EffectCache, SelfKind};
use bpl_xref::cfg::{CfgBudget, CfgLimits, FlowCache, FlowOptions};
use bpl_xref::code_index::CodeIndex;
use bpl_xref::{Budget, ClassIndex, ExportTable, ImportTable, PeView, Va};

#[path = "support/locate_images.rs"]
mod locate_images;
use locate_images::{BASE, Pe, TEXT_RVA};

const CALLEE: u32 = TEXT_RVA + 0x100;

/// The effect of the one call to `CALLEE`, which removes `removed` bytes and
/// is exported as `name` and as `data` names of data, with the work charged to
/// the parent of its preparation.
fn prepared(name: &str, removed: u8, data: u32) -> (CallEffect, u64) {
    let mut pe = Pe::new();
    let mut caller = vec![0xe8];
    caller.extend_from_slice(&(CALLEE - TEXT_RVA - 5).to_le_bytes());
    caller.push(0xc3);
    pe.code(TEXT_RVA, &caller);
    pe.code(CALLEE, &[0xc2, removed, 0x00]);
    pe.export(name, CALLEE);
    for at in 0..data {
        pe.export(&format!("@Unit@_data{at:03}"), CALLEE);
    }
    let bytes = pe.build();
    let mut budget = Budget::default();
    let image = PeView::parse(&bytes, &mut budget).unwrap();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let classes = ClassIndex::discover(&image, &mut budget).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    let session = CfgLimits::for_budget(&budget, u64::from(image.image_size()));
    let mut cfg = CfgBudget::new(&mut budget, session);
    let mut flows = FlowCache::new();
    let flow = flows
        .get(
            &image,
            &index,
            &imports,
            Va(BASE + u64::from(TEXT_RVA)),
            FlowOptions::LOCATE,
            &mut cfg,
        )
        .unwrap();
    let mut parent = Budget::default();
    let session = CfgLimits::for_budget(&parent, u64::from(image.image_size()));
    let mut effects = EffectCache::new();
    effects
        .prepare(
            &image,
            &index,
            &imports,
            &mut FlowCache::new(),
            &mut CfgBudget::new(&mut parent, session),
            &flow.calls,
        )
        .unwrap();
    assert_eq!(effects.refused(), None);
    let effect = effects.effect_of(flow, &flow.calls[0]).unwrap();
    (effect, parent.used().work)
}

/// The walk of the names at the target pays one unit per name.
#[test]
fn each_name_walked_at_a_call_target_is_charged() {
    let (effect, work) = prepared("@Unit@Run$qqrv", 0, 0);
    for data in [1, 40] {
        let (more, spent) = prepared("@Unit@Run$qqrv", 0, data);
        assert_eq!(more, effect);
        assert_eq!(spent - work, u64::from(data), "{data} names");
    }
}

/// A name whose reading of Self the body settles is walked again, and the
/// names at the target pay for both walks.
#[test]
fn the_walk_that_settles_self_is_charged_too() {
    let name = "@Unit@TFoo@Bar$qqrp17System@TMetaClassiid";
    let (effect, work) = prepared(name, 8, 0);
    assert_eq!(
        effect.self_kind.unwrap().value,
        SelfKind::MetaclassFirstParam
    );
    for data in [1, 40] {
        let (more, spent) = prepared(name, 8, data);
        assert_eq!(more, effect);
        assert_eq!(spent - work, 2 * u64::from(data), "{data} names");
    }
}
