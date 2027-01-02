#![forbid(unsafe_code)]
//! The effects of a call pay for every export name at its target that they
//! walk, the names that say nothing included, and stop at the first one they
//! cannot pay. The search for the VMT of a constructor pays for the imports
//! that it reads.

use bpl_xref::abi::{CallEffect, EffectCache, EffectStats, SelfKind, signature};
use bpl_xref::cfg::{CfgBudget, CfgLimits, FlowCache, FlowOptions};
use bpl_xref::code_index::CodeIndex;
use bpl_xref::dataflow::StackDelta;
use bpl_xref::{Budget, ClassIndex, ExportTable, ImportTable, Limits, PeView, Va};

#[path = "support/locate_images.rs"]
mod locate_images;
use locate_images::{BASE, Pe, TEXT_RVA};

#[path = "support/class_images.rs"]
mod class_images;

const CALLEE: u32 = TEXT_RVA + 0x100;

/// One preparation of the effect of the one call to `CALLEE`.
struct Prepared {
    /// None when a quota stopped the preparation.
    effect: Option<CallEffect>,
    /// Work charged to the parent of the preparation.
    work: u64,
    stats: EffectStats,
}

/// Prepares the effect of the one call to `CALLEE`, which removes `removed`
/// bytes and is exported as `name` and as `data` names of data, with `limit`
/// units of work in the parent of the preparation.
fn prepare_under(name: &str, removed: u8, data: u32, limit: u64) -> Prepared {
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
    // the session limits stay the ones of a whole budget, so that only the
    // work of the parent runs short
    let session = CfgLimits::for_budget(&Budget::default(), u64::from(image.image_size()));
    let mut parent = Budget::new(Limits {
        work: limit,
        ..Limits::default()
    });
    let mut effects = EffectCache::new();
    effects
        .prepare(
            &image,
            &index,
            &exports,
            &imports,
            &mut FlowCache::new(),
            &mut CfgBudget::new(&mut parent, session),
            &flow.calls,
        )
        .unwrap();
    let effect = match effects.refused() {
        Some(_) => None,
        None => Some(effects.effect_of(flow, &flow.calls[0]).unwrap()),
    };
    Prepared {
        effect,
        work: parent.used().work,
        stats: effects.stats(),
    }
}

/// The effect and the parent work of a preparation that nothing stops.
fn prepared(name: &str, removed: u8, data: u32) -> (CallEffect, u64) {
    let whole = prepare_under(name, removed, data, Limits::default().work);
    (whole.effect.unwrap(), whole.work)
}

/// The smallest limit of parent work under which `reached` holds.
fn smallest(reached: impl Fn(u64) -> bool) -> u64 {
    let (mut low, mut high) = (0, 1 << 20);
    assert!(reached(high));
    while low < high {
        let middle = (low + high) / 2;
        if reached(middle) {
            high = middle;
        } else {
            low = middle + 1;
        }
    }
    low
}

/// The search of a target among `exports`.
fn search(exports: u32) -> u64 {
    u64::from(exports.ilog2()) + 2
}

const PLAIN: &str = "@Unit@Run$qqrv";
const SETTLED: &str = "@Unit@TFoo@Bar$qqrp17System@TMetaClassiid";

/// The walk of the names at the target pays one unit per name, after their
/// search.
#[test]
fn each_name_walked_at_a_call_target_is_charged() {
    let (effect, work) = prepared(PLAIN, 0, 0);
    for data in [1, 40] {
        let (more, spent) = prepared(PLAIN, 0, data);
        assert_eq!(more, effect);
        let searched = search(1 + data) - search(1);
        assert_eq!(spent - work, u64::from(data) + searched, "{data} names");
    }
}

/// A name whose reading of Self the body settles is walked again, and the
/// names at the target pay for both walks and their searches.
#[test]
fn the_walk_that_settles_self_is_charged_too() {
    let (effect, work) = prepared(SETTLED, 8, 0);
    assert_eq!(
        effect.self_kind.unwrap().value,
        SelfKind::MetaclassFirstParam
    );
    for data in [1, 40] {
        let (more, spent) = prepared(SETTLED, 8, data);
        assert_eq!(more, effect);
        let searched = search(1 + data) - search(1);
        assert_eq!(
            spent - work,
            2 * (u64::from(data) + searched),
            "{data} names"
        );
    }
}

/// A preparation stops at the first name it cannot pay. The body of the
/// target is asked for only once every name is paid, and the walk that settles
/// Self pays every name again before the effect is kept.
#[test]
fn a_refused_name_charge_stops_the_preparation() {
    let more = 40 + search(41) - search(1);
    for (name, removed) in [(PLAIN, 0), (SETTLED, 8)] {
        let asks =
            |data| smallest(|limit| prepare_under(name, removed, data, limit).stats.flows == 1);
        assert_eq!(asks(40) - asks(0), more, "{name}");
    }
    let keeps = |data| smallest(|limit| prepare_under(SETTLED, 8, data, limit).effect.is_some());
    assert_eq!(keeps(40) - keeps(0), 2 * more);
}

/// The work of the parent for the effect of a call to the imported constructor `name`, with the
/// VMT of its owner imported after `others` imports of its module, whose names have another
/// length, and after `like` ones whose names have the same.
fn constructor_work(name: &str, others: u32, like: u32) -> u64 {
    const MODULE: &str = "lib.bpl";
    let mut app = class_images::Package::new("app.bpl");
    let slot = app.import(MODULE, name);
    for at in 0..others {
        app.import(MODULE, &format!("@Unit@F{at:03}$qqrv"));
    }
    for at in 0..like {
        app.import(MODULE, &format!("@Unit@T{at:03}@"));
    }
    app.import(MODULE, "@Unit@TFoo@");
    app.align();
    // call dword [slot]; ret
    let start = app.put(&[0xff, 0x15]);
    app.pointer(slot);
    app.put(&[0xc3]);
    app.export("@App@Run$qqrv", start);
    let bytes = app.build();
    let mut budget = Budget::default();
    let image = PeView::parse(&bytes, &mut budget).unwrap();
    let exports = ExportTable::parse(&image, &mut budget).unwrap();
    let imports = ImportTable::parse(&image, &mut budget).unwrap();
    let classes = ClassIndex::discover(&image, &mut budget).unwrap();
    let index = CodeIndex::build(&image, &exports, &imports, &classes, &mut budget).unwrap();
    let session = CfgLimits::for_budget(&budget, u64::from(image.image_size()));
    let mut cfg = CfgBudget::new(&mut budget, session);
    let mut flows = FlowCache::new();
    let start = Va(u64::from(start));
    let flow = flows
        .get(
            &image,
            &index,
            &imports,
            start,
            FlowOptions::LOCATE,
            &mut cfg,
        )
        .unwrap();
    let mut parent = Budget::default();
    let mut effects = EffectCache::new();
    effects
        .prepare(
            &image,
            &index,
            &exports,
            &imports,
            &mut FlowCache::new(),
            &mut CfgBudget::new(&mut parent, session),
            &flow.calls,
        )
        .unwrap();
    assert_eq!(effects.refused(), None);
    let effect = effects.effect_of(flow, &flow.calls[0]).unwrap();
    assert_ne!(effect.fields.stack.value, StackDelta::Unknown, "{name}");
    parent.used().work
}

/// The search for the VMT of the owner of a constructor pays the bytes of the name of each module
/// and one unit more, two searches among the imports for each module of its name, one unit per
/// import and the bytes of each name that it compares. Every import of these images has a module
/// entry of its own. The search is not made when the count does not depend on the owner.
#[test]
fn the_search_for_the_vmt_of_a_constructor_is_charged() {
    let (two, one) = ("@Unit@TFoo@$bctr$qqrii", "@Unit@TFoo@$bctr$qqri");
    let decoding = |name: &str| {
        let mut alone = Budget::default();
        signature(name.as_bytes(), &mut alone).unwrap();
        alone.used().work
    };
    let plain = constructor_work(one, 0, 0);
    assert_eq!(constructor_work(one, 40, 40), plain);
    let (module, vmt) = ("lib.bpl".len() as u64, "@Unit@TFoo@".len() as u64);
    for (others, like) in [(0, 0), (40, 0), (0, 40), (100, 30)] {
        // with the constructor and the VMT
        let imports = u64::from(others + like) + 2;
        let search = u64::from(u64::BITS - imports.leading_zeros()) + 1;
        let entries = imports * (module + 1 + 2 * search + 1);
        let names = (u64::from(like) + 1) * vmt;
        assert_eq!(
            constructor_work(two, others, like) - decoding(two),
            plain - decoding(one) + two.len() as u64 + entries + names,
            "{others} {like}"
        );
    }
}
