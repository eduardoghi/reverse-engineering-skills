//! What is kept of the flow of a function for the search of the ways to its calls.

use super::*;
use crate::cfg::{FLOW_CACHE_ENTRIES, FlowOptions};

#[allow(clippy::duplicate_mod)]
#[path = "../../tests/support/locate_images.rs"]
mod locate_images;
use locate_images::{BASE, Pe};

/// `call` to the next instruction, `pop eax`, `test edx, edx`, `jne` over `mov eax, 5`, `mov ecx, 6`,
/// the call asked and `ret`.
const G: u32 = 0x1200;
const CODE: [u8; 24] = [
    0xe8, 0, 0, 0, 0, 0x58, 0x85, 0xd2, 0x75, 5, 0xb8, 5, 0, 0, 0, 0xb9, 6, 0, 0, 0, 0xff, 0x52, 4,
    0xc3,
];
const MIDDLE: u32 = G + 15;
const SITE: u32 = G + 20;
/// `jmp` to the middle.
const FAR: u32 = 0x1100;
/// A smaller function before the other one, with the `call` to the next instruction, `pop eax` and the
/// call asked. Nothing else goes to it.
const H: u32 = 0x1180;
const SMALL: [u8; 10] = [0xe8, 0, 0, 0, 0, 0x58, 0xff, 0x52, 4, 0xc3];
/// Functions of a `ret` each, more than the cache holds.
const OTHERS: u32 = 0x1400;
const COUNT: u32 = FLOW_CACHE_ENTRIES as u32 + 8;

fn va(rva: u32) -> Va {
    Va(BASE + u64::from(rva))
}

fn image() -> Vec<u8> {
    let mut pe = Pe::new();
    pe.relocations.push(0x4010);
    pe.data[0x10..0x14].copy_from_slice(&(BASE as u32 + 0x4020).to_le_bytes());
    pe.code(G, &CODE);
    pe.export("@Unit@G$qqrv", G);
    pe.code(H, &SMALL);
    pe.export("@Unit@H$qqrv", H);
    let relative = MIDDLE.wrapping_sub(FAR + 5).to_le_bytes();
    pe.code(FAR, &[&[0xe9], &relative[..]].concat());
    pe.export("@Unit@Far$qqrv", FAR);
    for at in 0..COUNT {
        pe.code(OTHERS + 16 * at, &[0xc3]);
        pe.export(&format!("@Unit@Other{at}$qqrv"), OTHERS + 16 * at);
    }
    pe.build()
}

#[derive(Clone, Copy, PartialEq)]
enum Keep {
    Never,
    /// With the flow of the function in the cache.
    Held,
    /// Once the others took its place there.
    Gone,
}

/// What the budget still has when the map is asked for.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Left {
    work: u64,
    memory: u64,
}

struct Run {
    entries: Vec<Entry>,
    maps: usize,
    /// The work of the session of the flows in the search.
    flows: u64,
    /// What the map took.
    paid: Left,
}

/// With `left`, only up to the map.
fn run(data: &[u8], keep: Keep, left: Option<Left>) -> Run {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let read = |analysis: &mut Analysis<'_, '_>, rva| {
        let read = analysis.with_exact_flow(va(rva), |_, flow, _| flow.is_ok());
        assert!(read.unwrap());
    };
    read(&mut analysis, G);
    if let Some(left) = left {
        let budget = analysis.budget();
        budget.work(budget.remaining_work() - left.work).unwrap();
        let memory = budget.remaining_memory() - left.memory;
        budget.reserve(memory).unwrap();
    }
    let before = analysis.budget().used();
    if keep == Keep::Held {
        analysis.keep_map(va(G)).unwrap();
    }
    let after = analysis.budget().used();
    let mut run = Run {
        entries: Vec::new(),
        maps: analysis.callers.maps.len(),
        flows: 0,
        paid: Left {
            work: after.work - before.work,
            memory: after.memory_bytes - before.memory_bytes,
        },
    };
    if left.is_some() {
        return run;
    }
    for at in 0..COUNT {
        read(&mut analysis, OTHERS + 16 * at);
    }
    let work = |analysis: &Analysis<'_, '_>| analysis.session_budget().unwrap().session_work();
    let first = work(&analysis);
    if keep == Keep::Gone {
        analysis.keep_map(va(G)).unwrap();
        run.maps = analysis.callers.maps.len();
    }
    let sites = [va(SITE)];
    analysis
        .entries_to(va(G), &sites, &mut run.entries)
        .unwrap();
    run.flows = work(&analysis) - first;
    run
}

/// The answer is that of the flow built again, for less work of the session. A flow that the cache
/// let go of is not built for the map.
#[test]
fn a_map_that_was_kept_gives_the_answer_of_the_flow() {
    let data = image();
    let [never, held, gone] =
        [Keep::Never, Keep::Held, Keep::Gone].map(|keep| run(&data, keep, None));
    let way = WayIn {
        confirmed: true,
        ..WayIn::to(va(MIDDLE), WayKind::Jumped, Some(va(FAR)))
    };
    assert_eq!(never.entries, [Entry::Open(way)]);
    assert_eq!(held.entries, never.entries);
    assert_eq!(gone.entries, never.entries);
    assert_eq!((never.maps, held.maps, gone.maps), (0, 1, 0));
    assert!(held.flows < never.flows);
    assert_eq!(gone.flows, never.flows);
}

/// The maps of two functions are apart, and asking for one again costs only the search for it.
#[test]
fn each_function_has_a_map_of_its_own() {
    let data = image();
    let asked = |keep: bool| {
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        for rva in [G, H] {
            let read = analysis.with_exact_flow(va(rva), |_, flow, _| flow.is_ok());
            assert!(read.unwrap());
        }
        if keep {
            for rva in [G, H] {
                analysis.keep_map(va(rva)).unwrap();
            }
            let once = analysis.budget().used();
            analysis.keep_map(va(G)).unwrap();
            let twice = analysis.budget().used();
            assert_eq!(twice.memory_bytes, once.memory_bytes);
            assert!(twice.work - once.work < 2 * FLOW_CACHE_ENTRIES as u64);
            assert_eq!(analysis.callers.maps.len(), 2);
            let mut bytes = |function| {
                let kept = analysis.callers.maps.remove(&function).unwrap();
                let bytes = kept.bytes();
                analysis.callers.maps.insert(function, kept);
                bytes
            };
            let both = [G, H].map(|rva| bytes(va(rva)));
            // What each one has alone.
            for (rva, both) in [G, H].into_iter().zip(both) {
                analysis.callers.maps.clear();
                analysis.callers.map = FlowMap::default();
                analysis.keep_map(va(rva)).unwrap();
                assert_eq!(analysis.callers.maps[&va(rva)].bytes(), both);
            }
            analysis.keep_map(va(G)).unwrap();
        }
        let mut entries = Vec::new();
        for (function, site) in [(H, H + 6), (G, SITE)] {
            let sites = [va(site)];
            analysis
                .entries_to(va(function), &sites, &mut entries)
                .unwrap();
        }
        assert!(analysis.callers.maps.is_empty());
        entries
    };
    let entries = asked(false);
    assert!(
        matches!(entries[..], [Entry::Closed, Entry::Open(_)]),
        "{entries:?}"
    );
    assert_eq!(asked(true), entries);
}

/// The map is paid for before it is kept. One that does not fit is left out, and that is no quota of
/// the run.
#[test]
fn a_map_that_does_not_fit_is_not_kept() {
    let data = image();
    let paid = run(&data, Keep::Held, None).paid;
    let kept = |left| run(&data, Keep::Held, Some(left)).maps;
    assert_eq!(kept(paid), 1);
    for memory in 0..paid.memory {
        assert_eq!(kept(Left { memory, ..paid }), 0, "{memory}");
    }
    // What does not fit takes nothing but the reading.
    let taken = |less| {
        let memory = paid.memory - less;
        run(&data, Keep::Held, Some(Left { memory, ..paid })).paid
    };
    let most = taken(1);
    assert!(most.memory < paid.memory);
    for less in 1..=64 {
        assert_eq!(taken(less), most, "{less}");
    }
    for work in 0..paid.work {
        assert_eq!(kept(Left { work, ..paid }), 0, "{work}");
    }
}

/// The cache may have flows of the same function by other options, which are not the one that the
/// search reads.
#[test]
fn a_flow_is_held_by_its_function_and_its_options() {
    let data = image();
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let held = analysis.with_flows(|flows, cache, cfg| {
        assert!(flows.get(cache, cfg, va(G)).is_ok());
        let held = |rva, options| cache.held(va(rva), options).map(|flow| flow.key.start);
        [
            held(G, FlowOptions::LOCATE),
            held(G, FlowOptions::EXTENDED),
            held(H, FlowOptions::LOCATE),
        ]
    });
    assert_eq!(held.unwrap(), [Some(va(G)), None, None]);
}
