//! The reserve of the greedy fallback for flows that `max_instructions`
//! lets grow past 131,071 candidates, where it grows with the bits of the
//! candidate count.

use super::*;

/// Options that admit `max_instructions` candidates over the whole section,
/// with any number of blocks and edges.
fn large(max_instructions: u32) -> FlowOptions {
    FlowOptions {
        max_instructions,
        max_span: u32::MAX,
        max_blocks: u32::MAX,
        max_edges: u32::MAX,
        ..options(false, false)
    }
}

/// Quotas that bind only through the work given here. The session is wider
/// than the flow, so the flow work is the room left at `finish`.
fn roomy_limits(flow_work: u64, session_work: u64) -> CfgLimits {
    CfgLimits {
        session_work,
        flow_work,
        redecode_work: 1 << 40,
        cache_live_bytes: 1 << 34,
        temp_live_bytes: 1 << 34,
        total_live_bytes: 1 << 35,
        single_flow_bytes: 1 << 34,
    }
}

/// A parent with `work` units left after preparing `data`, and memory for
/// the largest flows.
fn roomy_parent(data: &[u8], work: u64) -> Budget {
    let limits = crate::Limits {
        memory_bytes: 1 << 36,
        work: 1 << 50,
        ..crate::Limits::default()
    };
    let mut parent = Budget::new(limits);
    drop(prepare(data, &mut parent));
    let prepared = parent.used().work;
    Budget::new(crate::Limits {
        work: prepared.saturating_add(work),
        ..limits
    })
}

const FLOW: u64 = 1 << 40;
const ROOMY: u64 = 1 << 42;

/// One overlap at the start and then branches, `count` candidates in all.
fn one_overlap(count: usize) -> Vec<u8> {
    late_overlap(0, count - 4)
}

/// Builds `data` with room for everything, and returns the run, the work
/// the flow used before `finish` and the fallback meter.
fn measure(
    data: &[u8],
    options: FlowOptions,
    forced: bool,
) -> (Run, u64, super::super::super::build::FallbackMeter) {
    fallback_meter();
    let build = || {
        run_kept(
            data,
            options,
            Some(roomy_parent(data, ROOMY)),
            roomy_limits(FLOW, ROOMY),
        )
    };
    let (r, _) = if forced {
        skipping_exact(build)
    } else {
        build()
    };
    let used = FLOW - r.probe.work_room;
    (r, used, fallback_meter())
}

/// The three ways to leave `work` units to a flow, and the quota that
/// refuses past them.
fn quotas(data: &[u8], work: u64) -> [(Option<Budget>, CfgLimits, CfgResource); 3] {
    [
        (
            Some(roomy_parent(data, ROOMY)),
            roomy_limits(work, ROOMY),
            CfgResource::FlowWork,
        ),
        (
            Some(roomy_parent(data, ROOMY)),
            roomy_limits(ROOMY, work),
            CfgResource::SessionWork,
        ),
        (
            Some(roomy_parent(data, work)),
            roomy_limits(ROOMY, ROOMY),
            CfgResource::ParentWork,
        ),
    ]
}

/// The fallback, forced around the first bit past 17, decodes every
/// candidate, holds `fallback_work` of them, is charged the same amount and
/// runs within it, whether the overlap comes first or last, where its whole
/// share is added at once.
#[test]
fn the_fallback_past_17_bits_is_paid_by_its_reserve() {
    warm_up();
    for count in [131_071usize, 131_072, 131_073] {
        // `late_overlap(head, 3)` decodes `head` + 7 candidates.
        for (name, text) in [
            ("first", one_overlap(count)),
            ("last", late_overlap(count - 7, 3)),
        ] {
            let context = format!("{name} {count}");
            let data = big_image(&text);
            let (r, _, meter) = measure(&data, large(200_000), true);
            assert_eq!(r.probe.decoded, count, "{context}: {r:?}");
            assert_eq!(
                r.probe.work_reserve,
                FINISH_WORK_PER_INSTRUCTION * count as u64 + fallback_work(count),
                "{context}"
            );
            assert_eq!(meter.runs, 1, "{context}");
            assert_eq!(meter.candidates, count as u64);
            assert_eq!(meter.paid, fallback_work(count), "{context}");
            assert!(meter.operations <= meter.paid, "{context}: {meter:?}");
            assert_eq!(r.losses, [0; 5], "{context}: {r:?}");
            assert!(r.blocks > 0 && r.coherent, "{context}: {r:?}");
            eprintln!(
                "{context}: {} operations, {} paid",
                meter.operations, meter.paid
            );
        }
    }
}

/// With every work quota left at exactly what decoding and the reserve
/// need, the exact resolution is refused and the fallback keeps a coherent
/// flow with the reason of that quota, around the first bit past 17.
#[test]
fn every_work_quota_ends_in_the_fallback_past_17_bits() {
    warm_up();
    for count in [131_071usize, 131_072, 131_073] {
        let data = big_image(&one_overlap(count));
        let (roomy, used, _) = measure(&data, large(200_000), false);
        assert_eq!(roomy.probe.decoded, count);
        // The check before each decode asks for `DECODE_WORK` above the
        // reserve, and the exact resolution needs much more.
        let slack = 1_000;
        assert!(roomy.probe.above_work > 10 * slack, "{roomy:?}");
        let work = used + roomy.probe.work_reserve + slack;
        for (parent, limits, resource) in quotas(&data, work) {
            let context = format!("{count} {resource:?}");
            fallback_meter();
            let (r, _) = run_kept(&data, large(200_000), parent, limits);
            let meter = fallback_meter();
            assert_eq!(
                r.status,
                FlowStatus::Partial(PartialReason::Resource(resource)),
                "{context}: {r:?}"
            );
            assert_eq!(r.probe.decoded, count, "{context}: {r:?}");
            assert_eq!(r.probe.work_reserve, roomy.probe.work_reserve);
            assert_eq!(meter.runs, 1, "{context}");
            assert_eq!(meter.paid, fallback_work(count), "{context}");
            assert!(meter.operations <= meter.paid, "{context}: {meter:?}");
            assert_eq!(r.losses, [0; 5], "{context}: {r:?}");
            assert!(r.blocks > 0 && r.coherent, "{context}: {r:?}");
        }
    }
}

/// At 131,072 candidates the share per candidate goes from 117 to 121
/// units, so the reserve grows by `fallback_work(131_072) -
/// fallback_work(131_071)` and the linear share at once. With room for one
/// usual step but not for that increase, each work quota refuses it.
/// Decoding stops before the instruction, the reserve stays that of 131,071
/// candidates, and `finish` keeps a coherent flow with nothing lost.
#[test]
fn a_refused_increase_at_the_bit_boundary_stops_before_the_instruction() {
    warm_up();
    let short = big_image(&one_overlap(131_071));
    let (roomy, used, _) = measure(&short, large(200_000), false);
    let reserve = FINISH_WORK_PER_INSTRUCTION * 131_071 + fallback_work(131_071);
    assert_eq!(roomy.probe.work_reserve, reserve);
    let jump = FINISH_WORK_PER_INSTRUCTION + fallback_work(131_072) - fallback_work(131_071);
    let slack = 100_000;
    assert!(jump > slack && slack > 1_000);
    let data = big_image(&one_overlap(131_073));
    for (parent, limits, resource) in quotas(&data, used + reserve + slack) {
        fallback_meter();
        let (r, _) = run_kept(&data, large(200_000), parent, limits);
        let meter = fallback_meter();
        assert_eq!(
            r.status,
            FlowStatus::Partial(PartialReason::Resource(resource)),
            "{resource:?}: {r:?}"
        );
        assert_eq!(r.probe.decoded, 131_071, "{resource:?}: {r:?}");
        // The slack does not pay the exact resolution either.
        assert_eq!(meter.runs, 1, "{resource:?}: {r:?}");
        assert_eq!(meter.paid, fallback_work(131_071), "{resource:?}");
        assert_eq!(r.probe.work_reserve, reserve, "{resource:?}");
        assert_eq!(r.losses, [0; 5], "{resource:?}: {r:?}");
        assert!(r.blocks > 0 && r.coherent, "{resource:?}: {r:?}");
    }
}

/// `count` instructions, almost all `push` of an address inside the first one,
/// and the last one `words` words of a map of the flow after its start.
fn far_pushes(count: usize, words: usize) -> Vec<u8> {
    let mut text = push_inside(count as u32 - 3);
    text.pop();
    let gap = 64 * words - text.len() - 6;
    text.push(0xe9);
    text.extend_from_slice(&(gap as u32).to_le_bytes());
    text.resize(text.len() + gap, 0xcc);
    text.push(0xc3);
    text
}

/// The map that marks the held addresses grows with the distance between the
/// blocks. A search takes one step more from 131,072 instructions on, so a map
/// that costs less than the searches may then have more than 16 words per
/// instruction, which with the list of the addresses is past the memory that
/// decoding holds for `finish`.
#[test]
fn the_map_of_the_held_addresses_fits_in_the_reserve_past_17_bits() {
    warm_up();
    for (count, words, by_map) in [
        (131_071usize, 16 * 131_071 - 100, true),
        (131_083, 16 * 131_083 - 1, true),
        (131_083, 17 * 131_083 - 100, false),
    ] {
        let held = count - 3;
        let mapped = words + count + held;
        assert!((mapped as u64) < held as u64 * search_work(count));
        let data = big_image(&far_pushes(count, words));
        let parent = Budget::new(crate::Limits {
            memory_bytes: 1 << 36,
            work: 1 << 50,
            ..crate::Limits::default()
        });
        let limits = roomy_limits(FLOW, ROOMY);
        let r = run_on(&data, TEXT_RVA, large(u32::MAX), Some(parent), limits);
        let context = format!("{count} {words}");
        assert_eq!(r.probe.decoded, count, "{context}: {r:?}");
        // The last instruction, and the others in blocks of 4,096.
        let blocks = 1 + (count - 1).div_ceil(4_096);
        assert_eq!((r.blocks, r.unresolved), (blocks, held), "{context}");
        r.assert_reserve_was_enough(&context);
        let map = 8 * words as i64;
        assert_eq!(r.probe.peak_net >= map, by_map, "{context}: {r:?}");
    }
}

/// The fallback, forced on flows of 18 to 21 bits of candidates, runs
/// within `fallback_work`, counted at every comparison of its queue, binary
/// searches and windows and at every map operation. The fan fills the
/// queue, the dense shape fills the windows, and the single overlap crosses
/// 262,144 candidates.
#[test]
#[ignore = "builds flows of up to 1,048,577 candidates"]
fn the_fallback_of_larger_flows_runs_within_its_reserve() {
    warm_up();
    type Sized = (&'static str, fn(usize) -> Vec<u8>, &'static [usize]);
    let shapes: [Sized; 3] = [
        (
            "one overlap",
            one_overlap,
            &[262_143, 262_144, 262_145, 1_048_577],
        ),
        ("dense", dense, &[5_100, 10_300]),
        ("fan", fan, &[65_600, 131_100]),
    ];
    let mut worst = 0;
    for (name, shape, sizes) in shapes {
        for &size in sizes {
            let data = big_image(&shape(size));
            let (r, _, meter) = measure(&data, large(u32::MAX), true);
            let count = r.probe.decoded;
            assert!(count > 131_072, "{name} {size}: {count}");
            assert_eq!(meter.runs, 1, "{name} {size}");
            assert_eq!(meter.paid, fallback_work(count), "{name} {size}");
            assert!(meter.operations <= meter.paid, "{name} {size}: {meter:?}");
            assert_eq!(
                r.probe.work_reserve,
                FINISH_WORK_PER_INSTRUCTION * count as u64 + fallback_work(count),
                "{name} {size}"
            );
            assert_eq!(r.losses, [0; 5], "{name} {size}: {r:?}");
            assert!(r.blocks > 0 && r.coherent, "{name} {size}: {r:?}");
            let share = fallback_work(count) / (count as u64 + 1);
            worst = worst.max(meter.worst);
            eprintln!(
                "{name} {size}: {count} candidates, {} operations per share of {share}",
                meter.worst
            );
        }
    }
    eprintln!("most operations per share {worst}");
}
