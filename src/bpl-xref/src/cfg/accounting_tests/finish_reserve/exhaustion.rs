//! Adversarial overlap families and the contract of `finish` when the
//! overlap resolution runs out of work.

use super::*;

/// `bytes` repeated over `len` bytes.
fn motif(bytes: &[u8], len: usize) -> Vec<u8> {
    bytes.iter().copied().cycle().take(len).collect()
}

/// `jz +1` followed by `mov eax, imm32` repeated, which nests overlaps that
/// chain the conflicts, and a motif whose conflicts need repair rounds.
const CHAINED: &[u8] = &[0x74, 0x01];
const REPAIRS: &[u8] = &[0xe3, 0x77, 0xeb, 0xe0, 0x75, 0x83, 0xe2, 0x0f];

/// The chained and repair motifs from 1,000 to 16,000 bytes are never
/// emptied with the default limits, and keep the exact result with ample
/// ones. The tree algorithm, forced on the chained motif, runs a bounded
/// number of operations per candidate.
#[test]
fn motif_families_keep_a_coherent_flow() {
    warm_up();
    let options = options(false, false);
    let mut per_candidate = Vec::new();
    for len in [1_000usize, 2_000, 4_000, 8_000, 16_000] {
        for (name, bytes) in [("chained", CHAINED), ("repairs", REPAIRS)] {
            let data = big_image(&motif(bytes, len));
            let (ample, exact) = run_kept(&data, options, None, wide());
            assert!(ample.coherent, "{name} {len}: {ample:?}");
            let (r, kept) = run_kept(&data, options, None, CfgLimits::default());
            assert_eq!(r.lost(FinishLoss::Work), 0, "{name} {len}: {r:?}");
            assert!(r.blocks > 0 && r.coherent, "{name} {len}: {r:?}");
            r.assert_reserve_was_enough(&format!("{name} {len}"));
            if !stopped_by_a_resource(r.status) {
                assert_eq!(kept, exact, "{name} {len}");
            }
            if name == "chained" {
                take_meter();
                let tree = with_ceiling(Some(0), || run_kept(&data, options, None, wide()));
                assert_eq!(tree.1, exact, "{name} {len}");
                let meter = take_meter();
                assert_eq!(meter.switches, 1);
                per_candidate.push(meter.touched / tree.0.probe.decoded as u64);
            }
        }
    }
    eprintln!("tree operations per candidate of the chained motif {per_candidate:?}");
    assert!(
        per_candidate.iter().all(|&touched| touched <= 120),
        "{per_candidate:?}"
    );
}

/// An overlap at the start, the middle or the last instruction of a flow,
/// with every flow work from 96 to 420 units per candidate. Nothing decoded
/// is lost for lack of work. The flow either decodes everything and ends
/// with the exact result or the fallback, or stops decoding before the
/// instruction whose reserve did not fit.
#[test]
fn a_late_overlap_never_costs_the_flow_in_finish() {
    warm_up();
    let options = options(false, false);
    let total = 3_000usize;
    let mut outcomes = [0u32; 3];
    for head in [0, total / 2, total] {
        let data = big_image(&late_overlap(head, total - head));
        let (_, exact) = run_kept(&data, options, None, wide());
        let candidates = exact.len() as u64 + 1;
        for per in 96u64..=420 {
            let limits = CfgLimits {
                flow_work: per * candidates,
                ..CfgLimits::default()
            };
            let (r, kept) = run_kept(&data, options, None, limits);
            let context = format!("head {head}, {per} per candidate");
            assert_eq!(r.lost(FinishLoss::Work), 0, "{context}: {r:?}");
            r.assert_reserve_was_enough(&context);
            assert!(r.coherent, "{context}: {r:?}");
            if r.probe.decoded > 0 {
                assert!(r.blocks > 0, "{context}: {r:?}");
            }
            let outcome = if !stopped_by_a_resource(r.status) {
                assert_eq!(kept, exact, "{context}");
                0
            } else if r.probe.decoded as u64 == candidates {
                1
            } else {
                2
            };
            outcomes[outcome] += 1;
        }
    }
    eprintln!("exact, fallback and stopped decoding {outcomes:?}");
    assert!(outcomes.iter().all(|&count| count > 0), "{outcomes:?}");
}

/// The work held for `finish` pays the mark of the held addresses. At every
/// quota, a flow whose instructions all hold one keeps its blocks, and has the
/// reference of each instruction that it decoded.
#[test]
fn a_held_address_never_costs_the_flow_in_finish() {
    warm_up();
    let options = options(false, false);
    let mut stopped = 0;
    for n in [1u32, 2, 40, 700] {
        let data = big_image(&push_inside(n));
        let full = roomy(&data, TEXT_RVA, options);
        assert_eq!(full.unresolved, n as usize);
        for permille in 0..=1_000 {
            let limits = CfgLimits {
                flow_work: 2 * full.work * permille / 1_000,
                ..CfgLimits::default()
            };
            let r = run(&data, TEXT_RVA, options, None, limits);
            let context = format!("{n} addresses, {permille}");
            assert_eq!(r.losses, [0; 5], "{context}: {r:?}");
            assert!(r.coherent, "{context}: {r:?}");
            assert_eq!(r.blocks > 0, r.probe.decoded > 0, "{context}: {r:?}");
            // The first instruction holds none, and the `ret` neither. A flow
            // that stops also refers to the instruction after its last one.
            let held = r.probe.decoded.saturating_sub(1).min(n as usize);
            let next = (1..n as usize + 2).contains(&r.probe.decoded);
            assert_eq!(r.unresolved, held + usize::from(next), "{context}: {r:?}");
            stopped += u32::from(next && held > 0);
        }
    }
    assert!(stopped > 100, "{stopped}");
}

/// The work held for `finish` pays the order of the points of the frames. At
/// every quota, a flow with frames keeps its blocks, and `finish` charges
/// nothing above what it holds.
#[test]
fn the_points_of_the_frames_never_cost_the_flow_in_finish() {
    warm_up();
    let options = options(true, true);
    let mut framed = [0; 2];
    for (name, data) in [
        ("one after the other", except_seq(40)),
        ("nested", nested_seq(32)),
        ("on tables", on_seq(16, 2)),
    ] {
        let full = roomy(&data, exc::TEXT_RVA, options);
        assert!(full.frames >= 16, "{name}: {full:?}");
        for permille in 0..=1_000 {
            let limits = CfgLimits {
                flow_work: 3 * full.work * permille / 1_000,
                ..CfgLimits::default()
            };
            let r = run(&data, exc::TEXT_RVA, options, None, limits);
            let context = format!("{name}, {permille}");
            assert_eq!(r.losses, [0; 5], "{context}: {r:?}");
            assert!(r.coherent, "{context}: {r:?}");
            assert_eq!(r.blocks > 0, r.probe.decoded > 0, "{context}: {r:?}");
            assert_eq!(r.probe.above_work, 0, "{context}: {r:?}");
            assert!([0, full.frames].contains(&r.frames), "{context}: {r:?}");
            framed[usize::from(r.frames > 0)] += u32::from(r.blocks > 0);
        }
    }
    // Quotas that stop the flow before its frames settle, and ones that do not.
    assert!(framed.iter().all(|&runs| runs > 100), "{framed:?}");
}

/// Capacity of a flow with one overlap at its start under the default
/// limits. Up to 30,393 candidates it decodes entirely and keeps the exact
/// result. Up to 31,300 it decodes entirely and ends in the fallback. Past
/// that, decoding stops at 31,300 candidates, before the instruction whose
/// reserve does not fit, and the fallback keeps the prefix.
#[test]
fn the_capacity_of_a_flow_with_one_overlap_is_fixed() {
    warm_up();
    let options = options(false, false);
    // `late_overlap(0, tail)` decodes `tail` + 4 candidates.
    let cases = [
        (30_389, 30_393, PartialReason::StructuralConflict),
        (
            30_390,
            30_394,
            PartialReason::Resource(CfgResource::SessionWork),
        ),
        (
            31_296,
            31_300,
            PartialReason::Resource(CfgResource::SessionWork),
        ),
        (
            31_297,
            31_300,
            PartialReason::Resource(CfgResource::SessionWork),
        ),
        (
            65_530,
            31_300,
            PartialReason::Resource(CfgResource::SessionWork),
        ),
    ];
    for (tail, decoded, reason) in cases {
        fallback_meter();
        let r = roomy(&big_image(&late_overlap(0, tail)), TEXT_RVA, options);
        assert_eq!(r.status, FlowStatus::Partial(reason), "{tail}: {r:?}");
        assert_eq!(r.probe.decoded, decoded, "{tail}: {r:?}");
        assert_eq!(r.losses, [0; 5], "{tail}: {r:?}");
        assert!(r.blocks > 0 && r.coherent, "{tail}: {r:?}");
        // A flow whose decoding stopped has nothing left above the reserve
        // either, so it ends in the fallback too.
        let fell_back = reason != PartialReason::StructuralConflict;
        assert_eq!(fallback_meter().runs, u64::from(fell_back), "{tail}");
    }
}

/// A flow that ends in the fallback has blocks, so a full cache can still
/// refuse it by `RetainedMemory`. That refusal is counted apart from the
/// work.
#[test]
fn a_flow_from_the_fallback_can_still_exceed_the_retained_quota() {
    warm_up();
    let options = options(false, false);
    let data = big_image(&overlap(2048));
    let candidates = 6 * 2048 + 1;
    let tight = CfgLimits {
        flow_work: 280 * candidates,
        ..CfgLimits::default()
    };
    let (fallback, _) = run_kept(&data, options, None, tight);
    assert_eq!(
        fallback.status,
        FlowStatus::Partial(PartialReason::Resource(CfgResource::FlowWork))
    );
    assert!(fallback.blocks > 0);
    let r = run(
        &data,
        TEXT_RVA,
        options,
        None,
        CfgLimits {
            cache_live_bytes: 1024,
            ..tight
        },
    );
    assert_eq!(
        r.status,
        FlowStatus::Partial(PartialReason::Resource(CfgResource::RetainedMemory))
    );
    assert_eq!(r.lost(FinishLoss::Retained), 1);
    assert_eq!(r.lost(FinishLoss::Work), 0);
    assert_eq!(r.blocks, 0);
}
