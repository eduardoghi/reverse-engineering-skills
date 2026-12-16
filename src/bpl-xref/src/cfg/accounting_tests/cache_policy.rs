//! Cache policy of `FlowCache::get` around the retained quota.
//!
//! The scratch flow of the previous query is released before the next build,
//! so the status of a flow does not depend on what was asked before it.
//!
//! Sizes are measured from leases on a roomy session, so the tests follow the
//! layout of the flow vectors. Every limit is derived from those sizes.

use super::locate_images;
use super::*;

const A: u32 = 0x1100; // partial (structural conflict), 3 blocks
const B: u32 = 0x1500; // complete, 3 blocks
const C: u32 = 0x1400; // complete, 1 block
const D: u32 = 0x1600; // complete, 10 blocks
const BIG_PARTIAL: u32 = 0x1800; // partial, about 6 KB
const MID: u32 = 0x1a00; // complete, about 3.5 KB
const MID2: u32 = 0x1b00; // complete, about 3.5 KB, other start
const BIG: u32 = 0x1c00; // complete, about 7 KB

fn jcc_chain(code: &mut Vec<u8>, blocks: usize) {
    for _ in 0..blocks {
        code.extend_from_slice(&[0x74, 0x01, 0x90]);
    }
}

fn policy_image() -> Vec<u8> {
    let mut text = tab::Text::new();
    let mut put = |rva: u32, blocks: usize, conflict: bool| {
        let mut code = Vec::new();
        jcc_chain(&mut code, blocks);
        if conflict {
            code.extend_from_slice(&[0x74, 0x01, 0xb8, 0x90, 0x90, 0x90, 0x90]);
        }
        code.push(0xc3);
        text.at(rva, &code);
    };
    put(A, 3, true);
    put(B, 3, false);
    put(C, 1, false);
    put(D, 10, false);
    put(BIG_PARTIAL, 70, true);
    put(MID, 40, false);
    put(MID2, 41, false);
    put(BIG, 70, false);
    tab::image(&text, None)
}

fn opts() -> FlowOptions {
    options(true, true)
}

/// Runs `body` on a session with `cache_live_bytes = limit` and default
/// everything else.
fn session<R>(
    data: &[u8],
    limit: u64,
    body: impl FnOnce(&Prepared<'_>, &mut CfgBudget<'_>, &mut FlowCache) -> R,
) -> R {
    let mut parent = Budget::default();
    let prepared = prepare(data, &mut parent);
    let limits = CfgLimits {
        cache_live_bytes: limit,
        ..CfgLimits::default()
    };
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    body(&prepared, &mut budget, &mut cache)
}

fn get(
    prepared: &Prepared<'_>,
    budget: &mut CfgBudget<'_>,
    cache: &mut FlowCache,
    start: u32,
) -> (FlowStatus, u64) {
    let flow = cache
        .get(
            &prepared.indexes.view,
            &prepared.index,
            &prepared.indexes.imports,
            Va(BASE + u64::from(start)),
            opts(),
            budget,
        )
        .unwrap();
    (flow.status, flow.live_bytes)
}

/// Retained bytes of the flow of `start` on a roomy session.
fn size_of_flow(data: &[u8], start: u32) -> (FlowStatus, u64) {
    session(data, 64 << 20, |prepared, budget, _| {
        let lease = lease(budget, prepared, start);
        (lease.status, lease.live_bytes)
    })
}

const ENTRIES_ADMIN: u64 = FLOW_CACHE_ENTRIES as u64 * std::mem::size_of::<Flow>() as u64;
/// P2, direct. Flow `B` fits `cache_live_bytes` alone, and also after a
/// partial flow `A` sits in the scratch slot, since the scratch is released
/// before `B` is built. The status of `B` must not depend on what was asked
/// before.
#[test]
fn p2_scratch_flow_does_not_starve_the_next_build() {
    let data = policy_image();
    let (a_status, a) = size_of_flow(&data, A);
    let (b_status, b) = size_of_flow(&data, B);
    assert!(matches!(a_status, FlowStatus::Partial(_)) && a > 0);
    assert_eq!(b_status, FlowStatus::Complete);
    // Both fit alone, the two together do not.
    let limit = b + a / 2;
    assert!(a <= limit && b <= limit && a + b > limit);
    let alone = session(&data, limit, |p, bu, c| get(p, bu, c, B));
    assert_eq!(alone.0, FlowStatus::Complete);
    let after = session(&data, limit, |p, bu, c| {
        let first = get(p, bu, c, A);
        assert!(matches!(
            first.0,
            FlowStatus::Partial(PartialReason::StructuralConflict)
        ));
        let second = get(p, bu, c, B);
        let third = get(p, bu, c, B);
        (second, third)
    });
    assert_eq!(after.0, alone, "B after a partial A differs from B alone");
    assert_eq!(after.1, alone);
}

/// P2 over a whole range of limits. The status of `B` after `A` equals the
/// status of `B` alone for every limit.
#[test]
fn p2_sweep_every_limit() {
    let data = policy_image();
    let (_, a) = size_of_flow(&data, A);
    let (_, b) = size_of_flow(&data, B);
    let mut differing = Vec::new();
    for limit in (0..=a + b + 64).step_by(8) {
        let alone = session(&data, limit, |p, bu, c| get(p, bu, c, B));
        let after = session(&data, limit, |p, bu, c| {
            get(p, bu, c, A);
            get(p, bu, c, B)
        });
        if alone != after {
            differing.push((limit, alone.0, after.0));
        }
    }
    assert!(differing.is_empty(), "{} limits differ", differing.len());
}

/// P2 with entries in the cache, at a limit above the administrative bytes.
/// A cached `C`, a partial `A` in the scratch, then `B`.
#[test]
fn p2_with_cached_entries() {
    let data = policy_image();
    let (_, a) = size_of_flow(&data, A);
    let (_, b) = size_of_flow(&data, B);
    let (_, c) = size_of_flow(&data, C);
    let limit = ENTRIES_ADMIN + c + b + a / 2;
    assert!(ENTRIES_ADMIN + c + a <= limit && ENTRIES_ADMIN + c + a + b > limit);
    session(&data, limit, |p, bu, cache| {
        assert_eq!(get(p, bu, cache, C).0, FlowStatus::Complete);
        assert_eq!(cache.len(), 1);
        assert!(matches!(get(p, bu, cache, A).0, FlowStatus::Partial(_)));
        let second = get(p, bu, cache, B);
        assert_eq!(second.0, FlowStatus::Complete);
        assert_eq!(cache.len(), 2, "B must be cached once the scratch is gone");
        assert_eq!(bu.retained_bytes(), cache.retained_bytes());
    });
}

// Locator ---------------------------------------------------------------

/// Exports `F0` (partial), `F1` (complete) and `F2` (complete, larger). The
/// returned addresses lie inside each function.
fn locator_functions() -> (Vec<u8>, [Va; 3]) {
    let mut pe = locate_images::Pe::new();
    let mut rva = locate_images::TEXT_RVA;
    let mut inside = Vec::new();
    for (index, (blocks, conflict)) in [(3usize, true), (3, false), (12, false)]
        .into_iter()
        .enumerate()
    {
        let mut code = vec![0x55, 0x8b, 0xec];
        jcc_chain(&mut code, blocks);
        if conflict {
            code.extend_from_slice(&[0x74, 0x01, 0xb8, 0x90, 0x90, 0x90, 0x90]);
        }
        code.extend_from_slice(&[0x5d, 0xc3]);
        pe.code(rva, &code);
        pe.export(&format!("@Unit@F{index}$qqrv"), rva);
        inside.push(Va(BASE + u64::from(rva) + 3));
        rva += (code.len() as u32).next_multiple_of(16);
    }
    (pe.build(), [inside[0], inside[1], inside[2]])
}

fn with_locator<R>(
    data: &[u8],
    limit: u64,
    body: impl FnOnce(&Locator<'_>, &mut CfgBudget<'_>, &mut FlowCache) -> R,
) -> R {
    let mut parent = Budget::default();
    let indexes = indexes(data, &mut parent);
    let index = CodeIndex::build(
        &indexes.view,
        &indexes.exports,
        &indexes.imports,
        &indexes.classes,
        &mut parent,
    )
    .unwrap();
    let locator = Locator::new(
        &indexes.view,
        &indexes.exports,
        &indexes.imports,
        &indexes.classes,
        &index,
        &mut parent,
    )
    .unwrap();
    let limits = CfgLimits {
        cache_live_bytes: limit,
        ..CfgLimits::default()
    };
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    body(&locator, &mut budget, &mut cache)
}

/// Retained bytes of the three `LOCATE` flows of `locator_functions`.
fn locate_sizes(data: &[u8]) -> [u64; 3] {
    session(data, 64 << 20, |p, budget, _| {
        let mut sizes = [0u64; 3];
        for (index, size) in sizes.iter_mut().enumerate() {
            let mut rva = locate_images::TEXT_RVA;
            // Starts of the three exports, as laid out by `locator_functions`.
            for length in &LOCATOR_LENGTHS[..index] {
                rva += length.next_multiple_of(16);
            }
            let lease = budget
                .build_flow(
                    &p.indexes.view,
                    &p.index,
                    &p.indexes.imports,
                    Va(BASE + u64::from(rva)),
                    FlowOptions::LOCATE,
                    BuildKind::InitialDecode,
                )
                .unwrap();
            *size = lease.live_bytes;
        }
        sizes
    })
}

const LOCATOR_LENGTHS: [u32; 3] = [3 + 9 + 7 + 3, 3 + 9 + 2, 3 + 36 + 2];

/// The Locator needs the flow of each candidate start, one after the other.
/// The partial flow of `F0` and the flow of `F1` stay in the scratch slot
/// while the next candidate is built, so the answer of `F2` needs more than
/// the largest single flow. Every candidate must fit alone.
#[test]
fn p2_through_the_locator_threshold_is_the_largest_single_flow() {
    let (data, [_in_f0, _in_f1, in_f2]) = locator_functions();
    let sizes = locate_sizes(&data);
    let largest = *sizes.iter().max().unwrap();
    let mut first_verified = None;
    let mut first_not_budget = None;
    for limit in (0..=4000u64).step_by(8) {
        let owner = with_locator(&data, limit, |l, b, c| l.owner_of(c, b, in_f2).unwrap());
        if first_not_budget.is_none() && !matches!(owner, crate::locate::Owner::Budget(_)) {
            first_not_budget = Some(limit);
        }
        if matches!(owner, crate::locate::Owner::Verified { .. }) {
            first_verified = Some(limit);
            break;
        }
    }
    assert!(first_verified.unwrap() <= largest.next_multiple_of(8));
}

/// A query for `F2` after queries for `F0` and `F1` has the same answer as
/// the query alone, at every limit, and from the largest single flow on it
/// is the answer of a roomy session.
#[test]
fn p2_through_the_locator_answer_does_not_depend_on_history() {
    let (data, [in_f0, in_f1, in_f2]) = locator_functions();
    let largest = locate_sizes(&data).into_iter().max().unwrap();
    let roomy = with_locator(&data, 64 << 20, |l, b, c| l.owner_of(c, b, in_f2).unwrap());
    let mut differing = Vec::new();
    for limit in (0..=4000u64).step_by(8) {
        let alone = with_locator(&data, limit, |l, b, c| l.owner_of(c, b, in_f2).unwrap());
        let after = with_locator(&data, limit, |l, b, c| {
            l.owner_of(c, b, in_f0).unwrap();
            l.owner_of(c, b, in_f1).unwrap();
            l.owner_of(c, b, in_f2).unwrap()
        });
        let batch = with_locator(&data, limit, |l, b, c| {
            l.owner_of_many(c, b, &[in_f0, in_f1, in_f2])
                .unwrap()
                .pop()
                .unwrap()
        });
        if alone != after || alone != batch || (limit >= largest && alone != roomy) {
            differing.push(limit);
        }
    }
    assert!(differing.is_empty());
}
