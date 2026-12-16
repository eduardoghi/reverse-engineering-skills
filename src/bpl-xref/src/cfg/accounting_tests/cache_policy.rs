//! Cache policy of `FlowCache::get` around the retained quota.
//!
//! The scratch flow of the previous query is released before the next build,
//! so the status of a flow does not depend on what was asked before it. When
//! the finished flow does not fit the retained quota, the build asks the cache
//! to evict the least recently used entries that make it fit, all or none,
//! and never for a flow stopped by a resource.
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
const HISTORY_ADMIN: u64 = RECENT_EVICTIONS as u64 * std::mem::size_of::<FlowKey>() as u64;

fn resource_of(status: FlowStatus) -> Option<CfgResource> {
    match status {
        FlowStatus::Partial(PartialReason::Resource(resource)) => Some(resource),
        _ => None,
    }
}

/// Session with `cache_live_bytes = limit` and the other `CfgLimits` changed
/// by `adjust`, which caches `C`, `D` and `MID` and then asks for `BIG`.
/// Returns the status of `BIG`, the evictions, the entries before `BIG` and
/// the entries left.
fn small_entries_then_big(
    data: &[u8],
    limit: u64,
    adjust: impl FnOnce(&mut CfgLimits),
) -> (FlowStatus, u64, usize, usize) {
    let mut parent = Budget::default();
    let prepared = prepare(data, &mut parent);
    let mut limits = CfgLimits {
        cache_live_bytes: limit,
        ..CfgLimits::default()
    };
    adjust(&mut limits);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    for start in [C, D, MID] {
        get(&prepared, &mut budget, &mut cache, start);
    }
    let before = cache.len();
    let status = get(&prepared, &mut budget, &mut cache, BIG).0;
    assert_conserved(&budget, &[], &cache);
    assert_eq!(budget.accounting_fault(), None);
    assert!(cache.len() + cache.stats.evictions as usize <= before + 1);
    (status, cache.stats.evictions, before, cache.len())
}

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

/// P3, direct. `BIG` is cached and fills the room that `MID2` needs, but
/// `MID2` fits once `BIG` is evicted. `MID2` is built complete and cached at
/// every repetition, and `BIG` comes back as a reconstruction.
#[test]
fn p3_full_cache_evicts_instead_of_failing() {
    let data = policy_image();
    let (x_status, x) = size_of_flow(&data, BIG);
    let (y_status, y) = size_of_flow(&data, MID2);
    assert_eq!(
        (x_status, y_status),
        (FlowStatus::Complete, FlowStatus::Complete)
    );
    // Room for the administration, the history and `MID2`. `BIG` fits
    // alone, the two together do not.
    let limit = ENTRIES_ADMIN + HISTORY_ADMIN + y;
    assert!(ENTRIES_ADMIN + x <= limit);
    assert!(ENTRIES_ADMIN + x + y > limit);
    session(&data, limit, |p, bu, cache| {
        assert_eq!(get(p, bu, cache, BIG).0, FlowStatus::Complete);
        assert_eq!(cache.len(), 1);
        for _ in 0..3 {
            assert_eq!(get(p, bu, cache, MID2).0, FlowStatus::Complete);
        }
        assert_eq!(cache.stats.evictions, 1);
        assert_eq!(cache.len(), 1);
        get(p, bu, cache, BIG);
        assert_eq!(cache.stats.reconstructions, 1);
        assert_eq!(bu.retained_bytes(), cache.retained_bytes());
    });
}

/// The history of evicted keys would take the room of the pending flow, so
/// it is not allocated and the flow is cached. The evicted key then counts
/// as an initial build when asked again.
#[test]
fn p3_history_never_takes_the_room_of_the_pending_flow() {
    let data = policy_image();
    let (_, mid) = size_of_flow(&data, MID);
    let (_, mid2) = size_of_flow(&data, MID2);
    let limit = ENTRIES_ADMIN + mid.max(mid2) + HISTORY_ADMIN / 2;
    session(&data, limit, |p, bu, cache| {
        assert_eq!(get(p, bu, cache, MID).0, FlowStatus::Complete);
        assert_eq!(get(p, bu, cache, MID2).0, FlowStatus::Complete);
        assert_eq!(cache.len(), 1);
        assert_eq!(cache.admin_bytes(), ENTRIES_ADMIN, "no history");
        assert_eq!(bu.retained_bytes(), cache.retained_bytes());
        assert_eq!(get(p, bu, cache, MID).0, FlowStatus::Complete);
        assert_eq!(cache.stats.reconstructions, 0);
    });
}

/// The charge of the history fits beside the pending flow, but the capacity
/// the allocator gives on top of it does not. The history is undone, so the
/// excess cannot take the room of the flow either.
#[test]
fn p3_a_history_excess_never_takes_the_room_of_the_pending_flow() {
    let data = policy_image();
    let (_, big) = size_of_flow(&data, BIG);
    let (_, mid2) = size_of_flow(&data, MID2);
    let limit = ENTRIES_ADMIN + HISTORY_ADMIN + mid2 + 64;
    assert!(ENTRIES_ADMIN + big + mid2 > limit && big >= HISTORY_ADMIN);
    crate::cfg::cache::PRETENDED_HISTORY_EXCESS.with(|excess| excess.set(128));
    let outcome = session(&data, limit, |p, bu, cache| {
        assert_eq!(get(p, bu, cache, BIG).0, FlowStatus::Complete);
        let status = get(p, bu, cache, MID2).0;
        assert_conserved(bu, &[], cache);
        (status, cache.admin_bytes(), cache.stats.evictions)
    });
    crate::cfg::cache::PRETENDED_HISTORY_EXCESS.with(|excess| excess.set(0));
    assert_eq!(outcome, (FlowStatus::Complete, ENTRIES_ADMIN, 1));
}

/// Leases are never evicted. When even an empty cache cannot make room, the
/// build is partial and the entries stay where they are.
#[test]
fn p3_eviction_that_cannot_help_leaves_the_cache_alone() {
    let data = policy_image();
    let (_, c) = size_of_flow(&data, C);
    let (_, b) = size_of_flow(&data, B);
    let (_, held_bytes) = size_of_flow(&data, MID);
    // `B` does not fit with the lease, even with the cache empty.
    let limit = ENTRIES_ADMIN + held_bytes + b - 1;
    assert!(ENTRIES_ADMIN + c + held_bytes <= limit);
    session(&data, limit, |p, bu, cache| {
        assert_eq!(get(p, bu, cache, C).0, FlowStatus::Complete);
        let held = lease(bu, p, MID);
        assert_eq!(held.status, FlowStatus::Complete);
        let second = get(p, bu, cache, B);
        assert_eq!(resource_of(second.0), Some(CfgResource::RetainedMemory));
        assert_eq!(cache.stats.evictions, 0);
        assert_eq!(cache.len(), 1);
        drop(held);
        assert_eq!(get(p, bu, cache, B).0, FlowStatus::Complete);
    });
}

/// Several small entries make room for one large flow, oldest first, and the
/// eviction work of all of them is charged once with the query.
#[test]
fn p3_several_victims_are_evicted_in_lru_order() {
    let data = policy_image();
    let (_, big) = size_of_flow(&data, BIG);
    let limit = ENTRIES_ADMIN + big + 1000;
    let (status, evictions, before, len) = small_entries_then_big(&data, limit, |_| ());
    assert_eq!(status, FlowStatus::Complete);
    assert_eq!(before, 3);
    assert!(evictions >= 2, "{evictions}");
    assert_eq!(len, 4 - evictions as usize);
    session(&data, limit, |p, bu, cache| {
        for start in [C, D, MID] {
            get(p, bu, cache, start);
        }
        let work = bu.stats().query_work;
        get(p, bu, cache, BIG);
        assert_eq!(
            bu.stats().query_work - work,
            QUERY_CHARGE_FOR_TEST + 8 * cache.stats.evictions
        );
        // The victims are the oldest small entries, and the newer ones stay.
        let evicted = cache.stats.evictions as usize;
        for (age, start) in [C, D, MID].into_iter().enumerate().rev() {
            let hits = cache.stats.hits;
            get(p, bu, cache, start);
            assert_eq!(cache.stats.hits > hits, age >= evicted, "{start:#x}");
        }
    });
}

/// The eviction work is charged for all victims before any is evicted. When
/// the session work cannot pay it, nothing is evicted, so the cache never
/// loses entries for a flow that still does not fit.
#[test]
fn p3_an_unpaid_eviction_evicts_nothing() {
    let data = policy_image();
    let (_, big) = size_of_flow(&data, BIG);
    let limit = ENTRIES_ADMIN + big + 1000;
    let roomy = session(&data, 64 << 20, |p, bu, cache| {
        for start in [C, D, MID, BIG] {
            get(p, bu, cache, start);
        }
        bu.session_work()
    });
    let mut refused = 0;
    for session_work in (roomy - 4000..=roomy + 4000).step_by(7) {
        let (status, evictions, _, _) = small_entries_then_big(&data, limit, |limits| {
            limits.session_work = session_work;
        });
        if evictions > 0 {
            assert_eq!(status, FlowStatus::Complete, "{session_work}");
        } else if resource_of(status) == Some(CfgResource::RetainedMemory) {
            refused += 1;
        }
    }
    assert!(refused > 0, "some budget refuses the eviction work");
}

/// A flow stopped by a resource is already truncated, so it never evicts
/// valid entries to fit, at any flow work quota.
#[test]
fn a_flow_stopped_by_a_resource_never_evicts() {
    let data = policy_image();
    let (_, big) = size_of_flow(&data, BIG);
    let limit = ENTRIES_ADMIN + big + 1000;
    let mut truncated_without_room = 0;
    for flow_work in (200..=40_000).step_by(37) {
        let (status, evictions, before, len) = small_entries_then_big(&data, limit, |limits| {
            limits.flow_work = flow_work;
        });
        if status != FlowStatus::Complete {
            assert_eq!(evictions, 0, "{flow_work} {status:?}");
            assert_eq!(len, before);
        }
        if resource_of(status) == Some(CfgResource::RetainedMemory) {
            truncated_without_room += 1;
        }
    }
    assert!(truncated_without_room > 0, "the path was reached");
}

/// A structural partial flow is the final answer for its start, so it
/// evicts the least recently used entry it needs and keeps its content.
#[test]
fn a_structural_partial_flow_evicts_what_it_needs() {
    let data = policy_image();
    let (_, big) = size_of_flow(&data, BIG);
    let (_, mid) = size_of_flow(&data, MID);
    let reference = session(&data, 64 << 20, |p, bu, cache| {
        get(p, bu, cache, BIG_PARTIAL)
    });
    assert_eq!(
        reference.0,
        FlowStatus::Partial(PartialReason::StructuralConflict)
    );
    let limit = ENTRIES_ADMIN + HISTORY_ADMIN + big + mid;
    session(&data, limit, |p, bu, cache| {
        assert_eq!(get(p, bu, cache, BIG).0, FlowStatus::Complete);
        assert_eq!(get(p, bu, cache, MID).0, FlowStatus::Complete);
        assert_eq!(get(p, bu, cache, BIG_PARTIAL), reference);
        assert_eq!(cache.stats.evictions, 1);
        let hits = cache.stats.hits;
        get(p, bu, cache, MID);
        assert_eq!(cache.stats.hits, hits + 1, "BIG was the victim");
        assert_conserved(bu, &[], cache);
    });
}

/// A lease never evicts, so with a full cache it comes out partial while the
/// cache builds the same flow complete.
#[test]
fn a_lease_does_not_evict_but_the_cache_does() {
    let data = policy_image();
    let (_, big) = size_of_flow(&data, BIG);
    let (_, mid2) = size_of_flow(&data, MID2);
    let limit = ENTRIES_ADMIN + big + mid2 - 1;
    session(&data, limit, |p, bu, cache| {
        assert_eq!(get(p, bu, cache, BIG).0, FlowStatus::Complete);
        let held = lease(bu, p, MID2);
        assert_eq!(resource_of(held.status), Some(CfgResource::RetainedMemory));
        assert_eq!(cache.stats.evictions, 0);
        drop(held);
        assert_eq!(get(p, bu, cache, MID2).0, FlowStatus::Complete);
        assert_eq!(cache.stats.evictions, 1);
    });
}

/// A second cache on the same session never evicts the entries of the first.
#[test]
fn a_cache_never_evicts_another_cache() {
    let data = policy_image();
    let (_, big) = size_of_flow(&data, BIG);
    let (_, mid2) = size_of_flow(&data, MID2);
    // `MID2` fits only if `BIG` leaves, and only the first cache holds it.
    let limit = ENTRIES_ADMIN + big + mid2 - 1;
    session(&data, limit, |p, bu, first| {
        let mut second = FlowCache::new();
        assert_eq!(get(p, bu, first, BIG).0, FlowStatus::Complete);
        let status = get(p, bu, &mut second, MID2).0;
        assert_eq!(resource_of(status), Some(CfgResource::RetainedMemory));
        assert_eq!((first.len(), first.stats.evictions), (1, 0));
        assert_eq!((second.len(), second.stats.evictions), (0, 0));
        assert_eq!(
            bu.retained_bytes(),
            first.retained_bytes() + second.retained_bytes()
        );
        assert_eq!(bu.temp_bytes(), 0);
    });
}

const STARTS: [u32; 8] = [A, B, C, D, BIG_PARTIAL, MID, MID2, BIG];

fn next(state: &mut u64) -> usize {
    *state = state
        .wrapping_mul(6_364_136_223_846_793_005)
        .wrapping_add(1_442_695_040_888_963_407);
    (*state >> 33) as usize
}

/// Runs 40 pseudo-random queries with `seed` and returns every status with
/// the cache counters and the retained bytes after each one.
fn random_queries(data: &[u8], limit: u64, seed: u64) -> Vec<(FlowStatus, u64, u64, u64)> {
    let mut state = seed;
    session(data, limit, |p, bu, cache| {
        (0..40)
            .map(|_| {
                let start = STARTS[next(&mut state) % STARTS.len()];
                let status = get(p, bu, cache, start).0;
                assert_conserved(bu, &[], cache);
                assert_eq!(bu.accounting_fault(), None);
                assert_eq!(bu.parent_charged_bytes(), bu.peak_live_bytes());
                (
                    status,
                    cache.stats.evictions,
                    cache.stats.reconstructions,
                    bu.retained_bytes(),
                )
            })
            .collect()
    })
}

/// For every limit that holds the administration already allocated and a
/// complete flow, random sequences of queries give that flow the status of a
/// roomy session, and the same sequence gives the same states twice.
#[test]
fn random_sequences_answer_as_a_roomy_session_and_repeat() {
    let data = policy_image();
    let sizes: Vec<u64> = STARTS.iter().map(|&s| size_of_flow(&data, s).1).collect();
    let reference: Vec<FlowStatus> = STARTS
        .iter()
        .map(|&s| session(&data, 64 << 20, |p, bu, c| get(p, bu, c, s)).0)
        .collect();
    let biggest = *sizes.iter().max().unwrap();
    let mut evicting = 0;
    let mut checked = 0;
    for extra in (0..=HISTORY_ADMIN + 512).step_by(64) {
        let limit = ENTRIES_ADMIN + biggest + extra;
        for seed in 0..8u64 {
            let seed = seed * 104_729 + extra;
            let run = random_queries(&data, limit, seed);
            assert_eq!(run, random_queries(&data, limit, seed), "determinism");
            let mut state = seed;
            let mut admin = ENTRIES_ADMIN;
            for (status, evictions, _, _) in &run {
                let i = next(&mut state) % STARTS.len();
                if reference[i] == FlowStatus::Complete && admin + sizes[i] <= limit {
                    checked += 1;
                    assert_eq!(
                        *status, reference[i],
                        "limit {limit} start {:#x}",
                        STARTS[i]
                    );
                }
                if *evictions > 0 {
                    // The history may be allocated from the first eviction on.
                    admin = ENTRIES_ADMIN + HISTORY_ADMIN;
                }
            }
            if run.last().unwrap().1 > 0 {
                evicting += 1;
            }
        }
    }
    assert!(checked > 0 && evicting > 0);
}

/// With plenty of room, the flows from the cache equal the ones built
/// outside it, and nothing is evicted.
#[test]
fn flows_with_enough_budget_do_not_change() {
    let data = policy_image();
    let starts = [A, B, C, D, BIG_PARTIAL, MID, MID2, A, B, MID, C];
    session(&data, 64 << 20, |p, bu, cache| {
        for &start in &starts {
            let built = format!("{:?}", *lease(bu, p, start));
            let flow = cache
                .get(
                    &p.indexes.view,
                    &p.index,
                    &p.indexes.imports,
                    Va(BASE + u64::from(start)),
                    opts(),
                    bu,
                )
                .unwrap();
            assert_eq!(format!("{flow:?}"), built, "{start:#x}");
        }
        assert_eq!(cache.stats.evictions, 0);
    });
}

/// P3 through the Locator. Every limit that holds the administration and the
/// largest candidate flow answers `F2` as the roomy session does, whatever
/// the earlier queries left in the cache.
#[test]
fn p3_through_the_locator_full_cache_still_answers() {
    let (data, [in_f0, in_f1, in_f2]) = locator_functions();
    let largest = locate_sizes(&data).into_iter().max().unwrap();
    let roomy = with_locator(&data, 64 << 20, |l, b, c| l.owner_of(c, b, in_f2).unwrap());
    assert!(matches!(roomy, crate::locate::Owner::Verified { .. }));
    let low = ENTRIES_ADMIN + largest;
    let wrong: Vec<u64> = (low..low + 2048)
        .step_by(8)
        .filter(|&limit| {
            let answer = with_locator(&data, limit, |l, b, c| {
                l.owner_of(c, b, in_f0).unwrap();
                l.owner_of(c, b, in_f1).unwrap();
                l.owner_of(c, b, in_f2).unwrap()
            });
            answer != roomy
        })
        .collect();
    assert!(wrong.is_empty(), "{wrong:?}");
}

/// Image with one `.text` of `code.len()` bytes, rounded to 0x200.
fn big_image(code: &[u8]) -> Vec<u8> {
    let raw = code.len().next_multiple_of(0x200);
    let virt = raw.next_multiple_of(0x1000);
    let mut data = vec![0u8; tab::HEADERS + raw];
    data[..2].copy_from_slice(b"MZ");
    tab::put32(&mut data, 0x3c, 0x80);
    data[0x80..0x84].copy_from_slice(b"PE\0\0");
    tab::put16(&mut data, 0x84, 0x14c);
    tab::put16(&mut data, 0x86, 1);
    let table = tab::OPTIONAL + 96 + 16 * 8;
    tab::put16(&mut data, 0x94, (table - tab::OPTIONAL) as u16);
    tab::put16(&mut data, tab::OPTIONAL, 0x10b);
    tab::put32(&mut data, tab::OPTIONAL + 28, tab::BASE);
    tab::put32(&mut data, tab::OPTIONAL + 32, 0x1000);
    tab::put32(&mut data, tab::OPTIONAL + 36, 0x200);
    tab::put32(&mut data, tab::OPTIONAL + 56, 0x1000 + virt as u32);
    tab::put32(&mut data, tab::OPTIONAL + 60, tab::HEADERS as u32);
    tab::put32(&mut data, tab::OPTIONAL + 92, 16);
    data[table..table + 5].copy_from_slice(b".text");
    tab::put32(&mut data, table + 8, raw as u32);
    tab::put32(&mut data, table + 12, tab::TEXT_RVA);
    tab::put32(&mut data, table + 16, raw as u32);
    tab::put32(&mut data, table + 20, tab::HEADERS as u32);
    tab::put32(&mut data, table + 36, 0x6000_0020);
    data[tab::HEADERS..tab::HEADERS + code.len()].copy_from_slice(code);
    data
}

/// With the limits of `CfgLimits::for_budget` on a default parent and an
/// executable of 64 MiB (a cache of 32 MiB), 40 flows of about 1 MiB each,
/// the size of a function at the block limit of a flow, all come out complete
/// and the cache never holds more than its quota. Slow in debug builds.
#[test]
#[ignore = "slow in debug builds, run with --include-ignored"]
fn p3_with_default_for_budget_limits() {
    let mut code = Vec::new();
    jcc_chain(&mut code, 15_000);
    code.push(0xc3);
    let data = big_image(&code);
    let mut parent = Budget::default();
    let prepared = prepare(&data, &mut parent);
    let limits = CfgLimits::for_budget(&parent, 64 << 20);
    let limit = limits.cache_live_bytes;
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    for step in 0..40u32 {
        let (status, live) = get(&prepared, &mut budget, &mut cache, 0x1000 + 3 * step);
        assert_eq!(status, FlowStatus::Complete, "flow {step}");
        assert!(live > 1 << 20);
        assert!(budget.retained_bytes() <= limit);
    }
    assert!(cache.stats.evictions > 0);
}

/// The administrative vectors are allocated once and stay charged, so a
/// cache that once held them cannot build a flow that a fresh cache builds
/// at a limit below the administration plus the flow.
#[test]
fn administration_stays_charged_after_the_cache_emptied() {
    let data = policy_image();
    let (_, y) = size_of_flow(&data, MID2);
    let (_, c) = size_of_flow(&data, C);
    let fresh = session(&data, y + 64, |p, bu, cache| get(p, bu, cache, MID2).0);
    assert_eq!(fresh, FlowStatus::Complete);
    let limit = ENTRIES_ADMIN + c + 64;
    session(&data, limit, |p, bu, cache| {
        assert_eq!(get(p, bu, cache, C).0, FlowStatus::Complete);
        assert_eq!(cache.admin_bytes(), ENTRIES_ADMIN);
        assert!(y <= limit && ENTRIES_ADMIN + y > limit);
        let status = get(p, bu, cache, MID2).0;
        assert_eq!(resource_of(status), Some(CfgResource::RetainedMemory));
    });
}

/// The eviction inside the build keeps the accounting model. Every
/// allocation event is covered by the charge, the parent is charged the peak
/// of live memory, the eviction work is charged, and clearing or dropping
/// the cache afterwards releases everything.
#[test]
fn eviction_inside_the_build_keeps_the_accounting_model() {
    warm_up();
    let data = policy_image();
    let (_, x) = size_of_flow(&data, BIG);
    let (_, y) = size_of_flow(&data, MID2);
    let limit = ENTRIES_ADMIN + HISTORY_ADMIN + y;
    assert!(ENTRIES_ADMIN + x + y > limit);
    let build_peak = session(&data, limit, |prepared, budget, _| {
        drop(lease(budget, prepared, MID2));
        budget.peak_live_bytes()
    });
    let mut parent = Budget::default();
    let prepared = prepare(&data, &mut parent);
    let limits = CfgLimits {
        cache_live_bytes: limit,
        ..CfgLimits::default()
    };
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    test_alloc::start();
    assert_eq!(
        get(&prepared, &mut budget, &mut cache, BIG).0,
        FlowStatus::Complete
    );
    let work_before = budget.stats().query_work;
    let peak_before = budget.peak_live_bytes();
    assert_eq!(
        get(&prepared, &mut budget, &mut cache, MID2).0,
        FlowStatus::Complete
    );
    assert_conserved(&budget, &[], &cache);
    assert_eq!(cache.stats.evictions, 1);
    assert_eq!(
        budget.stats().query_work - work_before,
        QUERY_CHARGE_FOR_TEST + 8
    );
    assert_eq!(budget.parent_charged_bytes(), budget.peak_live_bytes());
    // Building MID2 next to the cache administration and the cached BIG,
    // then evicting BIG inside the build, holds no more than the three.
    assert!(budget.peak_live_bytes() <= peak_before.max(ENTRIES_ADMIN + x + build_peak));
    // A second eviction, then clear, then a drop of a cache that evicted.
    get(&prepared, &mut budget, &mut cache, BIG);
    cache.clear(&mut budget).unwrap();
    assert_eq!(budget.retained_bytes(), 0);
    let mut other = FlowCache::new();
    get(&prepared, &mut budget, &mut other, BIG);
    get(&prepared, &mut budget, &mut other, MID2);
    assert_eq!(other.stats.evictions, 1);
    drop(other);
    assert_eq!(budget.retained_bytes(), 0);
    assert_eq!(budget.accounting_fault(), None);
    drop(budget);
    assert_covered("eviction inside the build", test_alloc::stop());
}

const QUERY_CHARGE_FOR_TEST: u64 = super::QUERY_WORK + 4;
