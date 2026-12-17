#![forbid(unsafe_code)]

//! The analysis session builds only what a query needs, once, and applies
//! the batch policy of whole-binary consumers.

use bpl_xref::analysis::{
    Analysis, AnalysisError, Attribution, Builds, CLAIM_BATCH, Enumeration, Refusal, WorkSummary,
};
use bpl_xref::cfg::{CfgBudget, CfgLimits, CfgResource, FlowCache};
use bpl_xref::claim::{OwnerClaim, SiteClaim};
use bpl_xref::locate::{Exhaustion, Locator};
use bpl_xref::{
    Budget, ClassIndex, CodeIndex, ExportTable, ImportTable, Limits, PeView, ReferenceIndex, Va,
};

#[path = "support/locate_images.rs"]
mod locate_images;
use locate_images::*;

fn va(rva: u32) -> Va {
    Va(BASE + u64::from(rva))
}

const FUNCTIONS: u32 = 300;
const FIRST: u32 = 0x1100;

/// Weak prologue starts every 16 bytes, each `push ebp; mov ebp, esp`,
/// nine `nop`, `pop ebp; ret`, and a pointer to the first one in the data
/// section.
fn image() -> Vec<u8> {
    let mut pe = Pe::new();
    let mut body = vec![0x55, 0x8b, 0xec];
    body.extend_from_slice(&[0x90; 9]);
    body.extend_from_slice(&[0x5d, 0xc3, 0xcc, 0xcc]);
    for function in 0..FUNCTIONS {
        pe.code(FIRST + 16 * function, &body);
    }
    pe.data[..4].copy_from_slice(&(va(FIRST).0 as u32).to_le_bytes());
    pe.build()
}

fn sites() -> Vec<Va> {
    (FIRST..FIRST + 16 * FUNCTIONS).map(va).collect()
}

#[test]
fn nothing_is_built_until_a_query_needs_it() {
    let data = image();
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let before = budget.used();
    let mut analysis = Analysis::new(&view, &mut budget);
    assert_eq!(analysis.builds(), Builds::default());
    assert!(analysis.session_stats().is_none());
    assert_eq!(analysis.budget().used(), before);

    // The reference index alone costs what it costs by hand.
    let (references, budget_now) = analysis.references().unwrap();
    let _ = references.status();
    let after_references = budget_now.used();
    let mut alone = Budget::default();
    let alone_view = PeView::parse(&data, &mut alone).unwrap();
    let alone_before = alone.used();
    ReferenceIndex::build(&alone_view, &mut alone).unwrap();
    assert_eq!(
        after_references.work - before.work,
        alone.used().work - alone_before.work
    );
    assert_eq!(
        after_references.memory_bytes - before.memory_bytes,
        alone.used().memory_bytes - alone_before.memory_bytes
    );
    assert_eq!(
        analysis.builds(),
        Builds {
            references: 1,
            ..Builds::default()
        }
    );

    // The literal catalog needs the exports, never the code index.
    let literals = analysis.literal_vas().unwrap().count();
    assert_eq!(literals, 0);
    assert_eq!(
        analysis.builds(),
        Builds {
            references: 1,
            exports: 1,
            catalog: 1,
            ..Builds::default()
        }
    );
    analysis.references().unwrap();
    assert_eq!(analysis.literal_vas().unwrap().count(), 0);
    assert_eq!(analysis.builds().references, 1);
    assert_eq!(analysis.builds().catalog, 1);
    assert!(analysis.session_stats().is_none());
}

#[test]
fn claims_build_the_locator_once_and_share_one_session() {
    let data = image();
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    analysis.prepare_locator().unwrap();
    let located = Builds {
        exports: 1,
        imports: 1,
        classes: 1,
        code_index: 1,
        locator_tables: 1,
        ..Builds::default()
    };
    assert_eq!(analysis.builds(), located);
    assert!(analysis.session_stats().is_none());
    let sites = sites();
    let owners = analysis.owner_claims(&sites).unwrap();
    let (_, after_owners) = analysis.session_stats().unwrap();
    let checked = analysis.site_claims(&sites).unwrap();
    assert_eq!(
        analysis.builds(),
        Builds {
            sessions: 1,
            ..located
        }
    );
    // The second query reuses the cache of the first one.
    let (_, after_sites) = analysis.session_stats().unwrap();
    assert!(after_sites.hits > after_owners.hits);
    assert_eq!(owners.claims.len(), sites.len());
    assert_eq!(owners.attribution.first_refusal, None);
    assert_eq!(owners.attribution.not_analyzed, 0);
    assert!(owners.attribution.verified > 0);
    assert_eq!(checked.attribution.first_refusal, None);
    let total = |attribution: &Attribution| {
        attribution.verified
            + attribution.heuristic
            + attribution.not_analyzed
            + attribution.not_code
    };
    assert_eq!(total(&owners.attribution), sites.len() as u64);
    assert_eq!(total(&checked.attribution), sites.len() as u64);
}

/// The session answers what the same batches answer by hand, with the
/// same CFG work.
#[test]
fn claims_equal_the_batches_of_the_locator_by_hand() {
    let data = image();
    let sites = sites();
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let owners = analysis.owner_claims(&sites).unwrap();
    let (stats, _) = analysis.session_stats().unwrap();

    let mut parent = Budget::default();
    let view = PeView::parse(&data, &mut parent).unwrap();
    let exports = ExportTable::parse(&view, &mut parent).unwrap();
    let imports = ImportTable::parse(&view, &mut parent).unwrap();
    let classes = ClassIndex::discover(&view, &mut parent).unwrap();
    let index = CodeIndex::build(&view, &exports, &imports, &classes, &mut parent).unwrap();
    let locator = Locator::new(&view, &exports, &imports, &classes, &index, &mut parent).unwrap();
    let limits = CfgLimits::for_budget(&parent, u64::from(view.image_size()));
    let mut cfg = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    let mut by_hand = Vec::new();
    for batch in sites.chunks(CLAIM_BATCH) {
        by_hand.extend(
            locator
                .owner_claims_many(&mut cache, &mut cfg, batch)
                .unwrap(),
        );
    }
    assert_eq!(owners.claims, by_hand);
    let manual = cfg.stats();
    assert_eq!(stats, manual);
}

/// Shuffles with repetitions, deterministically.
fn shuffled(sites: &[Va]) -> Vec<Va> {
    let mut state = 0x5eed_a11cu64;
    let mut out: Vec<Va> = sites
        .iter()
        .chain(sites.iter().step_by(5))
        .copied()
        .collect();
    for at in (1..out.len()).rev() {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        out.swap(at, (state >> 33) as usize % (at + 1));
    }
    out
}

fn session_limits(session_work: u64) -> CfgLimits {
    CfgLimits {
        session_work,
        redecode_work: session_work / 2,
        ..CfgLimits::for_budget(&Budget::default(), TEXT_RAW as u64)
    }
}

/// A session quota stops the batches. Every address after the batch of the
/// first refusal is `NotAnalyzed`, or `NotCode` outside code, and the claims
/// depend only on the set of addresses.
#[test]
fn the_first_refusal_stops_the_batches_whatever_the_order() {
    let data = image();
    let mut sites = sites();
    sites.push(va(DATA_RVA));
    let run = |vas: &[Va]| {
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis =
            Analysis::with_session_limits(&view, &mut budget, session_limits(150_000));
        analysis.owner_claims(vas).unwrap()
    };
    let ordered = run(&sites);
    let Some(Refusal { site, cause }) = ordered.attribution.first_refusal else {
        panic!("{:?}", ordered.attribution)
    };
    assert!(matches!(
        cause,
        Exhaustion::Cfg(CfgResource::SessionWork | CfgResource::Redecode)
    ));
    let position = sites.iter().position(|&at| at == site).unwrap();
    assert!(position > 0, "the first batch must answer something");
    let batch_end = (position / CLAIM_BATCH + 1) * CLAIM_BATCH;
    for (at, claim) in ordered.claims.iter().enumerate() {
        if at < position {
            assert!(
                !matches!(claim, OwnerClaim::NotAnalyzed(_)),
                "{at} {claim:?}"
            );
        }
        if at >= batch_end {
            match claim {
                OwnerClaim::NotAnalyzed(stop) => assert_eq!(*stop, cause),
                OwnerClaim::NotCode(_) => assert_eq!(sites[at], va(DATA_RVA)),
                other => panic!("{at} {other:?}"),
            }
        }
    }
    assert!(ordered.attribution.verified > 0);
    assert!(ordered.attribution.not_analyzed > 0);
    assert_eq!(ordered.attribution.not_code, 1);
    let mixed = shuffled(&sites);
    let other = run(&mixed);
    assert_eq!(other.attribution, ordered.attribution);
    for (claim, at) in other.claims.iter().zip(&mixed) {
        let position = sites.iter().position(|site| site == at).unwrap();
        assert_eq!(*claim, ordered.claims[position]);
    }
}

/// A batch whose answers the parent refuses stops the batches from its
/// first address, and no address after it is analyzed.
#[test]
fn a_batch_refused_by_the_parent_memory_is_not_analyzed() {
    let data = image();
    let sites: Vec<Va> = sites().into_iter().take(10).collect();
    let mut probe = Budget::default();
    let view = PeView::parse(&data, &mut probe).unwrap();
    let mut analysis = Analysis::new(&view, &mut probe);
    analysis.prepare_locator().unwrap();
    let prepared = analysis.budget().used().memory_bytes;
    // The claims, the order and the distinct addresses fit, the answers of
    // the batch do not.
    let caller =
        (sites.len() * (2 * size_of::<OwnerClaim>() + size_of::<u32>() + size_of::<Va>())) as u64;
    let limits = Limits {
        memory_bytes: prepared + caller + 16,
        ..Limits::default()
    };
    let mut budget = Budget::new(limits);
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let claims = analysis.owner_claims(&sites).unwrap();
    let cause = Exhaustion::Cfg(CfgResource::ParentMemory);
    assert_eq!(
        claims.attribution.first_refusal,
        Some(Refusal {
            site: sites[0],
            cause
        })
    );
    assert!(
        claims
            .claims
            .iter()
            .all(|claim| *claim == OwnerClaim::NotAnalyzed(cause))
    );
    // Without room for its own claims, the query fails before any flow.
    let limits = Limits {
        memory_bytes: prepared + 16,
        ..Limits::default()
    };
    let mut budget = Budget::new(limits);
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    assert!(matches!(
        analysis.owner_claims(&sites),
        Err(AnalysisError::Index(_))
    ));
    assert!(analysis.session_stats().is_none());
}

#[test]
fn site_claims_count_dropped_and_confirmed_sites_as_facts() {
    let data = image();
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    // The `push ebp` starts an instruction, its next byte lies inside
    // `mov ebp, esp`, and the pointer in the data section is not code.
    let vas = [va(FIRST + 1), va(FIRST + 2), va(DATA_RVA)];
    let claims = analysis.site_claims(&vas).unwrap();
    assert!(matches!(
        claims.claims[0],
        SiteClaim::Confirmed { len: 2, .. }
    ));
    assert!(claims.claims[1].is_omitted());
    assert!(matches!(claims.claims[2], SiteClaim::NotCode(_)));
    assert_eq!(claims.attribution.verified, 2);
    assert_eq!(claims.attribution.not_code, 1);
}

#[test]
fn the_summary_never_reads_an_interrupted_enumeration_as_complete() {
    let attribution = Attribution {
        verified: 12,
        heuristic: 3,
        not_analyzed: 40,
        not_code: 0,
        first_refusal: Some(Refusal {
            site: Va(0x0040_1234),
            cause: Exhaustion::Cfg(CfgResource::Redecode),
        }),
    };
    let complete = WorkSummary {
        enumeration: Enumeration::Complete { sites: 55 },
        attribution,
    };
    assert_eq!(
        complete.to_string(),
        "bpl-xref: attribution: 12 verified, 3 heuristic, 40 not analyzed \
         (budget Redecode, first at site 0x00401234)"
    );
    let interrupted = WorkSummary {
        enumeration: Enumeration::Interrupted {
            sites: 55,
            reached: Some(Va(0x0041_0000)),
            cause: Exhaustion::Cfg(CfgResource::ParentWork),
        },
        attribution: Attribution {
            first_refusal: None,
            not_analyzed: 0,
            not_code: 2,
            ..attribution
        },
    };
    assert_eq!(
        interrupted.to_string(),
        "bpl-xref: enumeration: incomplete, the scan stopped after 0x00410000 \
         (budget ParentWork), 55 sites found and more may exist\n\
         bpl-xref: attribution: 12 verified, 3 heuristic, 0 not analyzed, \
         2 outside code, of the sites found"
    );
    let refused = WorkSummary {
        enumeration: Enumeration::Interrupted {
            sites: 0,
            reached: None,
            cause: Exhaustion::Cfg(CfgResource::ParentWork),
        },
        attribution: Attribution::default(),
    };
    assert_eq!(
        refused.to_string(),
        "bpl-xref: enumeration: incomplete, the scan stopped before its first address \
         (budget ParentWork), 0 sites found and more may exist\n\
         bpl-xref: attribution: 0 verified, 0 heuristic, 0 not analyzed, of the sites found"
    );
}

#[test]
fn an_empty_query_builds_and_charges_nothing() {
    let data = image();
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let before = budget.used();
    let mut analysis = Analysis::new(&view, &mut budget);
    let owners = analysis.owner_claims(&[]).unwrap();
    let sites = analysis.site_claims(&[]).unwrap();
    assert!(owners.claims.is_empty() && sites.claims.is_empty());
    assert_eq!(owners.attribution, Attribution::default());
    assert_eq!(sites.attribution, Attribution::default());
    assert_eq!(analysis.builds(), Builds::default());
    assert!(analysis.session_stats().is_none());
    assert_eq!(analysis.budget().used(), before);
}

/// The sorts and the linear passes over the addresses are charged before
/// any flow, so a parent without that work refuses the query before the
/// session opens.
#[test]
fn the_passes_over_the_addresses_are_charged_before_any_flow() {
    let data = image();
    let sites = sites();
    let n = sites.len() as u64;
    let prelude = 2 * n * u64::from(n.ilog2() + 1) + 4 * n;
    // The parent keeps `left` work after the indexes are built.
    let run = |left: u64| {
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        analysis.prepare_locator().unwrap();
        let spare = analysis.budget().remaining_work() - left;
        analysis.budget().work(spare).unwrap();
        let result = analysis
            .owner_claims(&sites)
            .map(|claims| claims.attribution);
        (result, analysis.session_stats().is_some())
    };
    let (short, opened) = run(prelude - 1);
    assert!(matches!(short, Err(AnalysisError::Index(_))), "{short:?}");
    assert!(!opened);
    // With exactly that work the query goes on to the batches, and the
    // parent refuses the first one.
    let (exact, opened) = run(prelude);
    let attribution = exact.unwrap();
    assert!(opened);
    assert_eq!(attribution.not_analyzed, n);
}

/// Session limits where only `session_work` or only `redecode_work` is
/// tight.
fn tight(session_work: u64, redecode_work: u64) -> CfgLimits {
    CfgLimits {
        session_work,
        redecode_work,
        ..CfgLimits::for_budget(&Budget::default(), TEXT_RAW as u64)
    }
}

/// Claims of `sites()` under `limits`, and the work of the query. With
/// `left`, the parent keeps only that work once the indexes are built,
/// since the work of building them varies by a few units between runs.
fn claims_under(
    limits: CfgLimits,
    left: Option<u64>,
) -> (bpl_xref::analysis::Claims<OwnerClaim>, u64) {
    let data = image();
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::with_session_limits(&view, &mut budget, limits);
    analysis.prepare_locator().unwrap();
    if let Some(left) = left {
        let spare = analysis.budget().remaining_work() - left;
        analysis.budget().work(spare).unwrap();
    }
    let before = analysis.budget().used().work;
    let claims = analysis.owner_claims(&sites()).unwrap();
    (claims, analysis.budget().used().work - before)
}

/// Each quota of the session stops the batches with its own cause.
#[test]
fn the_session_work_and_the_redecode_quota_stop_the_batches_alone() {
    for (limits, resource) in [
        (tight(150_000, 1 << 40), CfgResource::SessionWork),
        (tight(1 << 40, 4_000), CfgResource::Redecode),
    ] {
        let (claims, _) = claims_under(limits, None);
        let cause = Exhaustion::Cfg(resource);
        let refusal = claims.attribution.first_refusal.expect("a refusal");
        assert_eq!(refusal.cause, cause);
        assert!(claims.attribution.verified > 0);
        let position = sites().iter().position(|&at| at == refusal.site).unwrap();
        let batch_end = (position / CLAIM_BATCH + 1) * CLAIM_BATCH;
        assert!(batch_end < sites().len());
        assert!(
            claims.claims[batch_end..]
                .iter()
                .all(|claim| *claim == OwnerClaim::NotAnalyzed(cause))
        );
    }
}

/// When the parent cannot pay for placing the addresses of a batch that is
/// not asked, they are `NotAnalyzed` by the parent work, and the first
/// refusal keeps the quota that stopped the batches.
#[test]
fn unasked_batches_without_parent_work_are_not_analyzed_by_it() {
    let limits = tight(150_000, 1 << 40);
    let (wide, used) = claims_under(limits, None);
    let refusal = wide.attribution.first_refusal.expect("a refusal");
    // The work of the query with ample parent work, less the placement of
    // the batches that were not asked, leaves the first of them without it.
    let position = sites().iter().position(|&at| at == refusal.site).unwrap();
    let batch_end = (position / CLAIM_BATCH + 1) * CLAIM_BATCH;
    let unasked = (sites().len() - batch_end) as u64;
    let (claims, _) = claims_under(limits, Some(used - unasked));
    assert_eq!(claims.attribution.first_refusal, Some(refusal));
    let parent = OwnerClaim::NotAnalyzed(Exhaustion::Cfg(CfgResource::ParentWork));
    assert!(
        claims.claims[batch_end..]
            .iter()
            .all(|claim| *claim == parent)
    );
    assert_eq!(claims.claims[..batch_end], wide.claims[..batch_end]);
}
