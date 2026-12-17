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
            reached: Va(0x0041_0000),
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
}
