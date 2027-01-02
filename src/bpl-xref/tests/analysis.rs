#![forbid(unsafe_code)]

//! The analysis session builds only what a query needs, once, and applies
//! the batch policy of whole-binary consumers.

use bpl_xref::analysis::{
    Analysis, AnalysisError, Attribution, BranchSite, Builds, ByLink, CLAIM_BATCH, Enumeration,
    OperandSite, OwnerCounts, Refusal, SiteCounts, WorkSummary,
};
use bpl_xref::cfg::{CfgBudget, CfgError, CfgLimits, CfgResource, FlowCache};
use bpl_xref::claim::{AddressClaim, OperandClaim, OwnerClaim, SiteClaim};
use bpl_xref::locate::{Exhaustion, Locator};
use bpl_xref::{
    Budget, ClassIndex, CodeIndex, Error, ExportTable, ImportTable, Limits, PeView, ReferenceIndex,
    Va,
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

/// The sites that a function holds, without the padding after each `ret`, so
/// that no address is examined a second time.
fn held_sites() -> Vec<Va> {
    sites()
        .into_iter()
        .filter(|site| (site.0 - va(FIRST).0) % 16 < 14)
        .collect()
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
    let checked = analysis.claims(&sites).unwrap();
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
    assert_eq!(owners.attribution.owners.not_analyzed, 0);
    // Every start is four starts or more after the farthest one examined,
    // so the window cuts and no owner is exclusive, but each is reached.
    assert!(owners.attribution.owners.reached.total() > 0);
    assert_eq!(checked.attribution.first_refusal, None);
    // The owner query is the owner axis of the full one.
    let projected: Vec<OwnerClaim> = checked.claims.iter().map(|claim| claim.owner).collect();
    assert_eq!(owners.claims, projected);
    assert_eq!(owners.attribution, checked.attribution);
    let owners_total = |counts: &OwnerCounts| {
        counts.exclusive.total()
            + counts.reached.total()
            + counts.conflict
            + counts.probable
            + counts.not_recovered
            + counts.not_analyzed
            + counts.not_code
    };
    let sites_total = |counts: &SiteCounts| {
        counts.confirmed.total()
            + counts.omitted
            + counts.unverified
            + counts.not_analyzed
            + counts.not_code
    };
    assert_eq!(
        owners_total(&checked.attribution.owners),
        sites.len() as u64
    );
    assert_eq!(sites_total(&checked.attribution.sites), sites.len() as u64);
    assert!(checked.attribution.sites.confirmed.flow > 0);
}

/// The session answers what the same batches answer by hand, with the
/// same CFG work when no address is examined a second time.
#[test]
fn claims_equal_the_batches_of_the_locator_by_hand() {
    let data = image();
    let sites = held_sites();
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
                .claims_many(&mut cache, &mut cfg, batch)
                .unwrap()
                .into_iter()
                .map(|claim| claim.owner),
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
    let held = held_sites();
    for (at, claim) in ordered.claims.iter().enumerate() {
        // No flow holds the padding after a `ret`, and a quota that keeps it
        // from a second examination shows.
        if at < position && held.contains(&sites[at]) {
            assert!(
                !matches!(claim, OwnerClaim::NotAnalyzed { .. }),
                "{at} {claim:?}"
            );
        }
        if at >= batch_end {
            match claim {
                OwnerClaim::NotAnalyzed {
                    cause: stop,
                    covered_by: None,
                } => assert_eq!(*stop, cause),
                OwnerClaim::NotCode(_) => assert_eq!(sites[at], va(DATA_RVA)),
                other => panic!("{at} {other:?}"),
            }
        }
    }
    assert!(ordered.attribution.owners.reached.total() > 0);
    assert!(ordered.attribution.owners.not_analyzed > 0);
    assert_eq!(ordered.attribution.owners.not_code, 1);
    let mixed = shuffled(&sites);
    let other = run(&mixed);
    assert_eq!(other.attribution, ordered.attribution);
    for (claim, at) in other.claims.iter().zip(&mixed) {
        let position = sites.iter().position(|site| site == at).unwrap();
        assert_eq!(*claim, ordered.claims[position]);
    }
}

/// The parent pays, before any flow, for the claims in the order of the
/// query, the order, the distinct queries with their claims and one answer
/// buffer of at most `CLAIM_BATCH` claims that every batch reuses. Without
/// room for that, the query fails before any flow.
#[test]
fn the_parent_pays_for_the_claims_and_one_answer_buffer() {
    let data = image();
    let all = held_sites();
    assert!(all.len() > 2 * CLAIM_BATCH);
    for (sites, owners) in [(&all[..10], true), (&all[..], true), (&all[..], false)] {
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        analysis.prepare_locator().unwrap();
        // A first query opens the session and builds the flows, so the
        // second one charges only what the query itself keeps.
        analysis.claims(sites).unwrap();
        let before = analysis.budget().used().memory_bytes;
        let claim = if owners {
            analysis.owner_claims(sites).unwrap();
            size_of::<OwnerClaim>()
        } else {
            analysis.claims(sites).unwrap();
            size_of::<AddressClaim>()
        };
        let used = analysis.budget().used().memory_bytes - before;
        let buffer = sites.len().min(CLAIM_BATCH) * size_of::<AddressClaim>();
        let caller = sites.len() * (2 * claim + size_of::<u32>() + size_of::<Va>());
        assert_eq!(used, (caller + buffer) as u64, "{} {owners}", sites.len());
    }
    // A branch or operand site keeps its target next to the address, and an
    // operand claim is smaller than a branch one.
    let branches: Vec<BranchSite> = all
        .iter()
        .map(|&site| BranchSite {
            site,
            target: Va(0),
        })
        .collect();
    let operands: Vec<OperandSite> = all
        .iter()
        .map(|&site| OperandSite {
            site,
            target: Va(0),
        })
        .collect();
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    analysis.claims(&all).unwrap();
    let buffered = all.len().min(CLAIM_BATCH);
    let before = analysis.budget().used().memory_bytes;
    analysis.branch_claims(&branches).unwrap();
    let claim = size_of::<AddressClaim>();
    let expected = all.len() * (2 * claim + size_of::<u32>() + size_of::<BranchSite>());
    let used = analysis.budget().used().memory_bytes - before;
    assert_eq!(used, (expected + buffered * claim) as u64);
    let before = analysis.budget().used().memory_bytes;
    analysis.operand_claims(&operands).unwrap();
    let claim = size_of::<AddressClaim<OperandClaim>>();
    let expected = all.len() * (2 * claim + size_of::<u32>() + size_of::<OperandSite>());
    let used = analysis.budget().used().memory_bytes - before;
    assert_eq!(used, (expected + buffered * claim) as u64);
    let sites = &all[..10];
    let mut probe = Budget::default();
    let view = PeView::parse(&data, &mut probe).unwrap();
    let mut analysis = Analysis::new(&view, &mut probe);
    analysis.prepare_locator().unwrap();
    let prepared = analysis.budget().used().memory_bytes;
    // The claims, the order and the distinct addresses fit, the buffer
    // does not.
    let caller =
        (sites.len() * (2 * size_of::<OwnerClaim>() + size_of::<u32>() + size_of::<Va>())) as u64;
    let limits = Limits {
        memory_bytes: prepared + caller + 16,
        ..Limits::default()
    };
    let mut budget = Budget::new(limits);
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    assert!(matches!(
        analysis.owner_claims(sites),
        Err(AnalysisError::Index(_))
    ));
    assert!(analysis.session_stats().is_none());
}

#[test]
fn claims_count_both_axes_by_level() {
    let data = image();
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    // The `mov ebp, esp` of the first start is an instruction, its next
    // byte lies inside it, and the pointer in the data section is not code.
    // The first start has no start before it, so it is exclusive.
    let vas = [va(FIRST + 1), va(FIRST + 2), va(DATA_RVA)];
    let claims = analysis.claims(&vas).unwrap();
    assert!(matches!(
        claims.claims[0].site,
        SiteClaim::Confirmed { len: 2, .. }
    ));
    assert!(claims.claims[1].site.is_omitted());
    assert!(matches!(claims.claims[2].site, SiteClaim::NotCode(_)));
    assert_eq!(
        claims.attribution.sites,
        SiteCounts {
            confirmed: ByLink {
                flow: 1,
                frame_stub: 0
            },
            omitted: 1,
            not_code: 1,
            ..SiteCounts::default()
        }
    );
    assert_eq!(
        claims.attribution.owners,
        OwnerCounts {
            exclusive: ByLink {
                flow: 2,
                frame_stub: 0
            },
            not_code: 1,
            ..OwnerCounts::default()
        }
    );
}

/// The session hands out location queries without the raw Locator, and
/// the commands never read the raw owner or instruction answers.
#[test]
fn location_queries_go_through_the_session_and_commands_through_the_claims() {
    let data = image();
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    assert!(analysis.place(va(FIRST)).unwrap().is_backed_code());
    assert!(!analysis.place(va(DATA_RVA)).unwrap().is_backed_code());
    assert!(analysis.exports_around(va(FIRST)).unwrap().prev.is_none());
    let mut symbols = 0;
    analysis.symbols_at(va(FIRST), |_| symbols += 1).unwrap();
    assert_eq!(symbols, 1);
    assert!(analysis.call_target_name(va(FIRST)).unwrap().is_none());
    assert!(analysis.session_stats().is_none());
    let commands = include_str!("../src/commands.rs");
    for raw in [
        "Owner::",
        "DecodedAt::",
        "owner_of",
        "decoded_at",
        "with_locator",
        "Locator::",
    ] {
        assert!(!commands.contains(raw), "commands.rs uses {raw}");
    }
}

/// The refusals of a quota, of the size of a file and of an allocation are
/// limits, and what is wrong in the file or in the question is not.
#[test]
fn a_limit_is_told_from_an_error_of_the_file() {
    let limits = ["work", "memory", "file size", "file I/O"].map(Error::Limit);
    for error in limits.into_iter().chain([Error::Allocation]) {
        assert!(error.is_limit(), "{error}");
        assert!(AnalysisError::from(error).is_limit());
    }
    let io = std::io::Error::from(std::io::ErrorKind::NotFound);
    for error in [
        Error::Malformed("table"),
        Error::Overflow("RVA"),
        Error::Io(io),
    ] {
        assert!(!error.is_limit(), "{error}");
        assert!(!AnalysisError::from(error).is_limit());
    }
    for resource in [CfgResource::SessionWork, CfgResource::Dataflow] {
        assert!(AnalysisError::Flow(CfgError::Exhausted(resource)).is_limit());
    }
    assert!(!AnalysisError::Flow(CfgError::InvalidStart).is_limit());
}

#[test]
fn the_summary_never_reads_an_interrupted_enumeration_as_complete() {
    let attribution = Attribution {
        owners: OwnerCounts {
            exclusive: ByLink {
                flow: 2,
                frame_stub: 0,
            },
            reached: ByLink {
                flow: 7,
                frame_stub: 3,
            },
            conflict: 1,
            probable: 1,
            not_recovered: 1,
            not_analyzed: 40,
            not_code: 0,
        },
        sites: SiteCounts {
            confirmed: ByLink {
                flow: 9,
                frame_stub: 2,
            },
            omitted: 1,
            unverified: 3,
            not_analyzed: 40,
            not_code: 0,
        },
        first_refusal: Some(Refusal {
            site: Va(0x0040_1234),
            cause: Exhaustion::Cfg(CfgResource::Redecode),
        }),
    };
    let complete = WorkSummary {
        enumeration: Enumeration::Complete { sites: 55 },
        attribution,
        sites: false,
    };
    assert_eq!(
        complete.to_string(),
        "bpl-xref: owners: 2 exclusive, 10 reached but not proven exclusive (3 only through a frame stub), 1 in conflict, \
         1 probable, 1 not recovered, 40 not analyzed (budget Redecode, first at site 0x00401234)"
    );
    let with_sites = WorkSummary {
        sites: true,
        ..complete
    };
    assert_eq!(
        with_sites.to_string(),
        "bpl-xref: owners: 2 exclusive, 10 reached but not proven exclusive (3 only through a frame stub), 1 in conflict, \
         1 probable, 1 not recovered, 40 not analyzed (budget Redecode, first at site 0x00401234)\n\
         bpl-xref: sites: 11 confirmed (2 by the start of a frame stub), 1 inside another instruction, 3 unverified, \
         40 not analyzed"
    );
    let interrupted = WorkSummary {
        enumeration: Enumeration::Interrupted {
            sites: 55,
            reached: Some(Va(0x0041_0000)),
            cause: Exhaustion::Cfg(CfgResource::ParentWork),
        },
        attribution: Attribution {
            first_refusal: None,
            owners: OwnerCounts {
                not_analyzed: 0,
                not_code: 2,
                ..attribution.owners
            },
            sites: SiteCounts {
                not_analyzed: 0,
                not_code: 2,
                ..attribution.sites
            },
        },
        sites: true,
    };
    assert_eq!(
        interrupted.to_string(),
        "bpl-xref: enumeration: incomplete, the scan stopped after 0x00410000 \
         (budget ParentWork), 55 sites found and more may exist\n\
         bpl-xref: owners: 2 exclusive, 10 reached but not proven exclusive (3 only through a frame stub), 1 in conflict, \
         1 probable, 1 not recovered, 0 not analyzed, 2 outside code, of the sites found\n\
         bpl-xref: sites: 11 confirmed (2 by the start of a frame stub), 1 inside another instruction, 3 unverified, \
         0 not analyzed, 2 outside code, of the sites found"
    );
    let refused = WorkSummary {
        enumeration: Enumeration::Interrupted {
            sites: 0,
            reached: None,
            cause: Exhaustion::Cfg(CfgResource::ParentWork),
        },
        attribution: Attribution::default(),
        sites: false,
    };
    assert_eq!(
        refused.to_string(),
        "bpl-xref: enumeration: incomplete, the scan stopped before its first address \
         (budget ParentWork), 0 sites found and more may exist\n\
         bpl-xref: owners: 0 exclusive, 0 reached but not proven exclusive, 0 in conflict, \
         0 probable, 0 not recovered, 0 not analyzed, of the sites found"
    );
    // Each part that a quota can leave out is enough, and a doubt is none.
    for summary in [complete, with_sites, interrupted, refused] {
        assert!(summary.incomplete(), "{summary}");
    }
    let whole = WorkSummary {
        attribution: interrupted.attribution,
        ..complete
    };
    assert!(!whole.incomplete(), "{whole}");
}

#[test]
fn an_empty_query_builds_and_charges_nothing() {
    let data = image();
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let before = budget.used();
    let mut analysis = Analysis::new(&view, &mut budget);
    let owners = analysis.owner_claims(&[]).unwrap();
    let sites = analysis.claims(&[]).unwrap();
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
    assert_eq!(attribution.owners.not_analyzed, n);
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

/// Claims of `sites` under `limits`, and the work of the query. With
/// `left`, the parent keeps only that work once the indexes are built,
/// since the work of building them varies by a few units between runs.
fn claims_under(
    sites: &[Va],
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
    let claims = analysis.owner_claims(sites).unwrap();
    (claims, analysis.budget().used().work - before)
}

/// Each quota of the session stops the batches with its own cause.
#[test]
fn the_session_work_and_the_redecode_quota_stop_the_batches_alone() {
    for (limits, resource) in [
        (tight(150_000, 1 << 40), CfgResource::SessionWork),
        (tight(1 << 40, 4_000), CfgResource::Redecode),
    ] {
        let (claims, _) = claims_under(&sites(), limits, None);
        let cause = Exhaustion::Cfg(resource);
        let refusal = claims.attribution.first_refusal.expect("a refusal");
        assert_eq!(refusal.cause, cause);
        let owners = claims.attribution.owners;
        assert!(
            owners.exclusive.total() + owners.reached.total() > 0,
            "{owners:?}"
        );
        let position = sites().iter().position(|&at| at == refusal.site).unwrap();
        let batch_end = (position / CLAIM_BATCH + 1) * CLAIM_BATCH;
        assert!(batch_end < sites().len());
        assert!(
            claims.claims[batch_end..]
                .iter()
                .all(|claim| *claim == AddressClaim::<SiteClaim>::not_analyzed(cause).owner)
        );
    }
}

/// When the parent cannot pay for placing the addresses of a batch that is
/// not asked, they are `NotAnalyzed` by the parent work, and the first
/// refusal keeps the quota that stopped the batches.
#[test]
fn unasked_batches_without_parent_work_are_not_analyzed_by_it() {
    let limits = tight(150_000, 1 << 40);
    // Without padding, the placement is the last work of the query.
    let sites = held_sites();
    let (wide, used) = claims_under(&sites, limits, None);
    let refusal = wide.attribution.first_refusal.expect("a refusal");
    // The work of the query with ample parent work, less the placement of
    // the batches that were not asked, leaves the first of them without it.
    let position = sites.iter().position(|&at| at == refusal.site).unwrap();
    let batch_end = (position / CLAIM_BATCH + 1) * CLAIM_BATCH;
    assert!(batch_end < sites.len());
    let unasked = (sites.len() - batch_end) as u64;
    let (claims, _) = claims_under(&sites, limits, Some(used - unasked));
    assert_eq!(claims.attribution.first_refusal, Some(refusal));
    let parent =
        AddressClaim::<SiteClaim>::not_analyzed(Exhaustion::Cfg(CfgResource::ParentWork)).owner;
    assert!(
        claims.claims[batch_end..]
            .iter()
            .all(|claim| *claim == parent)
    );
    assert_eq!(claims.claims[..batch_end], wide.claims[..batch_end]);
}
