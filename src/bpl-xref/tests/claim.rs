#![forbid(unsafe_code)]

//! Owner and site claims over real flows of generated images.

use bpl_xref::cfg::{
    CfgBudget, CfgLimits, CfgResource, FlowCache, FlowFailure, FlowOptions, FlowStatus,
    InstructionAt, RedecodeKind,
};
use bpl_xref::claim::{
    AddressClaim, Exclusion, Gap, Link, OperandClaim, OperandDoubt, OperandField, OperandSite,
    OwnerClaim, SiteClaim, SiteDoubt, SiteProof, Stop, Unsettled,
};
use bpl_xref::locate::{
    Coverage, Exhaustion, Locator, LocatorTables, MAX_CANDIDATES, Owner, Place, Strength,
};
use bpl_xref::{
    Budget, ClassIndex, CodeIndex, ExportTable, FunctionStart, ImportTable, PeView, StartEvidence,
    Va,
};

#[path = "support/locate_images.rs"]
mod locate_images;
use locate_images::*;

fn va(rva: u32) -> Va {
    Va(BASE + u64::from(rva))
}

/// Owner and claim of each address, in one session with `flow_work` as the
/// work of one flow.
fn claims(data: &[u8], vas: &[Va], flow_work: Option<u64>) -> Vec<(Owner, AddressClaim)> {
    claims_with(data, vas, |limits| {
        if let Some(work) = flow_work {
            limits.flow_work = work;
        }
    })
}

fn claims_with(
    data: &[u8],
    vas: &[Va],
    adjust: impl Fn(&mut CfgLimits),
) -> Vec<(Owner, AddressClaim)> {
    let mut parent = Budget::default();
    let view = PeView::parse(data, &mut parent).unwrap();
    let exports = ExportTable::parse(&view, &mut parent).unwrap();
    let imports = ImportTable::parse(&view, &mut parent).unwrap();
    let classes = ClassIndex::discover(&view, &mut parent).unwrap();
    let index = CodeIndex::build(&view, &exports, &imports, &classes, &mut parent).unwrap();
    let locator = Locator::new(&view, &exports, &imports, &classes, &index, &mut parent).unwrap();
    let mut limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    adjust(&mut limits);
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    let owners = locator.owner_of_many(&mut cache, &mut budget, vas).unwrap();
    let claims = locator.claims_many(&mut cache, &mut budget, vas).unwrap();
    owners.into_iter().zip(claims).collect()
}

/// The claim of a site confirmed by the flow of `by`.
fn confirmed(len: u8, by: Va) -> SiteClaim {
    SiteClaim::Confirmed {
        len,
        by,
        proof: SiteProof::Flow,
        contested_by: None,
    }
}

fn reached(start: Va, strength: Strength, gap: Gap) -> OwnerClaim {
    OwnerClaim::Reached {
        start,
        strength,
        link: Link::Flow,
        gap,
    }
}

fn exclusive(start: Va, strength: Strength) -> OwnerClaim {
    OwnerClaim::Exclusive {
        start,
        strength,
        link: Link::Flow,
        by: Exclusion::Window,
    }
}

const PROLOGUE_NOP: [u8; 4] = [0x55, 0x8b, 0xec, 0x90];
const POP_RET: [u8; 2] = [0x5d, 0xc3];

#[test]
fn a_lone_complete_weak_start_is_exclusive() {
    const START: u32 = 0x1100;
    let mut pe = Pe::new();
    pe.code(START, &PROLOGUE_NOP).code(START + 4, &POP_RET);
    let data = pe.build();
    let [(owner, claim)] = claims(&data, &[va(START + 4)], None)[..] else {
        unreachable!()
    };
    let Owner::Verified { via } = owner else {
        panic!("{owner:?}")
    };
    assert_eq!(via.flow.start, va(START));
    assert_eq!(claim.owner, exclusive(va(START), Strength::Weak));
    assert_eq!(claim.site, confirmed(1, va(START)));
    assert_eq!(claim.refusal, None);
    // Inside `mov ebp, esp` the site is dropped, with the same flow.
    let [(_, inside)] = claims(&data, &[va(START + 2)], None)[..] else {
        unreachable!()
    };
    assert_eq!(
        inside.site,
        SiteClaim::InsideInstruction {
            start: va(START + 1),
            len: 2,
            by: va(START),
        }
    );
}

/// Operand claims of `sites`, in one session.
fn operands(
    data: &[u8],
    sites: &[OperandSite],
    flow_work: Option<u64>,
) -> Vec<AddressClaim<OperandClaim>> {
    let mut parent = Budget::default();
    let view = PeView::parse(data, &mut parent).unwrap();
    let exports = ExportTable::parse(&view, &mut parent).unwrap();
    let imports = ImportTable::parse(&view, &mut parent).unwrap();
    let classes = ClassIndex::discover(&view, &mut parent).unwrap();
    let index = CodeIndex::build(&view, &exports, &imports, &classes, &mut parent).unwrap();
    let locator = Locator::new(&view, &exports, &imports, &classes, &index, &mut parent).unwrap();
    let mut limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
    if let Some(work) = flow_work {
        limits.flow_work = work;
    }
    let mut budget = CfgBudget::new(&mut parent, limits);
    let mut cache = FlowCache::new();
    locator
        .operand_claims_many(&mut cache, &mut budget, sites)
        .unwrap()
}

/// An operand site lies inside the instruction that reads it. The claim
/// confirms that instruction, its start, length and the field at the site,
/// and only when that field encodes the target of the query. A site where
/// an instruction starts, or whose field encodes another value, stays
/// unverified, and none is ever dropped.
#[test]
fn operand_sites_confirm_the_instruction_and_the_field_that_encodes_the_target() {
    const START: u32 = 0x1100;
    let literal = BASE as u32 + DATA_RVA + 0x10;
    let other = BASE as u32 + DATA_RVA + 0x20;
    let l = literal.to_le_bytes();
    let o = other.to_le_bytes();
    let mut code = vec![0x55, 0x8b, 0xec];
    // mov eax, imm32
    code.extend_from_slice(&[0xb8, l[0], l[1], l[2], l[3]]);
    // push imm32
    code.extend_from_slice(&[0x68, l[0], l[1], l[2], l[3]]);
    // mov eax, [moffs32]
    code.extend_from_slice(&[0xa1, l[0], l[1], l[2], l[3]]);
    // mov dword [disp32], imm32, with the literal as the immediate
    code.extend_from_slice(&[0xc7, 0x05, o[0], o[1], o[2], o[3], l[0], l[1], l[2], l[3]]);
    code.extend_from_slice(&[0x5d, 0xc3]);
    let mut pe = Pe::new();
    pe.code(START, &code);
    let data = pe.build();
    let at = |offset: u32| va(START + offset);
    let site = |offset: u32, target: u32| OperandSite {
        site: at(offset),
        target: Va(u64::from(target)),
    };
    let sites = [
        site(4, literal),
        site(9, literal),
        site(14, literal),
        site(20, other),
        site(24, literal),
        site(4, other),
        site(3, literal),
        site(5, literal),
    ];
    let claims = operands(&data, &sites, None);
    let confirmed = |start: u32, len: u8, field: OperandField| OperandClaim::Confirmed {
        start: at(start),
        len,
        field,
        by: at(0),
        contested_by: None,
    };
    assert_eq!(claims[0].site, confirmed(3, 5, OperandField::Immediate));
    assert_eq!(claims[1].site, confirmed(8, 5, OperandField::Immediate));
    assert_eq!(claims[2].site, confirmed(13, 5, OperandField::Displacement));
    assert_eq!(
        claims[3].site,
        confirmed(18, 10, OperandField::Displacement)
    );
    assert_eq!(claims[4].site, confirmed(18, 10, OperandField::Immediate));
    let not_encoded =
        |at: Coverage| OperandClaim::Unverified(OperandDoubt::NotEncoded { by: va(START), at });
    // The field at the site encodes another value.
    assert_eq!(
        claims[5].site,
        not_encoded(Coverage::Inside {
            start: at(3),
            len: 5
        })
    );
    // An instruction starts at the site.
    assert_eq!(claims[6].site, not_encoded(Coverage::Start { len: 5 }));
    // No field starts at the site.
    assert_eq!(
        claims[7].site,
        not_encoded(Coverage::Inside {
            start: at(3),
            len: 5
        })
    );
    for claim in &claims {
        assert_eq!(claim.owner.reached().map(|(start, _)| start), Some(at(0)));
    }
}

/// A flow stopped by its own quota reads the operand without proving it.
#[test]
fn a_weak_flow_reads_an_operand_without_confirming_it() {
    const START: u32 = 0x1100;
    const BODY: u32 = 0x1800;
    let literal = BASE as u32 + DATA_RVA + 0x10;
    let l = literal.to_le_bytes();
    let mut code = vec![0x55, 0x8b, 0xec, 0xb8, l[0], l[1], l[2], l[3], 0xe9];
    code.extend_from_slice(&(BODY - (START + 13)).to_le_bytes());
    let mut pe = Pe::new();
    pe.code(START, &code)
        .code(BODY, &[0x90; 3000])
        .code(BODY + 3000, &[0xc3]);
    let data = pe.build();
    let target = Va(u64::from(literal));
    let [claim] = operands(
        &data,
        &[OperandSite {
            site: va(START + 4),
            target,
        }],
        Some(3_000),
    )[..] else {
        unreachable!()
    };
    assert!(
        matches!(
            claim.site,
            OperandClaim::Unverified(OperandDoubt::WeakOnly {
                encodes: true,
                at: Coverage::Inside { .. },
                ..
            })
        ),
        "{claim:?}"
    );
}

/// Two weak starts whose complete flows both reach the address. The
/// Locator names the nearest, and the claim does not choose (D14).
#[test]
fn a_competitor_of_the_same_strength_that_covers_the_address_conflicts() {
    const OUTER: u32 = 0x1100;
    const INNER: u32 = 0x1104;
    let mut pe = Pe::new();
    pe.code(OUTER, &PROLOGUE_NOP)
        .code(INNER, &PROLOGUE_NOP)
        .code(INNER + 4, &POP_RET);
    let data = pe.build();
    let [(owner, claim)] = claims(&data, &[va(INNER + 4)], None)[..] else {
        unreachable!()
    };
    assert!(matches!(owner, Owner::Verified { via } if via.flow.start == va(INNER)));
    assert_eq!(
        claim.owner,
        OwnerClaim::Conflict {
            first: va(INNER),
            second: va(OUTER),
            strength: Strength::Weak,
            reached: 2,
        }
    );
    // Both flows agree that an instruction starts there.
    assert_eq!(claim.site, confirmed(1, va(INNER)));
}

/// An export wins over the weak starts that also reach the address, which
/// are weaker and not competitors.
#[test]
fn weaker_candidates_that_cover_the_address_do_not_compete() {
    const WEAK: u32 = 0x1100;
    const EXPORT: u32 = 0x1104;
    let mut pe = Pe::new();
    pe.code(WEAK, &PROLOGUE_NOP)
        .code(EXPORT, &PROLOGUE_NOP)
        .code(EXPORT + 4, &POP_RET)
        .export("@Unit@Owner$qqrv", EXPORT);
    let data = pe.build();
    let [(owner, claim)] = claims(&data, &[va(EXPORT + 4)], None)[..] else {
        unreachable!()
    };
    let Owner::Verified { via } = owner else {
        panic!("{owner:?}")
    };
    assert_eq!(via.flow.start, va(EXPORT));
    assert_eq!(claim.owner, exclusive(va(EXPORT), Strength::Strong));
}

/// The farther weak start jumps to a long body that its flow work does not
/// cover. Its flow stops by `FlowWork` without reaching the address, so it
/// could reach it with more work. The nearer start still reaches it, and
/// the instruction there stays confirmed.
#[test]
fn a_competitor_stopped_by_its_flow_work_keeps_exclusivity_unknown() {
    const FAR: u32 = 0x1100;
    const NEAR: u32 = 0x1108;
    const BODY: u32 = 0x1800;
    let mut pe = Pe::new();
    let mut far = vec![0x55, 0x8b, 0xec, 0xe9];
    far.extend_from_slice(&(BODY - (FAR + 8)).to_le_bytes());
    pe.code(FAR, &far)
        .code(NEAR, &[0x55, 0x8b, 0xec, 0x5d, 0xc3])
        .code(BODY, &[0x90; 3000])
        .code(BODY + 3000, &[0xc3]);
    let data = pe.build();
    let site = va(NEAR + 3);
    let [(owner, claim)] = claims(&data, &[site], Some(40_000))[..] else {
        unreachable!()
    };
    let Owner::Verified { via } = owner else {
        panic!("{owner:?}")
    };
    assert_eq!(via.flow.start, va(NEAR));
    assert_eq!(via.status, FlowStatus::Complete);
    let cause = Unsettled::Quota(CfgResource::FlowWork);
    let gap = Gap::UnsettledCompetitor {
        competitor: va(FAR),
        cause,
    };
    assert_eq!(claim.owner, reached(va(NEAR), Strength::Weak, gap));
    assert_eq!(claim.site, confirmed(1, va(NEAR)));
    // The stopped flow could also start an instruction around it, so a
    // site inside an instruction is kept.
    let [(_, inside)] = claims(&data, &[va(NEAR + 2)], Some(40_000))[..] else {
        unreachable!()
    };
    assert_eq!(
        inside.site,
        SiteClaim::Unverified(SiteDoubt::ProbablyInside {
            by: va(NEAR),
            within: Coverage::Inside {
                start: va(NEAR + 1),
                len: 2,
            },
            gap,
        })
    );
    // With the default flow work both flows complete, and the far one
    // does not reach the address.
    let [(_, claim)] = claims(&data, &[site], None)[..] else {
        unreachable!()
    };
    assert!(claim.owner.is_exclusive(), "{claim:?}");
}

/// A weak start whose `jmp [eax*4+table]` reads a table in the data
/// section that does not resolve, and a weak start after it that returns.
/// The flow of the first is partial by the unresolved target, and the jump
/// could lead into the body of the second, so the owner is not exclusive.
#[test]
fn a_competitor_with_an_unresolved_jump_keeps_exclusivity_unknown() {
    let mut pe = Pe::new();
    let mut first = vec![0x55, 0x8b, 0xec, 0xff, 0x24, 0x85];
    first.extend_from_slice(&(va(DATA_RVA + 0x40).0 as u32).to_le_bytes());
    pe.code(0x1100, &first)
        .code(0x1110, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    let data = pe.build();
    let [(owner, claim)] = claims(&data, &[va(0x1113)], None)[..] else {
        unreachable!()
    };
    let Owner::Verified { via } = owner else {
        panic!("{owner:?}")
    };
    assert_eq!(via.flow.start, va(0x1110));
    let OwnerClaim::Reached {
        start,
        gap:
            Gap::UnsettledCompetitor {
                competitor,
                cause: Unsettled::OpenPath { edge: Some(edge) },
            },
        ..
    } = claim.owner
    else {
        panic!("{claim:?}")
    };
    assert_eq!((start, competitor), (va(0x1110), va(0x1100)));
    assert!(bpl_xref::claim::opens(edge), "{edge:?}");
    assert_eq!(claim.site, confirmed(1, va(0x1110)));
}

/// A complete competitor whose `ud2` ends a path is not exhaustive, since
/// the successor of the trap is not modeled. The reading of another start
/// inside an instruction there is kept and the owner stays reached.
#[test]
fn a_competitor_with_a_trap_is_not_exhaustive_and_excludes_nothing() {
    const JUMPER: u32 = 0x1100;
    const TRAPPED: u32 = 0x1200;
    let mut pe = Pe::new();
    // `jmp` into the second byte of the `ud2` of the other start, which
    // reads `or ebp, ecx; ret` from there.
    let mut jumper = vec![0x55, 0x8b, 0xec, 0xe9];
    jumper.extend_from_slice(&(TRAPPED + 4 - (JUMPER + 8)).to_le_bytes());
    pe.code(JUMPER, &jumper).code(
        TRAPPED,
        &[0x55, 0x8b, 0xec, 0x0f, 0x0b, 0xe9, 0xc3, 0x90, 0x90, 0x90],
    );
    let data = pe.build();
    let site = va(TRAPPED + 5);
    let mut parent = Budget::default();
    let view = PeView::parse(&data, &mut parent).unwrap();
    let exports = ExportTable::parse(&view, &mut parent).unwrap();
    let imports = ImportTable::parse(&view, &mut parent).unwrap();
    let classes = ClassIndex::discover(&view, &mut parent).unwrap();
    let index = CodeIndex::build(&view, &exports, &imports, &classes, &mut parent).unwrap();
    let mut budget = CfgBudget::new(
        &mut parent,
        CfgLimits::for_budget(&Budget::default(), TEXT_RAW as u64),
    );
    let mut cache = FlowCache::new();
    let trapped = cache
        .get(
            &view,
            &index,
            &imports,
            va(TRAPPED),
            FlowOptions::LOCATE,
            &mut budget,
        )
        .unwrap();
    assert_eq!(trapped.status, FlowStatus::Complete);
    assert_eq!(trapped.metrics.traps, 1);
    assert!(!trapped.exhaustive());
    let [(owner, claim)] = claims(&data, &[site], None)[..] else {
        unreachable!()
    };
    assert!(
        matches!(owner, Owner::Verified { via } if via.flow.start == va(JUMPER)),
        "{owner:?}"
    );
    let gap = Gap::NotExhaustive {
        competitor: va(TRAPPED),
    };
    assert_eq!(claim.owner, reached(va(JUMPER), Strength::Weak, gap));
    assert_eq!(
        claim.site,
        SiteClaim::Unverified(SiteDoubt::ProbablyInside {
            by: va(JUMPER),
            within: Coverage::Inside {
                start: va(TRAPPED + 4),
                len: 2,
            },
            gap,
        })
    );
    assert!(!claim.site.is_omitted() && !claim.owner.is_exclusive());
}

/// An unresolved call returns to the next instruction, so a competitor
/// whose only unresolved reference is `call eax` is settled, and the owner
/// after it is exclusive.
#[test]
fn a_competitor_with_an_unresolved_call_is_settled() {
    let mut pe = Pe::new();
    pe.code(0x1100, &[0x55, 0x8b, 0xec, 0xff, 0xd0, 0x5d, 0xc3])
        .code(0x1110, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    let data = pe.build();
    let [(owner, claim)] = claims(&data, &[va(0x1113)], None)[..] else {
        unreachable!()
    };
    let Owner::Verified { via } = owner else {
        panic!("{owner:?}")
    };
    assert_eq!(claim.owner, exclusive(via.flow.start, Strength::Weak));
    assert_eq!(claim.site, confirmed(1, via.flow.start));
}

/// A weak start whose flow reaches the address and also runs into an
/// invalid instruction is not reliable, so the Locator verifies the nearer
/// start alone. Its flow still reaches the address, so the owner claim
/// names it as a conflict in which one of the two reaches it exactly.
#[test]
fn a_broken_competitor_that_covers_the_address_conflicts() {
    let mut pe = Pe::new();
    // `je` to invalid bytes, then `jmp` into the body of the second start.
    pe.code(
        0x1100,
        &[0x55, 0x8b, 0xec, 0x74, 0x02, 0xeb, 0x0c, 0x0f, 0x04],
    )
    .code(0x1110, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    let data = pe.build();
    let [(owner, claim)] = claims(&data, &[va(0x1113)], None)[..] else {
        unreachable!()
    };
    let Owner::Verified { via } = owner else {
        panic!("{owner:?}")
    };
    assert_eq!(via.flow.start, va(0x1110));
    assert_eq!(
        claim.owner,
        OwnerClaim::Conflict {
            first: va(0x1110),
            second: va(0x1100),
            strength: Strength::Weak,
            reached: 1,
        }
    );
    // Both flows start an instruction there, so the weak one does not
    // contest it.
    assert_eq!(claim.site, confirmed(1, va(0x1110)));
}

/// Weak starts every 0x10 bytes from 0x1100 to 0x1140, and a tail
/// `pop ebp; ret` at 0x1150. The first start jumps to the tail, the ones in
/// `middle` return at once and the last one runs `nop` into the tail.
fn chain_image(middle: &[u32]) -> Vec<u8> {
    const TAIL: u32 = 0x1150;
    let mut pe = Pe::new();
    let mut first = vec![0x55, 0x8b, 0xec, 0xe9];
    first.extend_from_slice(&(TAIL - 0x1108).to_le_bytes());
    pe.code(0x1100, &first);
    for &rva in middle {
        pe.code(rva, &[0x55, 0x8b, 0xec, 0xc3]);
    }
    let mut last = vec![0x55, 0x8b, 0xec];
    last.extend_from_slice(&[0x90; 13]);
    pe.code(0x1140, &last).code(TAIL, &POP_RET);
    pe.build()
}

/// With three starts in the middle, the window of four leaves the first
/// start out, and its complete flow reaches the tail too. The farthest
/// examined start returns before the tail, which proves nothing about the
/// start beyond it, so the owner is reached but not exclusive, and the
/// instruction is still confirmed.
#[test]
fn a_start_left_out_of_the_window_keeps_exclusivity_unknown() {
    let data = chain_image(&[0x1110, 0x1120, 0x1130]);
    let [(owner, claim)] = claims(&data, &[va(0x1150)], None)[..] else {
        unreachable!()
    };
    let Owner::Verified { via } = owner else {
        panic!("{owner:?}")
    };
    assert_eq!(via.flow.start, va(0x1140));
    let gap = Gap::Window {
        farthest: va(0x1110),
    };
    assert_eq!(claim.owner, reached(va(0x1140), Strength::Weak, gap));
    assert_eq!(claim.site, confirmed(1, va(0x1140)));
    assert_eq!(
        claim
            .owner
            .exclusion_request(va(0x1150))
            .map(|request| request.floor),
        Some(Some(Strength::Weak))
    );
    // With the first start inside the window, its flow is examined and
    // competes.
    let data = chain_image(&[0x1120, 0x1130]);
    let [(_, claim)] = claims(&data, &[va(0x1150)], None)[..] else {
        unreachable!()
    };
    assert_eq!(
        claim.owner,
        OwnerClaim::Conflict {
            first: va(0x1140),
            second: va(0x1100),
            strength: Strength::Weak,
            reached: 2,
        }
    );
    assert_eq!(claim.site, confirmed(1, va(0x1140)));
}

#[test]
fn quotas_and_places_keep_their_own_states() {
    const START: u32 = 0x1100;
    let mut pe = Pe::new();
    pe.code(START, &PROLOGUE_NOP).code(START + 4, &POP_RET);
    let data = pe.build();
    let data_va = va(DATA_RVA);
    let [(_, claim)] = claims(&data, &[data_va], None)[..] else {
        unreachable!()
    };
    assert!(matches!(claim.owner, OwnerClaim::NotCode(_)), "{claim:?}");
    assert!(matches!(claim.site, SiteClaim::NotCode(_)), "{claim:?}");
    // A flow work below the first instruction stops every flow by a quota
    // of its own, which is not exhaustion of the session, and no flow
    // answers.
    let [(owner, claim)] = claims(&data, &[va(START + 4)], Some(1))[..] else {
        unreachable!()
    };
    assert!(matches!(owner, Owner::NotRecovered { .. }), "{owner:?}");
    assert_eq!(
        claim.owner,
        OwnerClaim::NotRecovered {
            nearest: Some(va(START)),
            limit: Some(Exhaustion::Cfg(CfgResource::FlowWork)),
            examined: 1,
            stop: Stop::Span,
        }
    );
    assert_eq!(
        claim.site,
        SiteClaim::Unverified(SiteDoubt::NoCoverage {
            examined: 1,
            stop: Stop::Span,
        })
    );
    // A session quota is exhaustion, never another answer.
    let [(owner, claim)] = claims_with(&data, &[va(START + 4)], |limits| {
        limits.session_work = 1;
        limits.flow_work = 1;
    })[..] else {
        unreachable!()
    };
    let Owner::Budget(exhaustion) = owner else {
        panic!("{owner:?}")
    };
    assert!(matches!(
        exhaustion,
        Exhaustion::Cfg(CfgResource::SessionWork)
    ));
    assert_eq!(claim, AddressClaim::not_analyzed(exhaustion));
}

#[test]
fn a_locator_from_kept_tables_answers_the_same_without_work() {
    const START: u32 = 0x1100;
    let mut pe = Pe::new();
    pe.code(START, &PROLOGUE_NOP)
        .code(START + 4, &POP_RET)
        .export("@Unit@Owner$qqrv", START)
        .export("@Unit@Next$qqrv", START + 0x10);
    let data = pe.build();
    let mut parent = Budget::default();
    let view = PeView::parse(&data, &mut parent).unwrap();
    let exports = ExportTable::parse(&view, &mut parent).unwrap();
    let imports = ImportTable::parse(&view, &mut parent).unwrap();
    let classes = ClassIndex::discover(&view, &mut parent).unwrap();
    let index = CodeIndex::build(&view, &exports, &imports, &classes, &mut parent).unwrap();
    let before = parent.used();
    let owned = Locator::new(&view, &exports, &imports, &classes, &index, &mut parent).unwrap();
    let after_new = parent.used();
    let tables =
        LocatorTables::build(&view, &exports, &imports, &classes, &index, &mut parent).unwrap();
    let after_tables = parent.used();
    // The tables cost what `new` costs, and a locator from them nothing.
    assert_eq!(
        after_new.work - before.work,
        after_tables.work - after_new.work
    );
    assert_eq!(
        after_new.memory_bytes - before.memory_bytes,
        after_tables.memory_bytes - after_new.memory_bytes
    );
    let borrowed = Locator::from_tables(&view, &imports, &classes, &index, &tables).unwrap();
    assert_eq!(parent.used(), after_tables);
    for rva in [START, START + 4, START + 0x10, DATA_RVA] {
        let at = va(rva);
        assert_eq!(owned.place(at), borrowed.place(at));
        assert_eq!(owned.exports_around(at), borrowed.exports_around(at));
    }
    // Tables of another image are refused.
    let mut other = Pe::new();
    other.code(START, &POP_RET);
    let other = other.build();
    let mut scratch = Budget::default();
    let other_view = PeView::parse(&other, &mut scratch).unwrap();
    let other_exports = ExportTable::parse(&other_view, &mut scratch).unwrap();
    let other_imports = ImportTable::parse(&other_view, &mut scratch).unwrap();
    let other_classes = ClassIndex::discover(&other_view, &mut scratch).unwrap();
    let other_index = CodeIndex::build(
        &other_view,
        &other_exports,
        &other_imports,
        &other_classes,
        &mut scratch,
    )
    .unwrap();
    assert!(
        Locator::from_tables(
            &other_view,
            &other_imports,
            &other_classes,
            &other_index,
            &tables
        )
        .is_err()
    );
}

/// Generated straight-line and branching code with prologues, for property
/// checks, and the offsets of the prologues after a `ret`.
fn generated(state: &mut u64) -> (Vec<u8>, Vec<u32>) {
    let mut next = || {
        *state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (*state >> 33) as u32
    };
    let mut text = Vec::new();
    let mut prologues = Vec::new();
    while text.len() < 0x180 {
        match next() % 13 {
            0 => text.push(0x90),
            1 => text.extend_from_slice(&[0x8b, 0xc3]),
            2 => text.extend_from_slice(&[0xb8, next() as u8, next() as u8, 0, 0]),
            3 => text.extend_from_slice(&[0x74, (next() % 24) as u8]),
            4 => text.extend_from_slice(&[0x0f, 0x85, (next() % 64) as u8, 0, 0, 0]),
            5 => text.extend_from_slice(&[0xe8, (next() % 32) as u8, 0, 0, 0]),
            6 => text.extend_from_slice(&[0xc3, 0x90, 0x90, 0x90]),
            7 => {
                while text.len() % 4 != 3 {
                    text.push(0x90);
                }
                text.push(0xc3);
                prologues.push(text.len() as u32);
                text.extend_from_slice(&[0x55, 0x8b, 0xec]);
            }
            8 => text.extend_from_slice(&[0x66, 0x89, 0x45, next() as u8]),
            // `jmp eax`, a path that no flow can follow.
            9 if next() % 4 == 0 => text.extend_from_slice(&[0xff, 0xe0]),
            // `call eax`, which returns.
            10 => text.extend_from_slice(&[0xff, 0xd0]),
            // `ud2`, a trap whose successor no flow models.
            11 if next() % 2 == 0 => text.extend_from_slice(&[0x0f, 0x0b]),
            _ => text.push(0x50 + (next() % 8) as u8),
        }
    }
    text.push(0xc3);
    (text, prologues)
}

/// Whether the flow of `start` holds `address`, in a block or in table data.
fn flow_holds(
    cache: &mut FlowCache,
    budget: &mut CfgBudget<'_>,
    parts: (&PeView<'_>, &CodeIndex<'_>, &ImportTable<'_>),
    start: Va,
    address: Va,
) -> bool {
    let (view, index, imports) = parts;
    let flow = cache
        .get(view, index, imports, start, FlowOptions::LOCATE, budget)
        .unwrap();
    let rva = view.va_to_rva(address).unwrap();
    flow.block_at(rva).is_some()
        || flow
            .data_ranges
            .iter()
            .any(|range| rva.0.wrapping_sub(range.start_rva) < range.len)
}

/// Whether the flow of `start` shows that it reaches nothing it does not
/// hold, exhaustive or with a start that decodes nothing.
fn flow_excludes(
    cache: &mut FlowCache,
    budget: &mut CfgBudget<'_>,
    parts: (&PeView<'_>, &CodeIndex<'_>, &ImportTable<'_>),
    start: Va,
) -> bool {
    let (view, index, imports) = parts;
    let flow = cache
        .get(view, index, imports, start, FlowOptions::LOCATE, budget)
        .unwrap();
    flow.exhaustive() || flow.status == FlowStatus::Failed(FlowFailure::InvalidStart)
}

/// Whether the flow of `start` decodes an instruction that starts at
/// `address`.
fn flow_starts(
    cache: &mut FlowCache,
    budget: &mut CfgBudget<'_>,
    parts: (&PeView<'_>, &CodeIndex<'_>, &ImportTable<'_>),
    start: Va,
    address: Va,
) -> bool {
    let (view, index, imports) = parts;
    let flow = cache
        .get(view, index, imports, start, FlowOptions::LOCATE, budget)
        .unwrap();
    let rva = view.va_to_rva(address).unwrap();
    let Some(block) = flow.block_at(rva).copied() else {
        return false;
    };
    let flow = cache
        .get(view, index, imports, start, FlowOptions::LOCATE, budget)
        .unwrap();
    matches!(
        budget
            .instruction_in_block(view, flow, &block, address, RedecodeKind::Boundary)
            .unwrap(),
        InstructionAt::Start { .. }
    )
}

/// Claims of a batch equal the claims of single queries in any order. Every
/// exact or reached owner, confirmed site and dropped site has a complete,
/// exact flow that holds the address. Against every start of the section
/// within the span, not only the window of the Locator, no other start at
/// least as strong as an exclusive owner holds its address, no start of any
/// strength starts an instruction at a dropped site, and neither has more
/// starts before it than the window examines. Some images export a part of
/// their prologues and some run with a flow work that stops the longer
/// flows, so conflicts, unsettled competitors and the window all occur.
#[test]
fn claims_are_order_independent_and_facts_rest_on_flows_that_hold_the_address() {
    let mut state = 0xc1a1_5eedu64;
    let (mut exclusive, mut reached, mut confirmed, mut omitted) = (0, 0, 0, 0);
    let (mut conflicts, mut unsettled, mut windows, mut unmodeled) = (0, 0, 0, 0);
    let span = u64::from(FlowOptions::LOCATE.max_span);
    for image in 0..90 {
        let (text, prologues) = generated(&mut state);
        let mut pe = Pe::new();
        pe.code(TEXT_RVA + 0x100, &text);
        if image % 3 != 0 {
            for (number, &offset) in prologues.iter().enumerate().step_by(2) {
                pe.export(&format!("@Unit@F{number}$qqrv"), TEXT_RVA + 0x100 + offset);
            }
        }
        let data = pe.build();
        let mut parent = Budget::default();
        let view = PeView::parse(&data, &mut parent).unwrap();
        let exports = ExportTable::parse(&view, &mut parent).unwrap();
        let imports = ImportTable::parse(&view, &mut parent).unwrap();
        let classes = ClassIndex::discover(&view, &mut parent).unwrap();
        let index = CodeIndex::build(&view, &exports, &imports, &classes, &mut parent).unwrap();
        let locator =
            Locator::new(&view, &exports, &imports, &classes, &index, &mut parent).unwrap();
        let vas: Vec<Va> = (0..text.len() as u32)
            .map(|offset| va(TEXT_RVA + 0x100 + offset))
            .collect();
        let mut limits = CfgLimits::for_budget(&Budget::default(), TEXT_RAW as u64);
        if image % 5 == 4 {
            limits.flow_work = 3_000;
        }
        let batch = |vas: &[Va]| {
            let mut parent = Budget::default();
            let mut budget = CfgBudget::new(&mut parent, limits);
            let mut cache = FlowCache::new();
            locator.claims_many(&mut cache, &mut budget, vas).unwrap()
        };
        let claims = batch(&vas);
        let reversed: Vec<Va> = vas.iter().rev().copied().collect();
        let mut back = batch(&reversed);
        back.reverse();
        assert_eq!(claims, back);
        for (at, &address) in vas.iter().enumerate().step_by(7) {
            assert_eq!(batch(&[address]), vec![claims[at]]);
        }
        let mut parent = Budget::default();
        let mut budget = CfgBudget::new(&mut parent, limits);
        let mut cache = FlowCache::new();
        let parts = (&view, &index, &imports);
        // The starts within the span before an address, all in the one
        // section.
        let before = |address: Va| {
            index
                .starts()
                .iter()
                .filter(move |start| start.va <= address && address.0 - start.va.0 < span)
        };
        let mut holds =
            |start: Va, address: Va| flow_holds(&mut cache, &mut budget, parts, start, address);
        // Flows of every start with the full flow work, for the checks
        // against the whole span.
        let mut wide_parent = Budget::default();
        let mut wide = CfgBudget::new(
            &mut wide_parent,
            CfgLimits::for_budget(&Budget::default(), TEXT_RAW as u64),
        );
        let mut fresh = FlowCache::new();
        for (at, &address) in vas.iter().enumerate() {
            let claim = claims[at];
            assert_eq!(claim.refusal, None);
            if let Some((start, link)) = claim.owner.reached() {
                assert_eq!(link, Link::Flow);
                assert!(holds(start, address));
            }
            match claim.owner {
                OwnerClaim::Exclusive {
                    start, strength, ..
                } => {
                    exclusive += 1;
                    assert!(before(address).count() <= MAX_CANDIDATES);
                    let rivals: Vec<Va> = before(address)
                        .filter(|rival| {
                            rival.va != start && Strength::of(rival.evidence) >= strength
                        })
                        .map(|rival| rival.va)
                        .collect();
                    for rival in rivals {
                        assert!(
                            !flow_holds(&mut fresh, &mut wide, parts, rival, address),
                            "{rival:?} also holds {address:?}"
                        );
                        assert!(
                            flow_excludes(&mut fresh, &mut wide, parts, rival),
                            "{rival:?} is not exhaustive for exclusive {address:?}"
                        );
                    }
                }
                OwnerClaim::Reached { gap, .. } => {
                    reached += 1;
                    match gap {
                        Gap::UnsettledCompetitor { .. } => unsettled += 1,
                        Gap::Window { .. } => windows += 1,
                        Gap::NotExhaustive { .. } => unmodeled += 1,
                        _ => {}
                    }
                }
                OwnerClaim::Conflict { .. } => conflicts += 1,
                OwnerClaim::Probable { .. } | OwnerClaim::NotRecovered { .. } => {}
                other => panic!("{other:?}"),
            }
            match claim.site {
                SiteClaim::Confirmed { by, proof, .. } => {
                    confirmed += 1;
                    assert_eq!(proof, SiteProof::Flow);
                    assert!(holds(by, address));
                }
                SiteClaim::InsideInstruction { by, .. } | SiteClaim::InsideData { by, .. } => {
                    omitted += 1;
                    assert!(holds(by, address));
                    assert!(before(address).count() <= MAX_CANDIDATES);
                    let starts: Vec<Va> = before(address).map(|start| start.va).collect();
                    for start in starts {
                        assert!(
                            !flow_starts(&mut fresh, &mut wide, parts, start, address),
                            "{start:?} starts an instruction at dropped {address:?}"
                        );
                        assert!(
                            flow_holds(&mut fresh, &mut wide, parts, start, address)
                                || flow_excludes(&mut fresh, &mut wide, parts, start),
                            "{start:?} could reach dropped {address:?}"
                        );
                    }
                }
                SiteClaim::Unverified(_) => {}
                other => panic!("{other:?}"),
            }
        }
    }
    assert!(exclusive > 500 && reached > 100, "{exclusive} {reached}");
    assert!(confirmed > 500 && omitted > 500, "{confirmed} {omitted}");
    assert!(
        conflicts > 50 && unsettled > 50 && windows > 50,
        "{conflicts} {unsettled} {windows}"
    );
    assert!(unmodeled > 20, "{unmodeled}");
}

#[test]
fn flow_doubt_reads_a_whole_flow_by_the_rule_of_the_claims() {
    use bpl_xref::claim::{FlowDoubt, Weakness, flow_doubt};

    let mut pe = Pe::new();
    // push ebp; mov ebp, esp; 64 x nop; pop ebp; ret
    let mut exact = vec![0x55, 0x8b, 0xec];
    exact.extend([0x90; 64]);
    exact.extend([0x5d, 0xc3]);
    pe.code(0x1100, &exact);
    // push ebp; mov ebp, esp; jmp eax
    pe.code(0x1200, &[0x55, 0x8b, 0xec, 0xff, 0xe0]);
    let data = pe.build();
    let doubt = |rva: u32, adjust: &dyn Fn(&mut CfgLimits)| {
        let mut parent = Budget::default();
        let view = PeView::parse(&data, &mut parent).unwrap();
        let exports = ExportTable::parse(&view, &mut parent).unwrap();
        let imports = ImportTable::parse(&view, &mut parent).unwrap();
        let classes = ClassIndex::discover(&view, &mut parent).unwrap();
        let index = CodeIndex::build(&view, &exports, &imports, &classes, &mut parent).unwrap();
        let mut limits = CfgLimits::for_budget(&parent, TEXT_RAW as u64);
        adjust(&mut limits);
        let mut budget = CfgBudget::new(&mut parent, limits);
        let mut cache = FlowCache::new();
        let flow = cache
            .get(
                &view,
                &index,
                &imports,
                va(rva),
                FlowOptions::LOCATE,
                &mut budget,
            )
            .unwrap();
        flow_doubt(flow)
    };
    assert_eq!(doubt(0x1100, &|_| {}), None);
    assert!(matches!(
        doubt(0x1200, &|_| {}),
        Some(FlowDoubt::Weak(Weakness::OpenPath { .. }))
    ));
    // A quota of the flow itself makes it weak, a shared one leaves it to
    // the budget.
    assert!(matches!(
        doubt(0x1100, &|limits| limits.flow_work = 100),
        Some(FlowDoubt::Weak(Weakness::Partial { .. }))
    ));
    assert!(matches!(
        doubt(0x1100, &|limits| limits.session_work = 100),
        Some(FlowDoubt::Budget(_))
    ));
}

/// A call from `0x1200` to the prologue at `target`, which the constants in
/// `before` run into.
fn after_constants(before: &[u8], target: u32) -> Pe {
    let mut pe = Pe::new();
    pe.code(0x1100, &PROLOGUE_NOP)
        .code(0x1104, &POP_RET)
        .code(target - before.len() as u32, before)
        .code(target, &PROLOGUE_NOP)
        .code(target + 4, &POP_RET);
    let rel = target.wrapping_sub(0x1205);
    pe.code(0x1200, &[0xe8]).code(0x1201, &rel.to_le_bytes());
    pe.code(0x1205, &POP_RET);
    pe
}

/// What an image gives to the index at `va`.
fn start_at(data: &[u8], va: Va) -> Option<FunctionStart> {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let exports = ExportTable::parse(&view, &mut budget).unwrap();
    let imports = ImportTable::parse(&view, &mut budget).unwrap();
    let classes = ClassIndex::discover(&view, &mut budget).unwrap();
    let index = CodeIndex::build(&view, &exports, &imports, &classes, &mut budget).unwrap();
    index.start(va).copied()
}

/// The constants of a function sit after its `ret`, and the next one starts
/// where they end. Neither a `ShortString`, a GUID nor a real number ends as
/// a function does.
#[test]
fn a_function_after_constants_is_found_by_its_caller() {
    const NEXT: u32 = 0x1120;
    let constants: [(&str, &[u8]); 4] = [
        ("ShortString", b"\x0aABCDEFGHIJ"),
        (
            "GUID",
            &[
                0x4b, 0x1e, 0x2f, 0x6a, 0x10, 0x32, 0x54, 0x76, 0x98, 0xba, 0xdc, 0xfe, 0x21, 0x9b,
                0x71, 0x4a,
            ],
        ),
        ("Double", &[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xf8, 0x3f]),
        ("Single", &[0x00, 0x00, 0xc0, 0x3f]),
    ];
    for (name, before) in constants {
        let data = after_constants(before, NEXT).build();
        let start = start_at(&data, va(NEXT)).unwrap_or_else(|| panic!("{name}"));
        assert!(start.needs_its_caller(), "{name}");
        assert!(!start.boundary, "{name}");
        assert_eq!(
            start.evidence.bits(),
            StartEvidence::DIRECT_CALL
                | StartEvidence::PROLOGUE
                | StartEvidence::BRANCH_WITHOUT_BOUNDARY,
            "{name}"
        );
        let [(owner, claim)] = claims(&data, &[va(NEXT + 4)], None)[..] else {
            unreachable!()
        };
        assert!(
            matches!(owner, Owner::Verified { via } if via.flow.start == va(NEXT)),
            "{name}: {owner:?}"
        );
        assert_eq!(claim.owner, exclusive(va(NEXT), Strength::Caller), "{name}");
        assert_eq!(claim.site, confirmed(1, va(NEXT)), "{name}");
    }
}

/// The bytes after the function are held by no start, so the one that needs
/// its caller adds nothing to what the others say of them.
#[test]
fn a_start_that_needs_its_caller_speaks_only_for_what_it_holds() {
    let constants = b"\x0aABCDEFGHIJ";
    let data = after_constants(constants, 0x1120).build();
    let mut without = Pe::new();
    without
        .code(0x1100, &PROLOGUE_NOP)
        .code(0x1104, &POP_RET)
        .code(0x1115, constants)
        .code(0x1120, &PROLOGUE_NOP)
        .code(0x1124, &POP_RET);
    let without = without.build();
    assert_eq!(start_at(&without, va(0x1120)), None);
    for address in [0x1126, 0x1129, 0x1180] {
        let kind = |data: &[u8]| {
            let [(owner, claim)] = claims(data, &[va(address)], None)[..] else {
                unreachable!()
            };
            (std::mem::discriminant(&owner), claim)
        };
        assert_eq!(kind(&data), kind(&without), "{address:#x}");
    }
}

/// The call alone and the prologue alone add no start, and neither does a
/// call to a prologue out of alignment.
#[test]
fn only_an_aligned_prologue_that_is_called_needs_no_boundary() {
    let before = b"\x0aABCDEFGHIJ";
    let data = after_constants(before, 0x1120).build();
    assert!(start_at(&data, va(0x1120)).is_some());
    let mut uncalled = Pe::new();
    uncalled.code(0x1115, before).code(0x1120, &PROLOGUE_NOP);
    assert_eq!(start_at(&uncalled.build(), va(0x1120)), None);
    let unaligned = after_constants(before, 0x1121).build();
    assert_eq!(start_at(&unaligned, va(0x1121)), None);
}

/// The call gives nothing to a start that an export names, and a call does not
/// make code of what the name of the address says is data.
#[test]
fn a_call_without_a_boundary_changes_nothing_that_a_name_says() {
    const NEXT: u32 = 0x1120;
    let constants = b"\x0aABCDEFGHIJ";
    let mut named = after_constants(constants, NEXT);
    named.export("@Unit@Run$qqrv", NEXT);
    let start = start_at(&named.build(), va(NEXT)).unwrap();
    assert_eq!(start.evidence.bits(), StartEvidence::EXPORT);
    assert!(!start.needs_its_caller());

    let mut data = after_constants(constants, NEXT);
    data.export("@Unit@_SName", NEXT);
    let data = data.build();
    assert!(start_at(&data, va(NEXT)).unwrap().needs_its_caller());
    let [(_, claim)] = claims(&data, &[va(NEXT)], None)[..] else {
        unreachable!()
    };
    assert!(
        matches!(claim.owner, OwnerClaim::NotCode(Place::KnownData { .. })),
        "{:?}",
        claim.owner
    );
}

/// An unexported function with four immediates that read as prologues, and an
/// `opcode` inside another immediate for each, which names it as the target of
/// a call (`e8`), of a near jump (`e9`), of a short one (`eb`) or of nothing.
fn planted(opcode: u8) -> Vec<u8> {
    let mut pe = Pe::new();
    pe.code(0x1100, &PROLOGUE_NOP)
        .code(0x1104, &[0x90, 0x90, 0x90]);
    for (index, at) in [0x1107u32, 0x110f, 0x1117, 0x111f].into_iter().enumerate() {
        // `mov eax, 0x90ec8b55`, then three `nop`s up to the next one.
        pe.code(at, &[0xb8, 0x55, 0x8b, 0xec, 0x90, 0x90, 0x90, 0x90]);
        let target = at + 1;
        // A short jump reaches only near it.
        if opcode == 0xeb {
            let caller = 0x1140 + 0x10 * index as u32;
            let rel = target.wrapping_sub(caller + 3) as u8;
            pe.code(caller, &[0xb8, opcode, rel, 0x90, 0x90, 0xc3]);
            continue;
        }
        let caller = 0x1300 + 0x10 * index as u32;
        // `mov eax, imm32` over the opcode, `inc eax` over the last byte of
        // the displacement, and `ret`.
        let rel = target.wrapping_sub(caller + 6).to_le_bytes();
        pe.code(
            caller,
            &[0xb8, opcode, rel[0], rel[1], rel[2], rel[3], 0xc0, 0xc3],
        );
    }
    pe.code(0x1127, &POP_RET);
    pe.build()
}

#[test]
fn a_start_that_needs_its_caller_never_competes_with_one_that_holds_the_address() {
    for opcode in [0xe8, 0xe9, 0xeb] {
        planted_starts_change_nothing(opcode);
    }
}

fn planted_starts_change_nothing(opcode: u8) {
    let with = planted(opcode);
    let without = planted(0x11);
    for target in [0x1108, 0x1110, 0x1118, 0x1120] {
        assert!(start_at(&with, va(target)).unwrap().needs_its_caller());
        assert_eq!(start_at(&without, va(target)), None);
    }
    // Every address of the function, the planted ones included. The owners
    // name the image of their flow, so only their starts compare.
    let owners = |answers: Vec<(Owner, AddressClaim)>| -> Vec<(Option<Va>, AddressClaim)> {
        answers
            .into_iter()
            .map(|(owner, claim)| match owner {
                Owner::Verified { via } => (Some(via.flow.start), claim),
                _ => (None, claim),
            })
            .collect()
    };
    let addresses: Vec<Va> = (0x1100..0x112c).map(va).collect();
    let with_claims = owners(claims(&with, &addresses, None));
    assert_eq!(with_claims, owners(claims(&without, &addresses, None)));
    for (&address, expected) in addresses.iter().zip(&with_claims) {
        assert_eq!(owners(claims(&with, &[address], None))[0], *expected);
    }
    let (owner, claim) = with_claims[0x28];
    assert_eq!(owner, Some(va(0x1100)));
    assert_eq!(claim.owner, exclusive(va(0x1100), Strength::Weak));
}

/// An address that no other start holds is asked of the start that needs its
/// caller too, and what that flow says keeps its doubts. Here the call leads
/// to bytes that end in no instruction.
#[test]
fn a_call_into_data_that_does_not_decode_confirms_nothing() {
    let mut pe = Pe::new();
    pe.code(0x1100, &PROLOGUE_NOP).code(0x1104, &POP_RET);
    pe.code(0x1115, b"\x0aABCDEFGHIJ")
        .code(0x1120, &[0x55, 0x8b, 0xec, 0xff, 0xff, 0xff, 0xff]);
    pe.code(0x1200, &[0xe8])
        .code(0x1201, &0x1120u32.wrapping_sub(0x1205).to_le_bytes())
        .code(0x1205, &POP_RET);
    let data = pe.build();
    assert!(start_at(&data, va(0x1120)).unwrap().needs_its_caller());
    let [(owner, claim)] = claims(&data, &[va(0x1121)], None)[..] else {
        unreachable!()
    };
    assert!(!matches!(owner, Owner::Verified { .. }), "{owner:?}");
    assert!(
        matches!(
            claim.owner,
            OwnerClaim::Probable {
                start,
                strength: Strength::Caller,
                ..
            } if start == va(0x1120)
        ),
        "{:?}",
        claim.owner
    );
    assert!(!claim.site.is_confirmed(), "{:?}", claim.site);
}

/// Neither of two called starts that hold an address is passed over for the
/// other, so the first answer stands.
#[test]
fn two_starts_that_need_their_caller_and_hold_an_address_leave_the_first_answer() {
    // Both readings end in `pop ebp; ret`, or in `jmp eax`, which leaves
    // both flows partial.
    for end in [[0x5du8, 0xc3], [0xff, 0xe0]] {
        let mut pe = Pe::new();
        pe.code(0x1115, b"\x0aABCDEFGHIJ");
        // `push ebp; mov ebp, esp; inc eax` twice, then the end.
        pe.code(0x1120, &[0x55, 0x8b, 0xec, 0x40, 0x55, 0x8b, 0xec, 0x40]);
        pe.code(0x1128, &end);
        for (caller, target) in [(0x1200u32, 0x1120u32), (0x1210, 0x1124)] {
            let rel = target.wrapping_sub(caller + 5);
            pe.code(caller, &[0xe8])
                .code(caller + 1, &rel.to_le_bytes())
                .code(caller + 5, &POP_RET);
        }
        let data = pe.build();
        let [(_, claim)] = claims(&data, &[va(0x1128)], None)[..] else {
            unreachable!()
        };
        assert!(
            matches!(claim.owner, OwnerClaim::NotRecovered { .. }),
            "{claim:?}"
        );
    }
}

/// An interface stub leads to its method with `jmp`, and the method may follow
/// the constants of another function.
#[test]
fn a_function_after_constants_is_found_by_a_jump_to_it() {
    const NEXT: u32 = 0x1120;
    // add dword ptr [esp+4], -8, then jmp rel32; and jmp rel8.
    let near = NEXT.wrapping_sub(0x120a).to_le_bytes();
    let stub = [
        0x83, 0x44, 0x24, 0x04, 0xf8, 0xe9, near[0], near[1], near[2], near[3],
    ];
    let short = [0xeb, NEXT.wrapping_sub(0x1182) as u8];
    for (at, jump) in [(0x1200, &stub[..]), (0x1180, &short[..])] {
        let mut pe = Pe::new();
        pe.code(0x1100, &PROLOGUE_NOP)
            .code(0x1104, &POP_RET)
            .code(0x1115, b"\x0aABCDEFGHIJ")
            .code(NEXT, &PROLOGUE_NOP)
            .code(NEXT + 4, &POP_RET)
            .code(at, jump);
        let data = pe.build();
        let start = start_at(&data, va(NEXT)).unwrap();
        assert!(start.needs_its_caller());
        assert_eq!(
            start.evidence.bits(),
            StartEvidence::PROLOGUE | StartEvidence::BRANCH_WITHOUT_BOUNDARY
        );
        let [(_, claim)] = claims(&data, &[va(NEXT + 4)], None)[..] else {
            unreachable!()
        };
        assert_eq!(claim.owner, exclusive(va(NEXT), Strength::Caller));
        assert_eq!(claim.site, confirmed(1, va(NEXT)));
    }
}

/// A target without the prologue, or not aligned to four bytes, names no
/// start after constants.
#[test]
fn a_jump_to_no_aligned_prologue_after_constants_adds_no_start() {
    // jmp rel32 to `mov eax, 1; ret`, and to a prologue at an odd address.
    for (next, body) in [
        (0x1120, &[0xb8, 1, 0, 0, 0, 0xc3][..]),
        (0x1122, &[0x55, 0x8b, 0xec, 0x5d, 0xc3][..]),
    ] {
        let near = 0u32.wrapping_add(next).wrapping_sub(0x1205).to_le_bytes();
        let mut pe = Pe::new();
        pe.code(0x1100, &PROLOGUE_NOP)
            .code(0x1104, &POP_RET)
            .code(0x1115, b"\x0aABCDEFGHIJ")
            .code(next, body)
            .code(0x1200, &[0xe9, near[0], near[1], near[2], near[3]]);
        assert_eq!(start_at(&pe.build(), va(next)), None, "{next:x}");
    }
}

/// A function whose code jumps over six labels that others call. The window of
/// the first examination holds only labels, and the second one looks past them.
#[test]
fn a_start_behind_the_window_is_found_by_the_second_examination() {
    const START: u32 = 0x1100;
    const SITE: u32 = 0x1140;
    let mut pe = Pe::new();
    // push ebp; mov ebp, esp; jmp over the labels
    pe.code(START, &[0x55, 0x8b, 0xec, 0xeb, (SITE - START - 5) as u8]);
    pe.code(START + 5, &[0x90; 11]);
    for number in 0..6 {
        let label = 0x1110 + 4 * number;
        pe.code(label, &[0x90, 0x90, 0x90, 0xc3]);
        let call = 0x1200 + 8 * number;
        let rel = label.wrapping_sub(call + 5);
        pe.code(call, &[0xe8])
            .code(call + 1, &rel.to_le_bytes())
            .code(call + 5, &[0xc3]);
    }
    pe.code(0x1128, &[0xcc; 24]).code(SITE, &POP_RET);
    let data = pe.build();
    for number in 0..6 {
        let label = start_at(&data, va(0x1110 + 4 * number)).unwrap();
        assert!(!label.needs_its_caller(), "{number}");
    }
    let [(owner, claim)] = claims(&data, &[va(SITE)], None)[..] else {
        unreachable!()
    };
    assert!(
        matches!(owner, Owner::Verified { via } if via.flow.start == va(START)),
        "{owner:?}"
    );
    assert_eq!(claim.owner, exclusive(va(START), Strength::Weak));
    assert_eq!(claim.site, confirmed(1, va(START)));

    // With a start before the function, the second window leaves one out and
    // the owner is not exclusive.
    let mut before = pe;
    before
        .code(0x10e0, &[0x55, 0x8b, 0xec, 0x5d, 0xc3])
        .code(0x10f0, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    let data = before.build();
    let [(_, claim)] = claims(&data, &[va(SITE)], None)[..] else {
        unreachable!()
    };
    assert!(
        matches!(
            claim.owner,
            OwnerClaim::Reached {
                gap: Gap::Window { .. },
                ..
            }
        ),
        "{claim:?}"
    );
}

/// W, at the start of the section, runs into C through a `jmp`, with
/// `between` functions in the way. Only the call of D says that C starts
/// there, after constants. Gives the image and the call inside C.
fn a_tail_behind_functions(between: u32, exported: bool) -> (Pe, u32) {
    const C: u32 = 0x1204;
    let mut pe = Pe::new();
    // push ebp; mov ebp, esp; pop ebp; jmp C
    let rel = C.wrapping_sub(0x1009);
    pe.code(0x1000, &[0x55, 0x8b, 0xec, 0x5d, 0xe9])
        .code(0x1005, &rel.to_le_bytes());
    if exported {
        pe.export("@Unit@Tail$qqrv", 0x1000);
    }
    for number in 0..between {
        // push ebp; mov ebp, esp; pop ebp; ret
        pe.code(0x1010 + 16 * number, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    }
    // push ebp; mov ebp, esp; mov edx, [eax]; call [edx+0x10]; pop ebp; ret
    pe.code(C - 4, &[0x11, 0x22, 0x33, 0x44]).code(
        C,
        &[0x55, 0x8b, 0xec, 0x8b, 0x10, 0xff, 0x52, 0x10, 0x5d, 0xc3],
    );
    let rel = C.wrapping_sub(0x1807);
    pe.code(0x1800, &[0x8b, 0xc0, 0xe8])
        .code(0x1803, &rel.to_le_bytes())
        .code(0x1807, &[0xc3]);
    pe.export("@Unit@Caller$qqrv", 0x1800);
    (pe, C + 5)
}

/// C holds the call with an exact flow, so the second examination does not
/// answer with W, stronger, and leave C out. Without a W in reach it adds C.
#[test]
fn the_second_examination_passes_over_no_start_that_holds_the_address() {
    for (between, exported) in [(4, true), (5, true), (4, false)] {
        let (pe, site) = a_tail_behind_functions(between, exported);
        let data = pe.build();
        assert!(start_at(&data, va(0x1204)).unwrap().needs_its_caller());
        let [(_, claim)] = claims(&data, &[va(site)], None)[..] else {
            unreachable!()
        };
        assert!(
            matches!(claim.owner, OwnerClaim::NotRecovered { .. }),
            "{between} {exported}: {claim:?}"
        );
    }
    let (pe, site) = a_tail_behind_functions(8, true);
    let [(_, claim)] = claims(&pe.build(), &[va(site)], None)[..] else {
        unreachable!()
    };
    assert!(
        matches!(claim.owner, OwnerClaim::Reached { start, .. } if start == va(0x1204)),
        "{claim:?}"
    );
}

/// A function ends in `jmp eax`, and the code that only it reaches follows
/// constants that read as the start of `mov eax, imm32`. A jump planted in
/// data names them, and its flow holds the call inside that instruction.
#[test]
fn the_second_examination_denies_no_instruction_that_a_false_start_engulfs() {
    let image = |planted: bool| {
        let mut pe = Pe::new();
        // push ebp; mov ebp, esp; mov eax, [ebp+8]; jmp eax
        pe.code(0x1000, &[0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08, 0xff, 0xe0]);
        pe.export("@Unit@Run$qqrv", 0x1000);
        pe.code(0x101c, &[0x11, 0x22, 0x33, 0x44]);
        // push ebp; mov ebp, esp; mov eax, imm32 over `call [edx+0x10]; ret`
        pe.code(0x1020, &[0x55, 0x8b, 0xec, 0xb8, 0xff, 0x52, 0x10, 0xc3]);
        pe.code(0x1028, &[0x5d, 0xc3]);
        if planted {
            let rel = 0x1020u32.wrapping_sub(0x1049);
            pe.code(0x1044, &[0xe9]).code(0x1045, &rel.to_le_bytes());
        }
        pe.build()
    };
    let (with, without) = (image(true), image(false));
    assert!(start_at(&with, va(0x1020)).unwrap().needs_its_caller());
    assert_eq!(start_at(&without, va(0x1020)), None);
    let [(owner, claim)] = claims(&with, &[va(0x1024)], None)[..] else {
        unreachable!()
    };
    let [(plain_owner, plain)] = claims(&without, &[va(0x1024)], None)[..] else {
        unreachable!()
    };
    assert_eq!(claim, plain);
    assert!(matches!(owner, Owner::NotRecovered { .. }), "{owner:?}");
    assert!(matches!(plain_owner, Owner::NotRecovered { .. }));
}

/// An address as the four bytes of an image that has no relocations.
fn bytes_of(rva: u32) -> [u8; 4] {
    (BASE as u32 + rva).to_le_bytes()
}

/// Writes at `at` the branch `opcode` to `target`.
fn branch(pe: &mut Pe, opcode: u8, at: u32, target: u32) {
    let rel = target.wrapping_sub(at + 5);
    pe.code(at, &[opcode]).code(at + 1, &rel.to_le_bytes());
}

/// Puts at `at` each of `parts`, one after the other.
fn parts(pe: &mut Pe, at: u32, parts: &[&[u8]]) {
    pe.code(at, &parts.concat());
}

/// Functions that fill the window between a start at the beginning of the
/// section and the addresses after them.
fn fill_window(pe: &mut Pe) {
    for number in 0..5 {
        // push ebp; mov ebp, esp; xor eax, eax; pop ebp; ret; nop
        pe.code(
            0x1040 + 16 * number,
            &[0x55, 0x8b, 0xec, 0x33, 0xc0, 0x5d, 0xc3, 0x90],
        );
    }
}

/// W at `0x1000` jumps to `into`, past the window. C at `0x1204` follows
/// constants, so only the call of D, at `0x1800`, says that it starts there.
fn a_jump_into_a_called_function(into: Option<u32>, body: &[u8]) -> Pe {
    let mut pe = Pe::new();
    if let Some(into) = into {
        // push ebp; mov ebp, esp; pop ebp; jmp into
        pe.code(0x1000, &[0x55, 0x8b, 0xec, 0x5d]);
        branch(&mut pe, 0xe9, 0x1004, into);
        pe.export("W", 0x1000);
    }
    fill_window(&mut pe);
    pe.code(0x1700, &[0xc3])
        .code(0x1200, &[0x11, 0x22, 0x33, 0x44])
        .code(0x1204, body)
        .code(0x1800, &[0x8b, 0xc0]);
    branch(&mut pe, 0xe8, 0x1802, 0x1204);
    pe.code(0x1807, &[0xc3]);
    pe.export("D", 0x1800);
    pe
}

/// The claim of the one address `rva`.
fn claim_at(data: &[u8], rva: u32) -> AddressClaim {
    claims(data, &[va(rva)], None)[0].1
}

/// The function that the owner axis names.
fn owner_start(claim: &AddressClaim<impl Copy>) -> Option<Va> {
    match claim.owner {
        OwnerClaim::Exclusive { start, .. }
        | OwnerClaim::Reached { start, .. }
        | OwnerClaim::Probable { start, .. } => Some(start),
        _ => None,
    }
}

/// Whether the owner axis names `start` as reached and not exclusive.
fn reached_from(claim: &AddressClaim, start: u32) -> bool {
    matches!(claim.owner, OwnerClaim::Reached { start: found, .. } if found == va(start))
}

/// C holds the site only by a weak flow, through a table with no bound, and W
/// jumps past what weakens it. C speaks for the address either way.
#[test]
fn a_weak_flow_of_a_called_function_holds_the_address() {
    let mut body = vec![0x55, 0x8b, 0xec, 0x85, 0xc0, 0x74, 0x07, 0xff, 0x24, 0x85];
    body.extend_from_slice(&bytes_of(0x1900));
    // mov edx, [eax]; call [edx+0x10]; pop ebp; ret
    body.extend_from_slice(&[0x8b, 0x10, 0xff, 0x52, 0x10, 0x5d, 0xc3]);
    let mut pe = a_jump_into_a_called_function(Some(0x1212), &body);
    pe.export("@System@@RaiseExcept$qqrv", 0x1700);
    pe.code(0x1900, &bytes_of(0x1212));
    let claim = claim_at(&pe.build(), 0x1214);
    assert!(
        matches!(claim.owner, OwnerClaim::NotRecovered { .. }),
        "{claim:?}"
    );
}

/// C does not get to the site, past a `jmp eax` or a call that does not
/// return, and does not show that the site is not its own, so W is not the
/// exclusive owner.
#[test]
fn a_called_function_that_does_not_exclude_the_address_competes() {
    // push ebp; mov ebp, esp; mov eax, [ebp+8]; jmp eax
    let open = [0x55, 0x8b, 0xec, 0x8b, 0x45, 0x08, 0xff, 0xe0];
    // push ebp; mov ebp, esp; call RaiseExcept
    let mut lacuna = vec![0x55, 0x8b, 0xec, 0xe8];
    lacuna.extend_from_slice(&0x1700u32.wrapping_sub(0x120c).to_le_bytes());
    // mov edx, [eax]; call [edx+0x10]; pop ebp; ret
    let rest = [0x8b, 0x10, 0xff, 0x52, 0x10, 0x5d, 0xc3];
    for head in [&open[..], &lacuna[..]] {
        let after = 0x1204 + head.len() as u32;
        let body = [head, &rest[..]].concat();
        let mut pe = a_jump_into_a_called_function(Some(after), &body);
        pe.export("@System@@RaiseExcept$qqrv", 0x1700);
        let claim = claim_at(&pe.build(), after + 2);
        assert!(reached_from(&claim, 0x1000), "{claim:?}");
    }
}

/// The site is where the stub of a frame of C starts, or inside its jump. The
/// frame is of C, so W, which jumps into C, is not its owner. Alone, C owns
/// the start of the stub and not the bytes inside its instruction.
#[test]
fn a_frame_stub_of_a_called_function_is_its_own() {
    let mut body = vec![0x55, 0x8b, 0xec, 0x33, 0xc0, 0x55, 0x68];
    body.extend_from_slice(&bytes_of(0x1224));
    // push fs:[eax]; mov fs:[eax], esp; xor eax, eax; pop edx; pop ecx;
    // pop ecx; mov fs:[eax], edx; push 0x122b
    body.extend_from_slice(&[0x64, 0xff, 0x30, 0x64, 0x89, 0x20, 0x33, 0xc0]);
    body.extend_from_slice(&[0x5a, 0x59, 0x59, 0x64, 0x89, 0x10, 0x68]);
    body.extend_from_slice(&bytes_of(0x122b));
    body.push(0xc3);
    let image = |into| {
        let mut pe = a_jump_into_a_called_function(into, &body);
        pe.export("@System@@HandleFinally$qqrv", 0x1700);
        branch(&mut pe, 0xe9, 0x1224, 0x1700);
        // jmp back; pop ebp; ret
        pe.code(0x1229, &[0xeb, 0xf8, 0x5d, 0xc3]);
        pe.build()
    };
    let claim = claim_at(&image(Some(0x1204)), 0x1224);
    assert!(
        matches!(claim.owner, OwnerClaim::NotRecovered { .. }),
        "{claim:?}"
    );
    let alone = image(None);
    let claim = claim_at(&alone, 0x1224);
    assert!(owner_start(&claim) == Some(va(0x1204)), "{claim:?}");
    let claim = claim_at(&alone, 0x1225);
    assert!(
        matches!(claim.owner, OwnerClaim::NotRecovered { .. }),
        "{claim:?}"
    );
}

/// A false start owns the address by an exact flow, and a weak flow of W,
/// past the window, starts another instruction there. The site is in
/// dispute, so the first answer stands.
#[test]
fn a_site_in_dispute_keeps_its_first_answer() {
    let image = |body: &[&[u8]]| {
        let mut pe = Pe::new();
        pe.export("W", 0x1000);
        // push ebp; mov ebp, esp; test eax, eax; je 0x1204; jmp [eax*4+0x1900]
        pe.code(0x1000, &[0x55, 0x8b, 0xec, 0x85, 0xc0, 0x0f, 0x84]);
        pe.code(0x1007, &(0x1204u32 - 0x100b).to_le_bytes());
        parts(&mut pe, 0x100b, &[&[0xff, 0x24, 0x85], &bytes_of(0x1900)]);
        pe.code(0x1900, &bytes_of(0x1204))
            .code(0x1910, &bytes_of(0x1240));
        fill_window(&mut pe);
        pe.code(0x11fc, &[0x11, 0x22, 0x33, 0x44]);
        parts(&mut pe, 0x1200, body);
        pe.code(0x1300, &[0x11, 0x22, 0x33, 0x44]);
        branch(&mut pe, 0xe9, 0x1304, 0x1200);
        pe.build()
    };
    // mov eax, imm32 over `call [edx+0x10]; nop`
    let call = image(&[&[0x55, 0x8b, 0xec, 0xb8, 0xff, 0x52, 0x10, 0x90, 0x5d, 0xc3]]);
    // mov eax, imm32 over `jmp [eax*4+0x1910]`
    let switch = image(&[
        &[0x55, 0x8b, 0xec, 0xb8, 0xff, 0x24, 0x85],
        &bytes_of(0x1910),
        &[0x5d, 0xc3],
    ]);
    for data in [call, switch] {
        let claim = claim_at(&data, 0x1204);
        assert!(
            matches!(claim.owner, OwnerClaim::NotRecovered { .. }),
            "{claim:?}"
        );
    }
}

/// The entry of an address table of a function that only its caller shows.
/// The reference stays marked, and the function is named.
#[test]
fn a_table_entry_of_a_called_function_has_it_for_owner() {
    let mut pe = Pe::new();
    pe.export("D", 0x1800);
    pe.code(0x1200, &[0x11, 0x22, 0x33, 0x44]);
    // push ebp; mov ebp, esp; cmp eax, 3; ja 0x1225; jmp [eax*4+0x1214]; nop
    parts(
        &mut pe,
        0x1204,
        &[
            &[
                0x55, 0x8b, 0xec, 0x83, 0xf8, 0x03, 0x77, 0x19, 0xff, 0x24, 0x85,
            ],
            &bytes_of(0x1214),
            &[0x90],
        ],
    );
    let entry = bytes_of(0x1226);
    parts(
        &mut pe,
        0x1214,
        &[&entry, &entry, &entry, &entry, &[0x5d, 0xc3]],
    );
    pe.code(0x1226, &[0x5d, 0xc3]).code(0x1800, &[0x8b, 0xc0]);
    branch(&mut pe, 0xe8, 0x1802, 0x1204);
    pe.code(0x1807, &[0xc3]);
    let site = OperandSite {
        site: va(0x1214),
        target: va(0x1226),
    };
    let claims = operands(&pe.build(), &[site], None);
    assert_eq!(owner_start(&claims[0]), Some(va(0x1204)), "{:?}", claims[0]);
}

/// A false start holds the address inside one of its instructions by a weak
/// flow only, which starts no instruction there, so the first answer stands.
#[test]
fn a_site_that_only_a_weak_flow_engulfs_keeps_its_first_answer() {
    let mut pe = Pe::new();
    pe.export("F", 0x1000).code(0x1000, &[0x8b, 0xc0, 0xc3]);
    pe.code(0x11fc, &[0x11, 0x22, 0x33, 0x44]);
    // push ebp; mov ebp, esp; mov eax, imm32 over `jmp [eax*4+0x1910]`;
    // jmp [ecx*4+0x1910]
    parts(
        &mut pe,
        0x1200,
        &[
            &[0x55, 0x8b, 0xec, 0xb8, 0xff, 0x24, 0x85],
            &bytes_of(0x1910),
            &[0xff, 0x24, 0x8d],
            &bytes_of(0x1910),
        ],
    );
    pe.code(0x1910, &bytes_of(0x1240))
        .code(0x1300, &[0x11, 0x22, 0x33, 0x44]);
    branch(&mut pe, 0xe9, 0x1304, 0x1200);
    let claim = claim_at(&pe.build(), 0x1204);
    assert!(
        matches!(claim.owner, OwnerClaim::NotRecovered { .. }),
        "{claim:?}"
    );
}

/// The second examination takes the nearest starts that the first one left
/// out, so its farthest one ends the window of both, and not a farther start
/// of the first one.
#[test]
fn the_window_of_both_examinations_ends_where_the_second_one_does() {
    let mut pe = Pe::new();
    fill_window(&mut pe);
    pe.code(0x1800, &[0x8b, 0xc0]);
    for number in 0..5 {
        let start = 0x1200 + 32 * number;
        // Constants, then push ebp; mov ebp, esp; mov edx, [eax];
        // call [edx+0x10]; pop ebp; ret
        pe.code(start - 4, &[0x11, 0x22, 0x33, 0x44]).code(
            start,
            &[0x55, 0x8b, 0xec, 0x8b, 0x10, 0xff, 0x52, 0x10, 0x5d, 0xc3],
        );
        branch(&mut pe, 0xe8, 0x1802 + 5 * number, start);
    }
    pe.code(0x1802 + 5 * 5, &[0xc3]);
    pe.export("D", 0x1800);
    let claim = claim_at(&pe.build(), 0x1285);
    assert!(
        matches!(
            claim.owner,
            OwnerClaim::Reached {
                start,
                gap: Gap::Window { farthest },
                ..
            } if start == va(0x1280) && farthest == va(0x1220)
        ),
        "{claim:?}"
    );
}

/// The candidates of both examinations are read nearest first, so the gap
/// names the nearest competitor whose flow is not settled.
#[test]
fn the_nearest_competitor_of_both_examinations_is_named() {
    let mut pe = Pe::new();
    // push ebp; mov ebp, esp; jmp eax
    let open = [0x55, 0x8b, 0xec, 0xff, 0xe0];
    pe.code(0x1100, &open);
    pe.export("P", 0x1100);
    // push ebp; mov ebp, esp; jmp 0x1240
    pe.code(0x11fc, &[0x11, 0x22, 0x33, 0x44])
        .code(0x1200, &[0x55, 0x8b, 0xec, 0xeb, 0x3b]);
    pe.code(0x1220, &[0x11, 0x22, 0x33, 0x44])
        .code(0x1224, &open);
    // mov edx, [eax]; call [edx+0x10]; pop ebp; ret
    pe.code(0x1240, &[0x8b, 0x10, 0xff, 0x52, 0x10, 0x5d, 0xc3]);
    pe.code(0x1800, &[0x8b, 0xc0]);
    branch(&mut pe, 0xe8, 0x1802, 0x1200);
    branch(&mut pe, 0xe8, 0x1807, 0x1224);
    pe.code(0x180c, &[0xc3]);
    pe.export("D", 0x1800);
    let claim = claim_at(&pe.build(), 0x1242);
    assert!(
        matches!(
            claim.owner,
            OwnerClaim::Reached {
                start,
                gap: Gap::UnsettledCompetitor { competitor, .. },
                ..
            } if start == va(0x1200) && competitor == va(0x1224)
        ),
        "{claim:?}"
    );
}

/// Only a start that needs its caller is never passed over when it holds the
/// address. A start of metadata that holds it by a weak flow, left out of the
/// window, does not keep the called start from owning it.
#[test]
fn a_weak_flow_of_a_start_of_metadata_lets_a_called_start_own_the_address() {
    let mut pe = Pe::new();
    // push ebp; mov ebp, esp; test eax, eax; jz +2; jmp eax; jmp 0x1207
    pe.code(
        0x1000,
        &[0x55, 0x8b, 0xec, 0x85, 0xc0, 0x74, 0x02, 0xff, 0xe0],
    );
    branch(&mut pe, 0xe9, 0x1009, 0x1207);
    pe.export("W", 0x1000);
    fill_window(&mut pe);
    // push ebp; mov ebp, esp; mov edx, [eax]; call [edx+0x10]; pop ebp; ret
    pe.code(0x1200, &[0x11, 0x22, 0x33, 0x44]).code(
        0x1204,
        &[0x55, 0x8b, 0xec, 0x8b, 0x10, 0xff, 0x52, 0x10, 0x5d, 0xc3],
    );
    pe.code(0x1800, &[0x8b, 0xc0]);
    branch(&mut pe, 0xe8, 0x1802, 0x1204);
    pe.code(0x1807, &[0xc3]);
    pe.export("D", 0x1800);
    let claim = claim_at(&pe.build(), 0x1209);
    assert!(reached_from(&claim, 0x1204), "{claim:?}");
}

/// A finally stub that leads back with a short jump has 7 bytes, so the first
/// byte of the function two bytes after its frame is only of that function.
/// Both starts are exports, so a stub of 10 would give the byte two owners.
#[test]
fn a_short_finally_stub_ends_with_its_second_jump() {
    let mut pe = Pe::new();
    let next = pe.finally_frame(0x1200, 0x1700);
    assert_eq!(next, 0x1200 + 0x26 + 9);
    pe.export("@Unit@Run$qqrv", 0x1200);
    pe.export("@Unit@Next$qqrv", next);
    // call 0x1180; ret
    branch(&mut pe, 0xe8, next, 0x1180);
    pe.code(next + 5, &[0xc3]).code(0x1180, &[0xc3]);
    let claim = claim_at(&pe.build(), next);
    assert!(
        matches!(claim.owner, OwnerClaim::Exclusive { start, .. } if start == va(next)),
        "{claim:?}"
    );
}
