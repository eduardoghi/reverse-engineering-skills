#![forbid(unsafe_code)]
//! The direct branches of an image to the starts of its code index.

use bpl_xref::analysis::Analysis;
use bpl_xref::sites::{BranchForm, EntrySite, SCAN_BLOCK, scan_direct_sites};
use bpl_xref::{Budget, Limits, PeView, Va};
use iced_x86::{Decoder, DecoderOptions, OpKind};

#[path = "support/locate_images.rs"]
mod locate_images;
use locate_images::*;

/// Bytes rich in branches and in what may come before one.
fn noise(seed: u64) -> Vec<u8> {
    const RICH: [u8; 14] = [
        0xe8, 0xe9, 0x0f, 0x84, 0x74, 0xeb, 0xe0, 0xe1, 0xe2, 0xe3, 0x66, 0x66, 0x3e, 0x67,
    ];
    let mut state = seed;
    (0..TEXT_RAW)
        .map(|_| {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            let byte = (state >> 33) as u8;
            RICH.get(usize::from(byte % 24)).copied().unwrap_or(byte)
        })
        .collect()
}

/// An image of noise loaded at `base`, with a start every 64 bytes.
fn noisy(seed: u64, base: u32) -> Vec<u8> {
    let mut pe = Pe::new();
    pe.text = noise(seed);
    for at in 0..TEXT_RAW as u32 / 64 {
        pe.export(&format!("@Unit@F{at:03}$qqrv"), TEXT_RVA + 64 * at);
    }
    let mut data = pe.build();
    put32(&mut data, OPTIONAL + 28, base);
    data
}

fn listed(data: &[u8]) -> Vec<EntrySite> {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let index = analysis.branches().unwrap();
    assert_eq!(index.stopped(), None);
    index.sites().to_vec()
}

/// The target of the near branch that `code` starts with at `address`, and
/// its length.
fn decoded(code: &[u8], address: u32) -> Option<(u32, u8)> {
    let mut decoder = Decoder::with_ip(32, code, u64::from(address), DecoderOptions::NONE);
    let instruction = decoder.decode();
    let near = !instruction.is_invalid()
        && matches!(
            instruction.op0_kind(),
            OpKind::NearBranch16 | OpKind::NearBranch32
        );
    near.then(|| {
        (
            instruction.near_branch_target() as u32,
            instruction.len() as u8,
        )
    })
}

/// Whatever address an execution starts to decode at, the index has the
/// branch that it finds there, with its target, and it has nothing else.
#[test]
fn the_index_has_every_branch_that_decodes_at_any_address() {
    let mut words = [0, 0];
    for (seed, base) in (0..12).flat_map(|seed| [(seed, BASE as u32), (seed, 0)]) {
        let data = noisy(seed, base);
        let sites = listed(&data);
        assert!(sites.is_sorted_by_key(|site| (site.target(), site.site())));
        let text = &data[HEADERS..HEADERS + TEXT_RAW];
        let first = base + TEXT_RVA;
        for at in 0..text.len() {
            let address = first + at as u32;
            let Some((target, len)) = decoded(&text[at..text.len().min(at + 15)], address) else {
                continue;
            };
            let start = target >= first
                && target < first + TEXT_RAW as u32
                && (target - first).is_multiple_of(64);
            let same = |site: &&EntrySite| {
                let site_at = site.site().0 as u32;
                site.target() == Va(u64::from(target))
                    && (address..address + u32::from(len)).contains(&site_at)
                    && site.is(&text[at..(site_at - first) as usize], len)
            };
            let found = sites.iter().filter(same).count();
            // The code index may have more starts than the exports.
            assert!(found <= 1 && (found == 1 || !start), "{seed} {address:x}");
        }
        for site in &sites {
            let at = (site.site().0 as u32 - first) as usize;
            // A branch of 16 bits starts at the last prefix that says so.
            let from = if site.word {
                words[usize::from(base == 0)] += 1;
                text[..at].iter().rposition(|&byte| byte == 0x66).unwrap()
            } else {
                at
            };
            let found = decoded(&text[from..text.len().min(from + 15)], first + from as u32);
            assert_eq!(
                found.map(|(target, _)| Va(target.into())),
                Some(site.target())
            );
        }
        let forms = |form: fn(&BranchForm) -> bool| sites.iter().any(|site| form(&site.form));
        assert!(forms(|form| matches!(form, BranchForm::Loop8 { .. })));
    }
    assert!(words[0] == 0 && words[1] > 0, "{words:?}");
}

/// `calls` lists the forms of the Python reference, and the index has them
/// all.
#[test]
fn the_index_adds_to_what_calls_lists() {
    let data = noisy(3, BASE as u32);
    let mut sites = listed(&data);
    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let targets: Vec<Va> = {
        let mut targets: Vec<Va> = sites.iter().map(EntrySite::target).collect();
        targets.dedup();
        targets
    };
    let scan = scan_direct_sites(&view, &targets, &mut budget).unwrap();
    assert!(
        scan.sites
            .iter()
            .all(|site| !matches!(site.form, BranchForm::Loop8 { .. }))
    );
    let before = sites.len();
    sites.retain(|site| !matches!(site.form, BranchForm::Loop8 { .. }));
    assert!(sites.len() < before);
    sites.sort_by_key(EntrySite::site);
    let same = |(one, two): (&EntrySite, _)| {
        let two: &bpl_xref::sites::DirectSite = two;
        (one.site(), one.target(), one.form) == (two.site, two.target, two.form)
    };
    assert_eq!(sites.len(), scan.sites.len());
    assert!(sites.iter().zip(&scan.sites).all(same));
}

/// The loader maps the file bytes that a section has past its own size.
#[test]
fn a_branch_past_the_declared_size_of_its_section_counts() {
    let mut pe = Pe::new();
    pe.export("@Unit@F$qqrv", TEXT_RVA + 0x100)
        .code(TEXT_RVA + 0x100, &[0xc3]);
    pe.text_virtual = 0x1800;
    let site = TEXT_RVA + 0x1900;
    let relative = (TEXT_RVA + 0x100).wrapping_sub(site + 5);
    pe.code(site, &[0xe9])
        .code(site + 1, &relative.to_le_bytes());
    let sites = listed(&pe.build());
    let sites: Vec<_> = sites.iter().map(|site| (site.site(), site.form)).collect();
    assert_eq!(sites, [(Va(BASE + u64::from(site)), BranchForm::Jmp32)]);
}

/// A scan that a quota stops gives no part of a list, and it is not repeated.
#[test]
fn a_stopped_index_has_no_sites() {
    let data = noisy(5, BASE as u32);
    let spent = |limits: Limits, asked: usize| {
        let mut budget = Budget::new(limits);
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        analysis.code_index().unwrap();
        let before = analysis.budget().used();
        let mut stop = None;
        for _ in 0..asked {
            let index = analysis.branches().unwrap();
            stop = index.stopped();
            assert_eq!(index.of(Va(BASE + 0x1040)).is_err(), stop.is_some());
            assert_eq!(stop.is_some(), index.sites().is_empty());
        }
        assert_eq!(analysis.builds().branches, 1);
        (before, analysis.budget().used(), stop)
    };
    let (before, whole, stop) = spent(Limits::default(), 1);
    assert_eq!(stop, None);
    assert_eq!(spent(Limits::default(), 3).1, whole);
    // Three passes over each byte, and a search for each branch.
    assert!(whole.work - before.work > 3 * TEXT_RAW as u64);
    for work in (before.work..whole.work).step_by(997) {
        let limits = Limits {
            work,
            ..Limits::default()
        };
        let (_, used, stop) = spent(limits, 1);
        let stop = stop.expect("a quota below the whole work");
        assert_eq!(spent(limits, 3).1, used);
        let blocks = stop
            .reached
            .map_or(0, |va| va.0 + 1 - BASE - u64::from(TEXT_RVA));
        assert!(blocks.is_multiple_of(SCAN_BLOCK as u64));
    }
    let short = Limits {
        memory_bytes: whole.memory_bytes - 1,
        ..Limits::default()
    };
    assert!(spent(short, 1).2.is_some());
}

/// A second question costs nothing more, whatever the size of the image, and
/// the scan grows with the bytes.
#[test]
fn an_image_is_scanned_once() {
    let mut works = Vec::new();
    for raw in [0x1000u32, 0x2000] {
        let mut pe = Pe::new();
        pe.export("@Unit@F$qqrv", TEXT_RVA).code(TEXT_RVA, &[0xc3]);
        let mut data = pe.build();
        let text = OPTIONAL + 96 + 16 * 8;
        put32(&mut data, text + 8, raw);
        put32(&mut data, text + 16, raw);
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&view, &mut budget);
        analysis.code_index().unwrap();
        let before = analysis.budget().used().work;
        analysis.branches().unwrap();
        let once = analysis.budget().used().work;
        analysis.branches().unwrap();
        assert_eq!(analysis.budget().used().work, once);
        works.push(once - before);
    }
    assert_eq!(works[1] - works[0], 3 * 0x1000);
}
