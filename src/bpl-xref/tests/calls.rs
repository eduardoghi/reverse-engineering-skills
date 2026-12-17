#![forbid(unsafe_code)]

//! The `calls` command over generated images, with the scan, the claims that
//! keep, mark or drop each site, and the budget.

use bpl_xref::analysis::Enumeration;
use bpl_xref::cfg::CfgLimits;
use bpl_xref::sites::{BranchForm, DirectSite, SCAN_BLOCK, SCAN_UNITS_PER_BYTE, scan_direct_sites};
use bpl_xref::{
    Budget, CallsError, CallsOptions, CallsReport, Limits, PeView, StoppedScan, Va, calls_command,
    parse_hex_address,
};

#[path = "support/locate_images.rs"]
mod locate_images;
use locate_images::*;

fn va(rva: u32) -> Va {
    Va(BASE + u64::from(rva))
}

/// The bytes of a rel32 branch at `site` to `target`.
fn rel32(opcode: &[u8], site: u32, target: u32) -> Vec<u8> {
    let end = site + opcode.len() as u32 + 4;
    let mut bytes = opcode.to_vec();
    bytes.extend_from_slice(&target.wrapping_sub(end).to_le_bytes());
    bytes
}

const START: u32 = 0x1100;
const CALLEE: u32 = 0x1180;
/// `push imm32` whose immediate starts with `E8`, so a call to `INNER`
/// appears inside it in the bytes.
const PUSH: u32 = 0x1108;

/// One function that calls `CALLEE` and pushes a constant whose bytes hold
/// an `E8` to `INNER`, and `CALLEE` itself.
fn image() -> (Vec<u8>, Va) {
    let mut pe = Pe::new();
    pe.code(START, &[0x55, 0x8b, 0xec]);
    pe.code(
        START + 3,
        &rel32(&[0xe8], va(START + 3).0 as u32, va(CALLEE).0 as u32),
    );
    // `push 0x112233e8`, then `pop eax; pop ebp; ret`.
    pe.code(PUSH, &[0x68, 0xe8, 0x33, 0x22, 0x11]);
    pe.code(PUSH + 5, &[0x58, 0x5d, 0xc3]);
    pe.code(CALLEE, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    let data = pe.build();
    // The call that the scan reads at PUSH + 1 takes its last displacement
    // byte from `pop eax`.
    let relative = i32::from_le_bytes([0x33, 0x22, 0x11, 0x58]);
    let next = va(PUSH + 6).0 as u32;
    (data, Va(u64::from(next.wrapping_add(relative as u32))))
}

fn run(
    data: &[u8],
    args: &[String],
    options: CallsOptions,
    limits: Limits,
) -> (String, Result<CallsReport, CallsError>) {
    let mut budget = Budget::new(limits);
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut out = Vec::new();
    let report = calls_command(&mut out, &view, args, options, &mut budget);
    (String::from_utf8(out).unwrap(), report)
}

fn hex(va: Va) -> String {
    format!("{:x}", va.0)
}

#[test]
fn a_proven_inside_site_is_dropped_and_a_confirmed_one_kept() {
    let (data, inner) = image();
    let args = [hex(va(CALLEE)), hex(inner)];
    let (out, report) = run(&data, &args, CallsOptions::default(), Limits::default());
    let report = report.unwrap();
    assert_eq!(
        out,
        format!(
            "no relocation table: pointers are matching values in code, some may be unrelated numbers\n\
             0x{:08x}\n    call 0x{:08x}\n        function 0x{:08x}\n\
             0x{:08x}\n    no references (it may only be reached through a register or a table built at run time)\n",
            va(CALLEE).0,
            va(START + 3).0,
            va(START).0,
            inner.0,
        )
    );
    let sites = report.summary.attribution.sites;
    assert_eq!(
        (sites.confirmed.total(), sites.omitted, sites.unverified),
        (1, 1, 0)
    );
    assert_eq!(
        report.summary.enumeration,
        Enumeration::Complete { sites: 2 }
    );
    let summary = report.summary.to_string();
    assert!(
        summary.contains("1 inside another instruction"),
        "{summary}"
    );
}

#[test]
fn a_second_start_keeps_the_inside_site_marked() {
    // A start before the function whose flow leaves a path open could hold
    // the site too, so the omission is not proven and the site stays,
    // marked.
    let (data, inner) = image();
    let mut pe = Pe::new();
    pe.text.copy_from_slice(&data[HEADERS..HEADERS + TEXT_RAW]);
    // `push ebp; mov ebp, esp; jmp eax`, a path left open.
    pe.code(START - 16, &[0x55, 0x8b, 0xec, 0xff, 0xe0]);
    let data = pe.build();
    let args = [hex(inner)];
    let (out, report) = run(&data, &args, CallsOptions::default(), Limits::default());
    let report = report.unwrap();
    assert!(
        out.contains(&format!("    call? 0x{:08x}\n", va(PUSH + 1).0)),
        "{out}"
    );
    assert!(
        out.ends_with("so it may be part of another instruction\n"),
        "{out}"
    );
    assert_eq!(report.summary.attribution.sites.omitted, 0);
}

#[test]
fn targets_are_unified_whatever_their_order_or_repetition() {
    let (data, inner) = image();
    let a = [
        hex(va(CALLEE)),
        hex(inner),
        format!("0x{}", hex(va(CALLEE))),
    ];
    let b = [hex(inner), hex(va(CALLEE))];
    let (out_a, report_a) = run(&data, &a, CallsOptions::default(), Limits::default());
    let (out_b, report_b) = run(&data, &b, CallsOptions::default(), Limits::default());
    let (report_a, report_b) = (report_a.unwrap(), report_b.unwrap());
    assert_eq!(report_a.summary, report_b.summary);
    // The blocks of each target are the same, in the order of the
    // arguments.
    let blocks = |out: &str| {
        let mut blocks: Vec<Vec<String>> = Vec::new();
        for line in out.lines() {
            if line.starts_with("0x") {
                blocks.push(Vec::new());
            }
            if let Some(block) = blocks.last_mut() {
                block.push(line.to_owned());
            }
        }
        blocks.sort();
        blocks
    };
    assert_eq!(blocks(&out_a), blocks(&out_b));
    assert!(
        out_a.find(&format!("0x{:08x}\n", va(CALLEE).0))
            < out_a.find(&format!("0x{:08x}\n", inner.0))
    );
}

#[test]
fn an_unknown_name_is_an_error_and_a_hex_name_is_an_address() {
    let (data, _) = image();
    let mut pe = Pe::new();
    pe.text.copy_from_slice(&data[HEADERS..HEADERS + TEXT_RAW]);
    pe.export("face", CALLEE);
    let data = pe.build();
    let (_, report) = run(
        &data,
        &["Missing".to_owned()],
        CallsOptions::default(),
        Limits::default(),
    );
    assert!(matches!(report, Err(CallsError::Unknown(ref text)) if text == "'Missing'"));
    // `face` is read as 0xface, not as the export.
    let (out, _) = run(
        &data,
        &["face".to_owned()],
        CallsOptions::default(),
        Limits::default(),
    );
    assert!(out.contains("0x0000face\n    no references"), "{out}");
    let mut pe2 = Pe::new();
    pe2.text.copy_from_slice(&data[HEADERS..HEADERS + TEXT_RAW]);
    pe2.export("Callee", CALLEE);
    let (out, _) = run(
        &pe2.build(),
        &["Callee".to_owned()],
        CallsOptions::default(),
        Limits::default(),
    );
    assert!(
        out.contains(&format!("    call 0x{:08x}", va(START + 3).0)),
        "{out}"
    );
}

#[test]
fn hex_addresses_follow_python_int() {
    for (text, value) in [
        ("401000", Some(0x40_1000)),
        ("0x401000", Some(0x40_1000)),
        (" 0X40_10_00 ", Some(0x40_1000)),
        ("0x_1f", Some(0x1f)),
        ("+1f", Some(0x1f)),
        ("face", Some(0xface)),
        ("1__0", None),
        ("_10", None),
        ("10_", None),
        ("0x", None),
        ("-1", None),
        ("g1", None),
        ("", None),
    ] {
        assert_eq!(parse_hex_address(text), value, "{text:?}");
    }
}

#[test]
fn a_refused_attribution_marks_every_site_and_states_no_owner() {
    let (data, _) = image();
    let options = CallsOptions {
        session_limits: Some(CfgLimits {
            session_work: 1,
            ..CfgLimits::default()
        }),
    };
    let (out, report) = run(&data, &[hex(va(CALLEE))], options, Limits::default());
    let report = report.unwrap();
    assert!(
        out.contains(&format!(
            "    call? 0x{:08x}\n        owner not determined (work budget)\n",
            va(START + 3).0
        )),
        "{out}"
    );
    assert!(!out.contains("function 0x"), "{out}");
    let attribution = report.summary.attribution;
    assert_eq!(attribution.owners.not_analyzed, 1);
    assert_eq!(attribution.sites.not_analyzed, 1);
    assert!(attribution.first_refusal.is_some());
    assert_eq!(
        report.summary.enumeration,
        Enumeration::Complete { sites: 1 }
    );
}

/// Under every parent work limit, the command either fails or prints only
/// what its evidence allows. An interrupted enumeration never reads as an
/// absence of references, and a refused attribution never names an owner.
#[test]
fn every_work_limit_keeps_the_output_honest() {
    let (data, inner) = image();
    let args = [hex(va(CALLEE)), hex(inner)];
    let (_, full) = run(&data, &args, CallsOptions::default(), Limits::default());
    full.unwrap();
    let mut probe = Budget::default();
    let view = PeView::parse(&data, &mut probe).unwrap();
    let mut out = Vec::new();
    let _ = calls_command(&mut out, &view, &args, CallsOptions::default(), &mut probe);
    let needed = probe.used().work;
    let mut seen_interrupted = false;
    let mut seen_refused = false;
    let mut step = 1;
    let mut work = 0;
    while work <= needed {
        let limits = Limits {
            work,
            ..Limits::default()
        };
        let mut budget = Budget::new(limits);
        let Ok(view) = PeView::parse(&data, &mut budget) else {
            work += step;
            continue;
        };
        let mut out = Vec::new();
        if let Ok(report) =
            calls_command(&mut out, &view, &args, CallsOptions::default(), &mut budget)
        {
            let out = String::from_utf8(out).unwrap();
            if let Enumeration::Interrupted { .. } = report.summary.enumeration {
                seen_interrupted = true;
                assert!(report.stopped_scan.is_some());
                assert!(!out.contains("no references (it may"), "{out}");
            }
            if report.summary.attribution.first_refusal.is_some() {
                seen_refused = true;
                let owners = report.summary.attribution.owners;
                assert_eq!(
                    owners.exclusive.total() + owners.reached.total(),
                    0,
                    "{out}"
                );
                assert!(
                    !out.contains("function 0x") && !out.contains("reached from"),
                    "{out}"
                );
            }
        }
        work += step;
        step = (step * 2).min(997);
    }
    assert!(seen_interrupted && seen_refused);
}

/// Every candidate of a naive scan, as the Python reference reads the
/// bytes, except that a `jcc rel32` may end at the last byte of the section.
fn naive(bytes: &[u8], base: u64, targets: &[Va]) -> Vec<DirectSite> {
    let mut sites = Vec::new();
    let hit = |target: u64| targets.binary_search(&Va(target & 0xffff_ffff)).is_ok();
    for position in 0..bytes.len() {
        let at = base + position as u64;
        let rel32 = |field: usize| -> Option<i64> {
            let raw = bytes.get(field..field + 4)?;
            Some(i64::from(i32::from_le_bytes(raw.try_into().unwrap())))
        };
        match bytes[position] {
            opcode @ (0xe8 | 0xe9) => {
                if let Some(relative) = rel32(position + 1) {
                    let target = ((at + 5) as i64 + relative) as u64;
                    if hit(target) {
                        let form = if opcode == 0xe8 {
                            BranchForm::Call
                        } else {
                            BranchForm::Jmp32
                        };
                        sites.push(DirectSite {
                            site: Va(at),
                            target: Va(target & 0xffff_ffff),
                            form,
                        });
                    }
                }
            }
            0x0f => {
                if let (Some(&second), Some(relative)) =
                    (bytes.get(position + 1), rel32(position + 2))
                    && second & 0xf0 == 0x80
                {
                    let target = ((at + 6) as i64 + relative) as u64;
                    if hit(target) {
                        sites.push(DirectSite {
                            site: Va(at),
                            target: Va(target & 0xffff_ffff),
                            form: BranchForm::Jcc32 {
                                condition: second & 0xf,
                            },
                        });
                    }
                }
            }
            _ => {}
        }
        let opcode = bytes[position];
        if (opcode & 0xf0 == 0x70 || opcode == 0xeb) && position + 2 <= bytes.len() {
            let target = ((at + 2) as i64 + i64::from(bytes[position + 1] as i8)) as u64;
            if hit(target) {
                let form = if opcode == 0xeb {
                    BranchForm::Jmp8
                } else {
                    BranchForm::Jcc8 {
                        condition: opcode & 0xf,
                    }
                };
                sites.push(DirectSite {
                    site: Va(at),
                    target: Va(target & 0xffff_ffff),
                    form,
                });
            }
        }
    }
    sites.sort_unstable();
    sites
}

/// Deterministic bytes rich in branch opcodes.
fn noise(seed: u64, len: usize) -> Vec<u8> {
    let mut state = seed;
    (0..len)
        .map(|_| {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let byte = (state >> 33) as u8;
            match byte % 8 {
                0 => 0xe8,
                1 => 0xe9,
                2 => 0x0f,
                3 => 0x84,
                4 => 0x74,
                5 => 0xeb,
                _ => byte,
            }
        })
        .collect()
}

#[test]
fn the_scan_matches_a_naive_scan_and_charges_before_reading() {
    for seed in 0..24 {
        let mut pe = Pe::new();
        pe.text = noise(seed, TEXT_RAW);
        let data = pe.build();
        let bytes = &data[HEADERS..HEADERS + TEXT_RAW];
        // Addresses spread over the section, which many candidates reach.
        let mut targets: Vec<Va> = (0..64u64)
            .map(|k| va(TEXT_RVA + (k * 97 % TEXT_RAW as u64) as u32))
            .collect();
        targets.sort_unstable();
        targets.dedup();
        let expected = naive(bytes, BASE + u64::from(TEXT_RVA), &targets);
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let before = budget.used().work;
        let scan = scan_direct_sites(&view, &targets, &mut budget).unwrap();
        assert_eq!(scan.stopped, None);
        assert_eq!(scan.sites, expected, "seed {seed}");
        // Three passes per byte and one search per candidate, at least.
        let candidates = bytes
            .iter()
            .filter(|&&b| matches!(b, 0xe8 | 0xe9) || b & 0xf0 == 0x70 || b == 0xeb)
            .count() as u64;
        let charged = budget.used().work - before;
        assert!(
            charged >= TEXT_RAW as u64 * SCAN_UNITS_PER_BYTE + candidates - 8,
            "seed {seed}"
        );
    }
}

#[test]
fn an_interrupted_scan_tells_how_far_it_got() {
    let mut pe = Pe::new();
    pe.text = noise(7, TEXT_RAW);
    let data = pe.build();
    let targets = [va(TEXT_RVA + 0x40)];
    let mut probe = Budget::default();
    let view = PeView::parse(&data, &mut probe).unwrap();
    let full = scan_direct_sites(&view, &targets, &mut probe).unwrap();
    // A budget that pays for the first block and its candidates but not for
    // the second block.
    for extra in [0u64, 1, 5000] {
        let mut budget = Budget::default();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let block = SCAN_BLOCK as u64 * SCAN_UNITS_PER_BYTE;
        let used = budget.used().work;
        let limits = Limits {
            work: used + block + SCAN_BLOCK as u64 + extra,
            ..Limits::default()
        };
        let mut budget = Budget::new(limits);
        let view2 = PeView::parse(&data, &mut budget).unwrap();
        let _ = view;
        let scan = scan_direct_sites(&view2, &targets, &mut budget).unwrap();
        let stop = scan.stopped.expect("the second block is refused");
        assert_eq!(stop.reached, Some(va(TEXT_RVA + SCAN_BLOCK as u32 - 1)));
        assert!(scan.sites.iter().all(|site| full.sites.contains(site)));
    }
    // Refused before the first block, nothing was reached.
    let mut budget = Budget::default();
    let used = {
        let mut probe = Budget::default();
        PeView::parse(&data, &mut probe).unwrap();
        probe.used().work
    };
    budget = Budget::new(Limits {
        work: used + 10,
        ..budget.limits()
    });
    let view = PeView::parse(&data, &mut budget).unwrap();
    let scan = scan_direct_sites(&view, &targets, &mut budget).unwrap();
    assert_eq!(scan.stopped.map(|stop| stop.reached), Some(None));
    assert!(scan.sites.is_empty());
}

#[test]
fn a_stopped_scan_is_reported_as_an_incomplete_enumeration() {
    let (data, _) = image();
    let mut probe = Budget::default();
    PeView::parse(&data, &mut probe).unwrap();
    // Enough to parse and resolve, not to scan the first block.
    let mut found = false;
    for extra in (0..40_000).step_by(16) {
        let limits = Limits {
            work: probe.used().work + extra,
            ..Limits::default()
        };
        let (out, report) = run(&data, &[hex(va(CALLEE))], CallsOptions::default(), limits);
        let Ok(report) = report else { continue };
        if report.stopped_scan == Some(StoppedScan::Branches) {
            found = true;
            assert!(matches!(
                report.summary.enumeration,
                Enumeration::Interrupted { reached: None, .. }
            ));
            assert!(
                out.contains("no references found before a quota stopped the search"),
                "{out}"
            );
            assert!(
                report
                    .summary
                    .to_string()
                    .contains("enumeration: incomplete")
            );
            break;
        }
    }
    assert!(found);
}

#[test]
fn calls_reads_only_claims() {
    for (name, source) in [
        ("calls.rs", include_str!("../src/calls.rs")),
        ("owner_text.rs", include_str!("../src/owner_text.rs")),
    ] {
        for raw in [
            "Owner::",
            "DecodedAt::",
            "owner_of",
            "decoded_at",
            "with_locator",
            "Locator::",
        ] {
            assert!(!source.contains(raw), "{name} uses {raw}");
        }
    }
}
