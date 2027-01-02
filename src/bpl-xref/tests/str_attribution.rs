#![forbid(unsafe_code)]

//! `str` names the function of a reference from the claims of the session,
//! with the operand and the owner apart, and says no more than they do.

use bpl_xref::analysis::Analysis;
use bpl_xref::cfg::CfgLimits;
use bpl_xref::claim::{AddressClaim, Link, OperandClaim, OperandSite, OwnerClaim};
use bpl_xref::{Budget, Limits, PeView, ReferenceSummary, Va, str_command};

#[path = "support/locate_images.rs"]
mod locate_images;
use locate_images::*;

const LITERAL: u32 = DATA_RVA + 0x10;
const OTHER: u32 = DATA_RVA + 0x40;
const POINTER: u32 = DATA_RVA + 0x80;

fn va(rva: u32) -> u32 {
    (BASE + u64::from(rva)) as u32
}

/// An AnsiString literal (reference count -1, length, text) at `rva`.
fn literal(pe: &mut Pe, rva: u32, text: &[u8]) {
    let at = (rva - DATA_RVA) as usize;
    pe.data[at - 8..at - 4].fill(0xff);
    put32(&mut pe.data, at - 4, text.len() as u32);
    pe.data[at..at + text.len()].copy_from_slice(text);
}

/// `push ebp; mov ebp, esp; mov eax, imm32; pop ebp; ret`, reading `target`.
fn reader(target: u32) -> Vec<u8> {
    let mut body = vec![0x55, 0x8b, 0xec, 0xb8];
    body.extend_from_slice(&target.to_le_bytes());
    body.extend_from_slice(&[0x5d, 0xc3]);
    body
}

struct Run {
    stdout: String,
    summary: Option<String>,
    code_index_builds: u32,
}

/// The text of `summary`, which names a quota exactly when it is incomplete.
fn told(summary: ReferenceSummary) -> String {
    let text = summary.to_string();
    let quota = text.contains("(budget ") || text.contains("not determined for");
    assert_eq!(summary.incomplete(), quota, "{text}");
    text
}

fn run(data: &[u8], needles: &[&str], limits: Option<CfgLimits>) -> Run {
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = match limits {
        Some(limits) => Analysis::with_session_limits(&view, &mut budget, limits),
        None => Analysis::new(&view, &mut budget),
    };
    let needles: Vec<String> = needles.iter().map(|&needle| needle.to_owned()).collect();
    let mut out = Vec::new();
    let report = str_command(&mut out, &mut analysis, &needles).unwrap();
    assert!(report.matched);
    Run {
        stdout: String::from_utf8(out).unwrap(),
        summary: report.references.map(told),
        code_index_builds: analysis.builds().code_index,
    }
}

#[test]
fn an_exclusive_owner_reads_as_the_function() {
    let mut pe = Pe::new();
    literal(&mut pe, LITERAL, b"Hello");
    pe.code(0x1100, &reader(va(LITERAL)));
    pe.export("Reader", 0x1100);
    let run = run(&pe.build(), &["Hello"], None);
    assert_eq!(
        run.stdout,
        format!(
            "'Hello' (cp1252, AnsiString literal) at 0x{:08x}\n    ref 0x{:08x}\n        function 0x{:08x}\n        prev export 0x{:08x} Reader\n",
            va(LITERAL),
            va(0x1104),
            va(0x1100),
            va(0x1100)
        )
    );
    let summary = run.summary.unwrap();
    assert!(
        summary.contains("owners: 1 exclusive, 0 reached"),
        "{summary}"
    );
    assert!(
        summary.contains("operands: 1 read by an instruction"),
        "{summary}"
    );
    assert!(!summary.contains("marked ?"), "{summary}");
}

#[test]
fn a_reached_owner_is_not_called_the_function() {
    // Five starts before the reader, so the window of four candidates
    // leaves one out and exclusivity stays unknown.
    let mut pe = Pe::new();
    literal(&mut pe, LITERAL, b"Hello");
    for function in 0..5 {
        pe.code(0x1100 + 0x10 * function, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    }
    pe.code(0x1150, &reader(va(LITERAL)));
    let run = run(&pe.build(), &["Hello"], None);
    assert!(
        run.stdout.contains(&format!(
            "    ref 0x{:08x}\n        reached from 0x{:08x}, not proven exclusive\n",
            va(0x1154),
            va(0x1150)
        )),
        "{}",
        run.stdout
    );
    assert!(!run.stdout.contains("function 0x"));
    assert!(
        run.summary
            .unwrap()
            .contains("owners: 0 exclusive, 1 reached but not proven exclusive")
    );
}

#[test]
fn a_pointer_no_flow_reads_stays_listed_with_its_mark() {
    // The pointer sits in padding after the function, where no flow goes.
    let mut pe = Pe::new();
    literal(&mut pe, LITERAL, b"Hello");
    pe.code(0x1100, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    pe.code(0x1108, &va(LITERAL).to_le_bytes());
    let run = run(&pe.build(), &["Hello"], None);
    assert!(
        run.stdout.contains(&format!(
            "    ref? 0x{:08x}\n        nearest prologue 0x{:08x}, not checked to reach it\n",
            va(0x1108),
            va(0x1100)
        )),
        "{}",
        run.stdout
    );
    let summary = run.summary.unwrap();
    assert!(summary.contains("1 not recovered"), "{summary}");
    assert!(summary.contains("1 unverified"), "{summary}");
    assert!(summary.contains("a ref marked ?"), "{summary}");
}

#[test]
fn a_refused_owner_keeps_the_structural_lines() {
    let mut pe = Pe::new();
    literal(&mut pe, LITERAL, b"Hello");
    pe.code(0x1100, &reader(va(LITERAL)));
    pe.export("Reader", 0x1100);
    let limits = CfgLimits {
        session_work: 1,
        ..CfgLimits::default()
    };
    let run = run(&pe.build(), &["Hello"], Some(limits));
    assert_eq!(
        run.stdout,
        format!(
            "'Hello' (cp1252, AnsiString literal) at 0x{:08x}\n    ref? 0x{:08x}\n        owner not determined (work budget)\n        nearest prologue 0x{:08x}, not checked to reach it\n        prev export 0x{:08x} Reader\n",
            va(LITERAL),
            va(0x1104),
            va(0x1100),
            va(0x1100)
        )
    );
    let summary = run.summary.unwrap();
    assert!(
        summary.contains("1 not analyzed (budget SessionWork, first at site"),
        "{summary}"
    );
    assert!(!summary.contains("enumeration"), "{summary}");
}

#[test]
fn the_claims_do_not_depend_on_the_order_of_the_needles() {
    // Many readers of two literals, with a session quota that stops the
    // batches partway, so both orders must stop at the same site.
    let mut pe = Pe::new();
    literal(&mut pe, LITERAL, b"Hello");
    literal(&mut pe, OTHER, b"World");
    for function in 0..200u32 {
        let target = if function % 3 == 0 { OTHER } else { LITERAL };
        pe.code(0x1100 + 0x10 * function, &reader(va(target)));
    }
    let data = pe.build();
    let wide = run(&data, &["Hello", "World"], None);
    let mut quota = 1;
    let limits = loop {
        let limits = CfgLimits {
            session_work: quota,
            ..CfgLimits::default()
        };
        let run = run(&data, &["Hello"], Some(limits));
        if run.stdout.contains("reached from") {
            break limits;
        }
        quota *= 2;
    };
    let blocks = |stdout: &str| {
        let mut blocks: Vec<String> = Vec::new();
        for line in stdout.lines() {
            if !line.starts_with(' ') {
                blocks.push(String::new());
            }
            let block = blocks.last_mut().unwrap();
            block.push_str(line);
            block.push('\n');
        }
        blocks.sort();
        blocks
    };
    let forward = run(&data, &["Hello", "World"], Some(limits));
    let backward = run(&data, &["World", "Hello"], Some(limits));
    assert_eq!(blocks(&forward.stdout), blocks(&backward.stdout));
    assert_eq!(forward.summary, backward.summary);
    assert!(
        forward
            .stdout
            .contains("owner not determined (work budget)")
    );
    assert!(forward.stdout.contains("reached from"));
    assert!(!wide.stdout.contains("owner not determined"));
}

/// Adds a base relocation directory in the data section with one HIGHLOW
/// entry per RVA in `rvas`, which must be sorted.
fn relocate(data: &mut [u8], rvas: &[u32]) {
    const DIRECTORY: u32 = DATA_RVA + 0x600;
    let mut directory = Vec::new();
    let mut pages: Vec<u32> = rvas.iter().map(|rva| rva & !0xfff).collect();
    pages.dedup();
    for page in pages {
        let mut words: Vec<u16> = rvas
            .iter()
            .filter(|rva| *rva & !0xfff == page)
            .map(|rva| 0x3000 | (rva & 0xfff) as u16)
            .collect();
        if words.len() % 2 == 1 {
            words.push(0);
        }
        directory.extend_from_slice(&page.to_le_bytes());
        directory.extend_from_slice(&(8 + 2 * words.len() as u32).to_le_bytes());
        for word in words {
            directory.extend_from_slice(&word.to_le_bytes());
        }
    }
    let at = HEADERS + TEXT_RAW + (DIRECTORY - DATA_RVA) as usize;
    data[at..at + directory.len()].copy_from_slice(&directory);
    put32(data, OPTIONAL + 96 + 5 * 8, DIRECTORY);
    put32(data, OPTIONAL + 96 + 5 * 8 + 4, directory.len() as u32);
}

/// `str` with a parent budget of `work` units, or `None` when a quota stops it.
fn run_with_work(data: &[u8], work: u64) -> Option<Run> {
    let mut budget = Budget::new(Limits {
        work,
        ..Limits::default()
    });
    let view = PeView::parse(data, &mut budget).ok()?;
    let mut analysis = Analysis::new(&view, &mut budget);
    let mut out = Vec::new();
    let report = str_command(&mut out, &mut analysis, &["Hello".to_owned()]).ok()?;
    Some(Run {
        stdout: String::from_utf8(out).unwrap(),
        summary: report.references.map(told),
        code_index_builds: analysis.builds().code_index,
    })
}

#[test]
fn the_lines_are_paid_before_the_claims() {
    // The smallest parent budget that prints the lines does not pay for the
    // claims, and the lines come without owners, every reference in code
    // marked and the pointer in data not. From there on, every
    // larger budget prints them too, with the owners that it pays.
    let mut pe = Pe::new();
    literal(&mut pe, LITERAL, b"Hello");
    let mut sites = Vec::new();
    for function in 0..20u32 {
        pe.code(0x1100 + 0x10 * function, &reader(va(LITERAL)));
        sites.push(0x1104 + 0x10 * function);
    }
    pe.export("Reader", 0x1100);
    put32(&mut pe.data, (POINTER - DATA_RVA) as usize, va(LITERAL));
    sites.push(POINTER);
    let mut data = pe.build();
    relocate(&mut data, &sites);
    let pointer = format!("    ptr 0x{:08x}\n", va(POINTER));
    let wide = run_with_work(&data, Limits::default().work).unwrap();
    assert_eq!(wide.stdout.matches(&pointer).count(), 1, "{}", wide.stdout);
    assert_eq!(
        wide.stdout.matches("    ref 0x").count(),
        20,
        "{}",
        wide.stdout
    );
    assert!(
        !wide
            .summary
            .as_ref()
            .unwrap()
            .contains("not analyzed (budget")
    );
    let (mut low, mut high) = (0, Limits::default().work);
    while low + 1 < high {
        let mid = low + (high - low) / 2;
        if run_with_work(&data, mid).is_some() {
            high = mid;
        } else {
            low = mid;
        }
    }
    let least = run_with_work(&data, high).unwrap();
    assert_eq!(least.code_index_builds, 0);
    assert!(
        least
            .summary
            .as_ref()
            .unwrap()
            .starts_with("bpl-xref: owners: not determined for 20 references in code"),
        "{:?}",
        least.summary
    );
    // No operand was confirmed, so no reference in code reads as one.
    assert_eq!(
        least.stdout.matches("    ref? 0x").count(),
        20,
        "{}",
        least.stdout
    );
    assert!(!least.stdout.contains("    ref 0x"), "{}", least.stdout);
    // Nor is a pointer in data, whose mark only a reference in code takes.
    assert_eq!(
        least.stdout.matches(&pointer).count(),
        1,
        "{}",
        least.stdout
    );
    assert!(!least.stdout.contains("ptr?"), "{}", least.stdout);
    assert_eq!(least.stdout.matches("nearest prologue").count(), 20);
    for owner in [
        "function",
        "reached from",
        "owner not determined",
        "probably in",
    ] {
        assert!(!least.stdout.contains(owner), "{}", least.stdout);
    }
    let mut attributed = false;
    let mut work = high;
    while !attributed {
        let run = run_with_work(&data, work).unwrap_or_else(|| panic!("failed at {work}"));
        let summary = run.summary.unwrap();
        attributed =
            !summary.contains("not determined for") && !summary.contains("not analyzed (budget");
        work += 61;
    }
    assert_eq!(run_with_work(&data, work).unwrap().stdout, wide.stdout);
}

#[test]
fn a_literal_without_references_in_code_builds_no_code_index() {
    // Without relocations only code is scanned for the pointer, and none
    // holds it.
    let mut pe = Pe::new();
    literal(&mut pe, LITERAL, b"Hello");
    pe.code(0x1100, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    let run = run(&pe.build(), &["Hello"], None);
    assert!(
        run.stdout.ends_with("    no direct references\n"),
        "{}",
        run.stdout
    );
    assert_eq!(run.code_index_builds, 0);
    assert!(run.summary.is_none());
}

/// A guard on the source of the renderer only.
/// `each_reference_prints_the_evidence_of_its_claim` checks the behavior.
#[test]
fn the_reference_lines_go_through_the_claims() {
    let describe = include_str!("../src/commands/describe.rs");
    for raw in [
        "Owner::",
        "DecodedAt::",
        "owner_of",
        "decoded_at",
        "with_locator",
        "Locator::",
    ] {
        assert!(!describe.contains(raw), "describe.rs uses {raw}");
    }
}

/// `count` functions without a prologue, each `mov eax, imm32; jmp eax`
/// reading the literal, called by one function after them, in an image
/// without exports. No reference has a structural line, so its owner line
/// alone pays for the vector of its lines.
fn without_structural_lines(count: u32) -> Vec<u8> {
    let mut pe = Pe::new();
    literal(&mut pe, LITERAL, b"Hello");
    let mut caller = vec![0x55, 0x8b, 0xec];
    for function in 0..count {
        let at = 0x1000 + 8 * function;
        let mut body = vec![0xb8];
        body.extend_from_slice(&va(LITERAL).to_le_bytes());
        body.extend_from_slice(&[0xff, 0xe0]);
        pe.code(at, &body);
        let next = 0x2000 + 3 + 5 * (function + 1);
        caller.push(0xe8);
        caller.extend_from_slice(&at.wrapping_sub(next).to_le_bytes());
    }
    caller.extend_from_slice(&[0x5d, 0xc3]);
    pe.code(0x2000, &caller);
    pe.build()
}

#[test]
fn owner_lines_without_structural_lines_fit_what_was_paid() {
    // Printing runs on a budget limited to what was paid, so a line that
    // costs more than its bound fails the command here, in every profile.
    for count in [1, 2, 5, 64, 300] {
        let run = run(&without_structural_lines(count), &["Hello"], None);
        assert_eq!(
            run.stdout.matches("probably in 0x").count(),
            count as usize,
            "{}",
            run.stdout
        );
        assert!(!run.stdout.contains("nearest prologue"), "{}", run.stdout);
        assert!(!run.stdout.contains("export"), "{}", run.stdout);
    }
}

/// Two weak starts whose flows both run into the reader, `push ebp; mov ebp,
/// esp; nop` at 0x1100 and again at 0x1104, then `mov eax, imm32; pop ebp;
/// ret` at 0x1108. Neither is stronger, so the owner is in conflict.
fn conflict_image() -> Vec<u8> {
    let mut pe = Pe::new();
    literal(&mut pe, LITERAL, b"Hello");
    let mut body = vec![0x55, 0x8b, 0xec, 0x90, 0x55, 0x8b, 0xec, 0x90, 0xb8];
    body.extend_from_slice(&va(LITERAL).to_le_bytes());
    body.extend_from_slice(&[0x5d, 0xc3]);
    pe.code(0x1100, &body);
    pe.build()
}

#[test]
fn two_owners_of_the_same_strength_disagree() {
    let run = run(&conflict_image(), &["Hello"], None);
    assert!(
        run.stdout.contains(&format!(
            "    ref 0x{:08x}\n        owners disagree (0x{:08x} or 0x{:08x})\n",
            va(0x1109),
            va(0x1104),
            va(0x1100)
        )),
        "{}",
        run.stdout
    );
    assert!(!run.stdout.contains("function 0x"), "{}", run.stdout);
    assert!(
        run.summary.unwrap().contains(", 1 in conflict,"),
        "{}",
        run.stdout
    );
}

#[test]
fn a_flow_with_an_open_path_is_only_probable() {
    let run = run(&without_structural_lines(1), &["Hello"], None);
    assert_eq!(
        run.stdout,
        format!(
            "'Hello' (cp1252, AnsiString literal) at 0x{:08x}\n    ref? 0x{:08x}\n        probably in 0x{:08x} (flow with an open path, not verified)\n",
            va(LITERAL),
            va(0x1001),
            va(0x1000)
        )
    );
    assert!(run.summary.unwrap().contains(", 1 probable,"));
}

/// A pointer to the literal after a lone `ret`, with no start and no
/// prologue before it and no exports.
fn not_recovered_image() -> Vec<u8> {
    let mut pe = Pe::new();
    literal(&mut pe, LITERAL, b"Hello");
    pe.code(0x1100, &[0xc3, 0xcc, 0xcc, 0xcc]);
    pe.code(0x1104, &va(LITERAL).to_le_bytes());
    pe.build()
}

#[test]
fn a_site_no_flow_holds_without_a_prologue_gets_no_owner_line() {
    // The Python reference without a decoder prints no owner line there
    // either, as no prologue comes before the site.
    let run = run(&not_recovered_image(), &["Hello"], None);
    assert_eq!(
        run.stdout,
        format!(
            "'Hello' (cp1252, AnsiString literal) at 0x{:08x}\n    ref? 0x{:08x}\n",
            va(LITERAL),
            va(0x1104)
        )
    );
    let summary = run.summary.unwrap();
    assert!(summary.contains(", 1 not recovered,"), "{summary}");
    assert!(summary.contains("1 unverified"), "{summary}");
}

/// The owner line that a claim gives, written apart from the renderer.
fn expected_owner(claim: &AddressClaim<OperandClaim>) -> Option<String> {
    let hex = |va: Va| format!("0x{:08x}", va.0);
    Some(match claim.owner {
        OwnerClaim::Exclusive {
            start,
            link: Link::Flow,
            ..
        } => format!("function {}", hex(start)),
        OwnerClaim::Exclusive {
            start,
            link: Link::FrameStub { handler },
            ..
        } => format!(
            "function {}, in the stub of its exception frame at {}",
            hex(start),
            hex(handler)
        ),
        OwnerClaim::Reached {
            start,
            link: Link::Flow,
            ..
        } => format!("reached from {}, not proven exclusive", hex(start)),
        OwnerClaim::Reached {
            start,
            link: Link::FrameStub { handler },
            ..
        } => format!(
            "in the stub of an exception frame of {} at {}, not proven exclusive",
            hex(start),
            hex(handler)
        ),
        OwnerClaim::Conflict { first, second, .. } => {
            format!("owners disagree ({} or {})", hex(first), hex(second))
        }
        OwnerClaim::Probable { start, .. } => format!("probably in {} (", hex(start)),
        OwnerClaim::NotAnalyzed { .. } => "owner not determined (".to_owned(),
        OwnerClaim::NotRecovered { .. } | OwnerClaim::NotCode(_) => return None,
    })
}

/// Checks that every reference in code of `str` prints the mark and the
/// owner line of its claim, asked from a session of its own.
fn assert_lines_follow_the_claims(data: &[u8]) {
    let printed = run(data, &["Hello"], None).stdout;
    let lines: Vec<&str> = printed.lines().collect();
    let mut sites = Vec::new();
    for (at, line) in lines.iter().enumerate() {
        let Some(rest) = line.strip_prefix("    ref") else {
            continue;
        };
        let (marked, address) = match rest.strip_prefix('?') {
            Some(address) => (true, address),
            None => (false, rest),
        };
        let site = u64::from_str_radix(address.trim_start_matches(" 0x"), 16).unwrap();
        sites.push((Va(site), marked, lines.get(at + 1).copied().unwrap_or("")));
    }
    assert!(!sites.is_empty(), "{printed}");
    let mut budget = Budget::default();
    let view = PeView::parse(data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let target = Va(u64::from(va(LITERAL)));
    let asked: Vec<OperandSite> = sites
        .iter()
        .map(|&(site, ..)| OperandSite { site, target })
        .collect();
    let claims = analysis.operand_claims(&asked).unwrap().claims;
    for (&(site, marked, next), claim) in sites.iter().zip(&claims) {
        assert_eq!(marked, !claim.site.is_confirmed(), "{site:?} {claim:?}");
        let next = next.trim_start();
        match expected_owner(claim) {
            Some(owner) => assert!(next.starts_with(&owner), "{next} for {claim:?}"),
            None => assert!(
                next.is_empty()
                    || next.starts_with("nearest prologue")
                    || next.contains(" export "),
                "{next} for {claim:?}"
            ),
        }
    }
}

#[test]
fn each_reference_prints_the_evidence_of_its_claim() {
    let mut exclusive = Pe::new();
    literal(&mut exclusive, LITERAL, b"Hello");
    exclusive.code(0x1100, &reader(va(LITERAL)));
    exclusive.export("Reader", 0x1100);
    let mut reached = Pe::new();
    literal(&mut reached, LITERAL, b"Hello");
    for function in 0..5 {
        reached.code(0x1100 + 0x10 * function, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    }
    reached.code(0x1150, &reader(va(LITERAL)));
    reached.code(0x1160, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    reached.code(0x1168, &va(LITERAL).to_le_bytes());
    for data in [
        exclusive.build(),
        reached.build(),
        conflict_image(),
        not_recovered_image(),
        without_structural_lines(3),
    ] {
        assert_lines_follow_the_claims(&data);
    }
}

#[test]
fn an_owner_that_only_a_call_gives_says_so_below_its_line() {
    let mut pe = Pe::new();
    literal(&mut pe, LITERAL, b"Hello");
    pe.export("Caller", 0x1100);
    // call 0x1120; ret
    pe.code(0x1100, &[0xe8, 0x1b, 0x00, 0x00, 0x00, 0xc3]);
    // Constants that end as no function does.
    pe.code(0x1115, b"\x0aABCDEFGHIJ");
    pe.code(0x1120, &reader(va(LITERAL)));
    let run = run(&pe.build(), &["Hello"], None);
    assert_eq!(
        run.stdout,
        format!(
            "'Hello' (cp1252, AnsiString literal) at 0x{:08x}\n    ref 0x{:08x}\n        function 0x{:08x}\n        only a call or a jump says a function starts there\n        prev export 0x{:08x} Caller\n",
            va(LITERAL),
            va(0x1124),
            va(0x1120),
            va(0x1100)
        )
    );
}
