#![forbid(unsafe_code)]

//! The `calls` command over generated images, with the scan, the claims that
//! keep, mark or drop each site, and the budget.

use bpl_xref::analysis::{Analysis, BranchSite, Enumeration};
use bpl_xref::cfg::{CfgLimits, CfgResource};
use bpl_xref::claim::SiteClaim;
use bpl_xref::locate::Exhaustion;
use bpl_xref::sites::{
    BranchForm, DirectSite, ORDER_WORK, SCAN_BLOCK, SCAN_UNITS_PER_BYTE, scan_direct_sites,
};
use bpl_xref::{
    Budget, CallsError, CallsOptions, CallsReport, Limits, PeView, StoppedScan, Va, calls_command,
    parse_hex_address, parse_hex_int,
};

#[path = "support/locate_images.rs"]
mod locate_images;
use locate_images::*;

#[path = "support/exception_images.rs"]
mod exception_images;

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

/// `calls` of `args` over `data`, with the default budget.
fn output(data: &[u8], args: &[String]) -> String {
    let (out, report) = run(data, args, CallsOptions::default(), Limits::default());
    report.unwrap();
    out
}

const NO_RELOCATIONS: &str =
    "no relocation table: pointers are matching values in code, some may be unrelated numbers\n";
const MARKED: &str = "a call or jump marked ? was found in the bytes only, since no complete flow of its function confirms an instruction there, so it may be part of another instruction\n";

/// `CALLEE` alone, for images that add their callers.
fn callee() -> Pe {
    let mut pe = Pe::new();
    pe.code(CALLEE, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    pe
}

/// A function at `at` with a prologue, a call to `CALLEE` and `tail`.
fn caller(pe: &mut Pe, at: u32, tail: &[u8]) {
    pe.code(at, &[0x55, 0x8b, 0xec]);
    pe.code(
        at + 3,
        &rel32(&[0xe8], va(at + 3).0 as u32, va(CALLEE).0 as u32),
    );
    pe.code(at + 8, tail);
}

/// Each owner level gives its own line, and only an exclusive owner reads
/// `function 0x...`.
#[test]
fn every_owner_level_has_its_own_line() {
    let target = [hex(va(CALLEE))];
    let block = |site: u32, mark: &str, owner: String| {
        format!(
            "{NO_RELOCATIONS}0x{:08x}\n    call{mark} 0x{:08x}\n        {owner}\n",
            va(CALLEE).0,
            va(site).0
        )
    };

    // A start before the caller leaves `jmp eax` open, so it could reach the
    // call too.
    let mut pe = callee();
    caller(&mut pe, START, &[0x5d, 0xc3]);
    pe.code(START - 16, &[0x55, 0x8b, 0xec, 0xff, 0xe0]);
    assert_eq!(
        output(&pe.build(), &target),
        block(
            START + 3,
            "",
            format!("reached from 0x{:08x}, not proven exclusive", va(START).0)
        )
    );

    // The caller itself leaves `jmp eax` open after the call, so its flow
    // holds the call but proves nothing.
    let mut pe = callee();
    caller(
        &mut pe,
        START,
        &[0x85, 0xc0, 0x74, 0x02, 0xff, 0xe0, 0x5d, 0xc3],
    );
    assert_eq!(
        output(&pe.build(), &target),
        block(
            START + 3,
            "?",
            format!(
                "probably in 0x{:08x} (flow with an open path, not verified)",
                va(START).0
            )
        ) + MARKED
    );

    // Another start jumps into the body of the caller, so two exact flows
    // of the same strength hold the call.
    let mut pe = callee();
    pe.code(START - 16, &[0x55, 0x8b, 0xec, 0xeb, 0x0e]);
    caller(&mut pe, START, &[0x5d, 0xc3]);
    assert_eq!(
        output(&pe.build(), &target),
        block(
            START + 3,
            "",
            format!(
                "owners disagree (0x{:08x} or 0x{:08x})",
                va(START).0,
                va(START - 16).0
            )
        )
    );
}

const MARKED_POINTER: &str = "a ptr marked ? lies in code where no complete flow confirms an instruction whose operand holds the address, so it may be data or part of another instruction\n";

/// A pointer is plain when an exact flow confirms an instruction whose
/// operand encodes the target, here `call [slot]` of an import, and marked
/// when the value only matches, here the displacement of a `call` read as
/// an absolute address. Both count in the site summary.
#[test]
fn a_pointer_is_marked_unless_an_instruction_reads_it() {
    const SLOT: u32 = 0x4900;
    const IMPORTER: u32 = 0x1300;
    const LOOKALIKE: u32 = 0x1200;
    let mut pe = callee();
    pe.import = Some(("Sleep".to_owned(), SLOT));
    pe.code(IMPORTER, &[0x55, 0x8b, 0xec, 0xff, 0x15]);
    pe.code(IMPORTER + 5, &(va(SLOT).0 as u32).to_le_bytes());
    pe.code(IMPORTER + 9, &[0x5d, 0xc3]);
    // `call` whose displacement bytes are the address of `CALLEE`.
    pe.code(LOOKALIKE, &[0x55, 0x8b, 0xec, 0xe8]);
    pe.code(LOOKALIKE + 4, &(va(CALLEE).0 as u32).to_le_bytes());
    pe.code(LOOKALIKE + 8, &[0x5d, 0xc3]);
    let (out, report) = run(
        &pe.build(),
        &[hex(va(SLOT)), hex(va(CALLEE))],
        CallsOptions::default(),
        Limits::default(),
    );
    assert_eq!(
        out,
        format!(
            "{NO_RELOCATIONS}0x{:08x}\n    ptr 0x{:08x}\n        function 0x{:08x}\n\
             0x{:08x}\n    ptr? 0x{:08x}\n        function 0x{:08x}\n{MARKED_POINTER}",
            va(SLOT).0,
            va(IMPORTER + 5).0,
            va(IMPORTER).0,
            va(CALLEE).0,
            va(LOOKALIKE + 4).0,
            va(LOOKALIKE).0,
        )
    );
    let sites = report.unwrap().summary.attribution.sites;
    assert_eq!(
        (sites.confirmed.total(), sites.unverified, sites.omitted),
        (1, 1, 0)
    );
}

/// Sites at the edges of the scan. A `jmp` in the padding after a `ret`,
/// a `jcc rel32` that ends at the last byte of the section (which the
/// Python scan misses) and a `call` in its last five bytes are kept and
/// marked. A `call` out of the image is found by its 32-bit target, and a
/// target above 32 bits has no site.
#[test]
fn the_edges_of_the_scan_keep_their_sites() {
    let end = TEXT_RVA + TEXT_RAW as u32;
    let outside = 0xffff_0000u32;
    let mut pe = callee();
    pe.code(START, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    pe.code(
        START + 5,
        &rel32(&[0xe9], va(START + 5).0 as u32, va(CALLEE).0 as u32),
    );
    pe.code(0x1200, &[0x55, 0x8b, 0xec]);
    pe.code(0x1203, &rel32(&[0xe8], va(0x1203).0 as u32, outside));
    pe.code(0x1208, &[0x5d, 0xc3]);
    pe.code(
        end - 11,
        &rel32(&[0x0f, 0x84], va(end - 11).0 as u32, va(CALLEE).0 as u32),
    );
    pe.code(
        end - 5,
        &rel32(&[0xe8], va(end - 5).0 as u32, va(CALLEE).0 as u32),
    );
    let args = [
        hex(va(CALLEE)),
        format!("{outside:x}"),
        format!("1{outside:08x}"),
    ];
    let nearest = |start: u32| {
        format!(
            "        nearest prologue 0x{:08x}, not checked to reach it\n",
            va(start).0
        )
    };
    assert_eq!(
        output(&pe.build(), &args),
        format!(
            "{NO_RELOCATIONS}0x{:08x}\n    jmp? 0x{:08x}\n{}    je? 0x{:08x}\n{}    call? 0x{:08x}\n{}\
             0x{outside:08x}\n    call 0x{:08x}\n        function 0x{:08x}\n\
             0x1{outside:08x}\n    no references (it may only be reached through a register or a table built at run time)\n\
             {MARKED}",
            va(CALLEE).0,
            va(START + 5).0,
            nearest(START),
            va(end - 11).0,
            nearest(0x1200),
            va(end - 5).0,
            nearest(0x1200),
            va(0x1203).0,
            va(0x1200).0,
        )
    );
}

/// The scan reads a section in blocks of `SCAN_BLOCK` bytes, and a call that
/// starts in one block and ends in the next is a site like any other.
#[test]
fn a_call_across_two_blocks_of_the_scan_is_listed() {
    // Where the second block of the executable section starts.
    let limit = TEXT_RVA + SCAN_BLOCK as u32;
    let start = limit - 0x20;
    // Each place from which the five bytes of the call cross the limit.
    for before in 1..=4 {
        let site = limit - before;
        let mut pe = callee();
        pe.code(start, &[0x55, 0x8b, 0xec]);
        pe.code(start + 3, &vec![0x90; (site - start - 3) as usize]);
        pe.code(
            site,
            &rel32(&[0xe8], va(site).0 as u32, va(CALLEE).0 as u32),
        );
        pe.code(site + 5, &[0x5d, 0xc3]);
        assert_eq!(
            output(&pe.build(), &[hex(va(CALLEE))]),
            format!(
                "{NO_RELOCATIONS}0x{:08x}\n    call 0x{:08x}\n        function 0x{:08x}\n",
                va(CALLEE).0,
                va(site).0,
                va(start).0,
            ),
            "{before} bytes before the limit"
        );
    }
}

/// A conditional branch of 32 bits, at each place around the limit between two
/// blocks of the scan, is a site.
#[test]
fn a_conditional_branch_across_two_blocks_of_the_scan_is_a_site() {
    let limit = TEXT_RVA + SCAN_BLOCK as u32;
    // From the branch that ends at the limit to the one that starts at it.
    for before in 0..=6 {
        let site = limit - before;
        let mut pe = callee();
        pe.code(
            site,
            &rel32(&[0x0f, 0x84], va(site).0 as u32, va(CALLEE).0 as u32),
        );
        let mut budget = Budget::default();
        let data = pe.build();
        let view = PeView::parse(&data, &mut budget).unwrap();
        let scan = scan_direct_sites(&view, &[va(CALLEE)], &mut budget).unwrap();
        assert_eq!(
            scan.sites,
            [DirectSite {
                site: va(site),
                target: va(CALLEE),
                form: BranchForm::Jcc32 { condition: 4 },
            }],
            "{before} bytes before the limit"
        );
    }
}

/// The same for the two branches of 8 bits, whose displacement may be the
/// first byte of the next block.
#[test]
fn a_short_branch_across_two_blocks_of_the_scan_is_a_site() {
    let limit = TEXT_RVA + SCAN_BLOCK as u32;
    let target = va(limit + 0x40);
    for (opcode, form) in [
        (0xeb, BranchForm::Jmp8),
        (0x74, BranchForm::Jcc8 { condition: 4 }),
    ] {
        // From the branch that ends at the limit to the one that starts at it.
        for before in 0..=2 {
            let site = limit - before;
            let mut pe = Pe::new();
            pe.code(site, &[opcode, (target.0 - va(site + 2).0) as u8]);
            let mut budget = Budget::default();
            let data = pe.build();
            let view = PeView::parse(&data, &mut budget).unwrap();
            let scan = scan_direct_sites(&view, &[target], &mut budget).unwrap();
            assert_eq!(
                scan.sites,
                [DirectSite {
                    site: va(site),
                    target,
                    form,
                }],
                "{opcode:#x} {before} bytes before the limit"
            );
        }
    }
}

/// Each executable section is scanned, and its code has flows of its own.
#[test]
fn every_executable_section_is_scanned() {
    let site = DATA_RVA + 0x13;
    let mut pe = callee();
    pe.data[0x10..0x13].copy_from_slice(&[0x55, 0x8b, 0xec]);
    pe.data[0x13..0x18].copy_from_slice(&rel32(&[0xe8], va(site).0 as u32, va(CALLEE).0 as u32));
    pe.data[0x18..0x1a].copy_from_slice(&[0x5d, 0xc3]);
    let mut data = pe.build();
    // The second section header, executable like the first.
    put32(&mut data, OPTIONAL + 96 + 16 * 8 + 40 + 36, 0x6000_0020);
    assert_eq!(
        output(&data, &[hex(va(CALLEE))]),
        format!(
            "{NO_RELOCATIONS}0x{:08x}\n    call 0x{:08x}\n        function 0x{:08x}\n",
            va(CALLEE).0,
            va(site).0,
            va(DATA_RVA + 0x10).0,
        )
    );
}

/// An `E8` in the jump table of a function, proven to lie in table data
/// because every entry carries a relocation, is left out, and the target says
/// it has no references.
#[test]
fn a_site_in_a_jump_table_is_dropped_as_table_data() {
    const TABLE: u32 = 0x1210;
    let mut pe = callee();
    // `cmp eax, 3; ja default; jmp [eax*4+TABLE]`.
    pe.code(0x1200, &[0x55, 0x8b, 0xec, 0x83, 0xf8, 0x03, 0x77, 0x58]);
    pe.code(0x1208, &[0xff, 0x24, 0x85]).pointer(0x120b, TABLE);
    // The first entry starts with `E8`.
    for (case, body) in [0x12e8u32, 0x1250, 0x1254, 0x1258].into_iter().enumerate() {
        pe.pointer(TABLE + 4 * case as u32, body);
        pe.code(body, &[0x5d, 0xc3]);
    }
    pe.code(0x1260, &[0x5d, 0xc3]);
    let data = pe.build();
    let at = HEADERS + (TABLE - TEXT_RVA) as usize;
    assert_eq!(data[at], 0xe8);
    let relative = i32::from_le_bytes(data[at + 1..at + 5].try_into().unwrap());
    let target = Va(u64::from(
        (va(TABLE + 5).0 as u32).wrapping_add(relative as u32),
    ));

    let mut budget = Budget::default();
    let view = PeView::parse(&data, &mut budget).unwrap();
    let mut analysis = Analysis::new(&view, &mut budget);
    let claims = analysis
        .branch_claims(&[BranchSite {
            site: va(TABLE),
            target,
        }])
        .unwrap();
    assert!(
        matches!(claims.claims[0].site, SiteClaim::InsideData { start, .. } if start == va(TABLE)),
        "{:?}",
        claims.claims[0]
    );

    let (out, report) = run(
        &data,
        &[hex(target)],
        CallsOptions::default(),
        Limits::default(),
    );
    assert_eq!(
        out,
        format!(
            "0x{:08x}\n    no references (it may only be reached through a register or a table built at run time)\n",
            target.0
        )
    );
    let sites = report.unwrap().summary.attribution.sites;
    assert_eq!((sites.omitted, sites.unverified), (1, 0));
}

/// An export and the hex forms of its address are one target.
#[test]
fn an_export_and_its_address_are_one_target() {
    let mut pe = callee();
    caller(&mut pe, START, &[0x5d, 0xc3]);
    pe.export("Callee", CALLEE);
    let data = pe.build();
    let block = output(&data, &["Callee".to_owned()]);
    let args = [
        hex(va(CALLEE)),
        "Callee".to_owned(),
        format!("0x{}", hex(va(CALLEE))),
    ];
    assert_eq!(output(&data, &args), block);
    let targets = block.lines().filter(|line| line.starts_with("0x")).count();
    assert_eq!(targets, 1, "{block}");
    assert!(
        block.contains(&format!("    call 0x{:08x}\n", va(START + 3).0)),
        "{block}"
    );
}

/// The function at `FRAME` of a stub image, with a try/finally whose stub
/// starts at `HANDLER` with `jmp @HandleFinally`, followed by a short jump
/// back to the finally body. Returns the finally body.
fn frame(code: &mut exception_images::Code) -> u32 {
    code.at(FRAME, &[0x55, 0x8b, 0xec]);
    let pc = code.open(FRAME + 3);
    let pc = code.at(pc, &[0x90; 4]);
    let push = code.close(pc);
    let body = push + 5;
    let terminal = code.at(body, &[0xb0, 0xb8, 0x90]);
    assert_eq!(terminal + 1, HANDLER);
    code.at(terminal, &[0xc3]);
    code.stub(HANDLER, exception_images::Rtl::HandleFinally);
    let cont = code.short(HANDLER + 5, 0xeb, body);
    code.push(push, cont);
    code.at(cont, &[0x5d, 0xc3]);
    code.set_handler(FRAME + 3, HANDLER);
    body
}

const FRAME: u32 = 0x1200;
const HANDLER: u32 = 0x1226;

fn stub_va(rva: u32) -> Va {
    Va(u64::from(exception_images::BASE + rva))
}

/// A site in the stub of an exception frame is linked to the frame, which
/// is not reach. The stub start is confirmed by its jump to the target, the
/// jump after it, to another destination, is not.
#[test]
fn a_stub_site_names_the_frame_and_says_it() {
    use exception_images::{Code, Mode, Rtl, image};
    let mut code = Code::new(Mode::Signature);
    let body = frame(&mut code);
    let handle = stub_va(code.rtl(Rtl::HandleFinally));
    let args = [hex(handle), hex(stub_va(body))];
    let expected = |owner: &str| {
        format!(
            "{NO_RELOCATIONS}0x{:08x}\n    jmp 0x{:08x}\n        {owner}\n\
             0x{:08x}\n    jmp? 0x{:08x}\n        {owner}\n{MARKED}",
            handle.0,
            stub_va(HANDLER).0,
            stub_va(body).0,
            stub_va(HANDLER + 5).0,
        )
    };
    assert_eq!(
        output(&image(&code, None), &args),
        expected(&format!(
            "function 0x{:08x}, in the stub of its exception frame at 0x{:08x}",
            stub_va(FRAME).0,
            stub_va(HANDLER).0
        ))
    );
    // A start before the frame leaves a path open, so the frame is not
    // proven the only one.
    code.at(0x1100, &[0x55, 0x8b, 0xec, 0xff, 0xe0]);
    assert_eq!(
        output(&image(&code, None), &args),
        expected(&format!(
            "in the stub of an exception frame of 0x{:08x} at 0x{:08x}, not proven exclusive",
            stub_va(FRAME).0,
            stub_va(HANDLER).0
        ))
    );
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
    assert!(
        matches!(report, Err(CallsError::Unknown { ref argument, .. }) if argument == "'Missing'")
    );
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
    // Negative and wide values keep the text of the reference, and only
    // the ones that are not negative and fit in 64 bits are addresses.
    for (text, python, address) in [
        ("-1", "0x-0000001", None),
        ("-0", "0x00000000", Some(0)),
        ("-0x_1F", "0x-000001f", None),
        (" -1_0 ", "0x-0000010", None),
        ("0000401000", "0x00401000", Some(0x40_1000)),
        ("123456789", "0x123456789", Some(0x1_2345_6789)),
        ("ffffffffffffffff", "0xffffffffffffffff", Some(u64::MAX)),
        ("10000000000000000", "0x10000000000000000", None),
    ] {
        let value = parse_hex_int(text).unwrap();
        assert_eq!(value.python_text(), python, "{text:?}");
        assert_eq!(value.address(), address, "{text:?}");
    }
    for text in ["--1", "+-1", "- 1", "-", "0x-1", "-g"] {
        assert_eq!(parse_hex_int(text), None, "{text:?}");
    }
}

/// A negative or wide value is a target with no site, as in the reference.
#[test]
fn a_value_beyond_64_bits_is_a_target_without_sites() {
    let (data, _) = image();
    let args = [
        "-1".to_owned(),
        "10000000000000000".to_owned(),
        "-1".to_owned(),
    ];
    let no = "    no references (it may only be reached through a register or a table built at run time)\n";
    assert_eq!(
        output(&data, &args),
        format!("{NO_RELOCATIONS}0x-0000001\n{no}0x10000000000000000\n{no}")
    );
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
            "    call? 0x{:08x}\n        owner not determined (work budget)\n        \
             nearest prologue 0x{:08x}, not checked to reach it\n",
            va(START + 3).0,
            va(START).0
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

/// Targets with every kind of site line, `CALLEE` with a `call`, a second
/// callee with a `jcc` and a `jmp` only, an import slot with a `ptr` only,
/// and one target without sites.
fn mixed_image() -> (Vec<u8>, Vec<String>) {
    const SLOT: u32 = 0x4900;
    const IMPORTER: u32 = 0x1300;
    const JUMPER: u32 = 0x1400;
    const NOWHERE: u32 = 0x1500;
    const SECOND: u32 = 0x1600;
    let mut pe = callee();
    caller(&mut pe, START, &[0x5d, 0xc3]);
    pe.import = Some(("Sleep".to_owned(), SLOT));
    pe.code(IMPORTER, &[0x55, 0x8b, 0xec, 0xff, 0x15]);
    pe.code(IMPORTER + 5, &(va(SLOT).0 as u32).to_le_bytes());
    pe.code(IMPORTER + 9, &[0x5d, 0xc3]);
    // `test eax, eax; je SECOND; jmp SECOND`.
    pe.code(JUMPER, &[0x55, 0x8b, 0xec, 0x85, 0xc0]);
    pe.code(
        JUMPER + 5,
        &rel32(&[0x0f, 0x84], va(JUMPER + 5).0 as u32, va(SECOND).0 as u32),
    );
    pe.code(
        JUMPER + 11,
        &rel32(&[0xe9], va(JUMPER + 11).0 as u32, va(SECOND).0 as u32),
    );
    pe.code(NOWHERE, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    pe.code(SECOND, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    let args = vec![
        hex(va(CALLEE)),
        hex(va(SECOND)),
        hex(va(SLOT)),
        hex(va(NOWHERE)),
    ];
    (pe.build(), args)
}

/// A line of a site, as `run_calls` prints it, whatever its kind.
fn is_site_line(line: &str) -> bool {
    let Some(rest) = line.strip_prefix("    ") else {
        return false;
    };
    let Some((kind, address)) = rest.split_once(' ') else {
        return false;
    };
    let kind = kind.strip_suffix('?').unwrap_or(kind);
    !kind.is_empty()
        && kind.bytes().all(|byte| byte.is_ascii_lowercase())
        && address.len() == 10
        && address.starts_with("0x")
        && address[2..].bytes().all(|byte| byte.is_ascii_hexdigit())
}

/// The sites listed for each target, and the lines that close its list.
fn blocks(out: &str) -> Vec<(String, usize, Vec<&str>)> {
    let mut blocks: Vec<(String, usize, Vec<&str>)> = Vec::new();
    for line in out.lines() {
        if line.starts_with("0x") {
            blocks.push((line.to_owned(), 0, Vec::new()));
        } else if let Some(block) = blocks.last_mut() {
            if is_site_line(line) {
                block.1 += 1;
            } else if line.starts_with("    ") && !line.starts_with("        ") {
                block.2.push(line);
            }
        }
    }
    blocks
}

/// Under every parent work and memory limit, the command either fails or
/// prints only what its evidence allows. An interrupted enumeration never
/// reads as an absence of references, every target that lists sites says
/// that its list may be partial, each naming the quota that stopped it, and
/// a refused attribution never names an owner.
#[test]
fn every_limit_keeps_the_output_honest() {
    let (data, args) = mixed_image();
    let (full, report) = run(&data, &args, CallsOptions::default(), Limits::default());
    let report = report.unwrap();
    // The full output lists every kind of site line, one per site kept.
    let sites = report.summary.attribution.sites;
    let kept = sites.confirmed.total() + sites.unverified + sites.not_analyzed + sites.not_code;
    let listed: usize = blocks(&full).iter().map(|block| block.1).sum();
    assert_eq!(listed as u64, kept, "{full}");
    for kind in ["    call", "    jmp", "    je", "    ptr"] {
        assert!(
            full.contains(&format!("{kind} 0x")) || full.contains(&format!("{kind}? 0x")),
            "{kind} in {full}"
        );
    }
    assert_eq!(
        blocks(&full)
            .iter()
            .map(|block| block.1)
            .collect::<Vec<_>>(),
        [1, 2, 1, 0],
        "{full}"
    );
    let mut seen = std::collections::BTreeSet::new();
    let mut seen_refused = false;
    let mut most_partial = 0;
    // The memory budget interrupts the enumeration of the first image only
    // after a quota refuses everything else, so the image of one call and an
    // inside site is swept too.
    let (single, inner) = image();
    let images = [(data, args), (single, vec![hex(va(CALLEE)), hex(inner)])];
    for (data, args) in &images {
        let (data, args) = (data.as_slice(), args.as_slice());
        let mut probe = Budget::default();
        let view = PeView::parse(data, &mut probe).unwrap();
        let mut out = Vec::new();
        calls_command(&mut out, &view, args, CallsOptions::default(), &mut probe).unwrap();
        let used = probe.used();
        let mut limits = Vec::new();
        let mut step = 1;
        let mut work = 0;
        while work <= used.work {
            limits.push(Limits {
                work,
                ..Limits::default()
            });
            work += step;
            step = (step * 2).min(997);
        }
        limits.extend(
            (0..=used.memory_bytes)
                .step_by(13)
                .map(|memory_bytes| Limits {
                    memory_bytes,
                    ..Limits::default()
                }),
        );
        for limits in limits {
            let mut budget = Budget::new(limits);
            let Ok(view) = PeView::parse(data, &mut budget) else {
                continue;
            };
            let mut out = Vec::new();
            let Ok(report) =
                calls_command(&mut out, &view, args, CallsOptions::default(), &mut budget)
            else {
                continue;
            };
            let out = String::from_utf8(out).unwrap();
            match report.summary.enumeration {
                Enumeration::Interrupted { cause, .. } => {
                    assert!(report.stopped_scan.is_some());
                    assert!(!out.contains("no references (it may"), "{out}");
                    let quota = match cause {
                        Exhaustion::Cfg(CfgResource::ParentWork) => "(work budget)",
                        Exhaustion::Cfg(CfgResource::ParentMemory) => "(memory budget)",
                        other => panic!("{other:?}"),
                    };
                    // Each target, by itself, closes its list with one line.
                    let blocks = blocks(&out);
                    most_partial =
                        most_partial.max(blocks.iter().filter(|block| block.1 > 0).count());
                    for (target, listed, closing) in blocks {
                        let expected = if listed > 0 {
                            format!(
                                "    more references may exist, a quota stopped the search {quota}"
                            )
                        } else {
                            format!(
                                "    no references found before a quota stopped the search {quota}"
                            )
                        };
                        assert_eq!(closing, [expected.as_str()], "{target} in {out}");
                        seen.insert((quota, listed > 0));
                    }
                }
                Enumeration::Complete { .. } => {
                    assert!(!out.contains("a quota stopped the search"), "{out}");
                }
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
    }
    assert!(seen.contains(&("(work budget)", true)));
    // Some interrupted run lists the sites of more than one target.
    assert!(most_partial >= 2, "{most_partial}");
    assert!(seen.contains(&("(work budget)", false)));
    // The memory budget stops these images only before any site is listed.
    // A unit test of `calls` checks its line after listed sites.
    assert!(seen.contains(&("(memory budget)", false)));
    assert!(seen_refused);
}

/// Under every parent work and memory limit that lets the command finish
/// with every site refused, the sites stay in place, marked and with no
/// owner named, whether the refusal came from the batches or from the
/// charges of the query itself. A query whose claims the parent cannot hold
/// is an error, never a partial answer.
#[test]
fn a_refused_claim_query_leaves_every_site_unattributed() {
    let (data, inner) = image();
    let args = [hex(va(CALLEE)), hex(inner)];
    let mut probe = Budget::default();
    let view = PeView::parse(&data, &mut probe).unwrap();
    let mut out = Vec::new();
    calls_command(&mut out, &view, &args, CallsOptions::default(), &mut probe).unwrap();
    let used = probe.used();
    let mut refused = 0;
    let limits = (0..=used.work)
        .step_by(7)
        .map(|work| Limits {
            work,
            ..Limits::default()
        })
        .chain(
            (0..=used.memory_bytes)
                .step_by(61)
                .map(|memory_bytes| Limits {
                    memory_bytes,
                    ..Limits::default()
                }),
        );
    for limits in limits {
        let mut budget = Budget::new(limits);
        let Ok(view) = PeView::parse(&data, &mut budget) else {
            continue;
        };
        let mut out = Vec::new();
        match calls_command(&mut out, &view, &args, CallsOptions::default(), &mut budget) {
            Ok(report) => {
                let attribution = report.summary.attribution;
                let sites = attribution.sites;
                let all = sites.confirmed.total()
                    + sites.omitted
                    + sites.unverified
                    + sites.not_analyzed
                    + sites.not_code;
                if all == 0 || sites.not_analyzed + sites.not_code != all {
                    continue;
                }
                refused += 1;
                let out = String::from_utf8(out).unwrap();
                assert!(attribution.first_refusal.is_some(), "{out}");
                assert!(
                    !out.contains("function 0x") && !out.contains("reached from"),
                    "{out}"
                );
                assert!(out.contains("    call? 0x"), "{out}");
            }
            Err(CallsError::Error(error)) => {
                assert!(error.to_string().contains("limit"), "{error}");
            }
            Err(error) => panic!("{error:?}"),
        }
    }
    assert!(refused > 0);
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

/// Each site pays for its place in the order when it is found, so a scan that a
/// quota ends anywhere tells the ones that it found in order.
#[test]
fn a_scan_pays_for_the_order_of_its_sites_as_it_finds_them() {
    let mut pe = Pe::new();
    pe.text = noise(3, TEXT_RAW);
    // The pass of the calls comes before the one of the conditional jumps.
    let pair = [
        (TEXT_RVA + 0x100, &[0x0f, 0x84][..]),
        (TEXT_RVA + 0x110, &[0xe8]),
    ];
    for (site, opcode) in pair {
        let target = va(TEXT_RVA + 0x200).0 as u32;
        pe.code(site, &rel32(opcode, va(site).0 as u32, target));
    }
    let data = pe.build();
    let targets = |rva: u32| -> Vec<Va> { (0..512).map(|at| va(rva + at)).collect() };
    let scan = |targets: &[Va], work| {
        let mut budget = Budget::default();
        PeView::parse(&data, &mut budget).unwrap();
        let mut budget = Budget::new(Limits {
            work: budget.used().work.saturating_add(work),
            ..Limits::default()
        });
        let view = PeView::parse(&data, &mut budget).unwrap();
        let before = budget.used();
        let scan = scan_direct_sites(&view, targets, &mut budget).unwrap();
        let used = budget.used();
        let memory = used.memory_bytes - before.memory_bytes;
        (scan, used.work - before.work, memory)
    };
    let inside = targets(TEXT_RVA + 0x200);
    let (full, paid, memory) = scan(&inside, 1 << 40);
    let (none, other, without) = scan(&targets(0x7000_0000), 1 << 40);
    assert!(full.sites.len() > 64 && none.sites.is_empty());
    let found = |rva| {
        full.sites
            .iter()
            .position(|one| one.site == va(rva))
            .unwrap()
    };
    assert!(found(pair[0].0) < found(pair[1].0));
    assert_eq!(paid - other, ORDER_WORK * full.sites.len() as u64);
    // The list doubles from 4 on, and half of a block waits in a merge.
    let mut grown = 4;
    let mut items = SCAN_BLOCK / 2 + grown;
    while grown < full.sites.len() {
        grown *= 2;
        items += grown;
    }
    assert_eq!(
        (without, memory),
        (0, (items * size_of::<DirectSite>()) as u64)
    );
    let mut cut = 0;
    for work in (0..paid).step_by(97) {
        let (scan, _, _) = scan(&inside, work);
        assert!(scan.stopped.is_some());
        assert!(scan.sites.is_sorted_by_key(|site| site.site));
        assert!(scan.sites.iter().all(|site| full.sites.contains(site)));
        cut += usize::from(!scan.sites.is_empty() && scan.sites.len() < full.sites.len());
    }
    assert!(cut > 8, "{cut}");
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
        ("describe.rs", include_str!("../src/commands/describe.rs")),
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

/// A reference through an operand inside a function that only its caller tells
/// about gets its owner from the second examination too.
#[test]
fn a_reference_in_a_function_found_by_its_caller_names_it() {
    const NEXT: u32 = 0x11a0;
    let mut pe = Pe::new();
    pe.code(START, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    pe.code(CALLEE, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    // Constants that end as no function does, then `push offset CALLEE`.
    pe.code(NEXT - 4, b"\x03ABC");
    pe.code(NEXT, &[0x55, 0x8b, 0xec, 0x68]);
    pe.code(NEXT + 4, &(va(CALLEE).0 as u32).to_le_bytes());
    pe.code(NEXT + 8, &[0x58, 0x5d, 0xc3]);
    pe.code(
        0x1200,
        &rel32(&[0xe8], va(0x1200).0 as u32, va(NEXT).0 as u32),
    );
    pe.code(0x1205, &[0xc3]);
    let args = [hex(va(CALLEE))];
    let (out, report) = run(
        &pe.build(),
        &args,
        CallsOptions::default(),
        Limits::default(),
    );
    report.unwrap();
    assert!(
        out.contains(&format!("function 0x{:08x}\n", va(NEXT).0))
            && out.contains("only a call or a jump says"),
        "{out}"
    );
}

/// A call inside a function that only its caller tells about gets its owner
/// from the second examination, as an operand does.
#[test]
fn a_call_in_a_function_found_by_its_caller_names_it() {
    const NEXT: u32 = 0x11a0;
    let mut pe = callee();
    // Constants that end as no function does, then a function that calls
    // `CALLEE`, and its caller.
    pe.code(NEXT - 4, b"\x03ABC");
    caller(&mut pe, NEXT, &[0x5d, 0xc3]);
    pe.code(
        0x1200,
        &rel32(&[0xe8], va(0x1200).0 as u32, va(NEXT).0 as u32),
    );
    pe.code(0x1205, &[0xc3]);
    assert_eq!(
        output(&pe.build(), &[hex(va(CALLEE))]),
        format!(
            "{NO_RELOCATIONS}0x{:08x}\n    call 0x{:08x}\n        function 0x{:08x}\n        only a \
             call or a jump says a function starts there\n",
            va(CALLEE).0,
            va(NEXT + 3).0,
            va(NEXT).0,
        )
    );
}

/// How many answers name the owner that only the second examination gives, with
/// `work` for the whole command.
fn named_by_the_caller(data: &[u8], work: u64) -> usize {
    let mut budget = Budget::new(Limits {
        work,
        ..Limits::default()
    });
    let Ok(view) = PeView::parse(data, &mut budget) else {
        return 0;
    };
    let mut out = Vec::new();
    // A quota too small for the answer also ends the command, after its text.
    let _ = calls_command(
        &mut out,
        &view,
        &[hex(va(CALLEE))],
        CallsOptions::default(),
        &mut budget,
    );
    String::from_utf8(out)
        .unwrap()
        .matches("only a call or a jump says")
        .count()
}

/// Each owner that the second examination gives is paid before it is kept, so
/// the smallest quota that names one of two is less than the one that names
/// both.
fn each_of_two_owners_is_paid_by_itself(data: &[u8]) {
    // The smallest quota with `owners` of them.
    let smallest = |owners: usize| {
        let (mut low, mut high) = (0, Limits::default().work);
        while low < high {
            let middle = low + (high - low) / 2;
            if named_by_the_caller(data, middle) >= owners {
                high = middle;
            } else {
                low = middle + 1;
            }
        }
        assert!(named_by_the_caller(data, low) >= owners);
        low
    };
    let (one, both) = (smallest(1), smallest(2));
    assert!(one < both, "{one} {both}");
}

/// `CALLEE`, then `body` as a function after constants that end as no function
/// does, and the caller that says where it starts.
fn found_by_its_caller(body: &[u8]) -> Vec<u8> {
    const NEXT: u32 = 0x11a0;
    let mut pe = callee();
    pe.code(NEXT - 4, b"\x03ABC");
    pe.code(NEXT, body);
    pe.code(
        0x1200,
        &rel32(&[0xe8], va(0x1200).0 as u32, va(NEXT).0 as u32),
    );
    pe.code(0x1205, &[0xc3]);
    pe.build()
}

#[test]
fn each_call_named_by_the_second_examination_is_paid_by_itself() {
    // push ebp; mov ebp, esp; call CALLEE; call CALLEE; pop ebp; ret
    let mut body = vec![0x55, 0x8b, 0xec];
    body.extend(rel32(&[0xe8], va(0x11a3).0 as u32, va(CALLEE).0 as u32));
    body.extend(rel32(&[0xe8], va(0x11a8).0 as u32, va(CALLEE).0 as u32));
    body.extend([0x5d, 0xc3]);
    each_of_two_owners_is_paid_by_itself(&found_by_its_caller(&body));
}

#[test]
fn each_operand_named_by_the_second_examination_is_paid_by_itself() {
    // push ebp; mov ebp, esp; push CALLEE; push CALLEE; pop eax; pop eax; pop ebp; ret
    let mut body = vec![0x55, 0x8b, 0xec];
    for _ in 0..2 {
        body.push(0x68);
        body.extend((va(CALLEE).0 as u32).to_le_bytes());
    }
    body.extend([0x58, 0x58, 0x5d, 0xc3]);
    each_of_two_owners_is_paid_by_itself(&found_by_its_caller(&body));
}

/// A jump from another executable section names a start at a prologue that
/// follows constants.
#[test]
fn a_jump_from_another_section_names_a_start_after_constants() {
    const NEXT: u32 = 0x1200;
    let mut pe = callee();
    pe.code(NEXT - 4, b"\x03ABC");
    caller(&mut pe, NEXT, &[0x5d, 0xc3]);
    pe.data[0x10..0x15].copy_from_slice(&rel32(
        &[0xe9],
        va(DATA_RVA + 0x10).0 as u32,
        va(NEXT).0 as u32,
    ));
    let mut data = pe.build();
    // The second section header, executable like the first.
    put32(&mut data, OPTIONAL + 96 + 16 * 8 + 40 + 36, 0x6000_0020);
    let out = output(&data, &[hex(va(CALLEE))]);
    assert!(
        out.contains(&format!(
            "    call 0x{:08x}\n        function 0x{:08x}\n        only a call or a jump says",
            va(NEXT + 3).0,
            va(NEXT).0
        )),
        "{out}"
    );
}

/// The function two bytes after a frame with a short finally stub is the only
/// owner of the call that starts it.
#[test]
fn a_call_that_follows_a_short_finally_stub_has_one_owner() {
    let mut pe = callee();
    let next = pe.finally_frame(0x1200, 0x1700);
    pe.export("Run", 0x1200);
    pe.export("Next", next);
    pe.code(
        next,
        &rel32(&[0xe8], va(next).0 as u32, va(CALLEE).0 as u32),
    );
    pe.code(next + 5, &[0xc3]);
    let out = output(&pe.build(), &[hex(va(CALLEE))]);
    let call = va(next).0;
    assert!(
        out.contains(&format!(
            "    call 0x{call:08x}\n        function 0x{call:08x}\n"
        )),
        "{out}"
    );
}
