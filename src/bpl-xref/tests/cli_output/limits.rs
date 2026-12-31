//! What `case` says of a jump when a limit that no budget changes ended a part of
//! its analysis. Every program that a limit cuts short has next to it the one at
//! the edge of that limit, or the one whose answer the limit does not change.

use std::collections::BTreeMap;

use bpl_xref::analysis::Analysis;
use bpl_xref::case::run_case;
use bpl_xref::cfg::CfgResource;
use bpl_xref::locate::Exhaustion;
use bpl_xref::{Budget, Limits, PeView, Va};

use super::class_images::{BASE, Package};
use super::locate_images::{CODE, with_section};
use super::status::{File, told};

/// A section of code of its own, farther than a flow goes.
const FAR: u32 = BASE + 0x10_0000;

/// The file of `program` and its labels. The names in `exports` are exported.
fn assemble(program: &str, exports: &[&str]) -> (Vec<u8>, BTreeMap<String, u32>) {
    let mut labels = BTreeMap::new();
    write(program, &mut labels);
    let mut package = write(program, &mut labels);
    for name in exports {
        package.export(name, labels[*name]);
    }
    let data = with_section(package.build(), FAR - BASE, &[0xc3; 0x200], 0x1000, CODE);
    (data, labels)
}

/// The code of `program`, with the addresses that `labels` already has, which then
/// has the ones of it.
fn write(program: &str, labels: &mut BTreeMap<String, u32>) -> Package {
    let mut package = Package::new("Limits.bpl");
    package.put(&[0xcc; 0x20]);
    let known = std::mem::take(labels);
    let address = |label: &str| match label {
        "Far" => FAR,
        _ => known.get(label).copied().unwrap_or(BASE),
    };
    let register = |name: &str| ["eax", "ecx"].iter().position(|&of| of == name).unwrap() as u8;
    let statements = program.split([';', '\n']).map(str::trim);
    for mut statement in statements.filter(|statement| !statement.is_empty()) {
        while let Some((label, rest)) = statement.split_once(':') {
            assert!(
                labels.insert(label.to_owned(), package.here()).is_none(),
                "{label}"
            );
            statement = rest.trim();
        }
        let (name, operands) = statement.split_once(' ').unwrap_or((statement, ""));
        let next = package.here();
        let distance = |length: u32| address(operands).wrapping_sub(next + length).to_le_bytes();
        match name {
            "" => {}
            "nop" => drop(package.put(&vec![0x90; operands.parse().unwrap()])),
            "int3" => drop(package.put(&vec![0xcc; operands.parse().unwrap()])),
            "ret" => drop(package.put(&[0xc3])),
            // Bytes in hexadecimal.
            "db" => {
                let bytes = operands.split(' ');
                let bytes = bytes.map(|byte| u8::from_str_radix(byte, 16).unwrap());
                package.put(&bytes.collect::<Vec<_>>());
            }
            // cmp REGISTER, imm32
            "cmp" => {
                let (of, value) = operands.split_once(", ").unwrap();
                package.put(&[0x81, 0xf8 + register(of)]);
                package.dword(value.parse().unwrap());
            }
            // jmp [REGISTER*4 + TABLE]
            "table" => {
                let (of, table) = operands.split_once(' ').unwrap();
                package.put(&[0xff, 0x24, 0x85 + 8 * register(of)]);
                package.pointer(address(table));
            }
            // The addresses of labels, or COUNT times the one of a label.
            "dd" => {
                let targets: Vec<&str> = operands.split(' ').collect();
                let (count, targets) = match targets[0].parse() {
                    Ok(count) => (count, &targets[1..]),
                    Err(_) => (1, &targets[..]),
                };
                for _ in 0..count {
                    for target in targets {
                        package.pointer(address(target));
                    }
                }
            }
            "short" => drop(package.put(&[0xeb, distance(2)[0]])),
            "jmp" => drop(package.put(&[&[0xe9][..], &distance(5)].concat())),
            "jz" => drop(package.put(&[&[0x0f, 0x84][..], &distance(6)].concat())),
            "jg" => drop(package.put(&[&[0x0f, 0x8f][..], &distance(6)].concat())),
            "ja" => drop(package.put(&[&[0x0f, 0x87][..], &distance(6)].concat())),
            _ => panic!("{statement}"),
        }
    }
    package
}

/// Asks for the `sites` of `program` alone and together. Each one has the text of
/// its answer and the limit that it names, which makes the status 2.
fn check(name: &str, program: &str, exports: &[&str], sites: &[(&str, &str, Option<&str>)]) {
    let (data, labels) = assemble(program, exports);
    let file = File::new(&format!("limits-{}", name.replace(' ', "-")), &data);
    let mut whole = String::new();
    for &(site, answer, limit) in sites {
        let at = format!("{:x}", labels[site]);
        let (status, stdout, stderr) = told(&file, &["case", "{file}", &at]);
        let context = format!("{name}, {site}\n{stdout}{stderr}");
        assert_eq!(status, if limit.is_some() { 2 } else { 0 }, "{context}");
        assert!(stdout.contains(answer), "{answer}, {context}");
        match limit {
            Some(limit) => assert!(stderr.contains(&format!("(limit {limit}")), "{context}"),
            None => assert!(!stdout.contains("limit") && stderr.is_empty(), "{context}"),
        }
        whole += &stdout;
    }
    // One site takes nothing from the answer of another.
    let all = sites.iter().map(|site| format!("{:x}", labels[site.0]));
    let all: Vec<_> = all.collect();
    let mut args = vec!["case", "{file}"];
    args.extend(all.iter().map(String::as_str));
    let (status, stdout, stderr) = told(&file, &args);
    let limited = sites.iter().any(|site| site.2.is_some());
    assert_eq!(
        (status, &stdout),
        (if limited { 2 } else { 0 }, &whole),
        "{name} {stderr}"
    );
}

const NO_BOUND: &str = "no cmp and ja bounding the selector right before the jump";
const NOT_PROVEN: &str = "a bound check exists, but it is not proven to bound the selector";
const TOO_MANY: &str = "the bound exceeds 4096 entries";
const SEARCH: &str = "not analyzed (limit BoundSearch)";

/// The span is a limit only for what comes after it in the section of the start.
/// Another section is out of any span.
#[test]
fn the_end_of_the_section_is_not_the_limit_of_the_span() {
    let held = |target: &str| {
        format!(
            "F: cmp ecx, 0; jz L; S: table eax T; C: ret; L: jmp {target}; dd C; T: dd C C;
             int3 262144; N: ret; int3 32"
        )
    };
    for target in ["Far", "C"] {
        check("held", &held(target), &["F"], &[("S", NOT_PROVEN, None)]);
    }
    // The flow does not hold the jump, and what is past the span could reach it.
    let left = |target: &str| {
        format!(
            "F: jmp {target}; int3 16; S: table eax T; B: cmp eax, 1; ja C; M: table eax T;
             C: ret; T: dd C C; int3 262144; N: ret; int3 32"
        )
    };
    let map = "since no owner was found for it";
    let span = "since the limit Span ended before the flow of a function could answer";
    let whole = [("S", NO_BOUND, None), ("M", map, None)];
    check("left far", &left("Far"), &["F"], &whole);
    check("left near", &left("C"), &["F"], &whole);
    let cut = [
        ("S", "not analyzed (limit Span)", Some("Span")),
        ("M", span, Some("Span")),
    ];
    check("left span", &left("N"), &["F"], &cut);
    // The last byte of the span has the start of an instruction that crosses its
    // end, or one that falls through it.
    for last in ["cmp eax, 1", "nop 4"] {
        let at_the_end = |program: String| {
            let program = program.replace("262144; N: ret", &format!("FILL; E: {last}; ret"));
            let filled = |fill: u32| program.replace("FILL", &fill.to_string());
            let labels = assemble(&filled(1), &["F"]).1;
            filled(262_144 - (labels["E"] - labels["F"]))
        };
        check("left at the end", &at_the_end(left("E")), &["F"], &cut);
        // By a jump after the table, and by one before it, whose cause is then the
        // first of the flow.
        for held in [held("E"), held("E").replace("jz L", "jz E")] {
            let held = at_the_end(held);
            check("held at the end", &held, &["F"], &[("S", NOT_PROVEN, None)]);
        }
    }
}

/// Two tables of a flow. A limit is told of the one that it cut short, by its name,
/// and the other one says what the flow shows.
#[test]
fn the_limit_of_a_table_is_told_of_no_other_one() {
    let chain = |nops: u32| format!("cmp ecx, 1; ja D; nop {nops}; C: table ecx TC;");
    let mask = |nops: u32| format!("nop {nops}; db 83 e1 01; C: table ecx TC;");
    let large = |last: u32| format!("cmp eax, {last}; ja D; L: table eax TL;");
    let two = |first: &str, second: &str| {
        format!(
            "F: db 85 d2; jz O; {first} O: {second} A: ret; B: ret; D: ret;
             TC: dd A B; TU: dd A B; TL: dd 4097 D"
        )
    };
    let unbound = "U: table eax TU;";
    let cases = "case on ecx (0..1)";
    let search = Some("BoundSearch");
    let entries = Some("TableEntries");
    check(
        "chain",
        &two(&chain(32), unbound),
        &["F"],
        &[("U", NO_BOUND, None), ("C", SEARCH, search)],
    );
    check(
        "chain within",
        &two(&chain(29), unbound),
        &["F"],
        &[("U", NO_BOUND, None), ("C", cases, None)],
    );
    check(
        "large",
        &two(&large(4096), "U: table ecx TU;"),
        &["F"],
        &[("U", NO_BOUND, None), ("L", TOO_MANY, entries)],
    );
    check(
        "large within",
        &two(&large(4095), "U: table ecx TU;"),
        &["F"],
        &[("U", NO_BOUND, None), ("L", "case on eax (0..4095)", None)],
    );
    check(
        "mask",
        &two(&mask(40), unbound),
        &["F"],
        &[("C", SEARCH, search), ("U", NO_BOUND, None)],
    );
    check(
        "mask within",
        &two(&mask(20), unbound),
        &["F"],
        &[("C", NOT_PROVEN, None), ("U", NO_BOUND, None)],
    );
    check(
        "chain and large",
        &two(&chain(32), &large(4096)),
        &["F"],
        &[("C", SEARCH, search), ("L", TOO_MANY, entries)],
    );
    check(
        "large and chain",
        &two(&large(4096), &chain(32)),
        &["F"],
        &[("L", TOO_MANY, entries), ("C", SEARCH, search)],
    );
}

/// The limit of the jump itself comes before the one of a nearer start.
#[test]
fn the_limit_of_a_jump_is_the_one_of_its_own_search() {
    let program = "F: jmp O; G: cmp eax, 4096; ja D; L: table eax TL; O: cmp ecx, 1; ja D; nop 32;
                   C: table ecx TC; A: ret; B: ret; D: ret; TC: dd A B; TL: dd 4097 D";
    let of_c = ("C", SEARCH, Some("BoundSearch"));
    let of_l = ("L", TOO_MANY, Some("TableEntries"));
    check("own", program, &["F", "G"], &[of_c, of_l]);
}

/// A table that a limit cut short in one function hides the way from it into the
/// jump of another one, which is what gives that jump its bound.
#[test]
fn a_table_that_a_limit_cut_may_hide_the_bound_of_another_function() {
    let program = |nops: u32| {
        format!(
            "G: cmp ecx, 1; ja D; nop {nops}; C: table ecx TC; A: cmp eax, 1; ja D; jmp S;
             B: ret; D: ret; int3 9; N: db 55; db 8b ec; S: table eax TS; X: ret; Y: ret;
             TC: dd A B; TS: dd X Y"
        )
    };
    let search = Some("BoundSearch");
    let hidden = [("S", SEARCH, search), ("C", SEARCH, search)];
    check("hidden", &program(32), &["G", "N"], &hidden);
    let seen = [
        ("S", "case on eax (0..1)", None),
        ("C", "case on ecx (0..1)", None),
    ];
    check("seen", &program(20), &["G", "N"], &seen);
}

/// The flow reaches the jump `S` only through a table that the paths bound, and a
/// limit at another table refuses the flow with that bound. The limit counts when
/// the paths bound `S` too, since without it `S` has a map.
#[test]
fn a_jump_past_a_table_of_the_paths_takes_a_limit_that_hides_its_map() {
    // sub ecx, 8 gives the values from -8 to 0.
    let program = |nops: u32, load: &str| {
        format!(
            "F: db 85 d2; jz K; cmp ecx, 32; ja D; db 83 e9 08; jg D; table ecx TP;
             K: cmp eax, 1; ja D; nop {nops}; C: table eax TC; D: ret; R: db {load};
             S: table eax TS; A: ret; B: ret; dd 8 R; TP: dd R; TC: dd A B; TS: dd A B"
        )
    };
    // xor eax, eax, which has one value, and mov eax, [esi], which has any.
    let (zero, read) = ("31 c0", "8b 06");
    let map = "bound from every path into the jump";
    check(
        "paths hidden",
        &program(32, zero),
        &["F"],
        &[("S", SEARCH, Some("BoundSearch"))],
    );
    check(
        "paths seen",
        &program(20, zero),
        &["F"],
        &[("S", map, None)],
    );
    for nops in [32, 20] {
        check(
            "paths read",
            &program(nops, read),
            &["F"],
            &[("S", NO_BOUND, None)],
        );
    }
}

/// A map of a flow with a path left open at a table says when a limit left it there.
#[test]
fn a_map_of_a_flow_open_at_a_table_past_the_limit_says_it() {
    for (nops, open, limit) in [
        (
            32,
            "(path left open at JumpTableNoBound, limit BoundSearch)",
            Some("BoundSearch"),
        ),
        (29, "case on eax (0..1)", None),
    ] {
        let program = format!(
            "F: db 85 d2; jz O; cmp eax, 1; ja D; M: table eax TM; O: cmp ecx, 1; ja D; nop {nops};
             table ecx TC; A: ret; B: ret; D: ret; TC: dd A B; TM: dd A B"
        );
        check("open", &program, &["F"], &[("M", open, limit)]);
    }
    // Without a bound at any distance, the path is open for the code.
    let program = "F: db 85 d2; jz O; cmp eax, 1; ja D; M: table eax TM; O: table ecx TC;
                   A: ret; B: ret; D: ret; TC: dd A B; TM: dd A B";
    let open = "(path left open at JumpTableNoBound)";
    check("no bound", program, &["F"], &[("M", open, None)]);
}

/// Instructions that overlap, whose resolution restores one candidate a round.
///
/// Band `k` has `mov al, imm8`, `ret imm16` one byte later and, one more byte later,
/// a jump to the band `k + 1`. The first instruction of a band is reached only by
/// the jump of the band before it, and covers the `ret`, which covers the jump. The
/// band 0 has no first one, so its jump is rejected, the `ret` of the band 1 comes
/// back in the first round and rejects the jump there, and so on.
#[test]
fn overlaps_that_do_not_settle_in_the_repair_rounds_name_that_limit() {
    for (rounds, limit) in [(1, None), (16, None), (17, Some("OverlapRepairs"))] {
        let mut program = "F:".to_owned();
        for band in (0..=rounds).rev() {
            program += &format!("; jz R{band}; jz J{}", band + 1);
        }
        program += "; cmp ecx, 1; ja D; S: table ecx T; A: ret; B: ret; D: ret";
        for band in (0..=rounds).rev() {
            let first = if band == 0 { "cc" } else { "b0" };
            let next = band + 1;
            program += &format!("; Z{band}: db {first}; R{band}: db c2; J{next}: short Z{next}");
            program += "; int3 4";
        }
        program += &format!("; Z{}: int3 4; T: dd A B", rounds + 1);
        check(
            "repair",
            &program,
            &["F"],
            &[("S", "case on ecx (0..1)", limit)],
        );
    }
}

/// A block has at most 4,096 instructions. The steps on the selector are read across
/// the start of a block that only that limit made, unless one of them is there.
#[test]
fn a_block_that_a_limit_splits_among_the_steps_names_that_limit() {
    // mov eax, [ecx]; add eax, 1; add eax, 2
    let load = "db 8b 01; db 83 c0 01; db 83 c0 02;";
    let program = |nops: u32, load: &str| {
        format!(
            "F: nop {nops}; {load} E: cmp eax, 1; ja D; S: table eax T; A: ret; B: ret; D: ret; T: dd A B"
        )
    };
    let labels = "labels derived as slot - 3";
    let split = "is unknown, since the limit BlockInstructions split the block of the cmp";
    for (nops, says, limit) in [
        (4090, labels, None),
        (4093, split, Some("BlockInstructions")),
        (4094, split, Some("BlockInstructions")),
        // The load is the last one of the block before the steps.
        (4095, labels, None),
        (4096, labels, None),
    ] {
        check("block", &program(nops, load), &["F"], &[("S", says, limit)]);
    }
    // The `cmp` starts a block for another way into it, also when the one before it
    // has as many instructions as a block may have.
    let other = "is unknown, since other paths reach the cmp";
    for nops in [4092, 4093, 4094] {
        let entered = program(nops, load).replace("F:", "F: jz E;");
        check("entered", &entered, &["F"], &[("S", other, None)]);
    }
}

/// A function jumps past the test of another one, whose flow alone is not exact and bounds the
/// table. A limit that hides that jump leaves the map open, and only when the bytes of the jump
/// go between the test and the table.
#[test]
fn a_map_of_a_partial_flow_that_a_limit_may_let_others_into_says_it() {
    let program = |bound: &str, nops: u32, code: &str, entries: u32| {
        format!(
            "F: {bound}; ja D; nop {nops}; table ecx TA; C: {code}; O: ret; D: ret; int3 7;
             N: cmp eax, 1; ja D; P: nop 1; S: table eax TB; A: ret; B: ret; E: ret; G: ret;
             TB: dd A B E G; TA: dd {entries} C"
        )
    };
    let few = "cmp ecx, 1";
    let (one, four, open) = (
        "case on eax (0..1)",
        "case on eax (0..3)",
        "ended before the image was searched for other ways into 0x",
    );
    let owners = "owners disagree";
    let search = Some("BoundSearch");
    for (bound, nops, code, entries, says, limit) in [
        (few, 20, "jmp S", 2, owners, None),
        (few, 32, "jmp S", 2, open, search),
        (few, 32, "jmp P", 2, open, search),
        (few, 32, "short S", 2, open, search),
        (few, 20, "cmp eax, 3; ja D; jmp S", 2, four, None),
        (few, 32, "cmp eax, 3; ja D; jmp S", 2, open, search),
        (few, 32, "cmp eax, 3; jz S; ret", 2, open, search),
        (
            "cmp ecx, 4095",
            0,
            "cmp eax, 3; ja D; jmp S",
            4096,
            four,
            None,
        ),
        (
            "cmp ecx, 4096",
            0,
            "cmp eax, 3; ja D; jmp S",
            4097,
            open,
            Some("TableEntries"),
        ),
        // The test bounds who goes to it, and the others go nowhere near.
        (few, 32, "jmp N", 2, one, None),
        (few, 32, "jmp O", 2, one, None),
        (few, 32, "ret", 2, one, None),
    ] {
        let program = program(bound, nops, code, entries);
        check("let in", &program, &["F", "N"], &[("S", says, limit)]);
    }
}

/// What the limit hides counts only for the map that it may reach, and only when it goes into
/// the code of the map itself. The bytes at `X`, that no flow has, go there and are under no
/// limit.
#[test]
fn a_limit_that_lets_no_one_into_a_map_of_a_partial_flow_is_not_told() {
    let one = "case on eax (0..1)";
    let open = "ended before the image was searched for other ways into 0x";
    for (code, before, within, says, limit) in [
        ("jmp S", "", "", open, Some("BoundSearch")),
        // `mov eax, imm32`, and from `Q` on three `nop` and a `cmp eax, imm32` that has the first
        // bytes of the test.
        ("jmp Q", "db b8; Q: db 90 90 90 3d", "", one, None),
        // `mov edx, imm32` with the bytes of a jump inside the code of the map.
        ("ret", "", "db ba eb 00 00 00", one, None),
    ] {
        let program = format!(
            "X: jmp S; int3 16; F: cmp ecx, 1; ja D; nop 32; table ecx TA; C: {code}; D: ret;
             int3 7; N: {before}; cmp eax, 1; ja D; {within}; S: table eax TB; A: ret; B: ret;
             int3 7; E: ret; int3 7; O: cmp eax, 1; ja E; T: table eax TB;
             TB: dd A B; TA: dd 2 C"
        );
        let sites = [("S", says, limit), ("T", one, None)];
        check("let no one in", &program, &["F", "N", "O"], &sites);
    }
}

/// The quota of the process may end while the command looks for how far the starts
/// are. The site is then not analyzed for that quota, and the command goes on.
#[test]
fn a_quota_that_ends_at_the_question_of_the_span_leaves_the_site_without_an_answer() {
    let (data, labels) = assemble(
        "F: ret; int3 262144; S: table eax T; C: ret; T: dd C",
        &["F"],
    );
    let sites = [("S".to_owned(), Va(u64::from(labels["S"])))];
    let whole = Limits::for_inputs([data.len() as u64]).unwrap();
    // The limit of the answer and the work done, or `None` when the command ended.
    let run = |work: u64| {
        let mut budget = Budget::new(Limits { work, ..whole });
        let image = PeView::parse(&data, &mut budget).unwrap();
        let mut analysis = Analysis::new(&image, &mut budget);
        let report = run_case(&mut Vec::new(), &mut analysis, &sites).ok()?;
        assert_eq!(report.not_analyzed, 1, "work {work}");
        Some((report.stopped_at.unwrap().1, analysis.budget().used().work))
    };
    let span = Exhaustion::Cfg(CfgResource::Span);
    let (limit, after) = run(whole.work).unwrap();
    assert_eq!(limit, span);
    // Only the tables that every site needs end the command. The span is asked last.
    let first = (1..after).rev().step_by(61);
    let first = first
        .take_while(|&work| run(work).is_some())
        .last()
        .unwrap();
    assert!(first < after - 1000, "{first} {after}");
    assert_ne!(run(after - 1).unwrap().0, span);
}
