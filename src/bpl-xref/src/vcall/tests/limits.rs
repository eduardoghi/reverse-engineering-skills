//! The calls of a function whose flow a limit of its own cut.

use super::*;
use crate::cfg::{
    CfgResource, FLOW_LIMIT, MAX_BOUND_CHAIN, MAX_FLOW_BLOCKS, MAX_FLOW_EDGES, MAX_FRAME_DEPTH,
    MAX_RECOVERY_ROUNDS, MAX_TABLE_ENTRIES,
};

/// `ja` to the address after its four bytes, and `jmp [ecx*4+table]`.
const ABOVE: [u8; 2] = [0x0f, 0x87];
const BY_TABLE: [u8; 3] = [0xff, 0x24, 0x8d];
/// `test dword [ebp-10h], 0`.
const LONG: [u8; 10] = [0xf7, 0x85, 0xf0, 0xff, 0xff, 0xff, 0, 0, 0, 0];

/// The file of `app` with the size that gives the session the work of several flows at a limit.
fn built(mut app: App) -> Vec<u8> {
    app.package.put(&[0xcc].repeat(4 << 20));
    app.package.build()
}

/// What the command gives a run.
fn enough() -> Budget {
    Budget::new(crate::Limits {
        work: 512 << 20,
        memory_bytes: 256 << 20,
        ..crate::Limits::default()
    })
}

/// Writes at `at` the distance to the next byte.
fn close(package: &mut Package, at: u32) {
    package.patch(at, package.here() - (at + 4));
    package.leave_unrelocated(at);
}

/// Adds code that goes on to what comes after it, whose flow passes the limit `by`.
fn pass(package: &mut Package, finally: u32, by: CfgResource) {
    match by {
        CfgResource::Blocks => {
            // jmp to the next one
            package.put(&[0xeb, 0].repeat(MAX_FLOW_BLOCKS as usize));
        }
        CfgResource::Span => {
            package.put(&LONG.repeat(FLOW_LIMIT as usize / LONG.len() + 1));
        }
        CfgResource::Edges => {
            // Tables of the same targets. cmp ecx, last; ja over the jump
            let tables: Vec<_> = (0..=MAX_FLOW_EDGES / MAX_TABLE_ENTRIES)
                .map(|_| {
                    package.put(&[0x81, 0xf9]);
                    package.dword(MAX_TABLE_ENTRIES - 1);
                    package.put(&[0x77, 7]);
                    package.put(&BY_TABLE);
                    package.dword(0)
                })
                .collect();
            let first = package.put(&[0x90].repeat(MAX_TABLE_ENTRIES as usize));
            package.put(&[0xe9]);
            let over = package.dword(0);
            for at in tables {
                package.align();
                package.patch(at, package.here());
                for entry in 0..MAX_TABLE_ENTRIES {
                    package.pointer(first + entry);
                }
            }
            close(package, over);
        }
        CfgResource::RecoveryRounds => {
            // Each table is read only after the one before. cmp ecx, 1; ja out
            let outs: Vec<_> = (0..=MAX_RECOVERY_ROUNDS)
                .map(|_| {
                    package.put(&[0x83, 0xf9, 1]);
                    package.put(&ABOVE);
                    let out = package.dword(0);
                    package.put(&BY_TABLE);
                    let table = package.dword(0);
                    package.align();
                    package.patch(table, package.here());
                    let next = package.here() + 8;
                    package.pointer(next);
                    package.pointer(next);
                    out
                })
                .collect();
            for out in outs {
                close(package, out);
            }
        }
        CfgResource::ExceptionDepth => {
            // xor eax, eax; push ebp; push handler; push fs:[eax]; mov fs:[eax], esp
            let handlers: Vec<_> = (0..=MAX_FRAME_DEPTH)
                .map(|_| {
                    package.put(&[0x33, 0xc0, 0x55, 0x68]);
                    let handler = package.dword(0);
                    package.put(&[0x64, 0xff, 0x30, 0x64, 0x89, 0x20]);
                    handler
                })
                .collect();
            for handler in handlers.into_iter().rev() {
                // xor eax, eax; pop edx; pop ecx; pop ecx; mov fs:[eax], edx; push after; ret
                package.put(&[0x33, 0xc0, 0x5a, 0x59, 0x59, 0x64, 0x89, 0x10, 0x68]);
                let after = package.dword(0);
                package.put(&[0xc3]);
                package.patch(handler, package.here());
                package.put(&[0xe9]);
                package.dword(finally.wrapping_sub(package.here() + 4));
                // jmp to the ret
                package.put(&[0xeb, 0xf8]);
                package.patch(after, package.here());
            }
        }
        other => unreachable!("{other:?}"),
    }
}

/// An exported function with a call through the VMT of a leaf before and after the code of
/// [`pass`], and both sites.
fn passing(app: &mut App, finally: u32, by: Option<CfgResource>) -> [u32; 2] {
    let call = [Address(0xba, app.leaf.vmt), BY_EDX];
    let (_, before) = app.function(&call);
    if let Some(by) = by {
        pass(&mut app.package, finally, by);
    }
    app.package.put(&[0xba]);
    app.package.pointer(app.leaf.vmt);
    let after = app.package.put(&[0xff, 0x52, 4, 0xc3]);
    [before, after]
}

/// A limit of the flow leaves the calls of its function without a class, or without the function,
/// and the report names it. The other functions keep their answers.
#[test]
fn a_limit_that_cuts_the_flow_is_told() {
    // Whether each of the two calls still has the function, and how many are told. The start is no
    // candidate for a call past the span.
    let cases = [
        (CfgResource::Blocks, [true, false], 2),
        (CfgResource::Span, [true, false], 1),
        (CfgResource::Edges, [false, false], 1),
        (CfgResource::RecoveryRounds, [true, true], 2),
        (CfgResource::ExceptionDepth, [true, false], 2),
    ];
    for (by, held, count) in cases {
        let mut app = App::new();
        let finally = app.package.method();
        app.package.export("@System@@HandleFinally$qqrv", finally);
        let whole = passing(&mut app, finally, None);
        let cut = passing(&mut app, finally, Some(by));
        let file = built(app);
        let sites = [whole, cut].concat();
        let run = ask_within(&[&file], &sites, &VcallOptions::default(), &mut enough());
        for answer in &run.answers[..2] {
            let seen = answer.as_ref().unwrap();
            assert_eq!(
                (seen.level, seen.form),
                ("conditional", "class-table"),
                "{by:?}"
            );
        }
        let limit = Exhaustion::Cfg(by);
        for (answer, held) in run.answers[2..].iter().zip(held) {
            match answer {
                Ok(seen) => {
                    assert!(held, "{by:?} {seen:?}");
                    assert_eq!((seen.level, seen.form), ("unknown", "unknown"));
                    assert_eq!(seen.missing, ["exact-flow"]);
                }
                Err(text) => assert!(!held && text.contains("no owner"), "{by:?} {text}"),
            }
        }
        let limited = |sites, lowest: u32| Cut {
            sites,
            lowest: Some((Va(lowest.into()), limit)),
            quotas: vec![(limit, sites)],
        };
        assert_eq!(run.report.limited, limited(count, cut[0]), "{by:?}");
        assert_eq!(run.report.incomplete, Cut::default());
        assert_eq!(run.report.unread, Cut::default());
        let json = written_within(&file, &sites, true, &mut enough());
        let named = format!("\"quota\": \"{by:?}\"");
        let named_in = held.iter().filter(|&&held| held).count();
        assert_eq!(json.matches(&named).count(), named_in, "{json}");
        assert_eq!(json.matches("\"quota\": null").count(), 2, "{json}");
        let run = ask(&[&file], &whole, &VcallOptions::default());
        assert_eq!(run.report.limited, Cut::default());
    }
}

/// A limit that leaves out one reference of a flow, as the search for the bound of a table that goes
/// back over too many instructions does, is told as one that ends the flow is.
#[test]
fn a_limit_that_leaves_out_a_part_of_the_flow_is_told() {
    let ask_past = |between: u32| {
        let mut app = App::new();
        // cmp ecx, 1; ja over the jump; the nops; jmp [ecx*4+table]
        let package = &mut app.package;
        let start = package.put(&[0x83, 0xf9, 1, 0x77, between as u8 + 7]);
        package.put(&vec![0x90; between as usize]);
        package.put(&BY_TABLE);
        let at = package.dword(0);
        package.put(&[0xba]);
        package.pointer(app.leaf.vmt);
        let site = package.put(&[0xff, 0x52, 4, 0xc3]);
        let case = package.put(&[0xba]);
        package.pointer(app.leaf.vmt);
        let hidden = package.put(&[0xff, 0x52, 4, 0xc3]);
        package.align();
        package.patch(at, package.here());
        package.pointer(case);
        package.pointer(case);
        package.export("Run", start);
        let file = built(app);
        let run = ask_within(
            &[&file],
            &[site, hidden],
            &VcallOptions::default(),
            &mut enough(),
        );
        let levels = run
            .answers
            .iter()
            .map(|answer| answer.as_ref().ok().map(|seen| seen.level));
        (levels.collect::<Vec<_>>(), run.report.limited, site)
    };
    // The compare, the branch and the jump count too.
    let (levels, limited, _) = ask_past(MAX_BOUND_CHAIN - 3);
    assert_eq!(levels, [Some("conditional"), Some("conditional")]);
    assert_eq!(limited, Cut::default());
    let (levels, limited, site) = ask_past(MAX_BOUND_CHAIN - 2);
    assert_eq!(levels, [Some("unknown"), None]);
    let limit = Exhaustion::Cfg(CfgResource::Edges);
    let told = Cut {
        sites: 2,
        lowest: Some((Va(site.into()), limit)),
        quotas: vec![(limit, 2)],
    };
    assert_eq!(limited, told);
}

/// A routine that a limit cut before it links a frame does not show that it returns without one,
/// and the handler of that frame may come back into who calls it with another table. The function
/// has no answer then, called directly or by another routine, as it has none when the link is seen.
#[test]
fn a_limit_that_hides_a_linked_frame_leaves_no_answer() {
    let cuts = [
        None,
        Some(CfgResource::Blocks),
        Some(CfgResource::Span),
        Some(CfgResource::Edges),
        Some(CfgResource::RecoveryRounds),
        Some(CfgResource::ExceptionDepth),
    ];
    for by in cuts {
        let mut app = App::new();
        let (leaf, base) = (app.leaf.vmt, app.base.vmt);
        let finally = app.package.method();
        app.package.export("@System@@HandleFinally$qqrv", finally);
        // pop ecx
        let (linker, _) = app.function(&[Bytes(&[0x59])]);
        if let Some(by) = by {
            pass(&mut app.package, finally, by);
        }
        app.package.put(&[0x68]);
        let handler = app.package.dword(0);
        // push fs:[0]; mov fs:[0], esp; jmp ecx
        app.package
            .put(&[0x64, 0xff, 0x35, 0, 0, 0, 0, 0x64, 0x89, 0x25, 0, 0, 0, 0]);
        app.package.put(&[0xff, 0xe1]);
        // mov esp, ebp; pop ebp; ret
        let enter = Bytes(&[0x55, 0x8b, 0xec]);
        let leave = Bytes(&[0x8b, 0xe5, 0x5d, 0xc3]);
        let call = [enter, Call(linker), Address(0xba, leaf), BY_EDX, leave];
        let (_, site) = app.function(&call);
        // The handler sets the other table and goes on at the call.
        let (start, _) = put(&mut app.package, &[Address(0xba, base), Jump(site)]);
        app.package.patch(handler, start);
        let file = built(app);
        let run = ask_within(&[&file], &[site], &VcallOptions::default(), &mut enough());
        let seen = run.answers[0].as_ref().unwrap();
        assert!(seen.rows.is_empty(), "{by:?} {seen:?}");
        let Some(by) = by else {
            assert_eq!(seen.level, "unknown");
            assert_eq!(seen.missing, ["exact-flow"]);
            assert_eq!(run.report.incomplete, Cut::default());
            continue;
        };
        assert_eq!((seen.level, seen.form), ("incomplete", "unknown"), "{by:?}");
        let limit = Exhaustion::Cfg(by);
        let lowest = Some((Va(site.into()), limit));
        assert_eq!(run.report.incomplete.lowest, lowest);
        let json = written_within(&file, &[site], true, &mut enough());
        assert!(json.contains(&format!("\"quota\": \"{by:?}\"")), "{json}");
    }
}

/// A quota that stops a call of a flow that a limit cut counts it for both, and the JSON names the
/// quota of the call and not the limit.
#[test]
fn a_quota_and_a_limit_of_one_call_are_both_told() {
    let by = CfgResource::RecoveryRounds;
    let mut app = App::new();
    let finally = app.package.method();
    app.package.export("@System@@HandleFinally$qqrv", finally);
    let [site, _] = passing(&mut app, finally, Some(by));
    let file = app.package.build();
    // The text of a site is paid for each time that it is asked. This quota gives the flow all that
    // it takes from a whole run, and it does not pay for the text of this many copies.
    let copies = vec![site; 1 << 16];
    let short = || {
        Budget::new(crate::Limits {
            work: 8 << 20,
            ..enough().limits()
        })
    };
    let told = |cause| Cut {
        sites: 1,
        lowest: Some((Va(site.into()), cause)),
        quotas: vec![(cause, 1)],
    };
    let limit = Exhaustion::Cfg(by);
    let quota = Exhaustion::Cfg(CfgResource::ParentWork);
    let options = VcallOptions::default();
    let run = ask_within(&[&file], &[site], &options, &mut short());
    assert_eq!(run.report.incomplete, Cut::default());
    assert_eq!(run.report.limited, told(limit));
    let run = ask_within(&[&file], &copies, &options, &mut short());
    assert_eq!(run.report.incomplete, told(quota));
    assert_eq!(run.report.limited, told(limit));
    let named = |cause| format!("\"quota\": \"{}\"", crate::case::exhaustion_text(cause));
    let json = written_within(&file, &[site], true, &mut short());
    assert!(json.contains(&named(limit)), "{json}");
    let json = written_within(&file, &copies, true, &mut short());
    assert_eq!(json.matches(&named(quota)).count(), copies.len());
    assert!(!json.contains(&named(limit)));
}

/// The search for who enters past the start reads the flow of another function that a limit cuts.
/// Only the calls that it may enter are not known, and each one gets what it gets alone. A jump
/// that the limit left unread is not told from the others of the same part.
#[test]
fn a_flow_that_a_limit_cut_leaves_the_calls_that_it_may_enter_unread() {
    // test ecx, ecx; je over the first call and a ret; or a nop
    let (over, ret) = (&[0x85, 0xc9, 0x74, 9][..], &[0xc3][..]);
    for (opcode, before, between) in [
        (0xe8, &[][..], &[0x90][..]),
        (0xe8, over, ret),
        (0xe9, over, ret),
    ] {
        let mut app = App::new();
        let load = Address(0xba, app.leaf.vmt);
        let pieces = [
            Bytes(before),
            load,
            BY_EDX,
            Bytes(between),
            load,
            BY_EDX,
            RET,
        ];
        let (_, second) = app.function(&pieces);
        let first = second - 9;
        app.package.align();
        let other = app.package.here();
        app.package.export("@App@Long$qqrv", other);
        pass(&mut app.package, 0, CfgResource::Blocks);
        app.package.put(&[opcode]);
        let after = app.package.here() + 4;
        app.package.dword(second.wrapping_sub(after));
        app.package.put(&[0xc3]);
        let file = built(app);
        let read = |sites: &[u32]| {
            let run = ask_within(&[&file], sites, &VcallOptions::default(), &mut enough());
            let levels = run.answers.into_iter().map(|answer| {
                let answer = answer.unwrap();
                (answer.level, answer.assumed.contains(&"indexed-owners"))
            });
            (levels.collect::<Vec<_>>(), run.report.unentered)
        };
        let (levels, unread) = read(&[first, second]);
        assert_eq!(
            levels,
            [("conditional", false), ("conditional", true)],
            "{opcode:x}"
        );
        assert_eq!(
            (unread.sites, unread.quotas[0].0),
            (1, Exhaustion::Cfg(CfgResource::Blocks))
        );
        for (at, site) in [first, second].into_iter().enumerate() {
            let (alone, unread) = read(&[site]);
            assert_eq!(
                (alone[0], unread.sites),
                (levels[at], at as u64),
                "{opcode:x}"
            );
        }
    }
}

/// What else is not certain of another call, as the bytes of a jump that no flow has, is no
/// matter of the limit.
#[test]
fn the_limit_of_a_flow_is_not_told_of_a_call_that_only_other_bytes_may_enter() {
    let mut app = App::new();
    let load = Address(0xba, app.leaf.vmt);
    let (_, second) = app.function(&[load, BY_EDX, load, BY_EDX, RET]);
    let first = second - 8;
    let put = |app: &mut App, opcode, to: u32| {
        app.package.put(&[opcode]);
        let after = app.package.here() + 4;
        app.package.dword(to.wrapping_sub(after));
    };
    put(&mut app, 0xe9, first);
    app.package.align();
    let other = app.package.here();
    app.package.export("@App@Long$qqrv", other);
    pass(&mut app.package, 0, CfgResource::Blocks);
    put(&mut app, 0xe8, second);
    app.package.put(&[0xc3]);
    let file = built(app);
    let options = VcallOptions::default();
    let run = ask_within(&[&file], &[first, second], &options, &mut enough());
    for answer in run.answers {
        let answer = answer.unwrap();
        assert_eq!(answer.level, "conditional");
        assert!(answer.assumed.contains(&"indexed-owners"));
    }
    assert_eq!(run.report.unentered.sites, 1);
}
