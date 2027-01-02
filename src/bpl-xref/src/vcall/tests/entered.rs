//! What the file shows of the ways to a call past the start of its function.

use super::*;
use crate::callers::Entry;
use crate::cfg::CfgResource;

#[allow(clippy::duplicate_mod)]
#[path = "../../../tests/support/exception_images.rs"]
mod exception_images;
use exception_images::{Rtl, SIGNATURES};

/// `mov edx, leaf; call [edx+4]` twice and `ret`.
const SECOND: u32 = 13;

fn twice(app: &mut App) -> [u32; 2] {
    let load = Address(0xba, app.leaf.vmt);
    let (start, site) = app.function(&[load, BY_EDX, load, BY_EDX, RET]);
    assert_eq!(site, start + SECOND);
    [start + 5, site]
}

/// The levels of both calls, and whether each one names `indexed-owners`.
fn seen(app: &App, sites: [u32; 2]) -> [(&'static str, bool); 2] {
    let run = ask(&[&app.package.build()], &sites, &VcallOptions::default());
    assert_eq!(run.report.unentered, Cut::default());
    let answers: Vec<_> = run.answers.into_iter().map(Result::unwrap).collect();
    let told = |answer: &Seen| {
        let base = answer.missing == ["base-definition"];
        assert_eq!(answer.level != "conditional", base, "{answer:?}");
        let owners = answer.assumed.contains(&"indexed-owners");
        (answer.level, owners)
    };
    [told(&answers[0]), told(&answers[1])]
}

/// [`seen`], where each call gets the same when it is asked alone.
fn each(app: &App, sites: [u32; 2]) -> [(&'static str, bool); 2] {
    let both = seen(app, sites);
    let alone = sites.map(|site| seen(app, [site; 2])[0]);
    assert_eq!(alone, both);
    both
}

const HOLDS: (&str, bool) = ("conditional", false);
const DOUBTED: (&str, bool) = ("conditional", true);
const DENIED: (&str, bool) = ("candidate", false);

/// Something certain that gets to a call past the start takes its targets away, and leaves those
/// of a call that it does not get to.
#[test]
fn a_certain_way_past_the_start_denies_the_calls_that_it_leads_to() {
    type Enter = fn(&mut App, u32);
    // The export makes a function of its own of what follows, so no one owns the call.
    let named = ("unknown", false);
    let ways: [(&str, _, Enter); 6] = [
        ("a jump of another function", DENIED, |app, to| {
            app.function(&[Jump(to)]);
        }),
        ("a branch with a condition", DENIED, |app, to| {
            app.package.align();
            let at = app.package.put(&[0x0f, 0x84]);
            app.package.dword(to.wrapping_sub(at + 6));
            app.package.put(&[0xc3]);
            app.package.export("@App@Branch$qqrv", at);
        }),
        ("a call", DENIED, |app, to| {
            app.function(&[Call(to), RET]);
        }),
        ("an export", named, |app, to| {
            app.package.export("@App@Middle$qqrv", to);
        }),
        ("a relocated address", DENIED, |app, to| {
            app.package.align();
            app.package.pointer(to);
        }),
        ("an address that the code pushes", DENIED, |app, to| {
            app.function(&[Address(0x68, to), RET]);
        }),
    ];
    for (name, denied, enter) in ways {
        let mut app = App::new();
        let sites = twice(&mut app);
        assert_eq!(seen(&app, sites), [HOLDS; 2], "{name}");
        // Past the first call, then before both.
        let mut second = App::new();
        let sites = twice(&mut second);
        enter(&mut second, sites[1]);
        assert_eq!(seen(&second, sites), [HOLDS, denied], "{name}");
        let mut both = App::new();
        let sites = twice(&mut both);
        enter(&mut both, sites[0]);
        assert_eq!(seen(&both, sites), [denied; 2], "{name}");
        // The end of the function leads to no call.
        let mut end = App::new();
        let sites = twice(&mut end);
        enter(&mut end, sites[1] + 3);
        assert_eq!(seen(&end, sites), [HOLDS; 2], "{name}");
    }
}

/// The function that jumps back is before the one that it enters, so its own flow leaves its span
/// by that jump and is open for no other reason.
#[test]
fn a_jump_back_into_the_function_denies_the_call() {
    for relative in [&[0xeb, 0xee][..], &[0x74, 0xee, 0xc3]] {
        let mut app = App::new();
        let sites = twice(&mut app);
        let after = app.package.here();
        let back = sites[1].wrapping_sub(after + 2) as u8;
        let at = app.package.put(&[relative[0], back]);
        app.package.put(&relative[2..]);
        app.package.export("@App@Back$qqrv", at);
        assert_eq!(seen(&app, sites), [HOLDS, DENIED], "{relative:x?}");
    }
}

/// `call` to the next instruction gives the code its own address. The flow goes on there with the
/// registers and without the stack, so it is no other way in. Another way to the same place is.
#[test]
fn a_call_to_the_next_instruction_is_no_way_in() {
    let mut app = App::new();
    let load = Address(0xba, app.leaf.vmt);
    let next = |app: &App| app.package.here().next_multiple_of(4) + 6;
    // push ebx; call the next one; pop ebx; the call asked; pop ebx
    let to = next(&app);
    let pieces = [
        Bytes(&[0x53]),
        Call(to),
        Bytes(&[0x5b]),
        load,
        BY_EDX,
        Bytes(&[0x5b]),
        RET,
    ];
    let (_, site) = app.function(&pieces);
    assert_eq!(seen(&app, [site; 2]), [HOLDS; 2]);
    app.function(&[Jump(to)]);
    assert_eq!(seen(&app, [site; 2]), [DENIED; 2]);
}

/// The code that leads to the call may come after it, by more than one jump back.
#[test]
fn a_way_into_code_that_jumps_back_denies_the_call() {
    let mut app = App::new();
    let load = Address(0xba, app.leaf.vmt);
    // jmp to the last one, which goes to the one before it, and that to the call
    let pieces = [
        Bytes(&[0xeb, 11]),
        load,
        BY_EDX,
        RET,
        Bytes(&[0xeb, 0xf5]),
        Bytes(&[0xeb, 0xfc]),
        RET,
    ];
    let (_, site) = app.function(&pieces);
    assert_eq!(seen(&app, [site; 2]), [HOLDS; 2]);
    app.function(&[Jump(site + 6)]);
    assert_eq!(seen(&app, [site; 2]), [DENIED; 2]);
}

/// A function that calls its own middle comes there with other registers.
#[test]
fn a_call_of_the_function_to_its_own_middle_denies_the_call() {
    let mut app = App::new();
    let load = Address(0xba, app.leaf.vmt);
    let to = app.package.here().next_multiple_of(4) + 6;
    // nop
    let (_, site) = app.function(&[Call(to), Bytes(&[0x90]), load, BY_EDX, RET]);
    assert_eq!(seen(&app, [site; 2]), [DENIED; 2]);
}

/// The step says what enters and where, for the first way of all.
#[test]
fn a_denied_answer_tells_the_way() {
    let mut app = App::new();
    let sites = twice(&mut app);
    app.function(&[Jump(sites[1])]);
    let from = app.package.here() - 5;
    app.function(&[Jump(sites[1])]);
    for json in [false, true] {
        let text = told(&app, sites[1], json);
        let step = format!(
            "the branch at 0x{from:08x} goes to 0x{:08x}, past the start of the function and on a path to this call",
            sites[1]
        );
        assert!(text.contains(&step), "{text}");
    }
}

/// What the command writes for one call.
fn told(app: &App, site: u32, json: bool) -> String {
    let file = app.package.build();
    let mut free = Budget::default();
    let image = PeView::parse(&file, &mut free).unwrap();
    let mut out = Vec::new();
    let options = VcallOptions {
        json,
        ..VcallOptions::default()
    };
    run_vcall(&mut out, &[&image], &[Va(site.into())], &options, &mut free).unwrap();
    String::from_utf8(out).unwrap()
}

/// `jmp` over what is between two parts of the function, the second of which has the call.
fn parted(app: &mut App, between: &[u8]) -> u32 {
    let load = Address(0xba, app.leaf.vmt);
    let over = [0xeb, between.len() as u8];
    app.function(&[Bytes(&over), Bytes(between), load, BY_EDX, RET])
        .1
}

/// Bytes that no examined flow has next to a part of the function may go on into it. Padding is
/// looked through, and what a jump or a return of an exact flow leaves behind does not.
#[test]
fn unexamined_bytes_before_a_part_are_told() {
    let cases: [(&str, &[u8], (&str, bool)); 7] = [
        ("nothing", &[], HOLDS),
        ("padding after the jump", &[0x90, 0x90], HOLDS),
        ("wide padding", &[0x8d, 0x40, 0, 0x8b, 0xc0], HOLDS),
        ("code", &[0x40], DOUBTED),
        ("code and padding", &[0x40, 0x90], DOUBTED),
        // mov eax, ebx, whose last byte is that of a return, and add eax, 0c3h
        ("the last byte of a return", &[0x8b, 0xc3], DOUBTED),
        ("a return that no flow has", &[0x40, 0xc3], DOUBTED),
    ];
    for (name, between, expected) in cases {
        let mut app = App::new();
        let site = parted(&mut app, between);
        let [seen, _] = seen(&app, [site; 2]);
        assert_eq!(seen, expected, "{name}");
    }
}

/// `mov ecx`, of a number that reads as a jump of `over` bytes.
const fn hides(over: u8) -> [u8; 5] {
    [0xb9, 0x90, 0xeb, over, 0x90]
}

/// Two parts of a function next to each other. The first goes on to the second call, and the
/// second one has the first call. A jump goes over `between` to them, and they begin with `first`.
fn beside(app: &mut App, between: &[u8], first: &[u8]) -> [u32; 2] {
    let load = Address(0xba, app.leaf.vmt);
    let over = [0xeb, between.len() as u8];
    let one = (2 + between.len() + first.len() + 7) as u8;
    let pieces = [
        // test ecx, ecx; je to the second part
        Bytes(&[0x85, 0xc9, 0x74, one]),
        Bytes(&over),
        Bytes(between),
        Bytes(first),
        load,
        Bytes(&[0xeb, 9]),
        load,
        BY_EDX,
        RET,
        BY_EDX,
        RET,
    ];
    let (_, site) = app.function(&pieces);
    [site - 4, site]
}

/// Who falls into a part goes by its paths, and so not to every call of what follows it.
#[test]
fn unexamined_bytes_are_told_of_the_calls_that_they_lead_to() {
    let mut app = App::new();
    let sites = beside(&mut app, &[], &[]);
    assert_eq!(each(&app, sites), [HOLDS; 2]);
    let mut app = App::new();
    let sites = beside(&mut app, &[0x40], &[]);
    assert_eq!(each(&app, sites), [HOLDS, DOUBTED]);
}

/// The bytes of an instruction of the function that read as a branch may be one. Who runs them is
/// already on a path to the calls that the instruction leads to, so they add a way only to another.
#[test]
fn a_branch_inside_an_instruction_is_told_of_the_calls_past_it() {
    // To the same instruction, and to the second part.
    for (over, first) in [(0, HOLDS), (8, DOUBTED)] {
        let mut app = App::new();
        // nop, so that the first part does not touch the start of the function.
        let sites = beside(&mut app, &[0x90], &hides(over));
        assert_eq!(each(&app, sites), [first, HOLDS], "{over}");
    }
    // Back to the first call, from what only comes after the second one.
    let mut app = App::new();
    let load = Address(0xba, app.leaf.vmt);
    let back = hides(0xf1);
    let (_, site) = app.function(&[load, BY_EDX, load, BY_EDX, Bytes(&back), RET]);
    assert_eq!(each(&app, [site - 8, site]), [DOUBTED; 2]);
}

/// The bytes that read as a branch may be of another function, which is between two parts of this
/// one. The part before them leads to the call and does not have them.
#[test]
fn a_branch_inside_another_function_between_two_parts_is_told() {
    // The number of its `mov ecx` is a jump to the second part, or none. Then ret.
    let cases = [
        ([0xb9, 0x90, 0xeb, 2, 0x90, 0xc3], DOUBTED),
        ([0xb9, 0x90, 0x90, 2, 0x90, 0xc3], HOLDS),
    ];
    for (other, expected) in cases {
        let mut app = App::new();
        let site = parted(&mut app, &other);
        let start = site - 5 - other.len() as u32;
        app.function(&[Call(start), RET]);
        app.package.export("@App@Other$qqrv", start);
        assert_eq!(each(&app, [site; 2]), [expected; 2], "{other:x?}");
    }
}

/// Two parts next to each other, the first of which goes only to the other call. The last byte of
/// its `jmp` is an `inc eax` for who comes there, and runs into the second one.
#[test]
fn a_branch_into_the_end_of_another_part_denies_the_call_after_it() {
    let mut app = App::new();
    let load = Address(0xba, app.leaf.vmt);
    let pieces = [
        // test ecx, ecx; je to the second part
        Bytes(&[0x85, 0xc9, 0x74, 7]),
        load,
        Bytes(&[0xeb, 0x40]),
        load,
        BY_EDX,
        RET,
        Bytes(&[0xcc; 55]),
        BY_EDX,
        RET,
    ];
    let (start, last) = app.function(&pieces);
    let sites = [start + 16, last];
    assert_eq!(last, start + 11 + 0x40);
    assert_eq!(each(&app, sites), [HOLDS; 2]);
    app.function(&[Jump(start + 10)]);
    assert_eq!(each(&app, sites), [DENIED; 2]);
}

/// Whoever has the address of a table of the function may jump by it.
#[test]
fn the_address_of_a_table_of_the_function_is_told() {
    let mut app = App::new();
    let load = Address(0xba, app.leaf.vmt);
    let start = app.package.here().next_multiple_of(4);
    let table = start + 28;
    let pieces = [
        // cmp ecx, 1; ja to the first call; jmp [ecx*4+table]
        Bytes(&[0x83, 0xf9, 1, 0x77, 7, 0xff, 0x24]),
        Address(0x8d, table),
        load,
        BY_EDX,
        Bytes(&[0xeb, 14]),
        Bytes(&[0xcc; 6]),
    ];
    assert_eq!(app.function(&pieces).0, start);
    assert_eq!(app.package.here(), table);
    let first = start + 17;
    let after = table + 8;
    app.package.pointer(after);
    app.package.pointer(after);
    app.package.put(&[0xba]);
    app.package.pointer(app.leaf.vmt);
    let second = app.package.put(&[0xff, 0x52, 4, 0xc3]);
    assert_eq!(each(&app, [first, second]), [HOLDS; 2]);
    app.package.align();
    app.package.pointer(table);
    assert_eq!(each(&app, [first, second]), [HOLDS, DOUBTED]);
}

/// An export that was not read may be a way in. A class gives the start of the function, since the
/// exports then give none.
#[test]
fn exports_that_were_not_all_read_are_told() {
    let mut app = App::new();
    let load = Address(0xba, app.leaf.vmt);
    let (start, site) = put(&mut app.package, &[load, BY_EDX, RET]);
    app.package.class(Class {
        name: b"TOther",
        parent: app.base.cell,
        methods: &[start],
        ..Class::default()
    });
    assert_eq!(seen(&app, [site; 2]), [HOLDS; 2]);
    app.package.missing_names = 1;
    assert_eq!(seen(&app, [site; 2]), [DOUBTED; 2]);
}

/// A branch to the padding slides into the part after it.
#[test]
fn a_branch_to_the_padding_before_a_part_denies_the_call() {
    let mut app = App::new();
    let site = parted(&mut app, &[0x90; 4]);
    let (from, _) = app.function(&[Jump(site - 5 - 3)]);
    assert_eq!(seen(&app, [site; 2]), [DENIED; 2]);
    let step = format!(
        "the branch at 0x{from:08x} goes to 0x{:08x}, which runs into 0x{:08x}, past the start of the function and on a path to this call",
        site - 8,
        site - 5
    );
    let text = told(&app, site, false);
    assert!(text.contains(&step), "{text}");
}

/// `test edx, edx; je +2; jmp ecx`, which leaves a flow open.
const OPEN: Code<'_> = Bytes(&[0x85, 0xd2, 0x74, 2, 0xff, 0xe1]);

/// Who goes farther back than the padding that is looked through, or gets there only past a call
/// of a flow that is not exact, is found by the second search.
#[test]
fn who_runs_into_a_part_from_far_before_it_denies_the_call() {
    let nops = [0x90; 100];
    let mut stops = nops;
    stops[50] = 0xc3;
    for (name, between, before, calls, expected) in [
        ("a jump", nops, &[][..], false, DENIED),
        ("a jump that nothing runs", nops, &[RET], false, DOUBTED),
        ("past a call", nops, &[OPEN], true, DENIED),
        (
            "past a call that nothing runs",
            nops,
            &[RET, OPEN],
            true,
            DOUBTED,
        ),
        ("a return on the way", stops, &[], false, DOUBTED),
    ] {
        let mut app = App::new();
        let site = parted(&mut app, &between);
        let (called, _) = app.function(&[RET]);
        let mut code = before.to_vec();
        if calls {
            code.push(Call(called));
        }
        code.push(Jump(site - 5 - 100));
        app.function(&code);
        assert_eq!(seen(&app, [site; 2]), [expected; 2], "{name}");
    }
}

/// One of two branches runs, and only the call that it leads to falls.
#[test]
fn a_branch_that_nothing_runs_is_only_told_beside_one_that_runs() {
    let mut app = App::new();
    let sites = twice(&mut app);
    let (called, _) = app.function(&[RET]);
    app.function(&[OPEN, Call(called), Jump(sites[1])]);
    app.function(&[RET, OPEN, Call(called), Jump(sites[0])]);
    assert_eq!(each(&app, sites), [DOUBTED, DENIED]);
}

/// The limit of one search leaves the answer with its level, and names itself and the owners.
#[test]
fn a_search_that_does_not_end_leaves_the_level_and_is_told() {
    let mut app = App::new();
    let site = parted(&mut app, &[0x90; 120]);
    let file = app.package.build();
    let run = |flow_work: u64| {
        let mut limits = CfgLimits::for_budget(&Budget::default(), 1 << 20);
        limits.flow_work = flow_work;
        let options = VcallOptions {
            session_limits: Some(limits),
            ..VcallOptions::default()
        };
        let run = ask(&[&file], &[site], &options);
        let answer = run.answers.into_iter().next().unwrap().unwrap();
        assert_eq!(answer.level, "conditional", "{flow_work}");
        assert!(answer.assumed.contains(&"indexed-owners"), "{flow_work}");
        let cut = run.report.unentered;
        assert!(
            cut.quotas
                .iter()
                .all(|cut| cut.0 == Exhaustion::Cfg(CfgResource::FlowWork))
        );
        cut.sites == 1
    };
    // More than the padding that is looked through has the name in any case.
    let (mut less, mut enough) = (3_000, 1 << 20);
    assert!(run(less) && !run(enough));
    while enough - less > 1 {
        let middle = less.midpoint(enough);
        match run(middle) {
            true => less = middle,
            false => enough = middle,
        }
    }
    assert!(!run(enough) && run(enough - 1));
}

/// Bytes that read as a branch to the function, in no examined flow, may be one.
#[test]
fn the_bytes_of_a_branch_are_told() {
    let mut app = App::new();
    let sites = twice(&mut app);
    app.package.put(&[0xe9]);
    app.package
        .dword(sites[1].wrapping_sub(app.package.here() + 4));
    assert_eq!(seen(&app, sites), [HOLDS, DOUBTED]);
}

/// Without relocations nothing tells an address of the function from a number. A certain branch
/// is still found.
#[test]
fn an_image_without_relocations_is_told() {
    let mut app = App::new();
    app.package.fixed = true;
    let sites = twice(&mut app);
    assert_eq!(seen(&app, sites), [DOUBTED; 2]);
    app.function(&[Jump(sites[1])]);
    assert_eq!(seen(&app, sites), [DOUBTED, DENIED]);
}

/// Refusing the supposition does not keep the search from being made. What rests on it falls, and
/// the rest stays.
#[test]
fn an_answer_falls_without_the_owners_that_it_rests_on() {
    let options = refusing(&["indexed-owners"]);
    let mut app = App::new();
    let sites = twice(&mut app);
    let answer = one(&[&app.package.build()], sites[1], &options);
    assert_eq!((answer.level, answer.missing.len()), ("conditional", 0));
    app.package.put(&[0xe9]);
    app.package
        .dword(sites[1].wrapping_sub(app.package.here() + 4));
    let answer = one(&[&app.package.build()], sites[1], &options);
    assert_eq!(answer.level, "candidate");
    assert_eq!(answer.missing, ["indexed-owners"]);
    assert!(!answer.assumed.contains(&"indexed-owners"));
}

/// Refusing what every answer of a flow rests on leaves none with targets.
#[test]
fn an_answer_falls_without_the_known_addresses() {
    let mut app = App::new();
    let sites = twice(&mut app);
    let file = app.package.build();
    let answer = one(&[&file], sites[1], &VcallOptions::default());
    assert_eq!((answer.level, answer.assumed.len()), ("conditional", 0));
    let answer = one(&[&file], sites[1], &refusing(&["known-addresses"]));
    assert_eq!(answer.level, "unknown");
    assert_eq!(answer.missing, ["known-addresses"]);
}

/// A quota that ends before the search or in it leaves the answers with the name, and the run
/// says so. With the supposition refused they fall. A certain way found before stays.
#[test]
fn a_quota_that_ends_before_the_search_is_told() {
    let _direct = crate::vcall::Direct::new();
    let mut app = App::new();
    let sites = twice(&mut app);
    // The search of what comes after the first one goes on when it is found.
    for _ in 0..8 {
        app.function(&[Jump(sites[1])]);
    }
    let file = app.package.build();
    let mut whole = Budget::default();
    let last = ask_within(&[&file], &sites, &VcallOptions::default(), &mut whole);
    assert_eq!(last.report.unentered, Cut::default());
    let used = whole.used().work;
    let run = |work: u64, options: &VcallOptions| {
        let mut budget = Budget::new(crate::Limits {
            work,
            ..whole.limits()
        });
        ask_within(&[&file], &sites, options, &mut budget)
    };
    let (mut before, mut inside) = (0, 0);
    for work in (used / 2..used).step_by(7) {
        let refused = run(work, &refusing(&["indexed-owners"]));
        let found = run(work, &VcallOptions::default());
        if found.report.incomplete.sites != 0 {
            continue;
        }
        let answers: Vec<_> = found.answers.into_iter().map(Result::unwrap).collect();
        let cut = found.report.unentered;
        assert_ne!(cut.sites, 0, "{work} {used} {answers:?}");
        assert_eq!(cut.quotas[0].0, Exhaustion::Cfg(CfgResource::ParentWork));
        let levels: Vec<_> = answers.iter().map(|answer| answer.level).collect();
        assert_eq!(levels[0], "conditional", "{work}");
        for answer in &answers {
            let named = answer.assumed.contains(&"indexed-owners");
            assert_eq!(named, answer.level == "conditional", "{work}");
        }
        match (levels[1], cut.sites) {
            ("conditional", 2) => before += 1,
            ("candidate", 1) => inside += 1,
            other => panic!("{work}: {other:?}"),
        }
        assert_eq!(refused.report.unentered.sites, cut.sites, "{work}");
        for answer in refused.answers.into_iter().map(Result::unwrap) {
            assert_eq!(answer.level, "candidate", "{work}");
        }
    }
    assert!(before != 0 && inside != 0, "{before} {inside}");
}

/// Nothing is looked for around a function whose answers name no targets.
#[test]
fn an_answer_without_targets_asks_for_no_search() {
    let mut app = App::new();
    let (_, site) = app.function(&[TABLE, BY_EDX, RET]);
    app.function(&[Jump(site)]);
    let answer = one(&[&app.package.build()], site, &VcallOptions::default());
    assert_eq!(answer.missing, ["object-type"]);
}

/// Nor is anything of its flow kept for one, however long it is.
#[test]
fn an_answer_without_targets_keeps_nothing_of_its_flow() {
    let search = |length: usize| {
        let mut app = App::new();
        let mut pieces = vec![Bytes(&[0x85, 0xc9, 0x74, 1, 0x40]); length];
        pieces.extend([TABLE, BY_EDX, RET]);
        let (_, site) = app.function(&pieces);
        let file = app.package.build();
        let work = |skipped: bool| {
            let _rest = skipped.then(crate::vcall::entered::Skipped::new);
            let mut budget = Budget::default();
            ask_within(&[&file], &[site], &VcallOptions::default(), &mut budget);
            budget.used().work
        };
        work(false) - work(true)
    };
    assert_eq!(search(2), search(60));
}

/// More calls than one search takes, each with an answer of its own.
#[test]
fn the_calls_of_a_large_function_have_an_answer_each() {
    let mut app = App::new();
    let load = Address(0xba, app.leaf.vmt);
    let mut pieces = [load, BY_EDX].repeat(150);
    pieces.push(RET);
    let (start, _) = app.function(&pieces);
    let sites: Vec<_> = (0..150).map(|at| start + 8 * at + 5).collect();
    app.function(&[Jump(sites[70])]);
    let run = ask(&[&app.package.build()], &sites, &VcallOptions::default());
    for (at, answer) in run.answers.into_iter().enumerate() {
        let level = answer.unwrap().level;
        assert_eq!(level == "candidate", at >= 70, "{at}");
    }
}

/// What is found for each call of a function is paid for with the rest of the search. The lists of
/// two sizes tell the memory of a call from that of the image.
#[test]
fn what_is_found_for_a_call_is_paid_for() {
    let memory = |calls: u32, search: bool| {
        let mut app = App::new();
        // mov ebx, leaf
        let mut pieces = vec![Address(0xbb, app.leaf.vmt)];
        pieces.extend((0..calls).map(|_| BY_EBX));
        pieces.push(RET);
        let (start, _) = app.function(&pieces);
        let sites: Vec<_> = (0..calls).map(|at| start + 5 + 3 * at).collect();
        let file = app.package.build();
        let mut budget = Budget::default();
        let _rest = (!search).then(crate::vcall::entered::Skipped::new);
        let run = ask_within(&[&file], &sites, &VcallOptions::default(), &mut budget);
        let levels = run.answers.into_iter().map(|answer| answer.unwrap().level);
        for (at, level) in levels.enumerate() {
            assert_eq!(level, "conditional", "{at}");
        }
        budget.used().memory_bytes
    };
    let of_search = |calls| memory(calls, true) - memory(calls, false);
    let each = (of_search(1000) - of_search(500)) / 500;
    // The answer of the search for each site, the calls of a function with what was
    // found for each one, and the sites by their functions.
    let rows = size_of::<Option<Entry>>() + size_of::<Va>() + size_of::<Entry>();
    let rows = rows + size_of::<(Va, usize)>();
    assert!(each >= rows as u64, "{each} for {rows}");
}

/// A quota that stops the search of a function ends it for the ones after it too, also for one that
/// what is left would pay for.
#[test]
fn a_quota_ends_the_search_of_every_function_after_it() {
    let mut app = App::new();
    let load = Address(0xba, app.leaf.vmt);
    // Many blocks, by `test ecx, ecx`, `je` over `inc eax`.
    let mut pieces = vec![Bytes(&[0x85, 0xc9, 0x74, 1, 0x40]); 40];
    pieces.extend([load, BY_EDX, RET]);
    let (_, large) = app.function(&pieces);
    let (_, small) = app.function(&[load, BY_EDX, RET]);
    let file = app.package.build();
    let within = |work: u64| {
        let limits = crate::Limits {
            work,
            ..crate::Limits::default()
        };
        let mut budget = Budget::new(limits);
        let options = VcallOptions::default();
        let run = ask_within(&[&file], &[large, small], &options, &mut budget);
        let named = run.answers.into_iter().map(|answer| {
            let answer = answer.unwrap();
            let named = answer.assumed.contains(&"indexed-owners");
            (answer.level == "conditional").then_some(named)
        });
        (named.collect::<Option<Vec<_>>>(), budget.used().work)
    };
    let (named, all) = within(crate::Limits::default().work);
    assert_eq!(named, Some(vec![false; 2]));
    let before = {
        let _rest = crate::vcall::entered::Skipped::new();
        within(crate::Limits::default().work).1
    };
    // What the search needs of the flows is paid for before the rest of the answers.
    let enough = |&work: &u64| within(work).0.is_some();
    let before = (before..all).find(enough).unwrap();
    let mut stopped = 0;
    for work in before..all {
        // What is kept of the first flow may leave too little for the answer of the second one.
        let Some(named) = within(work).0 else {
            continue;
        };
        assert!(named[1] || !named[0], "{work}");
        stopped += u32::from(named[0]);
    }
    assert!(stopped != 0);
}

/// `RaiseExcept`, which its bytes tell, starts right after a `call` to it and is a part of the
/// function. That call does not come back, so the flow keeps only what the branch around it has, and
/// the call is a way to the rest with something else.
#[test]
fn a_call_to_the_next_instruction_that_does_not_come_back_is_a_way() {
    let raise = SIGNATURES[Rtl::RaiseExcept as usize];
    let inner = raise.iter().position(|&byte| byte == 0xe8).unwrap();
    let ask = |other: bool| {
        let mut app = App::new();
        let (nothing, _) = app.function(&[RET]);
        // mov ebx, leaf; test ecx, ecx; je the routine; mov ebx, base; call the routine
        let mut pieces = vec![Address(0xbb, app.leaf.vmt), Bytes(&[0x85, 0xc9])];
        if other {
            let entered = [Bytes(&[0x74, 10]), Address(0xbb, app.base.vmt)];
            pieces.extend(entered);
            pieces.push(Bytes(&[0xe8, 0, 0, 0, 0]));
        }
        pieces.extend([
            Bytes(&raise[..inner]),
            Call(nothing),
            Bytes(&raise[inner + 5..]),
        ]);
        pieces.extend([BY_EBX, RET]);
        let (_, site) = app.function(&pieces);
        one(&[&app.package.build()], site, &VcallOptions::default())
    };
    let alone = ask(false);
    assert_eq!(alone.level, "conditional", "{alone:?}");
    let answer = ask(true);
    assert_eq!(answer.level, "candidate", "{answer:?}");
    assert_eq!(answer.missing, ["base-definition"]);
}

/// The answers of many functions come before the search, and by then the cache let go of the flows of
/// most of them. The search does not build those again.
#[test]
fn the_search_builds_no_flow_that_an_answer_had() {
    let work = |functions: u32| {
        let mut app = App::new();
        // A long function, whose flow costs more than all the rest.
        let load = Address(0xba, app.leaf.vmt);
        let mut pieces = vec![load, BY_EDX];
        pieces.extend((0..60).map(|_| Bytes(&[0x85, 0xc0])));
        pieces.push(RET);
        let sites: Vec<_> = (0..functions)
            .map(|_| app.function(&pieces).0 + 5)
            .collect();
        let file = app.package.build();
        let mut budget = Budget::default();
        let run = ask_within(&[&file], &sites, &VcallOptions::default(), &mut budget);
        for answer in run.answers {
            assert_eq!(answer.unwrap().level, "conditional");
        }
        budget.used().work
    };
    // The cache holds the flows of the first two sizes, and not those of the others.
    let [few, held, more, most] = [16, 32, 48, 80].map(work);
    let (each, past) = ((held - few) / 16, (most - more) / 32);
    assert!(past < each + each / 8, "{past} for {each}");
}
