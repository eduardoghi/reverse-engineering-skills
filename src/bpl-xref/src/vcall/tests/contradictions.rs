//! What the answers say of the code that contradicts what they suppose.

use super::called::{NAME, called};
use super::changed::{self, BACK, FIELD, POP, SAVE, made, with_return};
use super::received::{CLOSED, Passing};
use super::typed::{Cells, Shapes, cast_to};
use super::writes::{method, put_table};
use super::*;
use crate::denial::{Contrary, Denial};
use crate::images::ImageVa;

const LAST: [Code<'static>; 3] = [TABLE, BY_EDX, RET];
/// The order of the levels, by what they state.
fn height(level: &str) -> u8 {
    match level {
        "proven" => 2,
        "conditional" => 1,
        _ => 0,
    }
}

/// The answer is a candidate with these contradictions, and refusing any names changes none of them
/// and makes no answer state more.
fn assert_conflicts(name: &str, made: &Shapes, expected: &[(&[&'static str], u32)]) {
    let whole = made.answer(&VcallOptions::default());
    let expected: Vec<_> = expected
        .iter()
        .map(|&(names, at)| (names.to_vec(), u64::from(at)))
        .collect();
    assert_eq!(whole.conflicts, expected, "{name}");
    assert_eq!(whole.missing, ["object-type"], "{name}");
    assert_eq!(whole.level, "candidate", "{name}");
    let each = Assumptions::ALL.names().map(|one| vec![one]);
    for refused in each.chain([Assumptions::ALL.names().collect()]) {
        // Without the last one the call may have no function, which is told with no answer.
        let file = made.package.build();
        let run = ask(&[&file], &[made.site], &refusing(&refused));
        let seen = run.answers[0].as_ref().unwrap();
        assert_eq!(seen.conflicts, expected, "{name} without {refused:?}");
        assert!(height(seen.level) <= height(whole.level), "{name}");
        assert_eq!(run.report.incomplete.sites, 0, "{name}");
    }
}

/// Where `code` puts its first instruction.
fn start(code: impl Fn(&Cells) -> Vec<Code<'static>>) -> (Shapes, u32) {
    let at = std::cell::Cell::new(0);
    let made = method(|cells| {
        at.set(cells.start);
        code(cells)
    });
    (made, at.get())
}

#[test]
fn a_table_that_the_function_puts_is_a_contradiction_of_one_name() {
    let (made, at) = start(|cells| [&put_table(cells.vmts[2])[..], &LAST].concat());
    assert_conflicts("an address", &made, &[(&["declared-types"], at)]);
    let text = made.text(false);
    let told = format!("; missing object-type; contradicted declared-types at 0x{at:08x}\n");
    assert!(text.contains(&told), "{text}");
    let step = format!(
        "    the instruction at 0x{at:08x} leaves 0x{:08x} where the object has the address of its \
         table, which is that of no class that it can have\n",
        made.other.vmt
    );
    assert!(text.contains(&step), "{text}");
    let json = made.text(true);
    let item = format!(
        "\"conflicts\": [{{\"names\": [\"declared-types\"], \"at\": \"0x{at:08x}\", \"module\": null}}]"
    );
    assert!(json.contains(&item), "{json}");
    assert!(json.contains(step.trim()), "{json}");

    // mov ecx, address; mov [eax], ecx
    let (made, at) = start(|cells| {
        let put = [Address(0xb9, cells.vmts[2]), Bytes(&[0x89, 0x08])];
        [&put[..], &LAST].concat()
    });
    assert_conflicts("a register", &made, &[(&["declared-types"], at + 5)]);
    let step = format!("0x{:08x} leaves 0x{:08x} where", at + 5, made.other.vmt);
    assert!(made.text(false).contains(&step), "{}", made.text(false));

    // mov byte [eax], 1
    let (made, at) = start(|_| [&[Bytes(&[0xc6, 0x00, 1])][..], &LAST].concat());
    let text = made.text(false);
    let is_told = text.contains(&format!("0x{at:08x} leaves a value where"));
    assert_eq!(is_told, text.contains("possible, not certain"), "{text}");
}

#[test]
fn an_answer_that_nothing_contradicts_has_no_conflict() {
    let made = method(|cells| [&put_table(cells.vmts[0])[..], &LAST].concat());
    let seen = made.answer(&VcallOptions::default());
    assert_eq!((seen.level, seen.conflicts.len()), ("conditional", 0));
    let json = made.text(true);
    assert!(
        json.contains("\"missing\": [],\n  \"conflicts\": [],\n  \"function\""),
        "{json}"
    );
    assert!(!made.text(false).contains("contradicted"));
}

/// Both ways of the function leave another table, so the first of the two is shown.
#[test]
fn a_write_on_every_way_is_a_contradiction_and_one_on_some_is_not() {
    let ways = |first: usize, second: usize| {
        start(move |cells| {
            // test edx, edx; je to the second write; the first one; jmp past the second one
            let [put, first] = put_table(cells.vmts[first]);
            let [_, second] = put_table(cells.vmts[second]);
            let test = Bytes(&[0x85, 0xd2, 0x74, 8]);
            let over = Bytes(&[0xeb, 6]);
            [&[test, put, first, over, put, second][..], &LAST].concat()
        })
    };
    let (made, at) = ways(2, 2);
    assert_conflicts("both", &made, &[(&["declared-types"], at + 4)]);
    for (first, second) in [(2, 0), (0, 2)] {
        let (made, _) = ways(first, second);
        assert_eq!(made.answer(&VcallOptions::default()).conflicts, []);
    }
}

/// The object is in a field of one that may have another table, on both ways or on one of the two.
#[test]
fn a_contradiction_needs_every_way_that_gives_the_object() {
    let ways = |both: bool| {
        start(move |cells| {
            let put = |is_put: bool| match is_put {
                true => put_table(cells.vmts[2]).to_vec(),
                false => vec![Bytes(&[0x90; 6])],
            };
            // test edx, edx; je to the second way; the first one; jmp past the second one
            let test = Bytes(&[0x85, 0xd2, 0x74, 11]);
            let over = Bytes(&[0xeb, 9]);
            let (first, second) = (put(true), put(both));
            [
                &[test],
                &first[..],
                &[FIELD, over],
                &second,
                &[FIELD],
                &LAST,
            ]
            .concat()
        })
    };
    let (made, at) = ways(true);
    assert_conflicts("both", &made, &[(&["declared-types"], at + 4)]);
    let (made, at) = ways(false);
    let seen = made.answer(&VcallOptions::default());
    assert_eq!((seen.level, &seen.conflicts[..]), ("candidate", &[][..]));
    let text = made.text(false);
    let told = format!("the instruction at 0x{:08x} leaves ", at + 4);
    assert!(text.contains(&told), "{text}");
    assert!(text.contains(" (possible, not certain on every way)\n"));
    assert!(!text.contains("contradicted"), "{text}");
}

/// A read through `nil` fails, so the way that gives it does not reach the call.
#[test]
fn a_way_that_gives_nil_takes_no_contradiction_away() {
    let (made, at) = start(|cells| {
        // test edx, edx; je to `xor eax, eax`; the write and the field; jmp past it
        let test = Bytes(&[0x85, 0xd2, 0x74, 11]);
        let none = Bytes(&[0xeb, 2, 0x33, 0xc0]);
        let first = put_table(cells.vmts[2]);
        [&[test], &first[..], &[FIELD, none], &LAST].concat()
    });
    assert_conflicts("nil", &made, &[(&["declared-types"], at + 4)]);
}

#[test]
fn a_routine_that_puts_another_object_in_a_field_is_a_contradiction_of_two_names() {
    let at = std::cell::Cell::new(0);
    let made = made(&|cells| {
        let last = vec![BACK, FIELD, TABLE, BY_EDX, POP];
        // The call comes after `push ebx; mov ebx, eax`.
        at.set(cells.start + 3);
        let put = changed::put_at(&[8], cells.square);
        [vec![SAVE], with_return(&put), last]
    });
    let names = &["declared-types", "published-field"][..];
    assert_conflicts("a field", &made, &[(names, at.get())]);
    let text = made.text(false);
    let told = format!(
        "; declared-types and published-field cannot both hold at 0x{:08x}\n",
        at.get()
    );
    assert!(text.contains(&told), "{text}");
    let step = format!(
        "the instruction at 0x{:08x} leaves in a field the address 0x{:08x}, of an object of a \
         class that the field cannot have\n",
        at.get(),
        made.square.cell
    );
    assert!(
        text.contains(&step) || text.contains("leaves in a field the address"),
        "{text}"
    );
}

/// The object is in a register that a call is supposed to keep, and then another table is put there.
#[test]
fn what_the_object_rests_on_is_part_of_the_contradiction() {
    let (made, at) = start(|cells| {
        // mov dword [ebx], address
        let put = [Bytes(&[0xc7]), Address(3, cells.vmts[2])];
        let last = [BACK, TABLE, BY_EDX, POP, RET];
        [&[SAVE, UNKNOWN_CALL][..], &put, &last].concat()
    });
    let names = &["abi-assumed", "declared-types"][..];
    assert_conflicts("a register", &made, &[(names, at + 5)]);
    let told = format!(
        "; abi-assumed and declared-types cannot both hold at 0x{:08x}\n",
        at + 5
    );
    assert!(made.text(false).contains(&told), "{}", made.text(false));
    // Without a class it is only the line of the register that rests on the call.
    let file = made.package.build();
    let image = PeView::parse(&file, &mut Budget::default()).unwrap();
    let text = |options: VcallOptions| {
        let mut out = Vec::new();
        let sites = [Va(made.site.into())];
        run_vcall(
            &mut out,
            &[&image],
            &sites,
            &options,
            &mut Budget::default(),
        )
        .unwrap();
        String::from_utf8(out).unwrap()
    };
    let rests = "(assumes abi-assumed)";
    assert!(text(VcallOptions::default()).contains(rests));
    let refused = text(refusing(&["abi-assumed"]));
    assert!(
        !refused.contains(rests) && refused.contains(&told),
        "{refused}"
    );
}

/// The write goes by an address that a local variable keeps past a write to an unknown place, or
/// takes the table from such a variable, and the object itself needs no variable.
#[test]
fn what_only_the_write_rests_on_is_part_of_the_contradiction() {
    // push ebp; mov ebp, esp; sub esp, 8
    let first = Bytes(&[0x55, 0x8b, 0xec, 0x83, 0xec, 8]);
    // mov edx, [eax]; call [edx+4]; mov esp, ebp; pop ebp; ret
    let last = [TABLE, BY_EDX, Bytes(&[0x8b, 0xe5, 0x5d]), RET];
    let names = &["declared-types", "private-locals"][..];
    // mov [ebp-4], eax; mov [edx], edx; mov ecx, [ebp-4]; mov dword [ecx], address
    let (made, at) = start(|cells| {
        let keep = Bytes(&[0x89, 0x45, 0xfc, 0x89, 0x12, 0x8b, 0x4d, 0xfc]);
        let put = [Bytes(&[0xc7]), Address(1, cells.vmts[2])];
        [&[first, keep][..], &put, &last].concat()
    });
    assert_conflicts("the address", &made, &[(names, at + 14)]);
    // mov ecx, address; mov [ebp-4], ecx; mov [edx], edx; mov ecx, [ebp-4]; mov [eax], ecx
    let (made, at) = start(|cells| {
        let keep = Bytes(&[0x89, 0x4d, 0xfc, 0x89, 0x12, 0x8b, 0x4d, 0xfc, 0x89, 0x08]);
        [&[first, Address(0xb9, cells.vmts[2]), keep][..], &last].concat()
    });
    assert_conflicts("the value", &made, &[(names, at + 19)]);
}

/// `TOther`, that is of `TBase` too.
fn other_leaf(made: &mut Passing) -> Vmt {
    let other = made.app.package.class(Class {
        name: b"TOther",
        parent: made.app.base.cell,
        methods: &made.app.methods[..2],
        ..Class::default()
    });
    // The code before the next function has to be read up to it.
    made.unnamed(&[RET]);
    other
}

/// Only a call says where the function starts, and that is in the contradiction too.
#[test]
fn what_gives_the_function_is_part_of_the_contradiction() {
    let mut made = Passing::new();
    let other = other_leaf(&mut made);
    let cast = cast_to(made.app.leaf.cell, made.cast);
    let code = [&cast[..3], &put_table(other.vmt), &LAST[..2]].concat();
    let (_, site) = called(&mut made.app, &code);
    let file = made.app.package.build();
    let seen = one(&[&file], site, &VcallOptions::default());
    // `mov dword [eax], address` and `mov edx, [eax]` are before the call.
    let names = vec!["declared-types", NAME];
    assert_eq!(seen.conflicts, [(names, u64::from(site - 8))]);
    assert_eq!(
        (seen.level, seen.missing),
        ("candidate", vec!["object-type"])
    );
}

/// The items and the steps are paid for in the format that takes more, however often a site is asked.
#[test]
fn a_contradiction_is_paid_for_by_the_byte() {
    let (made, _) = start(|cells| [&put_table(cells.vmts[2])[..], &LAST].concat());
    let file = made.package.build();
    let work = Budget::default().limits().work;
    for json in [false, true] {
        let [one, many] = [1, 21].map(|copies| priced(&file, &vec![made.site; copies], json, work));
        let (written, paid) = (many.0 - one.0, many.1 - one.1);
        assert!(written <= paid, "{written} for {paid}");
    }
}

/// Another caller may pass an object that can have that table, and a slot far enough is in what
/// `nil` points to, so neither is certain.
#[test]
fn a_write_that_may_be_right_is_no_contradiction() {
    let assert_possible = |made: &Passing, site: u32| {
        let file = made.app.package.build();
        let seen = one(&[&file], site, &VcallOptions::default());
        assert_eq!((height(seen.level), seen.conflicts), (0, vec![]));
        let text = written(&file, &[site], false);
        assert!(
            text.contains(" (possible, not certain on every way)\n"),
            "{text}"
        );
    };
    let mut made = Passing::new();
    let other = other_leaf(&mut made);
    let put = put_table(other.vmt);
    let leaf = made.app.leaf;
    let (start, site) = called(&mut made.app, &[&put[..], &LAST[..2]].concat());
    made.passes(leaf, start);
    assert_possible(&made, site);

    let mut made = Passing::new();
    let other = other_leaf(&mut made);
    let cast = cast_to(made.app.leaf.cell, made.cast);
    // call dword [edx+0x10000]
    let far = [TABLE, Site(&[0xff, 0x92, 0, 0, 1, 0]), RET];
    let code = [&cast[..3], &put_table(other.vmt), &far].concat();
    let (_, site) = made.app.function(&code);
    assert_possible(&made, site);
}

/// The answer with this work, whether it is incomplete and the work done.
fn within(file: &[u8], site: u32, work: u64, options: &VcallOptions) -> (Answered, u64, u64) {
    let limits = crate::Limits {
        work,
        ..Budget::default().limits()
    };
    let mut budget = Budget::new(limits);
    let mut run = ask_within(&[file], &[site], options, &mut budget);
    let incomplete = run.report.incomplete.sites;
    (run.answers.remove(0), incomplete, budget.used().work)
}

/// The quota may end after the reading with nothing refused, whose answer is not one to give.
#[test]
fn no_quota_leaves_an_answer_that_rests_on_what_was_refused() {
    let (made, _) = start(|_| LAST.to_vec());
    let file = made.package.build();
    let free = Budget::default().limits().work;
    let (whole, _, first) = within(&file, made.site, free, &VcallOptions::default());
    assert!(whole.unwrap().assumed.contains(&"declared-types"));
    let options = refusing(&["declared-types"]);
    let (_, _, both) = within(&file, made.site, free, &options);
    assert!(first < both);
    let mut cut = 0;
    let near = first - 100..(first + 100).min(both);
    let far = (first / 2..both).step_by(both as usize / 200);
    for work in near.chain(far) {
        let (answer, incomplete, _) = within(&file, made.site, work, &options);
        assert!(
            !answer.unwrap().assumed.contains(&"declared-types"),
            "{work}"
        );
        cut += incomplete;
    }
    assert!(cut > 0);
}

/// A quota takes no contradiction away without leaving the answer incomplete.
#[test]
fn a_quota_hides_no_contradiction_in_silence() {
    let (made, at) = start(|cells| [&put_table(cells.vmts[2])[..], &LAST].concat());
    let file = made.package.build();
    let run = |work: u64, options: &VcallOptions| within(&file, made.site, work, options);
    for options in [VcallOptions::default(), refusing(&["declared-types"])] {
        let free = Budget::default().limits().work;
        let (whole, _, needed) = run(free, &options);
        let whole = whole.unwrap();
        assert_eq!(whole.conflicts, [(vec!["declared-types"], at.into())]);
        let mut seen = [0; 2];
        for work in (needed / 2..needed).step_by(needed as usize / 500) {
            let (answer, incomplete, _) = run(work, &options);
            let answer = answer.unwrap();
            let is_told = answer.conflicts == whole.conflicts;
            assert!(is_told || incomplete == 1, "{work} of {needed}");
            assert!(is_told || answer.conflicts.is_empty(), "{work}");
            seen[usize::from(is_told)] += 1;
        }
        assert!(seen.iter().all(|&some| some > 0), "{seen:?}");
    }
}

/// Only the callers say the class of what the function received, and it puts another table there.
#[test]
fn what_the_callers_pass_can_be_contradicted_too() {
    let mut passing = Passing::new();
    let other = other_leaf(&mut passing);
    let put = put_table(other.vmt);
    let (to, site) = passing.unnamed(&[&put[..], &LAST].concat());
    let leaf = passing.app.leaf;
    passing.passes(leaf, to);
    let file = passing.app.package.build();
    let whole = one(&[&file], site, &VcallOptions::default());
    let names = [&["declared-types"][..], &CLOSED].concat();
    let text = written(&file, &[site], false);
    assert_eq!(whole.conflicts, [(names, u64::from(to))], "{text}");
    assert_eq!(
        (whole.level, &whole.missing[..]),
        ("candidate", &["object-type"][..])
    );
    for name in Assumptions::ALL.names() {
        let seen = one(&[&file], site, &refusing(&[name]));
        assert_eq!(seen.conflicts, whole.conflicts, "{name}");
        assert_eq!(height(seen.level), 0, "{name}");
    }
}

fn denial(names: &[&str], at: ImageVa, is_certain: bool) -> Denial {
    let set = names.iter().map(|name| Assumptions::named(name).unwrap());
    let set = set.fold(Assumptions::NONE, Assumptions::union);
    Denial {
        values: set.values,
        program: set.program,
        at,
        what: Contrary::Table(None),
        is_certain,
        by_limit: false,
    }
}

/// Those of the first site.
fn by_hand(list: &[Denial]) -> Denied {
    let mut denied = Denied::from_list(list.iter().map(|&one| (0, one)).collect());
    denied.settle(&mut Budget::default()).unwrap();
    denied
}

/// The first answer of `solved` with what `denied` has against it.
fn denied_by<'t, 's, 'a>(solved: &'t Solved<'s, 'a>, denied: &'t Denied) -> Place<'t, 's, 'a> {
    solved.with(0, denied.of(0))
}

/// The limit is the one of the answer only when each of them needs it, and the same one found twice, with
/// it and without it, does not.
#[test]
fn a_limit_is_told_when_nothing_else_denies_the_class() {
    let at = |va| ImageVa {
        image: 0,
        va: Va(va),
    };
    let one = |va, by_limit| denial(&[], at(va), false).only_by_limit(by_limit);
    let limit = Some(Exhaustion::Cfg(crate::cfg::CfgResource::AddressSearch));
    for (list, count, expected) in [
        (&[][..], 0, None),
        (&[one(1, true)], 1, limit),
        (&[one(1, false)], 1, None),
        (&[one(1, true), one(2, true)], 2, limit),
        (&[one(1, true), one(2, false)], 2, None),
        (&[one(1, false), one(2, true)], 2, None),
        (&[one(1, true), one(1, true)], 1, limit),
        (&[one(1, true), one(1, false)], 1, None),
        (&[one(1, false), one(1, true)], 1, None),
    ] {
        let denied = by_hand(list);
        assert_eq!(denied.list().len(), count, "{list:?}");
        assert_eq!(denied.of(0).limit(), expected, "{list:?}");
    }
}

/// Whatever finds one, an answer with it names no target, says all of it and says how many are not
/// shown.
#[test]
fn a_contradiction_takes_the_level_away_and_is_told_in_both_formats() {
    let mut app = App::new();
    let (_, site) = app.function(&[Address(0xba, app.leaf.vmt), BY_EDX, RET]);
    let (library, file) = (Package::new("lib.bpl").build(), app.package.build());
    let mut budget = Budget::default();
    let images = [&file, &library].map(|file| PeView::parse(file, &mut Budget::default()).unwrap());
    let views: Vec<_> = images.iter().collect();
    let at = |image, va| ImageVa { image, va: Va(va) };
    let three = &["abi-assumed", "declared-types", "given-modules"][..];
    let list = [
        denial(&["published-field"], at(1, 0x40_1234), true),
        denial(three, at(0, 0x40_1000), true),
        denial(&[], at(0, 0x40_2000), false),
    ];
    let options = VcallOptions::default();
    let sites = [Va(site.into())];
    solve(&views, &sites, &options, &mut budget, |_, solved, _| {
        let whole = solved.place(0);
        let facts = whole.traced.sites[whole.at].1.facts.as_ref().unwrap();
        let level = |place: &Place<'_, '_, '_>| {
            let answer = Answer::of(place, facts);
            (
                answer.level.as_str(),
                answer.lacks.names().collect::<Vec<_>>(),
            )
        };
        assert_eq!(level(&whole), ("conditional", vec![]));
        for part in [0..1, 2..3, 0..3] {
            let denied = by_hand(&list[part]);
            let place = denied_by(solved, &denied);
            assert_eq!(level(&place), ("candidate", vec!["object-type"]));
        }
        let denied = by_hand(&list);
        let place = denied_by(solved, &denied);
        let mut text = Vec::new();
        write::text(&mut text, &place).unwrap();
        let text = String::from_utf8(text).unwrap();
        let told = "; contradicted published-field at 0x00401234 of lib.bpl; abi-assumed, \
                    declared-types, given-modules cannot all hold at 0x00401000\n";
        let names: Vec<_> = Assumptions::ALL.names().collect();
        let place_of = |name| names.iter().position(|one| *one == name);
        assert!(place_of("given-modules") < place_of("declared-types"));
        let told = told.replace(
            "declared-types, given-modules",
            "given-modules, declared-types",
        );
        assert!(text.contains(&told), "{text}");
        let mut json = Vec::new();
        write::object(&mut json, &place).unwrap();
        let json = String::from_utf8(json).unwrap();
        assert!(
            json.contains("\"at\": \"0x00401234\", \"module\": \"lib.bpl\"}"),
            "{json}"
        );
        assert!(!json.contains("0x00402000\", \"module\""), "{json}");
        for written in [text, json] {
            assert!(written.contains("the instruction at 0x00401234 of lib.bpl leaves"));
            assert!(written.contains("the instruction at 0x00402000 leaves"));
            assert!(!written.contains("more contradictions"), "{written}");
        }
        Ok(())
    })
    .unwrap();
}

/// The ones that say no more than another are left out, and those of each site are in order.
#[test]
fn the_contradictions_of_an_answer_are_few_and_in_order() {
    let at = |image, va| ImageVa { image, va: Va(va) };
    let one = |names: &[&str], at| denial(names, at, true);
    let own = ["declared-types"];
    let two = ["abi-assumed", "declared-types"];
    let field = ["abi-assumed", "published-field"];
    let maybe = denial(&own, at(0, 1), false);
    let settled = |list: &[(usize, Denial)]| {
        let mut forward = Denied::from_list(list.to_vec());
        forward.settle(&mut Budget::default()).unwrap();
        let mut back = Denied::from_list(list.iter().rev().copied().collect());
        back.settle(&mut Budget::default()).unwrap();
        assert_eq!(forward.list(), back.list());
        forward.list().to_vec()
    };
    let first = one(&own, at(0, 8));
    let other = one(&field, at(0, 9));
    let list = [
        (1, one(&two, at(0, 4))),
        (0, other),
        (0, maybe),
        (0, one(&two, at(0, 2))),
        (0, one(&own, at(1, 3))),
        (0, first),
        (0, maybe),
    ];
    // The same names in the first image come first, and a possible one leaves none out.
    let left = [(0, first), (0, other), (0, maybe), (1, list[0].1)];
    assert_eq!(settled(&list), left);

    let mut names: Vec<_> = Assumptions::ALL.names().take(6).collect();
    names.sort_unstable();
    let many: Vec<_> = (0..6)
        .map(|at_| (3, one(&names[at_..=at_], at(0, 9 - at_ as u64))))
        .collect();
    let mut denied = Denied::from_list(many.clone());
    denied.settle(&mut Budget::default()).unwrap();
    let shown: Vec<_> = denied.of(3).certain().copied().collect();
    let expected: Vec<_> = many[..4].iter().map(|one| one.1).collect();
    assert_eq!(shown, expected);
    assert_eq!(denied.of(3).left_out(), [2, 0]);
    assert_eq!(
        denied.of(2).shown().count() + denied.of(4).shown().count(),
        0
    );
}
