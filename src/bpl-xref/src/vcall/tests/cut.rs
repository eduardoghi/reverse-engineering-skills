//! An answer that a limit of the search for the writes takes says so, and one that goes away without it
//! does not.

use super::reached::{PLACES, Part, made_of, put, put_field};
use super::received::{BODY, Passing};
use super::typed::{Cells, Kind};
use super::*;
use crate::cfg::CfgResource;

const NAME: &str = "AddressSearch";

/// The level of the answer, and whether the limit is given as what left it without more. The quota, the
/// step and the report say the same.
fn told(is_field: bool, first: &dyn Fn(&Cells) -> Part) -> (&'static str, bool) {
    told_of(Kind::default(), is_field, first)
}

fn told_of(kind: Kind, is_field: bool, first: &dyn Fn(&Cells) -> Part) -> (&'static str, bool) {
    let made = made_of(kind, is_field, first);
    let run = ask(
        &[&made.package.build()],
        &[made.site],
        &VcallOptions::default(),
    );
    let limited = &run.report.limited;
    let is_told = limited.sites == 1;
    if is_told {
        let limit = Exhaustion::Cfg(CfgResource::AddressSearch);
        assert_eq!(limited.quotas, [(limit, 1)]);
    }
    let (text, json) = (made.text(false), made.text(true));
    let step = format!("from stopped at the limit {NAME}, so the instruction at 0x");
    assert_eq!(text.contains(&step), is_told, "{text}");
    let quota = format!("\"quota\": \"{NAME}\"");
    assert_eq!(json.contains(&quota), is_told, "{json}");
    let level = run.answers[0].as_ref().unwrap().level;
    (level, is_told)
}

const LINKED: Kind = Kind {
    modern: false,
    described: false,
    cleans: false,
    more: 0,
    inner: &[],
    create: None,
    gives: None,
    cast: None,
    far: 0,
    is_linked: true,
};

const KEPT: (&str, bool) = ("conditional", false);
const LIMITED: (&str, bool) = ("candidate", true);
const GONE: (&str, bool) = ("candidate", false);

/// `mov dword [ecx], address`.
fn by_ecx(address: u32) -> Part {
    vec![Bytes(&[0xc7]), Address(1, address)]
}

/// `each`, `count` times.
fn times(each: &'static [u8], count: usize) -> Part {
    vec![Bytes(each); count]
}

/// `add ecx, [edx+at]`, each time at another place.
fn sums(count: usize) -> Part {
    let sum = |at: usize| Bytes(vec![0x03, 0x4a, 4 * at as u8].leak());
    (0..count).map(sum).collect()
}

/// `mov ecx, [ecx+8]`, and `inc ecx`.
const LOAD: &[u8] = &[0x8b, 0x49, 8];
const STEP: &[u8] = &[0x41];
/// `lea ecx, [ecx]`, which adds nothing.
const SAME: &[u8] = &[0x8d, 0x09];

/// What gives ECX, with the most of it that is followed.
type Limit = (&'static str, usize, fn(usize) -> Part);
const LIMITS: [Limit; 3] = [
    ("loads", 3, |count| times(LOAD, count)),
    ("followed", 32, |count| times(STEP, count)),
    ("names", 7, sums),
];

#[test]
fn an_answer_lost_past_a_limit_names_it() {
    for is_field in PLACES {
        for (name, last, each) in LIMITS {
            let write = |count| told(is_field, &|_| [each(count), by_ecx(5)].concat());
            assert_eq!(write(last), KEPT, "{name} {is_field}");
            assert_eq!(write(last + 1), LIMITED, "{name} {is_field}");
        }
        // test edx, edx and a jump over inc ecx. A register has four definitions at most, which is no
        // limit of this search.
        let many = |_: &Cells| [times(&[0x85, 0xd2, 0x74, 1, 0x41], 4), by_ecx(5)].concat();
        assert_eq!(told(is_field, &many), GONE, "{is_field}");
    }
}

/// The address of the object can be the one that is not followed.
#[test]
fn an_object_past_a_limit_names_it() {
    for is_field in PLACES {
        // mov eax, [eax+12], some times, and mov dword [edx], 5
        let loads = |count| {
            let write = Bytes(&[0xc7, 0x02, 5, 0, 0, 0]);
            let first = |_: &Cells| [times(&[0x8b, 0x40, 12], count), vec![write]].concat();
            told_of(LINKED, is_field, &first)
        };
        // The load of the table counts, and so does the one of the field.
        let last = 2 - usize::from(is_field);
        assert_eq!(loads(last), KEPT, "{is_field}");
        assert_eq!(loads(last + 1), LIMITED, "{is_field}");
    }
}

/// So can the value.
#[test]
fn a_value_past_a_limit_names_it() {
    // inc ecx; dec ecx, some times, and mov [eax+8], ecx
    let value = |count| {
        told(true, &|_| {
            [times(&[0x41, 0x49], count), times(&[0x89, 0x48, 8], 1)].concat()
        })
    };
    assert_eq!(value(16), KEPT);
    assert_eq!(value(17), LIMITED);
}

/// The other write may be before, after or on another path, and may have what the object cannot or what
/// it can.
#[test]
fn an_answer_that_another_write_takes_names_no_limit() {
    for is_field in PLACES {
        for (name, last, each) in LIMITS {
            for other in [false, true] {
                let own = |cells: &Cells, is_other: bool| {
                    let class = if is_field != is_other { 2 } else { 0 };
                    match is_field {
                        false => put(cells.vmts[class]),
                        // mov [eax+8], eax, or mov [eax+8], edx
                        true => times(
                            if is_other {
                                &[0x89, 0x40, 8]
                            } else {
                                &[0x89, 0x50, 8]
                            },
                            1,
                        ),
                    }
                };
                // No class and no object of the file.
                let past = |cells: &Cells| [each(last + 1), by_ecx(cells.start)].concat();
                let expected = if other { GONE } else { LIMITED };
                // test edx, edx; je past
                let maybe = |cells: &Cells| {
                    let write = own(cells, other);
                    let size = if is_field { 3 } else { 6 };
                    [times(vec![0x85, 0xd2, 0x74, size].leak(), 1), write].concat()
                };
                let shown = format!("{name} {is_field} {other}");
                let before = |cells: &Cells| [own(cells, other), past(cells)].concat();
                assert_eq!(told(is_field, &before), expected, "before, {shown}");
                let after = |cells: &Cells| [past(cells), maybe(cells)].concat();
                assert_eq!(told(is_field, &after), expected, "after, {shown}");
                let first = |cells: &Cells| [maybe(cells), past(cells)].concat();
                assert_eq!(told(is_field, &first), expected, "on a path, {shown}");
            }
        }
    }
}

/// A write of a right table by an address past a limit may be in the object and hide another one. It is
/// not when the address has more names than one, so the other one takes the answer by itself.
#[test]
fn a_write_that_a_limit_keeps_from_hiding_another_one_names_it() {
    let hidden = |each: &dyn Fn() -> Part, class: usize| {
        told(false, &|cells| {
            [put(cells.vmts[2]), each(), by_ecx(cells.vmts[class])].concat()
        })
    };
    let copies = |count: usize| move || [times(&[0x8b, 0xc8], 1), times(SAME, count)].concat();
    assert_eq!(hidden(&copies(30), 0), KEPT);
    assert_eq!(hidden(&copies(33), 0), LIMITED);
    // Either write denies it.
    assert_eq!(hidden(&copies(30), 2), GONE);
    assert_eq!(hidden(&copies(33), 2), GONE);
    assert_eq!(hidden(&|| sums(8), 0), GONE);
    assert_eq!(hidden(&|| times(LOAD, 4), 0), GONE);
}

/// A table written past a limit may be the one of an object of the file that is put in the field.
#[test]
fn an_object_of_the_file_whose_table_is_past_a_limit_names_it() {
    // The object comes after the code, 1 byte into its last part. mov ecx, the object; what comes back
    // to it, some times; mov dword [ecx], its table
    let object = |count: usize, class: usize| {
        told(true, &|cells| {
            let object = cells.start + 3;
            [
                &[Bytes(&[0xeb, 5]), Address(0, 0), Address(0xb9, object)][..],
                &times(SAME, count),
                &by_ecx(cells.vmts[class]),
                &put_field(object),
            ]
            .concat()
        })
    };
    assert_eq!(object(20, 2), KEPT);
    assert_eq!(object(33, 2), LIMITED);
    assert_eq!(object(20, 0), GONE);
}

/// A caller whose object has no class by a limit leaves the function that it calls without one.
#[test]
fn an_object_that_a_caller_passes_past_a_limit_names_it() {
    let ask = |count: usize, change: &dyn Fn(&mut Passing, u32)| {
        let mut made = Passing::new();
        let (start, site) = made.unnamed(&BODY);
        let first = [times(STEP, count), by_ecx(5)].concat();
        made.leaf_method(&[&first[..], &[Call(start), RET]].concat());
        change(&mut made, start);
        let run = ask(
            &[&made.app.package.build()],
            &[site],
            &VcallOptions::default(),
        );
        let limit = Exhaustion::Cfg(CfgResource::AddressSearch);
        let is_told = run.report.limited.quotas == [(limit, 1)];
        assert_eq!(run.report.limited.sites, u64::from(is_told));
        let json = written(&made.app.package.build(), &[site], true);
        assert_eq!(json.contains(NAME), is_told, "{json}");
        (run.answers[0].as_ref().unwrap().level, is_told)
    };
    assert_eq!(ask(32, &|_, _| {}), KEPT);
    assert_eq!(ask(33, &|_, _| {}), LIMITED);
    // Another one passes what nothing is known of.
    let other = |made: &mut Passing, to: u32| {
        made.app.function(&[UNKNOWN_CALL, Call(to), RET]);
    };
    assert_eq!(ask(33, &other), GONE);
}
