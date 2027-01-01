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
/// `test edx, edx`, and a jump over `inc ecx`, which is one more definition of it.
const OVER: &[u8] = &[0x85, 0xd2, 0x74, 1, 0x41];
/// `lea ecx, [ecx]`, which adds nothing.
const SAME: &[u8] = &[0x8d, 0x09];

/// `push edx`, then `sub esp, edx` and `mov ecx, [esp]`, which may load what any of them put.
fn pushes(count: usize) -> Part {
    [
        times(&[0x52], count),
        times(&[0x2b, 0xe2, 0x8b, 0x0c, 0x24], 1),
    ]
    .concat()
}

/// What gives ECX, with the most of it that is followed.
type Limit = (&'static str, usize, fn(usize) -> Part);
const LIMITS: [Limit; 5] = [
    ("loads", 3, |count| times(LOAD, count)),
    ("followed", 32, |count| times(STEP, count)),
    ("names", 7, sums),
    ("pushed", 31, pushes),
    ("defined", 3, |count| times(OVER, count)),
];

#[test]
fn an_answer_lost_past_a_limit_names_it() {
    for is_field in PLACES {
        for (name, last, each) in LIMITS {
            let write = |count| told(is_field, &|_| [each(count), by_ecx(5)].concat());
            assert_eq!(write(last), KEPT, "{name} {is_field}");
            assert_eq!(write(last + 1), LIMITED, "{name} {is_field}");
        }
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
        // What the code puts in the table of the owner is in the one of its field only by the limit.
        let owner =
            |cells: &Cells| [times(&[0x8b, 0x40, 12], last + 1), put(cells.vmts[0])].concat();
        assert_eq!(told_of(LINKED, is_field, &owner), LIMITED, "{is_field}");
        // So is it with another write past a limit, in the same place of the owner or not.
        let both = |cells: &Cells| {
            let past = [times(LOAD, 4), by_ecx(cells.vmts[0])].concat();
            [owner(cells), past].concat()
        };
        assert_eq!(told_of(LINKED, is_field, &both), LIMITED, "{is_field}");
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
    // mov ecx, [edx], and a jump over the same again, some times, and mov [eax+8], ecx, or
    // lea edi, [ecx] and mov [eax+8], edi
    let many = |count: usize, is_copied: bool| {
        let store: &[u8] = match is_copied {
            false => &[0x89, 0x48, 8],
            true => &[0x8d, 0x39, 0x89, 0x78, 8],
        };
        told(true, &|_| {
            let again = times(&[0x85, 0xd2, 0x74, 2, 0x8b, 0x0a], count);
            [times(&[0x8b, 0x0a], 1), again, vec![Bytes(store)]].concat()
        })
    };
    for is_copied in [false, true] {
        assert_eq!(many(3, is_copied), KEPT, "{is_copied}");
        assert_eq!(many(4, is_copied), LIMITED, "{is_copied}");
    }
}

/// So can what a comparison past the last one that is read says, unless a write denies the class.
#[test]
fn a_comparison_past_a_limit_names_it() {
    for is_field in PLACES {
        // cmp dword [eax], its table; jne to what comes next
        let compared =
            |count: usize, first: &dyn Fn(&Cells) -> Part, last: &dyn Fn(&Cells) -> Part| {
                told(is_field, &|cells| {
                    let one = [
                        Bytes(&[0x81]),
                        Address(0x38, cells.vmts[0]),
                        Bytes(&[0x75, 0]),
                    ];
                    let all = (0..count).flat_map(|_| one).collect();
                    [first(cells), all, last(cells)].concat()
                })
            };
        let none = |_: &Cells| vec![];
        assert_eq!(compared(16, &none, &none), KEPT, "{is_field}");
        assert_eq!(compared(17, &none, &none), LIMITED, "{is_field}");
        // mov [eax+8], eax, or another table
        let write = |cells: &Cells| match is_field {
            true => times(&[0x89, 0x40, 8], 1),
            false => put(cells.vmts[2]),
        };
        for count in [1, 17] {
            assert_eq!(compared(count, &write, &none), GONE, "before, {is_field}");
            let after = compared(count, &none, &write);
            assert_eq!(after, GONE, "after, {is_field}");
        }
    }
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
    // test edx, edx; je past
    let maybe = |table: u32| [times(&[0x85, 0xd2, 0x74, 6], 1), put(table)].concat();
    // One that comes after it on a path is not hidden, whatever comes before.
    let after = |cells: &Cells| {
        let past = [put(cells.vmts[0]), copies(33)(), by_ecx(cells.vmts[0])].concat();
        [past, maybe(cells.vmts[2])].concat()
    };
    assert_eq!(told(false, &after), GONE);
    // What another one leaves does not count for the one that hides.
    let other = |cells: &Cells| {
        let before = [put(cells.vmts[2]), maybe(cells.vmts[0])].concat();
        [before, copies(33)(), by_ecx(cells.vmts[2])].concat()
    };
    assert_eq!(told(false, &other), GONE);
}

/// An address that nothing tells, whatever the limits are, is not one of a limit.
#[test]
fn an_address_that_no_limit_cut_names_none() {
    for is_field in PLACES {
        for code in [
            // movd ecx, xmm0
            &[0x66, 0x0f, 0x7e, 0xc1][..],
            // popcnt ecx, [edx]
            &[0xf3, 0x0f, 0xb8, 0x0a],
            // mov ecx, [ecx]; dec edx; jne to the first
            &[0x8b, 0x09, 0x4a, 0x75, 0xfb],
        ] {
            let write = |_: &Cells| [vec![Bytes(code)], by_ecx(5)].concat();
            assert_eq!(told(is_field, &write), GONE, "{code:x?} {is_field}");
        }
    }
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
    // Nor can one of another class be the table of it.
    assert_eq!(object(33, 0), GONE);
    // mov edx, its table; inc edx and dec edx, some times; mov [ecx], edx
    let table = |count: usize, class: usize, other: u32| {
        told(true, &|cells| {
            let object = cells.start + 3;
            [
                &[Bytes(&[0xeb, 5]), Address(0, 0), Address(0xb9, object)][..],
                &[Address(0xba, cells.vmts[class])],
                &times(&[0x42, 0x4a], count),
                &times(&[0x89, 0x11], 1),
                &put_field(object + other),
            ]
            .concat()
        })
    };
    assert_eq!(table(15, 2, 0), KEPT);
    assert_eq!(table(16, 2, 0), LIMITED);
    assert_eq!(table(0, 0, 0), GONE);
    // The object in the field is another one.
    assert_eq!(table(16, 2, 4), GONE);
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

/// A routine that gives back an object of the file does not say which one.
#[test]
fn an_address_that_a_routine_gives_back_names_none() {
    // mov eax, the start of the code; mov dword [eax], 5; ret
    let kind = Kind {
        create: Some(&[0xb8, 0, 0x10, 0x40, 0, 0xc7, 0x00, 5, 0, 0, 0, 0xc3]),
        ..Kind::default()
    };
    // mov ebx, eax; the call; mov ecx, eax; the write, or nothing; mov eax, ebx
    let given = |write: Part| {
        told_of(kind, false, &|cells| {
            let call = [
                Bytes(&[0x8b, 0xd8]),
                Call(cells.create),
                Bytes(&[0x8b, 0xc8]),
            ];
            [&call[..], &write, &[Bytes(&[0x8b, 0xc3])]].concat()
        })
    };
    assert_eq!(given(vec![]), KEPT);
    assert_eq!(given(by_ecx(5)), GONE);
}

/// What a limit took in a function says nothing of the next one.
#[test]
fn the_limit_of_a_function_is_not_the_one_of_another() {
    // movd ecx, xmm0
    let untold = times(&[0x66, 0x0f, 0x7e, 0xc1], 1);
    let past = [times(STEP, 33), by_ecx(5)].concat();
    // mov dword [eax], 5, which takes the class without the limit too
    let taken = [past.clone(), put(5)].concat();
    let [limited, untold, taken] = [past, [untold, by_ecx(5)].concat(), taken].map(|first| {
        let before = [first, vec![TABLE]].concat();
        let sizes = before.iter().map(|one| match one {
            Bytes(bytes) => bytes.len() as u32,
            _ => 5,
        });
        let site = sizes.sum::<u32>();
        ([&before[..], &[BY_EDX, RET]].concat(), site)
    });
    for (is_first, gone) in [
        (true, &untold),
        (false, &untold),
        (true, &taken),
        (false, &taken),
    ] {
        let mut made = Passing::new();
        let mut add = |(code, site): &(Part, u32)| made.leaf_method(code) + site;
        let sites = match is_first {
            true => [add(&limited), add(gone)],
            false => [add(gone), add(&limited)],
        };
        let file = made.app.package.build();
        let run = ask(&[&file], &sites, &VcallOptions::default());
        assert_eq!(run.report.limited.sites, 1, "{is_first}");
        let told = written(&file, &sites, true).matches(NAME).count();
        let alone = sites.map(|site| written(&file, &[site], true).matches(NAME).count());
        assert_eq!(alone[usize::from(is_first)], 0, "{is_first}");
        assert_eq!(told, alone.iter().sum(), "{is_first}");
    }
}

/// A routine called may write more bytes than a size tells. What it does not get to is lost only by
/// that, and what it gets to is not.
#[test]
fn a_write_of_a_routine_past_a_size_names_the_limit() {
    let called = |is_field: bool, code: &[u8], before: Part| {
        let kind = Kind {
            create: Some(code.to_vec().leak()),
            ..Kind::default()
        };
        // mov ebx, eax; mov ecx, edx, and mov eax, ebx
        let first = |cells: &Cells| {
            let keep = Bytes(&[0x8b, 0xd8, 0x8b, 0xca]);
            let call = vec![keep, Call(cells.create), Bytes(&[0x8b, 0xc3])];
            [before.clone(), call].concat()
        };
        told_of(kind, is_field, &first)
    };
    // and ecx, mask; mov dword [eax+ecx*4+disp], 5; ret
    let indexed = |mask: u8, disp: i32| {
        let store = [&[0xc7, 0x84, 0x88][..], &disp.to_le_bytes(), &[5, 0, 0, 0]].concat();
        [&[0x83, 0xe1, mask][..], &store, &[0xc3]].concat()
    };
    for is_field in PLACES {
        let by = |mask, disp| called(is_field, &indexed(mask, disp), Vec::new());
        assert_eq!(by(0x3e, 16), KEPT, "{is_field}");
        assert_eq!(by(0x3f, 16), LIMITED, "{is_field}");
        // Up to the dword before the object, and over it.
        assert_eq!(by(0x3f, -0x100), LIMITED, "{is_field}");
        assert_eq!(by(0x3f, -0x80), GONE, "{is_field}");
        // mov dword [eax+ecx*4+16], 5 by an index of no known bits
        let any = [0xc7, 0x44, 0x88, 16, 5, 0, 0, 0, 0xc3];
        assert_eq!(called(is_field, &any, Vec::new()), GONE, "{is_field}");
        // push edi; lea edi, [eax+16]; mov ecx, count; rep stosd; pop edi; ret
        let filled = |count: u8| {
            let count = [0xb9, count, 0, 0, 0];
            let fill = [
                &[0x57, 0x8d, 0x78, 16][..],
                &count,
                &[0xf3, 0xab, 0x5f, 0xc3],
            ]
            .concat();
            called(is_field, &fill, Vec::new())
        };
        assert_eq!(filled(63), KEPT, "{is_field}");
        assert_eq!(filled(64), LIMITED, "{is_field}");
    }
    // mov dword [eax], 5, which takes the class with no limit
    let gone = vec![Bytes(&[0xc7, 0x00, 5, 0, 0, 0])];
    assert_eq!(called(false, &indexed(0x3f, 16), gone), GONE);
}

/// What takes the class without the limit takes it with the limit too, and from all that is read
/// through it. Here what is written past the limit denies nothing of the object of the field, so only
/// the field says that it is another one.
#[test]
fn a_write_past_a_limit_leaves_the_refusal_of_another_one() {
    // mov [eax+8], eax, which puts an object of another class, and the same past test edx, edx; je
    const OTHER: &[u8] = &[0x89, 0x40, 8];
    const MAYBE: &[u8] = &[0x85, 0xd2, 0x74, 3, 0x89, 0x40, 8];
    let refused = |name: &str, hides: bool, past: &dyn Fn(&Cells) -> Part| {
        assert_ne!(told(true, past), GONE, "{name}");
        for other in [OTHER, MAYBE] {
            let other = || times(other, 1);
            let before = |cells: &Cells| [other(), past(cells)].concat();
            let after = |cells: &Cells| [past(cells), other()].concat();
            let hidden = if hides { LIMITED } else { GONE };
            assert_eq!(told(true, &before), hidden, "before, {name}");
            assert_eq!(told(true, &after), GONE, "after, {name}");
        }
    };
    for (name, last, each) in LIMITS {
        for count in [last, last + 1] {
            // Where ESP is not known, a table in the frame may be in any object.
            let table = |cells: &Cells| if name == "pushed" { 5 } else { cells.vmts[2] };
            let past = |cells: &Cells| [each(count), by_ecx(table(cells))].concat();
            // An address past the limit that no other name tells may be the field, over what it had.
            let hides = matches!(name, "followed" | "defined") && count > last;
            refused(&format!("{name} {count}"), hides, &past);
        }
    }
    // cmp dword [eax], its table; jne to what comes next
    for count in [16, 17] {
        refused(&format!("comparisons {count}"), false, &|cells| {
            let one = [
                Bytes(&[0x81]),
                Address(0x38, cells.vmts[0]),
                Bytes(&[0x75, 0]),
            ];
            (0..count).flat_map(|_| one).collect()
        });
    }
    // inc ecx; dec ecx, some times, and mov [eax+8], ecx, which the other write hides or not
    for count in [16, 17] {
        let value = times(&[0x41, 0x49], count);
        let maybe = [value, times(&[0x89, 0x48, 8], 1), times(MAYBE, 1)].concat();
        assert_eq!(told(true, &|_| maybe.clone()), GONE, "value {count}");
    }
}

/// So does a routine that may write past a size, whatever it writes there.
#[test]
fn a_routine_past_a_size_leaves_the_refusal_of_a_write() {
    let called = |routine: &[u8], other: &'static [u8]| {
        let kind = Kind {
            create: Some(routine.to_vec().leak()),
            ..Kind::default()
        };
        // mov ebx, eax; mov ecx, edx, and mov eax, ebx
        told_of(kind, true, &|cells| {
            let keep = Bytes(&[0x8b, 0xd8, 0x8b, 0xca]);
            vec![keep, Call(cells.create), Bytes(&[0x8b, 0xc3]), Bytes(other)]
        })
    };
    // and ecx, mask; mov dword [eax+ecx*4+16], 5; ret
    let indexed = |mask: u8| vec![0x83, 0xe1, mask, 0xc7, 0x44, 0x88, 16, 5, 0, 0, 0, 0xc3];
    // push edi; lea edi, [eax+16]; mov ecx, count; rep stosd; pop edi; ret
    let filled = |count: u8| {
        let count = [0xb9, count, 0, 0, 0];
        [
            &[0x57, 0x8d, 0x78, 16][..],
            &count,
            &[0xf3, 0xab, 0x5f, 0xc3],
        ]
        .concat()
    };
    // and ecx, mask; btc [eax+16], ecx; ret
    let changed = |mask: u32| {
        let mask = mask.to_le_bytes();
        [&[0x81, 0xe1][..], &mask, &[0x0f, 0xbb, 0x48, 16, 0xc3]].concat()
    };
    for (name, routine, alone) in [
        ("252 bytes", indexed(0x3e), KEPT),
        ("256 bytes", indexed(0x3f), LIMITED),
        ("a fill of 252 bytes", filled(63), KEPT),
        ("a fill of 300 bytes", filled(75), LIMITED),
        ("a bit of 252 bytes", changed(0x7df), KEPT),
        ("a bit of 4096 bytes", changed(0x7fff), LIMITED),
    ] {
        assert_eq!(called(&routine, &[]), alone, "{name}");
        // mov [eax+8], eax, and the same past test edx, edx; je
        for other in [&[0x89, 0x40, 8][..], &[0x85, 0xd2, 0x74, 3, 0x89, 0x40, 8]] {
            assert_eq!(called(&routine, other), GONE, "{name} {other:x?}");
        }
    }
}
