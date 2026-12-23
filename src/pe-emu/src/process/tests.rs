//! Tests of the parts that don't need a process, on every system.

use std::cell::Cell;
use std::io::{self, ErrorKind};
use std::ops::Range;

use super::proc::{Kept, Mapping, Status, denied, is_over, modules, runs};
use super::*;

fn put(data: &mut [u8], at: usize, bytes: &[u8]) {
    data[at..at + bytes.len()].copy_from_slice(bytes);
}

/// Header of a PE file with a code section at 0x1000 and a data section at 0x2000.
fn header(stamp: u32) -> Vec<u8> {
    let mut data = vec![0; 0x400];
    put(&mut data, 0, b"MZ");
    put(&mut data, 0x3C, &0x40u32.to_le_bytes());
    put(&mut data, 0x40, b"PE\0\0\x64\x86\x02\0");
    put(&mut data, 0x48, &stamp.to_le_bytes());
    put(&mut data, 0x54, &0xF0u16.to_le_bytes());
    put(&mut data, 0x58, &[0x0B, 2]);
    put(&mut data, 0x68, &0x1010u32.to_le_bytes());
    put(&mut data, 0x90, &0x3000u32.to_le_bytes());
    let table = 0x58 + 0xF0;
    for (i, flags) in [0x6000_0020u32, 0xC000_0040].iter().enumerate() {
        let at = table + 40 * i;
        put(&mut data, at + 12, &(0x1000 * (i as u32 + 1)).to_le_bytes());
        put(&mut data, at + 36, &flags.to_le_bytes());
    }
    data
}

fn build(stamp: u32) -> Build {
    Build::of_file(&header(stamp)).expect("a valid header")
}

#[track_caller]
fn refusal<T>(result: Result<T>) -> String {
    match result {
        Err(Error::Refused(text)) => text,
        Err(other) => panic!("a refusal was expected and not {other:?}"),
        Ok(_) => panic!("a refusal was expected"),
    }
}

#[track_caller]
fn has(text: &str, part: &str) {
    assert!(text.contains(part), "{part:?} is not in {text:?}");
}

#[test]
fn a_header_gives_the_build() {
    let expected = Build {
        machine: 0x8664,
        stamp: 7,
        size: 0x3000,
        entry: 0x1010,
    };
    assert_eq!(build(7), expected);
}

#[test]
fn a_header_that_is_cut_or_wrong_is_refused() {
    let whole = header(7);
    for size in 0..0x94 {
        refusal(Build::of_file(&whole[..size]));
    }
    for (at, bytes) in [
        (0, &b"ZM"[..]),
        (0x3C, &[0xFF; 4]),
        (0x3C, &[0xF0, 3, 0, 0]),
        (0x40, b"NE"),
        (0x58, &[7, 1]),
    ] {
        let mut data = whole.clone();
        put(&mut data, at, bytes);
        has(
            &refusal(Build::of_file(&data)),
            "this is not a valid PE file",
        );
    }
}

fn module(base: u64, name: &str, build: Option<Build>) -> Module {
    Module {
        base,
        size: 0x3000,
        name: (!name.is_empty()).then(|| name.into()),
        build,
    }
}

#[test]
fn an_address_belongs_to_the_module_that_covers_it() {
    let modules = [
        module(0x1_0000, "a.dll", None),
        module(0x2_0000, "b.dll", None),
    ];
    let name = |at| module_at(&modules, at).map(Module::label);
    assert_eq!(name(0xFFFF), None);
    assert_eq!(name(0x1_0000), Some("a.dll".into()));
    assert_eq!(name(0x1_2FFF), Some("a.dll".into()));
    assert_eq!(name(0x1_3000), None);
    assert_eq!(name(0x2_0001), Some("b.dll".into()));
    assert_eq!(name(u64::MAX), None);
}

#[test]
fn the_build_decides_the_module_and_the_name_only_a_tie() {
    let modules = [
        module(0x1_0000, "Mod.dll", Some(build(1))),
        module(0x2_0000, "other.dll", Some(build(2))),
        module(0x3_0000, "twin.dll", Some(build(3))),
        module(0x4_0000, "Twin2.dll", Some(build(3))),
        module(0x5_0000, "broken.dll", None),
        Module {
            size: 0,
            ..module(0x6_0000, "Gone.dll", None)
        },
    ];
    let find = |name: &str, stamp| find_build(&modules, name, &build(stamp)).map(|m| m.base);
    assert_eq!(find("mod.dll", 1).expect("found"), 0x1_0000);
    assert_eq!(find("copy of it.dll", 1).expect("found"), 0x1_0000);
    // Another build has the name of the file, and the same build has another name
    assert_eq!(find("mod.dll", 2).expect("found"), 0x2_0000);
    assert_eq!(find("C:\\dir\\TWIN2.DLL", 3).expect("found"), 0x4_0000);
    has(
        &refusal(find("copy.dll", 3)),
        "2 modules of the same build as copy.dll",
    );
    let text = refusal(find("mod.dll", 9));
    has(
        &text,
        "another build of mod.dll loaded, with another time stamp.",
    );
    has(
        &refusal(find("broken.dll", 9)),
        "its header in memory isn't valid",
    );
    has(
        &refusal(find("gone.dll", 9)),
        "gone.dll in its list of modules, but there is no image of a file at its address, 0x60000,",
    );
    assert_eq!(module_at(&modules, 0x6_0000), None);
    let text = refusal(find("none.dll", 9));
    assert_eq!(text, "none.dll isn't loaded in the process");
}

#[test]
fn a_module_without_a_name_is_found_by_its_build() {
    let modules = [
        module(0x1_0000, "", Some(build(1))),
        module(0x2_0000, "a.dll", Some(build(2))),
        // Nothing is known about this one, not even that it is a file
        Module {
            size: 0,
            ..module(0x3_0000, "", None)
        },
    ];
    let found = find_build(&modules, "a.dll", &build(1)).expect("found");
    assert_eq!(found.label(), "module at 0x10000");
    let text = refusal(find_build(&modules, "b.dll", &build(3)));
    has(&text, "one of the modules without a name (1)");
}

#[test]
fn every_field_of_the_header_counts_in_the_build() {
    let one = build(1);
    for (other, said) in [
        (
            Build {
                machine: 0x14C,
                ..one
            },
            "another machine",
        ),
        (Build { stamp: 2, ..one }, "another time stamp"),
        (
            Build {
                size: 0x4000,
                ..one
            },
            "another image size",
        ),
        (Build { entry: 0, ..one }, "another entry point"),
        (
            Build {
                stamp: 2,
                size: 1,
                entry: 0,
                ..one
            },
            "another time stamp, another image size and another entry point",
        ),
    ] {
        let modules = [module(0x1_0000, "a.dll", Some(other))];
        has(&refusal(find_build(&modules, "a.dll", &one)), said);
    }
}

fn changes(file: &[u8], memory: &[u8], skip: &[Range<u64>]) -> Vec<(u64, Vec<u8>, Vec<u8>)> {
    code_changes(0x1000, file, memory, skip)
        .map(|c| (c.at, c.file.to_vec(), c.memory.to_vec()))
        .collect()
}

#[test]
fn close_differences_are_one_change() {
    let file = [0u8; 32];
    let mut memory = file;
    // Three equal bytes between two differences join them, and four split them
    for at in [0, 4, 9, 31] {
        memory[at] = 1;
    }
    let found = changes(&file, &memory, &[]);
    let places: Vec<(u64, usize)> = found.iter().map(|c| (c.0, c.1.len())).collect();
    assert_eq!(places, [(0x1000, 5), (0x1009, 1), (0x101F, 1)]);
    assert_eq!(found[0].1, [0; 5]);
    assert_eq!(found[0].2, [1, 0, 0, 0, 1]);
    assert_eq!(changes(&file, &file, &[]), []);
    assert_eq!(changes(&[], &[], &[]), []);
}

#[test]
fn changes_are_found_in_any_page() {
    for size in [0x1000, 0x2000, 0x2801] {
        let file = vec![0x90; size];
        for at in [0, 0xFFF, 0x1000, 0x1FFE, size - 1] {
            let mut memory = file.clone();
            let Some(byte) = memory.get_mut(at) else {
                continue;
            };
            *byte = 0xCC;
            assert_eq!(
                changes(&file, &memory, &[]),
                [(0x1000 + at as u64, vec![0x90], vec![0xCC])]
            );
        }
    }
}

#[test]
fn skipped_bytes_are_never_part_of_a_change() {
    let file = [0u8; 32];
    let memory = [1u8; 32];
    let places = |skip: &[Range<u64>]| -> Vec<(u64, usize)> {
        let found = changes(&file, &memory, skip);
        found.iter().map(|c| (c.0, c.1.len())).collect()
    };
    assert_eq!(places(&[]), [(0x1000, 32)]);
    // Out of order, overlapping, empty, and past both ends
    let skip = [
        0x101C..0x2000,
        0x1008..0x100C,
        0x1009..0x1010,
        0x1012..0x1012,
        0..0x1002,
        0x5000..0x6000,
    ];
    assert_eq!(places(&skip), [(0x1002, 6), (0x1010, 12)]);
    assert_eq!(places(std::slice::from_ref(&(0..u64::MAX))), []);
}

type Regions = Vec<std::result::Result<Region, String>>;

fn regions(ranges: &[(u64, u64, Access)]) -> Regions {
    let region = |r: &(u64, u64, Access)| {
        Ok(Region {
            range: r.0..r.1,
            access: r.2,
        })
    };
    ranges.iter().map(region).collect()
}

#[test]
fn the_highest_free_range_is_chosen() {
    use Access::{Closed, Free, Read};
    let used = [
        (0x1_0000, 0x2_0000, Read),
        (0x2_0000, 0x5_0000, Free),
        (0x5_0000, 0x6_1000, Closed("")),
        // Free without a region, as in Linux
        (0x9_0000, 0xA_0000, Read),
    ];
    let gap = |size, within| {
        highest_gap(regions(&used).into_iter(), size, 0x1_0000, &within).expect("no error")
    };
    assert_eq!(gap(0x1000, 0..0xA_0000), Some(0x8_0000));
    assert_eq!(gap(0x2_0000, 0..0xA_0000), Some(0x7_0000));
    // The start of the free bytes isn't aligned, so they have room for less than their size
    assert_eq!(gap(0x2_F000, 0..0xA_0000), Some(0x2_0000));
    assert_eq!(gap(0x3_0000, 0..0xA_0000), Some(0x2_0000));
    assert_eq!(gap(0x3_1000, 0..0xA_0000), None);
    // After the last region, and inside narrow bounds
    assert_eq!(gap(0x1_0000, 0..0x10_0000), Some(0xF_0000));
    assert_eq!(gap(0x1000, 0x3_0000..0x4_8000), Some(0x4_0000));
    assert_eq!(gap(0x1000, 0x4_8000..0x5_8000), None);
    assert_eq!(gap(0, 0..0xA_0000), None);
    assert_eq!(gap(u64::MAX, 0..u64::MAX), None);
    let none = highest_gap(regions(&used).into_iter(), 1, 0, &(0..0xA_0000));
    assert_eq!(none.expect("no error"), None);
}

#[test]
fn the_parts_of_a_range_are_joined_and_cut() {
    use Access::{Closed, Free, Read, Write};
    let list = [
        (0x1000, 0x3000, Read),
        (0x3000, 0x5000, Write),
        (0x5000, 0x6000, Closed("closed")),
        (0x6000, 0x7000, Free),
        (0x7000, 0x8000, Read),
        (0x9000, 0xB000, Read),
        (0xB000, 0xC000, Read),
    ];
    let found = |within, wanted| {
        parts(regions(&list).into_iter(), &within, wanted).expect("the regions are good")
    };
    let written = found(0..0x10000, |access| access == Write);
    assert_eq!(written, std::slice::from_ref(&(0x3000..0x5000)));
    let all = |access| matches!(access, Read | Write);
    assert_eq!(
        found(0x2000..0xA000, all),
        [0x2000..0x5000, 0x7000..0x8000, 0x9000..0xA000]
    );
    assert_eq!(found(0x5000..0x7000, all), []);
    assert_eq!(found(0x3000..0x3000, all), []);
    assert_eq!(found(0..0x10000, all).len(), 3);
    let endless = std::iter::repeat_with(|| {
        Ok(Region {
            range: 0..1,
            access: Free,
        })
    });
    assert!(parts(endless, &(0..2), all).is_err());
    assert!(parts([Err("lost".into())].into_iter(), &(0..2), all).is_err());
}

#[test]
fn an_endless_list_of_regions_ends_in_an_error() {
    let mut count = 0;
    let endless = std::iter::repeat_with(|| {
        count += 1;
        Ok(Region {
            range: 0..1,
            access: Access::Read,
        })
    });
    let text = highest_gap(endless, 1, 1, &(0..0x10_0000)).expect_err("too many");
    has(&text, "more than 1048576 ranges");
    assert_eq!(count, MAX_REGIONS + 1);
}

#[test]
fn a_range_is_readable_only_when_every_byte_is() {
    use Access::{Closed, Free, Read};
    let map = [
        (0x1000, 0x2000, Closed("low")),
        (0x2000, 0x3000, Read),
        (0x3000, 0x5000, Read),
        (0x5000, 0x6000, Closed("guard")),
        (0x7000, 0x8000, Read),
        (0x8000, 0x9000, Free),
    ];
    let hole = |at, size| {
        let result = readable(regions(&map).into_iter(), at, size);
        result.err().map(|h| (h.at, h.why))
    };
    let missing = "there is no memory there";
    assert_eq!(hole(0x2000, 0x3000), None);
    assert_eq!(hole(0x2FFF, 2), None);
    assert_eq!(hole(0x1FFF, 2), Some((0x1FFF, "low".into())));
    assert_eq!(hole(0x4FFF, 2), Some((0x5000, "guard".into())));
    assert_eq!(hole(0x6000, 1), Some((0x6000, missing.into())));
    assert_eq!(hole(0x7FFF, 2), Some((0x8000, missing.into())));
    assert_eq!(hole(0x9000, 1), Some((0x9000, missing.into())));
    assert_eq!(hole(0x9000, 0), None);
    assert!(hole(u64::MAX, 2).is_some());
    let map = [
        (0x1000, 0x3000, Access::Write),
        (0x3000, 0x4000, Read),
        (0x4000, 0x8000, Access::Write),
    ];
    let writable = readable(regions(&map).into_iter(), 0x2000, 0x3000);
    assert_eq!(writable.ok(), Some(vec![0x2000..0x3000, 0x4000..0x5000]));
    let failed = vec![Err("no answer".to_string())];
    let failed = readable(failed.into_iter(), 0x1000, 1);
    assert_eq!(failed.err().map(|h| h.why), Some("no answer".into()));
}

#[test]
fn a_line_of_maps_is_understood() {
    let parsed = |line: &str| Mapping::parse(line.as_bytes());
    let line = "140000000-140001000 r-xp 00001000 08:01 42                 /srv/My Games/Pro.exe\n";
    let expected = Mapping {
        range: 0x1_4000_0000..0x1_4000_1000,
        readable: true,
        writable: false,
        executable: true,
        offset: 0x1000,
        inode: 42,
        file: Some("Pro.exe".into()),
        device: false,
    };
    assert_eq!(parsed(line), Some(expected));
    let file = |line: &str| parsed(line).expect("a mapping").file;
    assert_eq!(file("1000-2000 ---p 00000000 00:00 0 \n"), None);
    assert_eq!(
        file("1000-2000 rw-p 00000000 00:00 0          [heap]\n"),
        None
    );
    let deleted = "1000-2000 r--p 00000000 08:01 42   /a/b.dll (deleted)\n";
    assert_eq!(file(deleted), Some("b.dll".into()));
    let hidden = "1000-2000 r--p 00000000 08:01 42   /a/b\x1B[31m.dll\n";
    assert_eq!(file(hidden), Some("b?[31m.dll".into()));
    let closed = parsed("1000-2000 -wxp 00000000 00:00 0").expect("a mapping");
    assert!(!closed.readable && closed.writable && closed.executable);
    // The kernel writes a line break as an escape in octal, and nothing else
    let broken = "1000-2000 r--p 00000000 08:01 42   /a b/c\\012 d\\x.dll (deleted)\n";
    assert_eq!(file(broken), Some("c? d\\x.dll".into()));
    let access = |line: &str| parsed(line).expect("a mapping").region().access;
    let device = "1000-2000 rw-s 00000000 00:06 42   /dev/dri/card0\n";
    assert_eq!(file(device), None);
    assert_eq!(
        access(device),
        Access::Closed("it is the memory of a device")
    );
    let shared = "1000-2000 rw-s 00000000 00:01 42   /dev/zero (deleted)\n";
    assert_eq!((file(shared), access(shared)), (None, Access::Write));
    let disk = "1000-2000 r--p 00000000 00:18 42   /dev/shm/a/b.dll\n";
    assert_eq!(
        (file(disk), access(disk)),
        (Some("b.dll".into()), Access::Read)
    );
    assert!(matches!(closed.region().access, Access::Closed(_)));
}

#[test]
fn nothing_past_the_addresses_of_a_program_is_free() {
    let lines = [
        "1000-2000 r--p 00000000 08:01 42   /a/b.dll",
        "7ffc00000000-7ffc00021000 rw-p 00000000 00:00 0   [stack]",
        "ffffffffff600000-ffffffffff601000 --xp 00000000 00:00 0   [vsyscall]",
    ];
    let list = |from| {
        let parsed = |line: &str| Mapping::parse(line.as_bytes()).ok_or("a line".to_string());
        proc::regions(lines.into_iter().map(parsed), from)
    };
    assert_eq!(list(0x2000).count(), 2);
    for within in [1 << 62..1 << 63, 0x7FFF_FFFF_F000..u64::MAX] {
        let gap = highest_gap(list(within.start), 0x1000, 0x1000, &within);
        assert_eq!(gap, Ok(None), "{within:x?}");
    }
    let gap = highest_gap(list(0), 0x1000, 0x1000, &(0..u64::MAX));
    assert_eq!(gap, Ok(Some(0x7FFF_FFFF_E000)));
    let hole = readable(list(1 << 63), 1 << 63, 1).err().map(|h| h.why);
    assert_eq!(
        hole.as_deref(),
        Some("the address is outside the ones of a program")
    );
}

#[test]
fn many_questions_in_a_row_read_the_regions_once() {
    use Access::{Read, Write};
    let list = [
        (0x1000, 0x2000, Read),
        (0x3000, 0x4000, Write),
        (0x4000, 0x5000, Read),
    ];
    let kept = Kept::default();
    let reads = Cell::new(0);
    let starts = |from: u64| -> Vec<u64> {
        let read = |from| {
            reads.set(reads.get() + 1);
            let near = regions(&list).into_iter();
            near.filter(move |r| r.as_ref().is_ok_and(|r| r.range.end > from))
        };
        let found = kept.regions(from, read);
        found.map(|r| r.expect("a region").range.start).collect()
    };
    let ask = || {
        for (from, expected) in [
            (0x2000, &[0x3000, 0x4000][..]),
            (0, &[0x1000, 0x3000, 0x4000]),
            (0x4FFF, &[0x4000]),
            (0x5000, &[]),
        ] {
            assert_eq!(starts(from), expected, "{from:#x}");
        }
        reads.take()
    };
    assert_eq!(ask(), 4);
    for _ in 0..2 {
        assert_eq!(kept.during(ask), 1);
    }
    assert_eq!(ask(), 4);
}

#[test]
fn regions_that_can_not_be_kept_are_an_error() {
    let kept = Kept::default();
    let region = || {
        Ok(Region {
            range: 0..1,
            access: Access::Read,
        })
    };
    let why = |list: Regions| {
        let found = kept.during(|| kept.regions(0, |_| list.into_iter()).next());
        found.and_then(|first| first.err())
    };
    assert_eq!(
        why(vec![region(), Err("lost".into())]).as_deref(),
        Some("lost")
    );
    assert_eq!(why((0..MAX_REGIONS).map(|_| region()).collect()), None);
    let text = why((0..=MAX_REGIONS).map(|_| region()).collect());
    has(&text.expect("too many"), "more than 1048576 ranges");
}

#[test]
fn a_process_that_does_not_let_be_read_did_not_end() {
    assert!(is_over(&Ok(0)));
    assert!(!is_over(&Ok(1)));
    // No such file, and no such process
    assert!(is_over(&Err(ErrorKind::NotFound.into())));
    assert!(is_over(&Err(io::Error::from_raw_os_error(3))));
    assert!(!is_over(&Err(ErrorKind::PermissionDenied.into())));
}

#[test]
fn a_part_without_memory_decides_what_a_range_has() {
    use Access::{Closed, Empty, Free, Read, Write};
    let list = [
        (0x1000, 0x2000, Write),
        (0x2000, 0x3000, Read),
        (0x3000, 0x5000, Closed("first")),
        (0x5000, 0x6000, Closed("second")),
        (0x6000, 0x7000, Read),
        (0x7000, 0x8000, Empty("reserved")),
        (0x9000, 0xA000, Write),
        (0xA000, 0xB000, Free),
    ];
    let ask = |range: Range<u64>| {
        holds(regions(&list).into_iter(), &range, &|| false).expect("an answer")
    };
    let memory = |writable| Holds::Memory { writable };
    let nothing = |at, why| Holds::Nothing { at, why };
    let closed = |at, why| Holds::Closed { at, why };
    for (range, expected) in [
        (0x1000..0x2000, memory(true)),
        (0x1000..0x2001, memory(false)),
        (0x1800..0x3001, closed(0x3000, "first")),
        (0x4000..0x7000, closed(0x4000, "first")),
        (0x5000..0x5001, closed(0x5000, "second")),
        (0x3000..0x7001, nothing(0x7000, "reserved")),
        (0x7800..0x9000, nothing(0x7800, "reserved")),
        (0x8000..0xA000, nothing(0x8000, NO_MEMORY)),
        (0x9000..0xA001, nothing(0xA000, NO_MEMORY)),
        (0xB000..0xC000, nothing(0xB000, NO_MEMORY)),
    ] {
        assert_eq!(ask(range.clone()), expected, "{range:#x?}");
    }
    let many = (0..=MAX_REGIONS as u64).map(|n| (n, n + 1, Write));
    let many = regions(&many.collect::<Vec<_>>());
    let text = holds(many.clone().into_iter(), &(0..u64::MAX), &|| false).expect_err("too many");
    has(&text, "more than 1048576 ranges");
    let looks = std::cell::Cell::new(0);
    let late = || looks.replace(looks.get() + 1) == 9;
    let text = holds(many.into_iter(), &(0..u64::MAX), &late).expect_err("no time");
    has(&text, "raise --max-seconds");
    assert_eq!(looks.get(), 10);
}

#[test]
fn a_line_of_maps_that_is_wrong_is_refused() {
    for line in [
        "",
        "\n",
        "1000",
        "1000-2000",
        "1000-2000 r--p",
        "1000-2000 r--p 0 08:01",
        "2000-1000 r--p 00000000 08:01 42",
        "1000-1000 r--p 00000000 08:01 42",
        "+100-2000 r--p 00000000 08:01 42",
        "1000-10000000000000000 r--p 00000000 08:01 42",
        "1000-2000 r-- 00000000 08:01 42",
        "1000-2000 r--p zero 08:01 42",
        "1000-2000 r--p 00000000 08:01 x",
        "-2000 r--p 00000000 08:01 42",
    ] {
        assert_eq!(Mapping::parse(line.as_bytes()), None, "{line:?}");
    }
    assert_eq!(Mapping::parse(b"\xFF\xFE-2000 r--p 0 0 0"), None);
}

/// Mappings from lines, and the modules in them when the memory at `at` holds `bytes`.
fn wine(lines: &[&str], memory: &[(u64, Vec<u8>)]) -> Vec<(u64, u64, String)> {
    let parsed = |line: &&str| Mapping::parse(line.as_bytes()).expect("a mapping");
    let mappings: Vec<Mapping> = lines.iter().map(parsed).collect();
    let mut read = |at: u64, into: &mut [u8]| {
        let found = memory.iter().find_map(|(start, bytes)| {
            let from = usize::try_from(at.checked_sub(*start)?).ok()?;
            bytes.get(from..)?.get(..into.len())
        });
        found.map(|bytes| into.copy_from_slice(bytes)).is_some()
    };
    let found = modules(&mappings, &mut read).expect("a list");
    let short = |m: Module| (m.base, m.size, m.label());
    found.into_iter().map(short).collect()
}

const HEAD: &str = "10000-11000 r--p 00000000 08:01 42 /srv/a.dll";
const CODE: &str = "11000-12000 r-xp 00000000 00:00 0";
const DATA: &str = "12000-13000 rw-p 00000000 00:00 0";

#[test]
fn wine_modules_come_from_the_mapped_header() {
    let memory = [(0x1_0000, header(1))];
    let one = [(0x1_0000, 0x3000, "a.dll".to_string())];
    assert_eq!(wine(&[HEAD, CODE, DATA], &memory), one);
    // Sections aligned in the file are mapped from it
    let code = "11000-12000 r-xp 00001000 08:01 42 /srv/a.dll";
    assert_eq!(wine(&[HEAD, code, DATA], &memory), one);
    // Another part of a file, a header that can't be read, and a file that isn't PE
    let middle = "10000-11000 r--p 00001000 08:01 42 /srv/a.dll";
    assert_eq!(wine(&[middle, CODE, DATA], &memory), []);
    let closed = "10000-11000 ---p 00000000 08:01 42 /srv/a.dll";
    assert_eq!(wine(&[closed, CODE, DATA], &memory), []);
    assert_eq!(wine(&[HEAD, CODE, DATA], &[(0x1_0000, vec![0; 0x400])]), []);
    assert_eq!(wine(&[HEAD, CODE, DATA], &[]), []);
}

const BLANK: &str = "10000-11000 r--p 00000000 00:00 0";

#[test]
fn wine_modules_can_be_in_memory_without_a_file() {
    let mut image = header(1);
    let at = |base| vec![(base, 0x3000, format!("module at {base:#x}"))];
    let memory = [(0x1_0000, image.clone())];
    assert_eq!(wine(&[BLANK, CODE, DATA], &memory), at(0x1_0000));
    let writable = "10000-13000 rwxp 00000000 00:00 0";
    assert_eq!(wine(&[writable], &memory), at(0x1_0000));
    // Read-only memory before the header, which Linux shows as one mapping with it
    let joined = "2f000-41000 r--p 00000000 00:00 0";
    let code = "41000-43000 r-xp 00000000 00:00 0";
    let memory = [(0x3_0000, vec![0; 0x1_0000]), (0x4_0000, image.clone())];
    assert_eq!(wine(&[joined, code], &memory), at(0x4_0000));
    // An image never starts at another alignment, nor in the memory of a device
    let memory = [(0x1_1000, image.clone())];
    let moved = "11000-14000 rwxp 00000000 00:00 0";
    assert_eq!(wine(&[moved], &memory), []);
    let device = "10000-13000 rwxp 00000000 00:06 42 /dev/dri/card0";
    assert_eq!(wine(&[device], &[(0x1_0000, image.clone())]), []);
    // The bytes of a file that the program read, which is not the layout of a module
    let buffer = "10000-20000 rw-p 00000000 00:00 0";
    assert_eq!(wine(&[buffer], &[(0x1_0000, image.clone())]), []);

    // The export table has the name that the file doesn't give
    image.resize(0x3000, 0);
    put(&mut image, 0xC4, &16u32.to_le_bytes());
    put(&mut image, 0xC8, &0x2000u32.to_le_bytes());
    put(&mut image, 0x200C, &0x2FF0u32.to_le_bytes());
    put(&mut image, 0x2FF0, b"dir\\In\x07side.dll");
    let label = |image: &[u8]| {
        let found = wine(&[BLANK, CODE, DATA], &[(0x1_0000, image.to_vec())]);
        let [(_, _, label)] = &found[..] else {
            panic!("one module was expected and not {found:?}");
        };
        label.clone()
    };
    assert_eq!(label(&image), "In?side.dll");
    // A name that doesn't end, and places outside the image
    for (at, bytes) in [
        (0x2FF0, &[b'a'; 16][..]),
        (0x2FF0, &[0]),
        (0xC4, &[0; 4]),
        (0xC8, &[0; 4]),
        (0xC8, &[0xFF; 4]),
        (0xC8, &[0xF8, 0x2F, 0, 0]),
        (0x200C, &[0; 4]),
        (0x200C, &[0xFF; 4]),
        (0x200C, &[0, 0x30, 0, 0]),
    ] {
        let mut wrong = image.clone();
        put(&mut wrong, at, bytes);
        assert_eq!(label(&wrong), "module at 0x10000", "{at:#x} {bytes:x?}");
    }
    // A table that is right, in the memory after the image
    let mut after = image.clone();
    after.resize(0x4000, 0);
    put(&mut after, 0xC8, &0x3000u32.to_le_bytes());
    put(&mut after, 0x300C, &0x2FF0u32.to_le_bytes());
    assert_eq!(label(&after), "module at 0x10000");
}

#[test]
fn the_places_of_a_header_are_limited() {
    let look = |line: &str| {
        let huge = Mapping::parse(line.as_bytes()).expect("a mapping");
        let mut reads = 0;
        let result = modules(&[huge], &mut |_, _| {
            reads += 1;
            false
        });
        (result, reads)
    };
    let (result, reads) = look("10000-7ffffffff000 r--p 00000000 00:00 0");
    has(&refusal(result), "more than 1048576 places");
    assert_eq!(reads, 1 << 20);
    // Heaps and files are large, and a header can only be at their start
    for line in [
        "10000-7ffffffff000 rw-p 00000000 00:00 0",
        "10000-7ffffffff000 r--p 00000000 08:01 42 /srv/a.dll",
    ] {
        let (result, reads) = look(line);
        assert_eq!((result.expect("a list"), reads), (Vec::new(), 1));
    }
}

#[test]
fn a_file_mapped_only_to_be_read_is_not_a_module() {
    let memory = [(0x1_0000, header(1))];
    let flat = "10000-14000 r--p 00000000 08:01 42 /srv/a.dll";
    assert_eq!(wine(&[flat], &memory), []);
    // The next mapping is executable and has nothing to do with it
    let next = "14000-15000 r-xp 00000000 08:01 43 /lib/libc.so";
    assert_eq!(wine(&[flat, next], &memory), []);
    // Even when it is where the code would be, after a file of one page
    let small = "10000-11000 r--p 00000000 08:01 42 /srv/a.dll";
    let next = "11000-14000 r-xp 00000000 08:01 43 /lib/libc.so";
    assert_eq!(wine(&[small, next], &memory), []);
}

#[test]
fn the_size_in_the_header_has_to_be_mapped() {
    let memory = [(0x1_0000, header(1))];
    assert_eq!(wine(&[HEAD, CODE], &memory), []);
    let apart = "13000-14000 rw-p 00000000 00:00 0";
    assert_eq!(wine(&[HEAD, CODE, apart], &memory), []);
    for size in [0u32, 0x3001, u32::MAX] {
        let mut wrong = header(1);
        put(&mut wrong, 0x90, &size.to_le_bytes());
        assert_eq!(wine(&[HEAD, CODE, DATA], &[(0x1_0000, wrong)]), []);
    }
}

#[test]
fn a_section_table_from_memory_can_say_anything() {
    let mut wrong = header(1);
    // More sections than the table has, at an address that isn't there
    put(&mut wrong, 0x46, &[0xFF; 2]);
    put(&mut wrong, 0x54, &[0xFF; 2]);
    assert_eq!(wine(&[HEAD, CODE, DATA], &[(0x1_0000, wrong)]), []);
    let mut wrong = header(1);
    put(&mut wrong, 0x58 + 0xF0 + 12, &[0xFF; 4]);
    assert_eq!(wine(&[HEAD, CODE, DATA], &[(0x1_0000, wrong)]), []);
}

#[test]
fn the_status_gives_the_process_and_its_users() {
    let text = "Name:\tUid:\\n1\nUmask:\t0022\nTgid:\t41\nPid:\t42\nUid:\t1000\t1001\t1002\t1003\nGid:\t5\t5\t5\t5\n";
    let expected = Status {
        process: 41,
        users: [1000, 1001, 1002, 1003],
    };
    assert_eq!(Status::parse(text.as_bytes()), Some(expected));
    for text in [
        "",
        "Tgid:\t41\n",
        "Uid:\t1\t1\t1\t1\n",
        "Tgid:\t41\nUid:\t1\t1\t1\n",
        "Tgid:\t41\nUid:\t1\t1\t1\t1\t1\n",
        "Tgid:\t41\nUid:\t1\t1\t1\t-1\n",
        "Tgid:\tx\nUid:\t1\t1\t1\t1\n",
    ] {
        assert_eq!(Status::parse(text.as_bytes()), None, "{text:?}");
    }
}

#[test]
fn the_program_of_a_wine_process_is_known_by_name() {
    let line = b"C:\\Program Files\\A Game\\Long Program Name.exe\0-window\0other.exe\0";
    assert!(runs("long program name.EXE", line, b"MainThrd\n"));
    // The arguments don't count, nor does the name in the kernel when the command line names a program
    assert!(!runs("other.exe", line, b"other.exe\n"));
    assert!(!runs("Long Program 2.exe", line, b"Long Program Na\n"));
    assert!(runs("a.exe", b"/home/name/games/a.exe\0", b"a.exe\n"));
    // Wine couldn't rewrite the command line
    let line = b"/usr/bin/wine-preloader\0/usr/bin/wine\0C:\\a.exe\0";
    assert!(runs("a.exe", line, b"a.exe\n"));
    assert!(runs("Long Program Name.exe", line, b"Long Program Na\n"));
    assert!(!runs("Long Program Name.exe", line, b"Long Program\n"));
    assert!(!runs("a.exe", line, b"b.exe\n"));
    assert!(!runs("a.exe", b"", b""));
}

#[test]
fn a_refusal_of_the_kernel_is_explained() {
    let text = |scope| denied(12, scope).to_string();
    for scope in ["1\n", "2\n", "3\n"] {
        let said = text(Some(scope));
        has(&said, "refused to read process 12, the setting");
        has(&said, &format!("ptrace_scope is {},", scope.trim()));
        assert!(!said.contains("root") && !said.contains("sudo"));
    }
    has(&text(Some("0\n")), "the process doesn't allow it");
    has(&text(None), "the process doesn't allow it");
}

#[test]
fn a_message_never_carries_what_a_terminal_would_obey() {
    let text = refusal::<()>(Err(other_program(5, "a\x1B[2J.exe", "b\n.exe")));
    has(&text, "runs a?[2J.exe and not b?.exe");
}

#[test]
fn a_process_with_too_many_modules_is_refused() {
    let place = |i: usize| (i as u64 + 1) << 16;
    let mapping = |i| {
        let line = format!("{:x}-{:x} rwxp 0 00:00 0", place(i), place(i) + 0x3000);
        Mapping::parse(line.as_bytes()).expect("a mapping")
    };
    let mut mappings: Vec<Mapping> = (0..MAX_MODULES).map(mapping).collect();
    let image = header(1);
    let mut read = |at: u64, into: &mut [u8]| {
        let from = (at & 0xFFFF) as usize;
        let bytes = image.get(from..from + into.len());
        bytes.map(|bytes| into.copy_from_slice(bytes)).is_some()
    };
    let found = modules(&mappings, &mut read).expect("a list");
    assert_eq!(found.len(), MAX_MODULES);
    mappings.push(mapping(MAX_MODULES));
    has(
        &refusal(modules(&mappings, &mut read)),
        "more than 4096 of them",
    );
}

/// A header with random damage gives an answer, whatever it is.
#[test]
fn damaged_headers_never_stop_the_program() {
    let mut whole = header(1);
    whole.resize(0x3000, 0);
    put(&mut whole, 0xC4, &16u32.to_le_bytes());
    put(&mut whole, 0xC8, &0x2000u32.to_le_bytes());
    let mut state = 0x9E37_79B9_7F4A_7C15u64;
    let mut random = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state as usize
    };
    for _ in 0..20_000 {
        let mut image = whole.clone();
        for _ in 0..1 + random() % 3 {
            let place = [random() % 0x1A0, 0x2000 + random() % 40][random() % 2];
            image[place] = random() as u8;
        }
        let _ = Build::of_file(&image);
        wine(&[BLANK, CODE, DATA], &[(0x1_0000, image)]);
    }
}
