//! A write whose size is not told goes from where it starts on, and not over one dword.

use super::places;
use super::reached::made_of;
use super::received::Passing;
use super::typed::{Cells, Kind};
use super::*;

/// The level of a method of the leaf that keeps its object at [ebp+at] of 400h bytes while it calls
/// `routine`, which gets the address at [ebp-4] in EAX and what the method got of EDX in ECX.
fn kept_at(at: i32, routine: &[u8]) -> (&'static str, Vec<&'static str>) {
    let mut made = Passing::new();
    let routine = made.app.function(&[Bytes(routine)]).0;
    let at = at.to_le_bytes();
    let (keep, take) = (
        [&[0x89, 0x85], &at[..]].concat(),
        [&[0x8b, 0x85], &at[..]].concat(),
    );
    let start = made.leaf_method(&[
        // push ebp; mov ebp, esp; sub esp, 400h
        Bytes(&[0x55, 0x8b, 0xec, 0x81, 0xec, 0, 4, 0, 0]),
        Bytes(&keep),
        // mov ecx, edx; lea eax, [ebp-4]
        Bytes(&[0x8b, 0xca, 0x8d, 0x45, 0xfc]),
        Call(routine),
        Bytes(&take),
        TABLE,
        BY_EDX,
        places::LEAVE,
    ]);
    let site = start + 9 + 6 + 5 + 5 + 6 + 2;
    let seen = made.answer(site);
    let text = written(&made.app.package.build(), &[site], false);
    let is_told = text.contains("may have left another value in the frame");
    assert_eq!(is_told, seen.level == "candidate", "{text}");
    (seen.level, seen.missing)
}

const KEPT: (&str, Vec<&str>) = ("conditional", Vec::new());

fn lost() -> (&'static str, Vec<&'static str>) {
    ("candidate", vec!["object-type"])
}

/// `and ecx, 3Fh; mov dword [eax+ecx*4-100h], 5; ret`, which ends at the address that it gets.
#[test]
fn a_write_of_a_routine_goes_on_in_the_frame_of_its_caller() {
    let below = |mask: u8| {
        let code = [
            0x83, 0xe1, mask, 0xc7, 0x84, 0x88, 0, 0xff, 0xff, 0xff, 5, 0, 0, 0, 0xc3,
        ];
        move |at| kept_at(at, &code)
    };
    // From [ebp-104h] to [ebp-4], and to [ebp-8] with one less.
    for at in [-8, -0x80, -0x104] {
        assert_eq!(below(0x3f)(at), lost(), "{at}");
    }
    assert_eq!(below(0x3f)(-0x108), KEPT);
    assert_eq!(below(0x1f)(-0x104), lost());
    assert_eq!(below(0x1f)(-0x80), KEPT);
    // The same with no bound, and push edi; lea edi, [eax-100h]; rep stosd; pop edi; ret
    let any = [0xc7, 0x84, 0x88, 0, 0xff, 0xff, 0xff, 5, 0, 0, 0, 0xc3];
    let fill = [
        0x57, 0x8d, 0xb8, 0, 0xff, 0xff, 0xff, 0xf3, 0xab, 0x5f, 0xc3,
    ];
    for code in [&any[..], &fill] {
        for at in [-8, -0x80, -0x104] {
            assert_eq!(kept_at(at, code), lost(), "{at}");
        }
        assert_eq!(kept_at(-0x108, code), KEPT);
    }
}

/// `sub esp, room; and ecx, 7Fh; mov dword [esp+ecx*4], 5; add esp, room; ret`, which writes in 200h
/// bytes of its own frame, or past it in the one of its caller.
#[test]
fn a_write_past_the_frame_of_the_routine_is_in_the_one_of_its_caller() {
    let own = |room: u32| {
        let room = room.to_le_bytes();
        let write = [0x83, 0xe1, 0x7f, 0xc7, 0x04, 0x8c, 5, 0, 0, 0];
        let code = [
            &[0x81, 0xec],
            &room[..],
            &write,
            &[0x81, 0xc4],
            &room,
            &[0xc3],
        ]
        .concat();
        kept_at(-0x3f8, &code)
    };
    assert_eq!(own(0x200), KEPT);
    assert_eq!(own(0x100), lost());
}

/// `mov [eax+ecx*scale+disp], edx; ret`, by what EDX gives ECX, where EDX has the table of the object.
#[test]
fn a_write_may_leave_a_part_of_the_table() {
    let over = |index: &[u8], scale: u8, disp: i8| {
        let code = [index, &[0x89, 0x54, scale << 6 | 0x08, disp as u8, 0xc3]].concat();
        let kind = Kind {
            create: Some(code.leak()),
            ..Kind::default()
        };
        let first = |cells: &Cells| {
            // mov ebx, eax; mov ecx, edx; mov edx, table, and mov eax, ebx
            vec![
                Bytes(&[0x8b, 0xd8, 0x8b, 0xca]),
                Address(0xba, cells.vmts[0]),
                Call(cells.create),
                Bytes(&[0x8b, 0xc3]),
            ]
        };
        let made = made_of(kind, false, &first);
        let seen = made.answer(&VcallOptions::default());
        (seen.level, seen.missing)
    };
    // movzx ecx, cl; and ecx, 3Fh; and the same and then shl ecx, 2
    let (byte, few): (&[u8], &[u8]) = (&[0x0f, 0xb6, 0xc9], &[0x83, 0xe1, 0x3f]);
    assert_eq!(over(byte, 0, -4), lost());
    assert_eq!(over(few, 0, -4), lost());
    assert_eq!(over(byte, 2, -4), KEPT);
    assert_eq!(over(byte, 2, -2), lost());
    // The function itself, with mov edx, table; mov [eax+ecx*scale-4], edx
    let own = |scale: u8| {
        let first = |cells: &Cells| {
            let write = vec![0x89, 0x54, scale << 6 | 0x08, 0xfc].leak();
            vec![Address(0xba, cells.vmts[0]), Bytes(write)]
        };
        let made = made_of(Kind::default(), false, &first);
        let seen = made.answer(&VcallOptions::default());
        (seen.level, seen.missing)
    };
    assert_eq!(own(0), lost());
    assert_eq!(own(2), KEPT);
}
