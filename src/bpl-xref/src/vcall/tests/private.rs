//! The answers that take a value back from the frame, or from a register that a routine keeps
//! there, after something that may write to it.

use super::received::{BODY, HAND, KEEP, LEAVE, Passing};
use super::typed::cast_to;
use super::*;

const NAME: &str = "private-locals";
/// `mov [ecx], eax`, of which no place is known.
const WRITE: Code<'static> = Bytes(&[0x89, 0x01]);
/// `test ecx, ecx`, and `je` over the same write, which one of two paths has.
const EITHER: Code<'static> = Bytes(&[0x85, 0xc9, 0x74, 2, 0x89, 0x01]);
/// `push ebp; mov ebp, esp; push ecx`, and `mov esp, ebp; pop ebp; ret`.
const ENTER: Code<'static> = Bytes(&[0x55, 0x8b, 0xec, 0x51]);
const EXIT: Code<'static> = Bytes(&[0x8b, 0xe5, 0x5d, 0xc3]);
/// `mov [ebp-4], eax` and `mov eax, [ebp-4]`.
const STORE: Code<'static> = Bytes(&[0x89, 0x45, 0xfc]);
const LOAD: Code<'static> = Bytes(&[0x8b, 0x45, 0xfc]);
/// `xor ebx, ebx`.
const CLEAR: Code<'static> = Bytes(&[0x31, 0xdb]);
const PUSH_EBX: Code<'static> = Bytes(&[0x53]);

/// A routine that saves EBX, writes to it and restores it, with `between` in the middle.
fn keeper(app: &mut App, between: &[Code<'_>]) -> u32 {
    let pieces = [&[PUSH_EBX, CLEAR][..], between, &[LEAVE]].concat();
    app.function(&pieces).0
}

/// The answer of the call at `site`, which has targets. When it supposes [`NAME`], it has none
/// without it.
#[track_caller]
fn held(app: &App, site: u32) -> Seen {
    let file = app.package.build();
    let seen = one(&[&file], site, &VcallOptions::default());
    assert_eq!(seen.level, "conditional", "{seen:?}");
    if seen.assumed.contains(&NAME) {
        let refused = one(&[&file], site, &refusing(&[NAME]));
        assert!(["candidate", "unknown"].contains(&refused.level));
        assert!(!refused.missing.is_empty());
        assert!(!refused.assumed.contains(&NAME));
    }
    seen
}

/// The table is in EBX across a routine that saves it in its own frame.
#[test]
fn a_register_that_a_routine_restores_supposes_that_nothing_wrote_to_its_frame() {
    for (between, supposed) in [(&[][..], false), (&[WRITE], true)] {
        let mut app = App::new();
        let routine = keeper(&mut app, between);
        let load = Address(0xbb, app.leaf.vmt);
        let site = app.function(&[load, Call(routine), BY_EBX, RET]).1;
        let seen = held(&app, site);
        assert_eq!(seen.rows, [app.row(2, app.leaf)]);
        assert_eq!(seen.assumed.contains(&NAME), supposed, "{:?}", seen.assumed);
    }
}

/// The routine is called by one of two paths, and the register has the same table by both.
#[test]
fn a_register_that_one_path_kept_supposes_it_too() {
    let mut app = App::new();
    let routine = keeper(&mut app, &[WRITE]);
    let load = Address(0xbb, app.leaf.vmt);
    // test ecx, ecx; je over the call
    let over = Bytes(&[0x85, 0xc9, 0x74, 5]);
    let site = app.function(&[load, over, Call(routine), BY_EBX, RET]).1;
    let seen = held(&app, site);
    assert_eq!(seen.rows, [app.row(2, app.leaf)]);
    assert_eq!(seen.assumed, [NAME]);
}

/// A routine that leaves EBX as it is and calls the one that restores it. What it does rests on
/// the convention that the inner one follows, whose name covers its frame too.
#[test]
fn a_register_kept_two_calls_away_supposes_the_convention() {
    let mut app = App::new();
    let inner = keeper(&mut app, &[WRITE]);
    let middle = app.function(&[Call(inner), RET]).0;
    let load = Address(0xbb, app.leaf.vmt);
    let site = app.function(&[load, Call(middle), BY_EBX, RET]).1;
    let seen = held(&app, site);
    let name = "abi-body-under-abi";
    assert_eq!(seen.assumed, [name]);
    let refused = one(&[&app.package.build()], site, &refusing(&[name]));
    assert_eq!((refused.level, refused.missing), ("unknown", vec![name]));
}

/// The object that the callers, a cast or a constructor give, after it was in the frame.
#[test]
fn an_object_taken_back_from_the_frame_supposes_that_nothing_wrote_there() {
    type Way = fn(&mut Passing, Code<'static>) -> u32;
    let ways: [(&str, Way); 5] = [
        ("the function that is called", |made, between| {
            let code = [ENTER, STORE, between, LOAD, TABLE, BY_EDX, EXIT];
            let (start, site) = made.unnamed(&code);
            made.passes(made.app.leaf, start);
            site
        }),
        ("the caller", |made, between| {
            let (start, site) = made.unnamed(&BODY);
            let [load, of, cast, ..] = cast_to(made.app.leaf.cell, made.cast);
            let code = [
                ENTER,
                load,
                of,
                cast,
                STORE,
                between,
                LOAD,
                Call(start),
                EXIT,
            ];
            made.app.function(&code);
            site
        }),
        ("the caller of the caller", |made, between| {
            let (start, site) = made.unnamed(&BODY);
            let (middle, _) = made.unnamed(&[ENTER, STORE, between, LOAD, Call(start), EXIT]);
            made.passes(made.app.leaf, middle);
            site
        }),
        (
            "a register that a routine of a caller keeps",
            |made, between| {
                let routine = keeper(&mut made.app, &[between]);
                let (start, site) = made.unnamed(&BODY);
                let (middle, _) = made.unnamed(&[KEEP, Call(routine), HAND, Call(start), LEAVE]);
                made.passes(made.app.leaf, middle);
                site
            },
        ),
        ("a cast", |made, between| {
            let [load, of, cast, ..] = cast_to(made.app.leaf.cell, made.cast);
            let before = [ENTER, load, of, cast, STORE, between, LOAD];
            let code = [&before[..], &[TABLE, BY_EDX, EXIT]].concat();
            made.app.function(&code).1
        }),
    ];
    // nop; nop
    let nothing = Bytes(&[0x90, 0x90]);
    for (name, way) in ways {
        for (between, supposed) in [(nothing, false), (WRITE, true), (EITHER, true)] {
            let mut made = Passing::new();
            let site = way(&mut made, between);
            let seen = held(&made.app, site);
            assert_eq!(seen.form, "object", "{name}");
            assert_eq!(seen.rows, [made.app.row(2, made.app.leaf)], "{name}");
            // A place that a call was made over supposes it with nothing between.
            let called = ["the caller", "a cast"].contains(&name);
            assert_eq!(seen.assumed.contains(&NAME), supposed || called, "{name}");
        }
    }
}

/// The function has no name and only a call gives its start, so the second examination answers.
#[test]
fn a_called_start_supposes_it_too() {
    for (between, supposed) in [(&[][..], false), (&[WRITE], true)] {
        let mut app = App::new();
        let routine = keeper(&mut app, between);
        app.package.align();
        app.package.put(b"\x0bABCDEFGHIJK");
        let load = Address(0xbb, app.leaf.vmt);
        let (start, site) = put(
            &mut app.package,
            &[ENTER, load, Call(routine), BY_EBX, EXIT],
        );
        app.function(&[Call(start), RET]);
        let seen = held(&app, site);
        assert!(seen.assumed.contains(&"called-start"));
        assert_eq!(seen.assumed.contains(&NAME), supposed);
    }
}
