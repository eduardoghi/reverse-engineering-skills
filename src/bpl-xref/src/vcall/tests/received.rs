//! The calls through an object that only the callers of the function say the
//! class of.

use super::typed::cast_to;
use super::*;

/// An application with the cast of `as`.
pub(super) struct Passing {
    pub(super) app: App,
    pub(super) cast: u32,
    leaf_is_named: bool,
}

/// `mov edx, [eax]; call [edx+4]; ret`.
pub(super) const BODY: [Code<'static>; 3] = [TABLE, BY_EDX, RET];
/// `mov ebx, eax` after `push ebx`, and `mov eax, ebx`.
pub(super) const KEEP: Code<'static> = Bytes(&[0x53, 0x8b, 0xd8]);
pub(super) const HAND: Code<'static> = Bytes(&[0x8b, 0xc3]);
pub(super) const LEAVE: Code<'static> = Bytes(&[0x5b, 0xc3]);

pub(super) const CLOSED: [&str; 1] = ["indexed-owners"];

impl Passing {
    pub(super) fn new() -> Self {
        let mut app = App::new();
        let cast = as_cast(&mut app.package);
        app.package.export("@System@@AsClass$qqrv", cast);
        Self {
            app,
            cast,
            leaf_is_named: false,
        }
    }

    /// A function that nothing names.
    pub(super) fn unnamed(&mut self, pieces: &[Code<'_>]) -> (u32, u32) {
        put(&mut self.app.package, pieces)
    }

    /// An exported function that casts an object to `class` and passes it.
    pub(super) fn passes(&mut self, class: Vmt, to: u32) -> u32 {
        let [load, of, cast, ..] = cast_to(class.cell, self.cast);
        self.app.function(&[load, of, cast, Call(to), RET]).0
    }

    /// A method of the leaf, which receives an object of it. A call of a routine with other calls in it
    /// would leave the stack pointer to a hypothesis.
    pub(super) fn leaf_method(&mut self, pieces: &[Code<'_>]) -> u32 {
        let (start, _) = self.unnamed(pieces);
        let package = &mut self.app.package;
        if !self.leaf_is_named {
            package.export("@App@TLeaf@", self.app.leaf.vmt);
        }
        self.leaf_is_named = true;
        package.export(&format!("@App@TLeaf@M{start:x}$qqrv"), start);
        start
    }

    pub(super) fn answer(&self, site: u32) -> Seen {
        one(&[&self.app.package.build()], site, &VcallOptions::default())
    }

    pub(super) fn rows(&self) -> Vec<(usize, u64, u64)> {
        both(&self.app)
    }

    /// The answer when nothing says the class.
    pub(super) fn assert_any(&self, seen: &Seen) {
        assert_eq!((seen.level, seen.form), ("candidate", "object"));
        assert_eq!(seen.missing, ["object-type"]);
        assert_eq!(seen.rows, self.rows());
        assert!(seen.assumed.is_empty(), "{:?}", seen.assumed);
    }
}

/// Every caller found passes a leaf, and what the answer rests on has what a
/// closed list of callers supposes. Without any of it the answer is the one
/// of a function that nobody asked the callers of.
#[test]
fn the_callers_of_a_function_say_what_it_receives() {
    let _direct = crate::vcall::Direct::new();
    let mut made = Passing::new();
    let (start, site) = made.unnamed(&BODY);
    let (leaf, base) = (made.app.leaf, made.app.base);
    made.passes(leaf, start);
    let seen = made.answer(site);
    assert_eq!((seen.level, seen.form), ("conditional", "object"));
    assert_eq!(seen.assumed, [&["declared-types"][..], &CLOSED].concat());
    assert_eq!(seen.rows, [made.app.row(2, leaf)]);
    let file = made.app.package.build();
    for name in seen.assumed {
        let refused = one(&[&file], site, &refusing(&[name]));
        assert_eq!(refused.level, "candidate");
        assert_eq!(refused.missing, ["object-type"]);
        assert_eq!(refused.rows, made.rows());
        assert!(refused.assumed.is_empty());
    }
    let functions = |options| ask(&[&file], &[site], &options).report.functions;
    assert_eq!(functions(VcallOptions::default()), 2);
    for name in CLOSED {
        assert_eq!(functions(refusing(&[name])), 1);
    }
    let text = written(&file, &[site], false);
    let line = "eax is the eax that the function received, by the only branch to it that was found";
    assert!(text.contains(line), "{text}");
    // Another one that passes any object.
    made.passes(base, start);
    let seen = made.answer(site);
    assert_eq!(
        (seen.level, seen.missing.len()),
        ("conditional", 0),
        "{seen:?}"
    );
    assert_eq!(seen.rows, made.rows());
    let text = written(&made.app.package.build(), &[site], false);
    assert!(text.contains(", by the 2 branches to it"), "{text}");
}

/// A caller that calls a routine that returns with an exception frame that it links has no
/// value, so it takes the type away, whatever it passes by its code.
#[test]
fn a_caller_refused_for_a_linked_frame_takes_the_type_away() {
    let mut made = Passing::new();
    let (start, site) = made.unnamed(&BODY);
    let leaf = made.app.leaf;
    made.passes(leaf, start);
    // mov fs:[0], esp; ret
    let (linker, _) = made.unnamed(&[Bytes(&[0x64, 0x89, 0x25, 0, 0, 0, 0, 0xc3])]);
    made.passes(leaf, start);
    assert_eq!(made.answer(site).level, "conditional");
    let [load, of, cast, ..] = cast_to(leaf.cell, made.cast);
    made.app
        .function(&[Call(linker), load, of, cast, Call(start), RET]);
    made.assert_any(&made.answer(site));
}

/// A value without a type leaves the function without one, whatever the other
/// callers pass, and so does a way in that is not a branch.
#[test]
fn one_caller_that_nothing_is_known_of_takes_the_type_away() {
    type Change = fn(&mut Passing, u32);
    let changes: [Change; 5] = [
        // One that says that it receives a number, and hands it on.
        |made, to| {
            let (start, _) = made.unnamed(&[Call(to), RET]);
            made.app.package.export("@Unit@Take$qqri", start);
        },
        // call [ecx]; call to
        |made, to| {
            made.app.function(&[UNKNOWN_CALL, Call(to), RET]);
        },
        // mov eax, 5; call to
        |made, to| {
            let number = Bytes(&[0xb8, 5, 0, 0, 0]);
            made.app.function(&[number, Call(to), RET]);
        },
        |made, to| made.app.package.export("Named", to),
        // mov eax, to
        |made, to| {
            made.app.function(&[Address(0xb8, to), RET]);
        },
    ];
    for change in changes {
        let mut made = Passing::new();
        let (start, site) = made.unnamed(&BODY);
        made.passes(made.app.leaf, start);
        assert_eq!(made.answer(site).level, "conditional");
        change(&mut made, start);
        made.assert_any(&made.answer(site));
    }
}

/// A function that nothing names and that only hands on what it received is
/// asked for its own callers, whether it keeps that in a register or in a local.
#[test]
fn a_caller_that_hands_on_what_it_received_is_asked_too() {
    let unknown = Passing::new().app.function(&[UNKNOWN_CALL, RET]).0;
    let by_register = |to| vec![KEEP, UNKNOWN_CALL, HAND, Call(to), LEAVE];
    let by_local = |to| {
        vec![
            // push ebp; mov ebp, esp; push eax; call; mov eax, [ebp-4]
            Bytes(&[0x55, 0x8b, 0xec, 0x50]),
            Call(unknown),
            Bytes(&[0x8b, 0x45, 0xfc]),
            Call(to),
            // mov esp, ebp; pop ebp
            Bytes(&[0x8b, 0xe5, 0x5d]),
            RET,
        ]
    };
    for hands in [
        &by_register as &dyn Fn(u32) -> Vec<Code<'static>>,
        &by_local,
    ] {
        let mut made = Passing::new();
        assert_eq!(made.app.function(&[UNKNOWN_CALL, RET]).0, unknown);
        let (start, site) = made.unnamed(&BODY);
        let (middle, _) = made.unnamed(&hands(start));
        made.passes(made.app.leaf, middle);
        let seen = made.answer(site);
        assert_eq!(
            (seen.level, seen.missing.len()),
            ("conditional", 0),
            "{seen:?}"
        );
        assert_eq!(seen.rows, [made.app.row(2, made.app.leaf)]);
        assert!(CLOSED.iter().all(|name| seen.assumed.contains(name)));
        assert!(seen.assumed.contains(&"declared-types"));
        // EBX and the local are kept across a call.
        assert!(seen.assumed.contains(&"abi-assumed"), "{:?}", seen.assumed);
        // What the middle one receives from another caller counts too.
        made.passes(made.app.base, middle);
        assert_eq!(made.answer(site).rows, made.rows());
        made.app.function(&[UNKNOWN_CALL, Call(middle), RET]);
        made.assert_any(&made.answer(site));
    }
}

/// Only what comes in a register of a parameter is asked of the callers. One that
/// passes what it received in EBX, always or on one path, passes a value that is
/// not known, whatever else is passed.
#[test]
fn what_a_caller_received_in_another_register_is_not_known() {
    let mut made = Passing::new();
    let (start, site) = made.unnamed(&BODY);
    let (middle, _) = made.unnamed(&[HAND, Call(start), RET]);
    let [load, of, cast, ..] = cast_to(made.app.leaf.cell, made.cast);
    // mov ebx, eax
    let into_ebx = Bytes(&[0x8b, 0xd8]);
    made.app
        .function(&[load, of, cast, into_ebx, Call(middle), RET]);
    made.passes(made.app.leaf, start);
    made.assert_any(&made.answer(site));

    let mut made = Passing::new();
    let (start, site) = made.unnamed(&BODY);
    // test ecx, ecx; je to the move from ebx, or the cast and a jmp over it
    let (middle, _) = made.unnamed(&[
        Bytes(&[0x85, 0xc9, 0x74, 13]),
        load,
        of,
        cast,
        Bytes(&[0xeb, 2]),
        HAND,
        Call(start),
        RET,
    ]);
    made.app.function(&[Call(middle), RET]);
    made.assert_any(&made.answer(site));
}

/// A constructor that passes an object still counts when its frame is not
/// accepted, and leaves the function without a class whatever the others pass.
#[test]
fn a_constructor_whose_frame_is_refused_is_still_a_caller() {
    let mut made = Passing::new();
    let (start, site) = made.unnamed(&BODY);
    let [load, of, cast, ..] = cast_to(made.app.base.cell, made.cast);
    let inner = framed(&mut made.app.package, &[load, of, cast, Call(start)]);
    // The code that the frame needs is no neighbour of the constructor.
    let fence = |made: &mut Passing| {
        for _ in 0..4 {
            made.app.function(&[RET]);
        }
    };
    fence(&mut made);
    made.app.function(&[&inner[..], &[RET]].concat());
    fence(&mut made);
    made.passes(made.app.leaf, start);
    let seen = made.answer(site);
    assert_eq!((seen.level, seen.missing.len()), ("conditional", 0));
    assert_eq!(seen.rows, made.rows());
    let file = made.app.package.build();
    let refused = one(&[&file], site, &refusing(&["constructor-frame"]));
    made.assert_any(&refused);
}

/// What a class constructor passes rests on its frame, and so does what it only
/// hands on, which has no other trace in the answer.
#[test]
fn a_caller_that_is_a_constructor_assumes_its_frame() {
    for hands_on in [false, true] {
        let mut made = Passing::new();
        let (start, site) = made.unnamed(&BODY);
        let [load, of, cast, ..] = cast_to(made.app.leaf.cell, made.cast);
        // mov eax, edi inside the frame
        let handed = [Bytes(&[0x8b, 0xc7]), Call(start)];
        let own = [load, of, cast, Call(start)];
        let inner = if hands_on { &handed[..] } else { &own };
        let inner = framed(&mut made.app.package, inner);
        // The code that the frame needs is no neighbour of the constructor.
        // The flow of a constructor may miss a path, so it is none of its caller.
        let fence = |made: &mut Passing| {
            for _ in 0..4 {
                made.app.function(&[RET]);
            }
        };
        fence(&mut made);
        if hands_on {
            // push edi; mov edi, ecx
            let keep = Bytes(&[0x57, 0x8b, 0xf9]);
            let code = [&[keep][..], &inner, &[Bytes(&[0x5f, 0xc3])]].concat();
            let (middle, _) = made.unnamed(&code);
            fence(&mut made);
            let ecx = Bytes(&[0x8b, 0xc8]);
            made.app.function(&[load, of, cast, ecx, Call(middle), RET]);
        } else {
            made.app.function(&[&inner[..], &[RET]].concat());
        }
        let seen = made.answer(site);
        let level = (seen.level, seen.form);
        assert_eq!(level, ("conditional", "object"), "{hands_on} {seen:?}");
        assert_eq!(seen.rows, [made.app.row(2, made.app.leaf)]);
        for name in ["constructor-frame", "indexed-owners"] {
            assert!(seen.assumed.contains(&name), "{name} {:?}", seen.assumed);
        }
        let file = made.app.package.build();
        let refused = one(&[&file], site, &refusing(&["constructor-frame"]));
        made.assert_any(&refused);
        // Nothing else that the answer rests on is left out of it. The calls
        // before the branch return, which it says apart.
        assert!(seen.reach);
        let every = ["returns", "known-addresses"];
        let told = |name: &&str| seen.assumed.contains(name) || every.contains(name);
        let others: Vec<_> = Assumptions::ALL
            .names()
            .filter(|name| !told(name))
            .collect();
        assert_eq!(one(&[&file], site, &refusing(&others)), seen);
    }
}

/// A caller may pass what it received or an object of its own. Both count.
#[test]
fn a_caller_may_hand_on_only_some_of_what_it_passes() {
    let mut made = Passing::new();
    let (start, site) = made.unnamed(&BODY);
    let [load, of, cast, ..] = cast_to(made.app.base.cell, made.cast);
    // test edx, edx; je over the cast, into ebx
    let middle = [
        KEEP,
        Bytes(&[0x85, 0xd2, 0x74, 13]),
        load,
        of,
        cast,
        Bytes(&[0x8b, 0xd8]),
        HAND,
        Call(start),
        LEAVE,
    ];
    let (middle, _) = made.unnamed(&middle);
    made.passes(made.app.leaf, middle);
    let seen = made.answer(site);
    assert_eq!((seen.level, seen.missing.len()), ("conditional", 0));
    assert_eq!(seen.rows, made.rows());
}

/// What comes into a circle of three goes all the way around it, whichever of
/// them is asked and in any order.
#[test]
fn what_enters_a_circle_reaches_all_of_it() {
    let mut made = Passing::new();
    made.app.package.align();
    let here = made.app.package.here();
    let sites = [1, 2, 0].map(|to| {
        let body = [KEEP, TABLE, BY_EDX, HAND, Call(here + 32 * to), LEAVE];
        let (_, site) = made.unnamed(&body);
        while !(made.app.package.here() - here).is_multiple_of(32) {
            made.app.package.put(&[0xcc]);
        }
        site
    });
    made.passes(made.app.leaf, here + 32);
    let file = made.app.package.build();
    for lot in [1, 2, 8] {
        let options = VcallOptions {
            lot,
            ..VcallOptions::default()
        };
        for seen in ask(&[&file], &sites, &options).answers {
            let seen = seen.unwrap();
            assert_eq!(
                (seen.level, seen.missing.len()),
                ("conditional", 0),
                "{seen:?}"
            );
            assert_eq!(seen.rows, [made.app.row(2, made.app.leaf)]);
        }
    }
}

/// Two functions that call one another receive what comes from outside.
#[test]
fn callers_that_call_one_another_end() {
    let mut made = Passing::new();
    // The body, then a call to the next function, which calls it back.
    let body = |to| [KEEP, TABLE, BY_EDX, HAND, Call(to), LEAVE];
    made.app.package.align();
    let here = made.app.package.here();
    let (first, site) = made.unnamed(&body(here + 32));
    assert_eq!(first, here);
    while made.app.package.here() < here + 32 {
        made.app.package.put(&[0xcc]);
    }
    let (second, _) = made.unnamed(&body(first));
    assert_eq!(second, here + 32);
    // Nothing comes from outside yet.
    made.assert_any(&made.answer(site));
    made.passes(made.app.leaf, second);
    let seen = made.answer(site);
    assert_eq!(
        (seen.level, seen.missing.len()),
        ("conditional", 0),
        "{seen:?}"
    );
    assert_eq!(seen.rows, [made.app.row(2, made.app.leaf)]);
}

/// A function that only itself calls receives nothing. What it has of its own
/// does not stand for the rest.
#[test]
fn a_circle_that_nothing_enters_has_no_class() {
    let mut made = Passing::new();
    made.app.package.align();
    let here = made.app.package.here();
    let [load, of, cast, ..] = cast_to(made.app.leaf.cell, made.cast);
    let body = [
        KEEP,
        // test edx, edx; je over the cast
        Bytes(&[0x85, 0xd2, 0x74, 11]),
        load,
        of,
        cast,
        TABLE,
        BY_EDX,
        HAND,
        Call(here),
        LEAVE,
    ];
    let (start, site) = made.unnamed(&body);
    assert_eq!(start, here);
    made.assert_any(&made.answer(site));
    made.passes(made.app.leaf, start);
    assert_eq!(made.answer(site).level, "conditional");
}

/// Bytes that no flow has and that may be a branch leave the list open. What
/// the callers found pass is then only what the function may receive.
#[test]
fn a_list_that_may_lack_a_caller_gives_candidates() {
    let mut made = Passing::new();
    let (start, site) = made.unnamed(&BODY);
    made.passes(made.app.leaf, start);
    made.unnamed(&[Call(start), RET]);
    let seen = made.answer(site);
    assert_eq!((seen.level, seen.form), ("candidate", "object"));
    assert_eq!(seen.missing, ["every-caller"]);
    assert_eq!(seen.rows, [made.app.row(2, made.app.leaf)]);
    let refused = one(
        &[&made.app.package.build()],
        site,
        &refusing(&["indexed-owners"]),
    );
    assert_eq!(refused.rows, made.rows());
}

/// What `calls` writes of the function at `start`.
fn calls(file: &[u8], start: u32) -> String {
    let mut budget = Budget::default();
    let image = PeView::parse(file, &mut budget).unwrap();
    let mut out = Vec::new();
    let args = [format!("{start:x}")];
    crate::calls::run_calls(&mut out, &image, &args, Default::default(), &mut budget).unwrap();
    String::from_utf8(out).unwrap()
}

/// An answer that may lack a caller says what follows from it, and counts only
/// the branches that a flow confirms.
#[test]
fn a_list_that_may_lack_a_caller_says_that_the_target_may_be_missing() {
    let may = ", and if another caller passes another class the target may not be in the list";
    for confirmed in [1, 2] {
        for open in [false, true] {
            let mut made = Passing::new();
            let (start, site) = made.unnamed(&BODY);
            // The branch is the last instruction before the `ret`.
            made.passes(made.app.leaf, start);
            let first = made.app.package.here() - 6;
            if confirmed == 2 {
                made.passes(made.app.leaf, start);
            }
            if open {
                made.unnamed(&[Call(start), RET]);
            }
            let missing = &["every-caller"][..usize::from(open)];
            assert_eq!(made.answer(site).missing, missing);
            let file = made.app.package.build();
            // The branches that `calls` lists, with the unconfirmed ones apart.
            let listed = calls(&file, start);
            assert_eq!(listed.matches("    call 0x").count(), confirmed);
            assert_eq!(listed.matches("    call? 0x").count(), usize::from(open));
            let at = format!("at 0x{first:08x}");
            assert!(
                listed.contains(&format!("    call 0x{first:08x}\n")),
                "{listed}"
            );
            let line = match (confirmed, open) {
                (1, false) => format!(", by the only branch to it that was found, {at}"),
                (_, false) => format!(", by the 2 branches to it that were found, the first {at}"),
                (1, true) => format!(", by the only confirmed branch to it, {at}{may}"),
                (_, true) => format!(", by the 2 confirmed branches to it, the first {at}{may}"),
            };
            let text = written(&file, &[site], false);
            assert!(text.contains(&format!("{line}\n")), "{line} in {text}");
            assert_eq!(text.contains("may not be in the list"), open, "{text}");
            let json = written(&file, &[site], true);
            assert!(json.contains(&format!("{line}\"")), "{line} in {json}");
        }
    }
}

/// Only the register whose callers may lack one says so. The other line has
/// the same branch, and what every caller passes there is known.
#[test]
fn each_register_says_whether_a_caller_may_be_missing() {
    let mut made = Passing::new();
    // test ecx, ecx; je over mov eax, edx
    let either = Bytes(&[0x85, 0xc9, 0x74, 2, 0x8b, 0xc2]);
    let (start, site) = made.unnamed(&[either, TABLE, BY_EDX, RET]);
    let [load, of, cast, ..] = cast_to(made.app.leaf.cell, made.cast);
    // push ebx; mov ebx, edx, and mov edx, ebx after the cast
    let keep = Bytes(&[0x53, 0x8b, 0xda]);
    let hand = Bytes(&[0x8b, 0xd3]);
    let (middle, _) = made.unnamed(&[keep, load, of, cast, hand, Call(start), LEAVE]);
    // mov edx, eax
    let object = Bytes(&[0x8b, 0xd0]);
    let pieces = [load, of, cast, object, Call(middle), RET];
    made.app.function(&pieces);
    let ask = |made: &Passing| {
        let text = written(&made.app.package.build(), &[site], false);
        let count = |words| text.matches(words).count();
        [
            count("by the only branch to it that was found"),
            count("by the only confirmed branch to it"),
            count("may not be in the list"),
        ]
    };
    assert_eq!(ask(&made), [2, 0, 0]);
    made.unnamed(&[Call(middle), RET]);
    assert_eq!(made.answer(site).missing, ["every-caller"]);
    assert_eq!(ask(&made), [1, 1, 1]);
}

/// The places that the answer does not name may be the callers.
#[test]
fn a_missing_caller_is_told_when_the_callers_are_not_named() {
    let mut made = Passing::new();
    let create = made.app.package.method();
    made.app.package.export("@App@TOther@$bctr$qqrv", create);
    for (times, skipped) in [(3, false), (4, false), (4, true)] {
        // The constructor keeps the object. Each call is xor edx, edx; call create
        let calls = (0..times).flat_map(|_| [Bytes(&[0x33, 0xd2]), Call(create)]);
        // test ecx, ecx; je over the constructors, which leaves what was received
        let either = skipped.then_some(Bytes(&[0x85, 0xc9, 0x74, 28]));
        let pieces: Vec<_> = either.into_iter().chain(calls).chain(BODY).collect();
        let (start, site) = made.unnamed(&pieces);
        made.passes(made.app.leaf, start);
        made.unnamed(&[Call(start), RET]);
        let missing = made.answer(site).missing;
        assert_eq!(missing, ["every-caller"], "{times} {skipped}");
        let text = written(&made.app.package.build(), &[site], false);
        let place = match (times, skipped) {
            (3, _) | (_, true) => ", by the only confirmed branch to it, at 0x",
            _ => "      the type comes from other places too, and if another caller",
        };
        assert!(text.contains(place), "{text}");
        let more = text.contains("the type comes from other places too");
        assert_eq!(more, times == 4, "{text}");
        assert_eq!(text.matches("may not be in the list").count(), 1, "{text}");
    }
}

/// The caller that may be missing can be one of a function that only hands on
/// what it received.
#[test]
fn a_caller_that_hands_on_what_it_received_may_lack_one_too() {
    let mut made = Passing::new();
    let (start, site) = made.unnamed(&BODY);
    let (middle, _) = made.unnamed(&[Call(start), RET]);
    made.passes(made.app.leaf, middle);
    made.unnamed(&[Call(middle), RET]);
    assert_eq!(made.answer(site).missing, ["every-caller"]);
    let text = written(&made.app.package.build(), &[site], false);
    let line = format!(
        ", by the only confirmed branch to it, at 0x{middle:08x}, and if another caller passes \
         another class the target may not be in the list\n"
    );
    assert!(text.contains(&line), "{line} in {text}");
}

/// EDX and ECX are parameters too. `loop` takes one from ECX as it jumps.
#[test]
fn each_register_of_a_parameter_is_asked() {
    // mov eax, [reg]; call [eax+4], and mov reg, eax
    for (load, put_in) in [([0x8b, 0x02], [0x8b, 0xd0]), ([0x8b, 0x01], [0x8b, 0xc8])] {
        for jumps in [false, true] {
            let mut made = Passing::new();
            let [first, of, cast, ..] = cast_to(made.app.leaf.cell, made.cast);
            let mut body = vec![first, of, cast, Bytes(&put_in)];
            made.app.package.align();
            if jumps {
                // loop over the ret, to the next function.
                body.push(Bytes(&[0xe2, 1, 0xc3]));
                // The start after it, without the alignment. The flow of the
                // caller holds it, since `loop` is a branch inside a function.
                let (start, _) = made.app.function(&body);
                made.app.package.put(&load);
                let site = made.app.package.put(&[0xff, 0x50, 4, 0xc3]);
                let seen = made.answer(site);
                assert_eq!(seen.function, Some(Va(start.into())));
                let ecx = put_in == [0x8b, 0xc8];
                assert_eq!(seen.level == "conditional", !ecx, "{seen:?}");
                continue;
            }
            let (start, site) = made.unnamed(&[Bytes(&load), Site(&[0xff, 0x50, 4]), RET]);
            made.app
                .function(&[&body[..], &[Call(start), RET]].concat());
            let seen = made.answer(site);
            assert_eq!(
                (seen.level, seen.missing.len()),
                ("conditional", 0),
                "{seen:?}"
            );
            assert_eq!(seen.rows, [made.app.row(2, made.app.leaf)]);
        }
    }
}

/// Whether the answer `cut` by a quota in the callers is the `first` one, with
/// what says so. It is the `whole` one otherwise.
pub(super) fn is_first(
    cut: &(String, Option<Exhaustion>),
    whole: &(String, Option<Exhaustion>),
    first: &(String, Option<Exhaustion>),
    json: bool,
) -> bool {
    let Some(cause) = cut.1 else {
        assert_eq!(cut, whole);
        return false;
    };
    let quota = crate::case::exhaustion_text(cause);
    let said = if json {
        vec![(format!("\"quota\": \"{quota}\""), "\"quota\": null")]
    } else {
        let line = "    what could narrow the class was not all read\n";
        vec![(line.to_owned(), ""), (format!("; quota {quota}"), "")]
    };
    let mut text = cut.0.clone();
    for (said, before) in said {
        assert_eq!(text.matches(&said).count(), 1, "{said} in {text}");
        text = text.replace(&said, before);
    }
    assert_eq!(text, first.0);
    true
}

/// The answer of each of `sites` alone as it is written, with the quota that left
/// its callers unread, and what the request spent.
pub(super) fn each_of(
    image: &PeView<'_>,
    sites: &[u32],
    limits: crate::Limits,
    options: &VcallOptions,
) -> (
    Vec<(String, Option<Exhaustion>)>,
    VcallReport,
    crate::Counters,
) {
    let mut budget = Budget::new(limits);
    let sites: Vec<_> = sites.iter().map(|&site| Va(site.into())).collect();
    let then = |report: VcallReport, solved: &Solved<'_, '_>, places: &[usize]| {
        assert_noted(solved);
        let each = places.iter().map(|&at| {
            let mut out = Vec::new();
            write::write(&mut out, solved, &[at], options.json).unwrap();
            (String::from_utf8(out).unwrap(), solved.place(at).unread)
        });
        let each: Vec<_> = each.collect();
        let written = each.iter().map(|(out, _)| out.len() as u64).sum::<u64>();
        assert!(written <= solved.paid() || report.incomplete.sites > 0);
        Ok((each, report))
    };
    let (each, report) = solve(&[image], &sites, options, &mut budget, then).unwrap();
    (each, report, budget.used())
}

/// The callers are read when every site has its answer. A quota that ends there
/// leaves those that they did not narrow as they were, but for what says so.
#[test]
fn a_quota_in_the_callers_leaves_every_first_answer() {
    let _direct = crate::vcall::Direct::new();
    let _rest = crate::vcall::entered::Skipped::new();
    let mut made = Passing::new();
    let (start, site) = made.unnamed(&BODY);
    made.passes(made.app.leaf, start);
    let (second, more) = made.unnamed(&BODY);
    made.passes(made.app.base, second);
    let (pointed, other) = made.unnamed(&BODY);
    made.passes(made.app.leaf, pointed);
    // mov eax, pointed
    made.app.function(&[Address(0xb8, pointed), RET]);
    let file = made.app.package.build();
    let sites = [other, site, more, site];
    let all = ask(&[&file], &sites, &VcallOptions::default());
    for lot in [1, 2] {
        let options = VcallOptions {
            lot,
            ..VcallOptions::default()
        };
        assert_eq!(ask(&[&file], &sites, &options).answers, all.answers);
    }
    let mut free = Budget::default();
    let image = PeView::parse(&file, &mut free).unwrap();
    let free = crate::Limits {
        work: 1 << 40,
        memory_bytes: 1 << 40,
        ..free.limits()
    };
    let run_of = |sites: &[u32], limits, json, accepted| {
        let options = VcallOptions {
            json,
            accepted,
            ..VcallOptions::default()
        };
        each_of(&image, sites, limits, &options)
    };
    let run = |limits, json, accepted| run_of(&sites, limits, json, accepted);
    // What comes after the callers has a test of its own.
    let every = refusing(&["called-start"]).accepted;
    let alone = refusing(&["called-start", "indexed-owners"]).accepted;
    for json in [false, true] {
        let (first, report, before) = run(free, json, alone);
        assert_eq!((report.incomplete.sites, report.unread.sites), (0, 0));
        let (whole, report, after) = run(free, json, every);
        assert_eq!((report.incomplete.sites, report.unread.sites), (0, 0));
        assert_eq!(whole[0], first[0]);
        assert!(whole[1..].iter().zip(&first[1..]).all(|(a, b)| a != b));
        let by_work = |work| crate::Limits { work, ..free };
        let by_memory = |memory_bytes| crate::Limits {
            memory_bytes,
            ..free
        };
        type Limited<'f> = &'f dyn Fn(u64) -> crate::Limits;
        let quotas: [(u64, u64, Limited<'_>); 2] = [
            (before.work, after.work, &by_work),
            (before.memory_bytes, after.memory_bytes, &by_memory),
        ];
        let (mut some, mut none) = (0, 0);
        for (before, after, limits) in quotas {
            let (mut apart, mut short) = (0, 0);
            // Where it starts, where it ends and some of what is between.
            let step = ((after - before) / 200).max(1) as usize;
            let edges = (before..after).take(50).chain(after - 50..after);
            for limit in edges.chain((before..after).step_by(step)) {
                let (cut, report, _) = run(limits(limit), json, every);
                if report.incomplete.sites != 0 {
                    // What the flows may keep at a time depends on the quota too, and the first
                    // answers do not fit in all of it either.
                    let (_, first, _) = run(limits(limit), json, alone);
                    assert_ne!(first.incomplete.sites, 0, "{limit}");
                    short += 1;
                    continue;
                }
                assert_eq!(cut[1], cut[3]);
                let mut unread = 0;
                for ((cut, whole), first) in cut.iter().zip(&whole).zip(&first) {
                    unread += u32::from(is_first(cut, whole, first, json));
                }
                assert!(unread > 0, "{limit} of {after}");
                // One whose address is taken has no list of callers to read.
                assert!(limit + 1 < after || cut[0].1.is_none());
                let some_read = cut[1..].iter().any(|one| one.1.is_none());
                assert!(!some_read || cut[0].1.is_none(), "{limit}");
                some += u32::from(unread < 3);
                none += u32::from(unread == 3);
                apart += u32::from(unread == 3 && cut[0].1.is_none());
            }
            // It is known not to need them before the others are read.
            assert!(apart > 0 && short < 20, "{apart} {short}");
        }
        assert!(none > 0 && some > 0, "{none} {some}");
        // A request of one call.
        let (first, _, before) = run_of(&[site], free, json, alone);
        let (whole, _, after) = run_of(&[site], free, json, every);
        let quotas: [(u64, u64, Limited<'_>); 2] = [
            (before.work, after.work, &by_work),
            (before.memory_bytes, after.memory_bytes, &by_memory),
        ];
        for (before, after, limits) in quotas {
            let step = ((after - before) / 200).max(1) as usize;
            for limit in (before..after).step_by(step) {
                let (cut, report, _) = run_of(&[site], limits(limit), json, every);
                assert_eq!(report.incomplete.sites, 0, "{limit}");
                assert!(is_first(&cut[0], &whole[0], &first[0], json), "{limit}");
            }
        }
        // A quota that ends in the first answers leaves no callers to read.
        for (_, _, limits) in quotas {
            let mut stopped = 0;
            for part in 1..200 {
                let before = if limits(0).work == 0 {
                    before.work
                } else {
                    before.memory_bytes
                };
                let (cut, report, _) = run(limits(before * part / 200), json, every);
                let mut unread = 0;
                for (out, cause) in &cut {
                    let incomplete = out.contains("incomplete");
                    assert!(!(incomplete && cause.is_some()), "{part} {out}");
                    let cut_short = report.incomplete.sites > 0;
                    assert!(!cut_short || incomplete || cause.is_some(), "{part} {out}");
                    stopped += u32::from(incomplete);
                    unread += u32::from(cause.is_some());
                }
                assert_eq!(report.unread.sites > 0, unread > 0);
            }
            assert!(stopped > 0);
        }
    }
}

/// The work of the flows may end in any part too. A site has one quota, that of
/// its answer or that of the callers.
#[test]
fn the_work_of_the_flows_may_end_in_the_callers() {
    let mut made = Passing::new();
    let (start, site) = made.unnamed(&BODY);
    let (middle, more) = made.unnamed(&[KEEP, TABLE, BY_EDX, HAND, Call(start), LEAVE]);
    made.passes(made.app.leaf, middle);
    let file = made.app.package.build();
    let run = |session_work, accepted| {
        let mut limits = CfgLimits::for_budget(&Budget::default(), 1 << 20);
        limits.session_work = session_work;
        let options = VcallOptions {
            session_limits: Some(limits),
            accepted,
            ..VcallOptions::default()
        };
        ask(&[&file], &[site, more], &options)
    };
    let alone = refusing(&["indexed-owners"]).accepted;
    let first = run(1 << 20, alone);
    let whole = run(1 << 20, Assumptions::ALL);
    assert_eq!(whole.report.unread.sites, 0);
    assert!(
        whole
            .answers
            .iter()
            .zip(&first.answers)
            .all(|(a, b)| a != b)
    );
    let (mut cut_first, mut cut_second, mut done) = (0, 0, 0);
    for work in (0..60_000).step_by(60) {
        let cut = run(work, Assumptions::ALL);
        let (incomplete, unread) = (cut.report.incomplete.sites, cut.report.unread.sites);
        assert!(incomplete + unread <= 2, "{work}");
        for ((cut, whole), first) in cut.answers.iter().zip(&whole.answers).zip(&first.answers) {
            let level = cut.as_ref().unwrap().level;
            assert!(
                level == "incomplete" || cut == whole || cut == first,
                "{work}"
            );
        }
        match (incomplete, unread) {
            (0, 0) => {
                assert_eq!(cut.answers, whole.answers, "{work}");
                done += 1;
            }
            (0, _) => cut_second += 1,
            _ => cut_first += 1,
        }
    }
    assert!(cut_first > 0 && cut_second > 0 && done > 0);
}

/// A flow that alone is too large leaves the first answer of the calls that
/// need it, and the others are asked all the same.
#[test]
fn a_flow_that_does_not_fit_leaves_only_its_own_calls() {
    type Large = fn(&mut Passing, u32, &[Code<'_>]);
    let cases: [Large; 2] = [
        // The caller of the function.
        |made, start, large| {
            made.app.function(&[large, &[Call(start), RET]].concat());
        },
        // The one of a caller that hands on what it received.
        |made, start, large| {
            let (middle, _) = made.unnamed(&[KEEP, HAND, Call(start), LEAVE]);
            made.app.function(&[large, &[Call(middle), RET]].concat());
        },
    ];
    for (case, large) in cases.into_iter().enumerate() {
        let mut made = Passing::new();
        let (start, site) = made.unnamed(&BODY);
        let [load, of, cast, ..] = cast_to(made.app.leaf.cell, made.cast);
        let long = [0x90; 20_000];
        let (second, more) = made.unnamed(&BODY);
        made.passes(made.app.leaf, second);
        large(&mut made, start, &[Bytes(&long), load, of, cast]);
        let file = made.app.package.build();
        let run = |flow_work| {
            let mut limits = CfgLimits::for_budget(&Budget::default(), 1 << 20);
            limits.flow_work = flow_work;
            limits.redecode_work = 8 << 20;
            limits.session_work = 32 << 20;
            let options = VcallOptions {
                session_limits: Some(limits),
                ..VcallOptions::default()
            };
            ask(&[&file], &[site, more], &options)
        };
        let whole = run(8 << 20);
        assert_eq!(whole.report.unread, Cut::default(), "{case}");
        let cut = run(15_000);
        assert_eq!(cut.report.incomplete, Cut::default(), "{case}");
        let lowest = cut.report.unread.lowest.map(|(at, _)| at);
        assert_eq!(cut.report.unread.sites, 1, "{case} {:?}", cut.answers);
        assert_eq!(lowest, Some(Va(site.into())), "{case}");
        made.assert_any(cut.answers[0].as_ref().unwrap());
        assert_eq!(cut.answers[1], whole.answers[1], "{case}");
    }
}

/// Functions of which some callers say less than the others, so that an answer by
/// a part of them has a class that is too narrow, and their calls.
fn partly_known() -> (Vec<u8>, Vec<u32>) {
    let mut made = Passing::new();
    let (leaf, base) = (made.app.leaf, made.app.base);
    let mut sites = Vec::new();
    // The widest class comes from the caller of a caller.
    let (start, site) = made.unnamed(&BODY);
    sites.push(site);
    made.passes(leaf, start);
    let (middle, _) = made.unnamed(&[KEEP, HAND, Call(start), LEAVE]);
    made.passes(leaf, middle);
    // More callers than a lot has, the widest one last.
    let (many, site) = made.unnamed(&BODY);
    sites.push(site);
    for _ in 0..11 {
        made.passes(leaf, many);
    }
    made.passes(base, middle);
    made.passes(base, many);
    (made.app.package.build(), sites)
}

/// The live memory may hold some flows and not others, and comes back after each.
/// An answer that lacks a caller by it is the first one, and says so.
#[test]
fn live_memory_never_leaves_a_caller_out_in_silence() {
    let (file, sites) = partly_known();
    let mut free = Budget::default();
    let image = PeView::parse(&file, &mut free).unwrap();
    let limits = CfgLimits::for_budget(&free, 1 << 20);
    let run = |session, accepted| {
        let options = VcallOptions {
            json: true,
            accepted,
            session_limits: Some(session),
            ..VcallOptions::default()
        };
        let (each, report, _) = each_of(&image, &sites, free.limits(), &options);
        (each, report)
    };
    let (first, _) = run(limits, refusing(&["indexed-owners"]).accepted);
    let whole = run(limits, Assumptions::ALL);
    assert!(whole.0.iter().zip(&first).all(|(a, b)| a != b));
    type Live = fn(&mut CfgLimits, u64);
    let quotas: [Live; 3] = [
        |limits, bytes| limits.temp_live_bytes = bytes,
        |limits, bytes| limits.cache_live_bytes = bytes,
        |limits, bytes| limits.total_live_bytes = bytes,
    ];
    for (which, set) in quotas.into_iter().enumerate() {
        let (mut unread, mut done) = (0, 0);
        for bytes in (0..40_000).step_by(97) {
            let mut cut = limits;
            set(&mut cut, bytes);
            let (each, report) = run(cut, Assumptions::ALL);
            let mut said = 0;
            for ((cut, whole), first) in each.iter().zip(&whole.0).zip(&first) {
                if cut.1.is_none() && cut.0.contains("\"incomplete\"") {
                    continue;
                }
                let is_first = is_first(cut, whole, first, true);
                said += u64::from(is_first);
                done += u32::from(!is_first);
            }
            assert_eq!(report.unread.sites, said, "{which} {bytes}");
            unread += said;
        }
        assert!(unread > 0 && done > 0, "{which} {unread} {done}");
    }
}

/// What a question to the callers costs besides the first answers, to the unit,
/// so that nothing of it is read or kept without its charge. The steps to find
/// a kept answer depend on its hash, which has the bits of the suppositions, so
/// a new one before others moves the work by a few units.
#[cfg(target_pointer_width = "64")]
#[test]
fn the_costs_of_what_the_callers_pass() {
    let _direct = crate::vcall::Direct::new();
    let _rest = crate::vcall::entered::Skipped::new();
    let (file, sites) = partly_known();
    let mut free = Budget::default();
    let image = PeView::parse(&file, &mut free).unwrap();
    let used = |accepted| {
        let options = VcallOptions {
            accepted,
            ..VcallOptions::default()
        };
        each_of(&image, &sites, free.limits(), &options).2
    };
    let first = used(refusing(&["indexed-owners"]).accepted);
    let whole = used(Assumptions::ALL);
    let spent = [
        whole.work - first.work,
        whole.memory_bytes - first.memory_bytes,
    ];
    assert_eq!(spent, [146_272, 220_054]);
}

/// The words that count the branches are paid for by the most that they take.
#[test]
fn the_text_of_the_branches_is_never_longer_than_what_it_costs() {
    use trace::Others;
    let first = Va(u64::MAX);
    for others in [Others::No, Others::Callers, Others::WithVariable] {
        for branches in [1, u32::MAX] {
            let mut budget = Budget::default();
            let text = trace::by_callers(branches, first, others, &mut budget).unwrap();
            assert!(text.len() as u64 <= budget.used().work, "{text}");
            let limits = budget.limits();
            let work = budget.used().work - 1;
            let mut less = Budget::new(crate::Limits { work, ..limits });
            assert!(trace::by_callers(branches, first, others, &mut less).is_err());
        }
    }
}
