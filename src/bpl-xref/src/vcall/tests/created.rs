//! The calls through the object of the class constructor that the function is.

use super::received::{BODY, CLOSED, Passing, each_of};
use super::typed::cast_to;
use super::*;
use crate::vcall::trace::second::SEARCHED;

/// `mov eax, esi`, which has `Self` past the call of `ClassCreate`.
const SELF: Code<'static> = Bytes(&[0x8b, 0xc6]);

const SUPPOSED: [&str; 3] = ["declared-types", "plain-new-instance", "constructor-frame"];

impl Passing {
    /// Adds `code` as the constructor of `TLeaf` and returns its site.
    fn constructor(&mut self, code: &[Code<'_>]) -> u32 {
        // The code that the frame needs is no neighbour of the constructor.
        let fence = |made: &mut Self| {
            for _ in 0..4 {
                made.app.function(&[RET]);
            }
        };
        fence(self);
        let (start, site) = self.unnamed(code);
        let leaf = self.app.leaf.vmt;
        self.app.package.export("@App@TLeaf@", leaf);
        self.app.package.export("@App@TLeaf@$bctr$qqrv", start);
        fence(self);
        site
    }

    /// That of a constructor with `inner` past the call of `ClassCreate`.
    fn inside(&mut self, inner: &[Code<'_>]) -> u32 {
        let code = [&framed(&mut self.app.package, inner)[..], &[RET]].concat();
        self.constructor(&code)
    }

    fn of_leaf(&self) -> [(usize, u64, u64); 1] {
        [self.app.row(2, self.app.leaf)]
    }

    /// The answer of a constructor when nothing says the class.
    fn assert_untyped(&self, seen: &Seen) {
        assert_eq!((seen.level, seen.form), ("candidate", "object"));
        assert_eq!(seen.missing, ["object-type"]);
        assert_eq!(seen.rows, self.rows());
        assert_eq!(seen.assumed, ["constructor-frame"]);
    }
}

/// How many functions are asked, one asked again counted again.
fn functions(file: &[u8], site: u32, options: &VcallOptions) -> u64 {
    ask(&[file], &[site], options).report.functions
}

/// The object is of the class of the constructor or of one below it, whether `ClassCreate` created
/// it or not. Each thing that this supposes can be refused.
#[test]
fn a_constructor_knows_the_class_of_its_object() {
    let mut made = Passing::new();
    let site = made.inside(&[SELF, TABLE, BY_EDX]);
    let file = made.app.package.build();
    let seen = one(&[&file], site, &VcallOptions::default());
    assert_eq!((seen.level, seen.form), ("conditional", "object"));
    assert_eq!(
        (seen.missing.len(), seen.rows),
        (0, made.of_leaf().to_vec())
    );
    assert_eq!(seen.assumed, SUPPOSED);
    for name in &SUPPOSED[..2] {
        let refused = one(&[&file], site, &refusing(&[name]));
        assert_eq!((refused.level, refused.form), ("candidate", "object"));
        assert_eq!(refused.missing, [name, "object-type"]);
        assert_eq!(refused.rows, made.rows());
        assert_eq!(refused.assumed, ["constructor-frame"]);
    }
    let refused = one(&[&file], site, &refusing(&["constructor-frame"]));
    assert_eq!((refused.level, refused.form), ("unknown", "unknown"));
    assert_eq!(refused.missing, ["exact-flow"]);
    // The first reading says it, and there is no other.
    assert_eq!(functions(&file, site, &VcallOptions::default()), 1);
    let text = written(&file, &[site], false);
    for line in [
        "    object: TLeaf or a class below it\n",
        ", by the name @App@TLeaf@$bctr$qqrv\n",
        ", the object of this constructor\n",
    ] {
        assert_eq!(text.matches(line).count(), 1, "{line} in {text}");
    }
}

/// The same with the object in the frame, where the pass over it finds the class. That pass does not
/// run when what the class rests on is refused.
#[test]
fn a_constructor_knows_the_class_of_its_object_in_the_frame() {
    let _direct = crate::vcall::Direct::new();
    let mut made = Passing::new();
    // mov [ebp-4], eax; mov eax, [ebp-4]
    let inner = [Bytes(&[0x89, 0x45, 0xfc, 0x8b, 0x45, 0xfc]), TABLE, BY_EDX];
    let framed = framed(&mut made.app.package, &inner);
    // push ebp; mov ebp, esp; push ecx, and pop ecx; pop ebp; ret
    let start = Bytes(&[0x55, 0x8b, 0xec, 0x51]);
    let code = [&[start][..], &framed, &[Bytes(&[0x59, 0x5d, 0xc3])]].concat();
    let site = made.constructor(&code);
    let file = made.app.package.build();
    let seen = one(&[&file], site, &VcallOptions::default());
    assert_eq!((seen.level, seen.form), ("conditional", "object"));
    assert_eq!(
        (seen.missing.len(), seen.rows),
        (0, made.of_leaf().to_vec())
    );
    let supposed = |name| seen.assumed.contains(name);
    assert!(SUPPOSED.iter().all(supposed), "{:?}", seen.assumed);
    assert_eq!(functions(&file, site, &VcallOptions::default()), 2);
    for name in &SUPPOSED[..2] {
        let options = refusing(&[name]);
        assert_eq!(functions(&file, site, &options), 1, "{name}");
        made.assert_untyped(&one(&[&file], site, &options));
    }
}

/// What the constructor received may be the class itself until the call. A copy of it from before
/// may be too, and then not even the call is known to give the object back.
#[test]
fn self_taken_before_the_call_may_be_a_class() {
    // mov eax, edi, and mov eax, esi
    for object in [Bytes(&[0x8b, 0xc7]), SELF] {
        let mut made = Passing::new();
        let framed = framed(&mut made.app.package, &[object, TABLE, BY_EDX]);
        // push edi; mov edi, eax, and pop edi; ret
        let start = Bytes(&[0x57, 0x8b, 0xf8]);
        let code = [&[start][..], &framed, &[Bytes(&[0x5f, 0xc3])]].concat();
        let site = made.constructor(&code);
        made.assert_untyped(&made.answer(site));
    }
}

/// A branch from before the test of DL goes around the call with any flag, so what is in EAX after
/// it may still be the class. It may also go by what the flow takes for another function. Nothing
/// is said even when it only leaves.
#[test]
fn a_way_around_the_test_of_the_flag_may_bring_a_class() {
    // The offsets of the body, of the site and of what follows the function. That of the test is 6.
    const BODY: u8 = 18;
    const SITE: u8 = 26;
    const AFTER: u8 = 55;
    // xor ebx, ebx; jmp to the mov esi, eax of the body
    let alone = Bytes(&[0x33, 0xdb, 0xeb, 20u8.wrapping_sub(AFTER + 4)]);
    // pop esi; pop ebx; ret
    let leaves = Bytes(&[0x5e, 0x5b, 0xc3]);
    for (to, after, exported) in [
        (AFTER, alone, false),
        (AFTER, alone, true),
        (BODY, leaves, false),
        (AFTER, leaves, false),
    ] {
        let mut made = Passing::new();
        let mut code = framed(&mut made.app.package, &[SELF, TABLE, BY_EDX]);
        // push ebx; push esi; test ecx, ecx; je to, and test dl, dl; je body; add esp, -10h
        let start = [0x53, 0x56, 0x85, 0xc9, 0x74, to - 6];
        code[0] = Bytes(&[0x84, 0xd2, 0x74, 8, 0x83, 0xc4, 0xf0]);
        code.insert(0, Bytes(&start));
        code.extend([RET, after]);
        let site = made.constructor(&code);
        if exported {
            let other = site + u32::from(AFTER - SITE);
            made.app.package.export("@App@Other$qqrv", other);
        }
        made.assert_untyped(&made.answer(site));
    }
}

/// What the object may be besides is asked with it, a place of the frame or a variable, and in no
/// other pass. Nothing is asked when what the class of the object rests on is refused.
#[test]
fn what_may_be_the_object_or_something_else_is_asked_once_more() {
    let _direct = crate::vcall::Direct::new();
    let _rest = crate::vcall::entered::Skipped::new();
    // The two get to one load of the table, or each one to its own.
    for apart in [false, true] {
        let mut made = Passing::new();
        let show = made.app.methods[2];
        made.app.package.export("@App@TLeaf@Show$qqrv", show);
        let slot = made.app.package.import("lib.bpl", "@Lib@Main");
        // mov eax, [slot]; mov eax, [eax]
        let [address, value] = [Address(0xa1, slot), Bytes(&[0x8b, 0x00])];
        made.app.function(&[address, value, Call(show), RET]);
        // test ecx, ecx; je to the call or to the load before it
        let (own, over) = match apart {
            false => (&[][..], Bytes(&[0x85, 0xc9, 0x74, 7])),
            true => (&[TABLE][..], Bytes(&[0x85, 0xc9, 0x74, 9])),
        };
        let inner = [&[SELF][..], own, &[over, address, value, TABLE, BY_EDX]].concat();
        let site = made.inside(&inner);
        let file = made.app.package.build();
        let seen = one(&[&file], site, &VcallOptions::default());
        assert_eq!(seen.level, "candidate");
        assert_eq!(seen.missing, ["variable-type"]);
        assert_eq!(seen.rows, made.of_leaf());
        SEARCHED.set(0);
        let text = written(&file, &[site], false);
        // Another pass would look for the answer four times more.
        assert_eq!(SEARCHED.get(), 3, "{apart}");
        let of_self = ", the object of this constructor\n";
        for line in [of_self, "gives its value to methods of TLeaf"] {
            assert_eq!(text.matches(line).count(), 1, "{line} in {text}");
        }
        assert_eq!(functions(&file, site, &VcallOptions::default()), 2);
        for name in &SUPPOSED[..2] {
            let options = refusing(&[name]);
            assert_eq!(functions(&file, site, &options), 1, "{name}");
            made.assert_untyped(&one(&[&file], site, &options));
        }
    }
}

/// Another object in the register that had `Self` is not of the class of the constructor.
#[test]
fn another_object_in_the_place_of_self_has_its_own_class() {
    // mov esi, ecx, on every way and over a je
    let other = Bytes(&[0x8b, 0xf1]);
    for way in [&[other][..], &[Bytes(&[0x85, 0xc9, 0x74, 2]), other]] {
        let mut made = Passing::new();
        let inner = [way, &[SELF, TABLE, BY_EDX]].concat();
        let site = made.inside(&inner);
        made.assert_untyped(&made.answer(site));
    }
    // The cast of an object to `TObject`, into esi.
    let mut made = Passing::new();
    let [load, of, cast, ..] = cast_to(made.app.base.cell, made.cast);
    let into = Bytes(&[0x8b, 0xf0]);
    let site = made.inside(&[load, of, cast, into, SELF, TABLE, BY_EDX]);
    let seen = made.answer(site);
    assert_eq!((seen.level, seen.missing.len()), ("conditional", 0));
    assert_eq!(seen.rows, made.rows());
    assert_eq!(seen.assumed, ["declared-types", "constructor-frame"]);
}

/// A routine that a constructor passes `Self` to past the call receives an object of its class.
#[test]
fn a_constructor_passes_its_object() {
    let mut made = Passing::new();
    let (start, site) = made.unnamed(&BODY);
    made.inside(&[SELF, Call(start)]);
    let seen = made.answer(site);
    assert_eq!((seen.level, seen.missing.len()), ("conditional", 0));
    assert_eq!(seen.rows, made.of_leaf());
    let supposed = |name| seen.assumed.contains(name);
    let both = SUPPOSED.iter().chain(&CLOSED);
    assert!(both.clone().all(supposed), "{:?}", seen.assumed);
    let file = made.app.package.build();
    for name in both {
        made.assert_any(&one(&[&file], site, &refusing(&[name])));
    }
}

/// What comes from the object is found once for the whole function, so a call on something else
/// costs the same after a longer chain of loads.
#[test]
fn a_call_beside_the_object_costs_the_same_after_a_longer_chain() {
    // The work of `calls` calls on what `loads` loads of a field give from a place of the frame
    // that the dataflow lost, and of one on the object.
    let work = |loads, calls| {
        let mut made = Passing::new();
        let (other, _) = made.unnamed(&BODY);
        // push ebp; mov ebp, esp; push ecx; lea eax, [ebp-4]; call other; mov ebx, [ebp-4]
        let start = [Bytes(&[0x55, 0x8b, 0xec, 0x51])];
        let mut inner = vec![
            Bytes(&[0x8d, 0x45, 0xfc]),
            Call(other),
            Bytes(&[0x8b, 0x5d, 0xfc]),
        ];
        // mov ebx, [ebx+4]
        inner.extend(vec![Bytes(&[0x8b, 0x5b, 0x04]); loads]);
        // mov eax, ebx
        inner.extend([Bytes(&[0x8b, 0xc3]), TABLE, BY_EDX].repeat(calls));
        inner.extend([SELF, TABLE, BY_EDX]);
        let framed = framed(&mut made.app.package, &inner);
        // pop ecx; pop ebp; ret
        let code = [&start[..], &framed, &[Bytes(&[0x59, 0x5d, 0xc3])]].concat();
        let last = made.constructor(&code);
        // From one call to the next there are 7 bytes.
        let sites: Vec<_> = (0..=calls as u32).map(|before| last - 7 * before).collect();
        let file = made.app.package.build();
        let image = PeView::parse(&file, &mut Budget::default()).unwrap();
        let limits = Budget::default().limits();
        let (each, report, used) = each_of(&image, &sites, limits, &VcallOptions::default());
        assert_eq!(report.incomplete.sites, 0);
        let known: Vec<_> = each
            .iter()
            .map(|(text, _)| text.contains("TLeaf or a class"))
            .collect();
        assert_eq!(known, [&[true][..], &vec![false; calls]].concat());
        used.work
    };
    let [short, long] = [100, 1600].map(|loads| (work(loads, 20) - work(loads, 10)) / 10);
    // The searches take a few steps more.
    assert!(long < short + 100, "{short} {long}");
}
