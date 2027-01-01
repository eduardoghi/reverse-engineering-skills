//! The calls through an object whose class something declares.

use super::*;
use crate::class_images::{BASE, Method};

/// `TShape` below `TObject`, with a second method of its own, and `TSquare`
/// below it with another one. `TOther`, not a shape, has a third one. `TShape`
/// publishes a `TOther` at 8.
pub(super) struct Shapes {
    pub(super) package: Package,
    pub(super) shape: Vmt,
    pub(super) square: Vmt,
    pub(super) other: Vmt,
    /// The second methods of the three.
    pub(super) draws: [u32; 3],
    /// The method whose code the tests write, with its call.
    pub(super) site: u32,
}

#[derive(Clone, Copy, Default)]
pub(super) struct Kind {
    /// The layout of the later compilers, whose names do not tell an instance
    /// method from another one.
    pub(super) modern: bool,
    /// `TShape` describes the method in its RTTI, and the package exports
    /// nothing of the class.
    pub(super) described: bool,
    /// The package has the routines of the RTL that [`Cells::clear`] and [`Cells::finally`] are.
    pub(super) cleans: bool,
    /// Methods that `TSquare` has besides the two, or fewer.
    pub(super) more: i32,
    /// What the constructor of `TOther` does between the two halves that the compiler gives it.
    pub(super) inner: &'static [Code<'static>],
    /// All the code of that constructor.
    pub(super) create: Option<&'static [u8]>,
    /// That constructor is `mov eax, vmt; ret` with the class of this order.
    pub(super) gives: Option<usize>,
    /// The cast of `as`, when it is another one than the one of [`as_cast`].
    pub(super) cast: Option<fn(&mut Package) -> u32>,
    /// How far past 8 the field of `TShape` is.
    pub(super) far: u32,
    /// `TShape` also has an object of its own class, 12 bytes from its start.
    pub(super) is_linked: bool,
}

/// The name of the method whose code the tests write.
const NAME: &str = "@App@TShape@Paint$qqrv";

pub(super) fn shapes(kind: Kind, code: impl Fn(&Cells) -> Vec<Code<'static>>) -> Shapes {
    // The first layout only gives the addresses of the classes.
    let cells = layout(kind, &code, &Cells::default()).1;
    let (made, again) = layout(kind, &code, &cells);
    assert_eq!(cells, again);
    made
}

/// What a method can name.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) struct Cells {
    pub(super) shape: u32,
    pub(super) square: u32,
    pub(super) other: u32,
    /// The tables of `TShape`, `TSquare` and `TOther`.
    pub(super) vmts: [u32; 3],
    pub(super) create: u32,
    pub(super) cast: u32,
    /// `@LStrClr` and `@HandleFinally`, zero without [`Kind::cleans`].
    pub(super) clear: u32,
    pub(super) finally: u32,
    /// The method itself.
    pub(super) start: u32,
    /// A routine that only returns.
    pub(super) returns: u32,
}

fn layout(
    kind: Kind,
    code: impl Fn(&Cells) -> Vec<Code<'static>>,
    cells: &Cells,
) -> (Shapes, Cells) {
    let mut package = Package::new("app.bpl");
    let first = package.method();
    let draws = [(); 3].map(|()| package.method());
    let create = match (kind.create, kind.gives) {
        (Some(code), _) => package.put(code),
        (None, Some(at)) => put(&mut package, &[Address(0xb8, cells.vmts[at]), RET]).0,
        (None, None) => {
            let code = framed(&mut package, kind.inner);
            let start = put(&mut package, &[&code[..], &[RET]].concat()).0;
            apart(&mut package);
            start
        }
    };
    let cast = kind.cast.unwrap_or(as_cast)(&mut package);
    let [clear, finally] = [(); 2].map(|()| if kind.cleans { package.method() } else { 0 });
    let (start, site) = put(&mut package, &code(cells));
    let described = Method {
        name: "Paint",
        code: start,
        flags: 2,
        signature: Some((0, 0, &[(8, 0, 0, "Self")])),
        ..Method::default()
    };
    let method_table = match kind.described {
        true => package.method_table(&[(start, "Paint")], &[described]),
        false => 0,
    };
    let fields = [
        (8 + kind.far, "Other", cells.other),
        (12, "Next", cells.shape),
    ];
    let fields = package.fields(&fields[..1 + usize::from(kind.is_linked)]);
    // `TOther` allocates its objects by a routine of its own, which calls the one of `TObject`.
    let allocate = put(&mut package, &[Call(first), RET]).0;
    let mut class = |name: &[u8], parent, methods: &[u32], fields, method_table| {
        let own = if name == b"TOther" { allocate } else { first };
        package.class(Class {
            name,
            parent,
            methods,
            inherited: &[0, 0, own],
            fields,
            method_table,
            modern: kind.modern,
            size: 0x20 + kind.far,
            ..Class::default()
        })
    };
    let object = class(b"TObject", 0, &[first], 0, 0);
    let shape = class(
        b"TShape",
        object.cell,
        &[first, draws[0]],
        fields,
        method_table,
    );
    let own = [first, draws[1], draws[0]];
    let own = &own[..(2 + kind.more) as usize];
    let square = class(b"TSquare", shape.cell, own, 0, 0);
    let other = class(b"TOther", object.cell, &[first, draws[2]], 0, 0);
    class(b"TObject", 0, &[], 0, 0);
    if !kind.described {
        package.export("@App@TShape@", shape.vmt);
        package.export(NAME, start);
    }
    package.export("@App@TOther@$bctr$qqrv", create);
    package.export("@System@@AsClass$qqrv", cast);
    if kind.cleans {
        package.export("@System@@LStrClr$qqrpv", clear);
        package.export("@System@@HandleFinally$qqrv", finally);
    }
    let made = Shapes {
        package,
        shape,
        square,
        other,
        draws,
        site,
    };
    let cells = Cells {
        shape: shape.cell,
        square: square.cell,
        other: other.cell,
        vmts: [shape, square, other].map(|class| class.vmt),
        create,
        cast,
        clear,
        finally,
        start,
        returns: first,
    };
    (made, cells)
}

impl Shapes {
    /// The row of the second method of a class.
    pub(super) fn row(&self, at: usize) -> (usize, u64, u64) {
        let vmt = [self.shape, self.square, self.other][at].vmt;
        (0, self.draws[at].into(), vmt.into())
    }

    pub(super) fn answer(&self, options: &VcallOptions) -> Seen {
        one(&[&self.package.build()], self.site, options)
    }

    pub(super) fn text(&self, json: bool) -> String {
        written(&self.package.build(), &[self.site], json)
    }

    /// The answer and its text in a file that `change` changed.
    pub(super) fn with(&self, change: impl Fn(&Self, &mut [u8])) -> (Seen, String) {
        let mut file = self.package.build();
        change(self, &mut file);
        let seen = one(&[&file], self.site, &VcallOptions::default());
        (seen, written(&file, &[self.site], false))
    }
}

/// `mov edx, [eax]; call [edx+4]`.
pub(super) fn by_self(_: &Cells) -> Vec<Code<'static>> {
    vec![TABLE, BY_EDX, RET]
}

/// `mov eax, [cell]` and `mov edx, [cell]`.
const EAX_CELL: u8 = 0xa1;
const EAX_OF: Code<'static> = Bytes(&[0x8b, 0x40, 8]);

/// The name of the method gives the class of `Self`, and only the classes from
/// it down are listed. It is exported, so another module may have more.
#[test]
fn the_class_of_the_object_gives_the_targets() {
    let made = shapes(Kind::default(), by_self);
    let seen = made.answer(&VcallOptions::default());
    assert_eq!((seen.level, seen.form), ("conditional", "object"));
    assert_eq!(seen.assumed, ["declared-types"]);
    assert!(seen.missing.is_empty());
    assert_eq!(seen.rows, [made.row(0), made.row(1)]);
    let text = made.text(false);
    for line in [
        "; assumes declared-types, known-addresses\n",
        "    object: TShape or a class below it\n      edx is loaded from [eax] at 0x",
        &format!("      eax is the eax that the function received, by the name {NAME}\n"),
        "    targets at offset 0x4: 2 addresses, 2 classes; more may exist (exported; not given rtl.bpl)\n",
    ] {
        assert!(text.contains(line), "{line} in {text}");
    }
    let json = made.text(true);
    let alternative = "\"alternatives\": [{\"kind\": \"class\", \"type\": \"TShape\", \
        \"exact\": false, \"assumptions\": [], \"steps\": [";
    for line in [
        alternative,
        "\"module\": \"app.bpl\"}],\n",
        "\"evidence\": \"conditional\"",
        "\"kind\": \"class\",\n  \"type\": \"TShape\",\n  \"exact\": false",
        "\"targets\": [\n",
        "\"candidates\": [],\n  \"open\": [\"exported\"]",
    ] {
        assert!(json.contains(line), "{line} in {json}");
    }
}

/// Two functions that are read together have each its own declaration, whatever
/// says it, in the order of the file or not.
#[test]
fn a_function_is_named_by_its_own_declaration() {
    let rtti = Kind {
        modern: true,
        described: true,
        ..Kind::default()
    };
    let by_name = format!("by the name {NAME}");
    for (kind, first) in [
        (Kind::default(), &by_name[..]),
        (rtti, "by the RTTI of TShape.Paint"),
    ] {
        let mut made = shapes(kind, by_self);
        made.package.export("@App@TOther@", made.other.vmt);
        let others = ["@App@TOther@Show$qqrv", "@App@TOther@Hide$qqrv"].map(|name| {
            let (start, site) = put(&mut made.package, &[TABLE, BY_EDX, RET]);
            made.package.export(name, start);
            (site, format!("by the name {name}"))
        });
        let mut asked = vec![(made.site, first.to_owned())];
        asked.extend(others);
        let file = made.package.build();
        for _ in 0..2 {
            let sites: Vec<_> = asked.iter().map(|&(site, _)| site).collect();
            let text = written(&file, &sites, false);
            let answers: Vec<_> = text.split("\n0x").collect();
            assert_eq!(answers.len(), asked.len(), "{text}");
            for (answer, (_, declared)) in answers.iter().zip(&asked) {
                let line = format!("that the function received, {declared}\n");
                assert!(answer.contains(&line), "{line} in {answer}");
            }
            asked.reverse();
        }
    }
}

/// The declaration of a function is told for a call that rests on it whatever
/// the next calls of the function rest on.
#[test]
fn a_later_call_does_not_take_the_declaration_away() {
    let made = shapes(Kind::default(), |cells| {
        vec![
            TABLE,
            Bytes(&[0xff, 0x52, 4]),
            Address(EAX_CELL, cells.other),
            Site(&[0xff, 0x50, 4]),
            RET,
        ]
    });
    let file = made.package.build();
    let text = written(&file, &[made.site - 8, made.site], false);
    let line = format!("that the function received, by the name {NAME}\n");
    assert_eq!(text.matches(&line).count(), 1, "{text}");
    assert!(text.contains(", the reference of a class\n"), "{text}");
}

/// The RTTI says the same of a method that nothing names, and no other module
/// can have a class below one that is not exported.
#[test]
fn a_list_that_nothing_opens_says_so() {
    let kind = Kind {
        modern: true,
        described: true,
        ..Kind::default()
    };
    let made = shapes(kind, by_self);
    let seen = made.answer(&VcallOptions::default());
    assert_eq!((seen.level, seen.missing.len()), ("conditional", 0));
    assert_eq!(seen.rows, [made.row(0), made.row(1)]);
    let text = made.text(false);
    assert!(
        text.contains("received, by the RTTI of TShape.Paint\n"),
        "{text}"
    );
    assert!(
        text.contains("    targets at offset 0x4: 2 addresses, 2 classes\n"),
        "{text}"
    );
    let json = made.text(true);
    assert!(
        json.contains("\"candidates\": [],\n  \"open\": []"),
        "{json}"
    );
    // The third method, which only `TSquare` has.
    let kind = Kind { more: 1, ..kind };
    let made = shapes(kind, |_| vec![TABLE, Site(&[0xff, 0x52, 8]), RET]);
    let text = made.text(false);
    let line = "    candidates of that class at offset 0x8: 1 address, 1 class, and the call may \
        reach any of them or none; 1 table has no such slot\n";
    assert!(text.contains(line), "{text}");
    let json = made.text(true);
    assert!(json.contains("\"evidence\": \"candidate\""), "{json}");
    assert!(json.contains("]],\n  \"open\": []"), "{json}");
}

/// The class of a reference that the code loads supposes nothing of its own.
#[test]
fn a_reference_of_a_class_is_known() {
    let made = shapes(Kind::default(), |cells| {
        // mov eax, [cell]; call [eax+4]
        vec![Address(EAX_CELL, cells.square), Site(&[0xff, 0x50, 4]), RET]
    });
    let seen = made.answer(&VcallOptions::default());
    assert_eq!((seen.level, seen.form), ("conditional", "class-reference"));
    assert!(seen.assumed.is_empty() && seen.missing.is_empty());
    assert_eq!(seen.rows, [made.row(1)]);
    let text = made.text(false);
    assert!(text.contains("    class: TSquare, exactly\n"), "{text}");
    assert!(text.contains(", the reference of a class\n"), "{text}");
    assert!(text.contains(": 1 address, 1 class\n"), "{text}");
    assert!(made.text(true).contains("\"open\": []"));
}

/// The object may be of the declared class or of any below it, so a slot of
/// each one has to follow the image. Another slot changes nothing, and neither
/// does the table of a class that is not one of them.
#[test]
fn the_slots_of_a_declared_class_and_of_those_below_need_a_relocation() {
    for (at, slot, moves) in [(0, 4, true), (1, 4, true), (0, 0, false), (2, 4, false)] {
        let mut made = shapes(Kind::default(), by_self);
        let before = made.answer(&VcallOptions::default());
        assert_eq!((before.level, before.missing.len()), ("conditional", 0));
        let vmt = [&made.shape, &made.square, &made.other][at].vmt;
        made.package.leave_unrelocated(vmt + slot);
        let after = made.answer(&VcallOptions::default());
        assert_eq!(after.rows, before.rows, "{at} {slot}");
        if moves {
            assert_eq!(after.level, "candidate", "{at} {slot}");
            assert_eq!(after.missing, ["slot-relocation"], "{at} {slot}");
        } else {
            assert_eq!(after, before, "{at} {slot}");
        }
        // An image without a table of relocations does not say which slot moves,
        // whatever its headers say.
        for unmarked in [false, true] {
            let mut fixed = shapes(Kind::default(), by_self);
            (fixed.package.fixed, fixed.package.unmarked) = (true, unmarked);
            let before = fixed.answer(&VcallOptions::default());
            assert_eq!((before.level, before.missing.len()), ("conditional", 0));
            fixed.package.leave_unrelocated(vmt + slot);
            assert_eq!(fixed.answer(&VcallOptions::default()), before);
        }
    }
}

/// A class that is known exactly gives one target, which is right in a moved
/// image only when the slot follows it, wherever the class was read from.
#[test]
fn the_slot_of_an_exact_class_needs_a_relocation() {
    type Code = fn(&Cells) -> Vec<super::Code<'static>>;
    let reference: Code = |cells| {
        // mov eax, [cell]; call [eax+4]
        vec![Address(EAX_CELL, cells.other), Site(&[0xff, 0x50, 4]), RET]
    };
    let constructor: Code = |cells| {
        // mov dl, 1; mov eax, [cell]; call create
        let class = Address(EAX_CELL, cells.other);
        let create = Call(cells.create);
        vec![Bytes(&[0xb2, 1]), class, create, TABLE, BY_EDX, RET]
    };
    for code in [reference, constructor] {
        let mut made = shapes(Kind::default(), code);
        let before = made.answer(&VcallOptions::default());
        assert_eq!((before.level, before.missing.len()), ("conditional", 0));
        assert!(made.text(false).contains(": TOther, exactly\n"));
        made.package.leave_unrelocated(made.other.vmt);
        assert_eq!(made.answer(&VcallOptions::default()), before);
        made.package.leave_unrelocated(made.other.vmt + 4);
        let after = made.answer(&VcallOptions::default());
        assert_eq!(after.level, "candidate");
        assert_eq!(after.missing, ["slot-relocation"]);
        assert_eq!(after.rows, before.rows);
        assert_eq!(after.assumed, before.assumed);
        // Without a table the headers have to say that the image stays.
        let mut fixed = shapes(Kind::default(), code);
        fixed.package.fixed = true;
        let before = fixed.answer(&VcallOptions::default());
        fixed.package.leave_unrelocated(fixed.other.vmt + 4);
        assert_eq!(fixed.answer(&VcallOptions::default()), before);
        fixed.package.unmarked = true;
        let after = fixed.answer(&VcallOptions::default());
        assert_eq!((before.level, after.level), ("conditional", "candidate"));
        assert_eq!(
            (before.missing.len(), &after.missing[..]),
            (0, &["slot-relocation"][..])
        );
    }
}

/// A constructor that was read makes an object when it is one of the compiler and no return shows
/// something else. Any other one may only give back the object that it received to keep.
#[test]
fn a_constructor_that_was_read_has_to_give_back_its_object() {
    const RECEIVED: &str = ", a constructor that gives back what it received in eax\n";
    const UNSHOWN: &str =
        ", a constructor whose body does not show that it gives back its object\n";
    const MADE: &str = ", a constructor\n";
    /// The level and what is said, for a new object and for one that is kept.
    type Expected = [(&'static str, &'static str); 2];
    const YES: Expected = [("conditional", MADE); 2];
    const NO: Expected = [("candidate", UNSHOWN); 2];
    let whole = |create| Kind {
        create: Some(create),
        ..Kind::default()
    };
    let inside = |inner| Kind {
        inner,
        ..Kind::default()
    };
    let cases: [(Kind, Expected); 13] = [
        (
            whole(&[0xc3]),
            [("candidate", RECEIVED), ("conditional", MADE)],
        ),
        // mov eax, 5; ret, where an object may be
        (whole(&[0xb8, 5, 0, 0, 0, 0xc3]), NO),
        // test edx, edx; je over mov eax, 5; ret
        (whole(&[0x85, 0xd2, 0x74, 5, 0xb8, 5, 0, 0, 0, 0xc3]), NO),
        // mov eax, [eax]; ret
        (whole(&[0x8b, 0x00, 0xc3]), NO),
        // mov eax, edx; ret
        (whole(&[0x8b, 0xc2, 0xc3]), NO),
        // The object is in ESI.
        (inside(&[]), YES),
        (inside(&[UNKNOWN_CALL]), YES),
        // push esi; the call, which may change it there; pop esi
        (inside(&[Bytes(&[0x56]), UNKNOWN_CALL, Bytes(&[0x5e])]), YES),
        // mov dword [esi+8], 1
        (inside(&[Bytes(&[0xc7, 0x46, 8, 1, 0, 0, 0])]), YES),
        // mov esi, 5
        (inside(&[Bytes(&[0xbe, 5, 0, 0, 0])]), NO),
        // the call; mov esi, eax
        (inside(&[UNKNOWN_CALL, Bytes(&[0x8b, 0xf0])]), NO),
        // What the dataflow does not follow to the return is not told from the object, which is
        // mov esi, [esi+8], and test ecx, ecx; je over mov esi, 5
        (inside(&[Bytes(&[0x8b, 0x76, 8])]), YES),
        (
            inside(&[Bytes(&[0x85, 0xc9, 0x74, 5, 0xbe, 5, 0, 0, 0])]),
            YES,
        ),
    ];
    for &(kind, expected) in &cases {
        // mov dl, 1; mov eax, [cell]
        let new = shapes(kind, |cells| {
            let class = Address(EAX_CELL, cells.other);
            vec![
                Bytes(&[0xb2, 1]),
                class,
                Call(cells.create),
                TABLE,
                BY_EDX,
                RET,
            ]
        });
        // xor edx, edx, with the object that the method received
        let kept = shapes(kind, |cells| {
            vec![Bytes(&[0x33, 0xd2]), Call(cells.create), TABLE, BY_EDX, RET]
        });
        for (made, (level, said)) in [new, kept].iter().zip(expected) {
            let text = made.text(false);
            assert_eq!(made.answer(&VcallOptions::default()).level, level, "{text}");
            assert_eq!(text.matches(said).count(), 1, "{said} in {text}");
        }
    }
    // mov dl, 1; mov eax, [cell], or xor edx, edx with the object that the method received
    const CLASS: &str = ", a constructor that gives back a class\n";
    for gives in 0..3 {
        let kind = Kind {
            gives: Some(gives),
            ..Kind::default()
        };
        for new in [true, false] {
            let made = shapes(kind, |cells| {
                let given = match new {
                    true => vec![Bytes(&[0xb2, 1]), Address(EAX_CELL, cells.other)],
                    false => vec![Bytes(&[0x33, 0xd2])],
                };
                [&given[..], &[Call(cells.create), TABLE, BY_EDX, RET]].concat()
            });
            let text = made.text(false);
            let level = made.answer(&VcallOptions::default()).level;
            assert_eq!(level, "candidate", "{text}");
            assert_eq!(text.matches(CLASS).count(), 1, "{text}");
        }
    }
    // the class that the object that the method received has in its field, so not an exact one
    let kind = cases[0].0;
    // mov eax, [eax]; mov dl, 1
    let own = Bytes(&[0x8b, 0x00, 0xb2, 1]);
    let made = shapes(kind, |cells| {
        vec![own, Call(cells.create), TABLE, BY_EDX, RET]
    });
    let text = made.text(false);
    let level = made.answer(&VcallOptions::default()).level;
    assert_eq!(
        (level, text.matches(RECEIVED).count()),
        ("candidate", 1),
        "{text}"
    );
}

/// What a cast gives does not depend on whether a call inside it was asked about before.
#[test]
fn a_cast_that_was_asked_about_is_read_as_one() {
    // push ebx; mov ebx, eax; the call [ebx+4]; mov eax, ebx; pop ebx; ret
    const INSIDE: u32 = 3;
    let kind = Kind {
        cast: Some(|package| {
            package.put(&[0x53, 0x8b, 0xd8, 0xff, 0x53, 4, 0x8b, 0xc3, 0x5b, 0xc3])
        }),
        ..Kind::default()
    };
    let cast = std::cell::Cell::new(0);
    let made = shapes(kind, |cells| {
        cast.set(cells.cast);
        // mov edx, [cell]
        let class = [Bytes(&[0x8b]), Address(0x15, cells.shape)];
        [&class[..], &[Call(cells.cast), TABLE, BY_EDX, RET]].concat()
    });
    let file = made.package.build();
    let alone = written(&file, &[made.site], false);
    assert!(alone.contains("object-type"), "{alone}");
    let after = written(&file, &[cast.get() + INSIDE, made.site], false);
    assert!(after.ends_with(&alone), "{alone}{after}");
}

/// The cast of `as` that was read has to have a way to the error, and to give back the object that it
/// received on every other one.
#[test]
fn a_cast_that_was_read_has_to_ask_about_its_object() {
    /// Adds a cast that is `first`, a call, `asks`, a jump to another routine when it `jumps`, and
    /// `last`.
    fn cast(package: &mut Package, asks: &[u8], jumps: bool, last: &[u8]) -> u32 {
        let other = package.method();
        // push ebx; mov ebx, eax
        let first = [Bytes(&[0x53, 0x8b, 0xd8]), Call(other), Bytes(asks)];
        let jump = [Jump(other)];
        let jump = if jumps { &jump[..] } else { &[] };
        put(package, &[&first[..], jump, &[Bytes(last)]].concat()).0
    }
    // test al, al; jne over the jump
    const ASKS: [u8; 4] = [0x84, 0xc0, 0x75, 5];
    type Adds = fn(&mut Package) -> u32;
    let cases: [(&str, Adds, &str); 9] = [
        ("one that asks a routine", as_cast, "conditional"),
        (
            "one that looks at the classes itself",
            |package| {
                let error = package.method();
                // test eax, eax; je to the ret; mov ecx, eax; mov ecx, [ecx]; cmp ecx, edx; je to
                // the ret; mov ecx, [ecx-24h]; test ecx, ecx; jne to the load; mov al, 0Ah
                let looks = [
                    0x85, 0xc0, 0x74, 0x16, 0x89, 0xc1, 0x8b, 0x09, 0x39, 0xd1, 0x74, 0x0e, 0x8b,
                    0x49, 0xdc, 0x85, 0xc9, 0x75, 0xf3, 0xb0, 0x0a,
                ];
                put(package, &[Bytes(&looks), Jump(error), RET]).0
            },
            "conditional",
        ),
        (
            "that does something else first",
            // mov ecx, [ebx+8]
            |package| {
                cast(
                    package,
                    &ASKS,
                    true,
                    &[0x8b, 0x4b, 8, 0x8b, 0xc3, 0x5b, 0xc3],
                )
            },
            "conditional",
        ),
        ("that only returns", |package| package.method(), "candidate"),
        (
            "that does nothing of the answer",
            |package| cast(package, &[], false, &[0x8b, 0xc3, 0x5b, 0xc3]),
            "candidate",
        ),
        (
            "that asks nothing",
            // test eax, eax; je over the nop; nop; ret
            |package| package.put(&[0x85, 0xc0, 0x74, 1, 0x90, 0xc3]),
            "candidate",
        ),
        (
            "that gives a field",
            // mov eax, [ebx+8]
            |package| cast(package, &ASKS, true, &[0x8b, 0x43, 8, 0x5b, 0xc3]),
            "candidate",
        ),
        (
            "that gives what the other routine gave",
            |package| cast(package, &ASKS, true, &[0x5b, 0xc3]),
            "candidate",
        ),
        (
            "that gives it on one way",
            // test ecx, ecx; je over mov ebx, 5
            |package| {
                let last = [
                    0x85, 0xc9, 0x74, 5, 0xbb, 5, 0, 0, 0, 0x8b, 0xc3, 0x5b, 0xc3,
                ];
                cast(package, &ASKS, true, &last)
            },
            "candidate",
        ),
    ];
    for (name, cast, level) in cases {
        let kind = Kind {
            cast: Some(cast),
            ..Kind::default()
        };
        let made = shapes(kind, |cells| cast_to(cells.square, cells.cast).to_vec());
        let seen = made.answer(&VcallOptions::default());
        assert_eq!(seen.level, level, "{name}");
    }
}

/// The relocations are those of the image with the class, which each quota may
/// refuse.
#[test]
fn the_slot_of_a_class_of_another_module_follows_that_one() {
    for (left, level) in [(false, "conditional"), (true, "candidate")] {
        let mut far = Package::new("far.bpl");
        let methods = [(); 2].map(|()| far.method());
        let class = far.class(Class {
            name: b"TFar",
            methods: &methods,
            ..Class::default()
        });
        far.export("@Far@TFar@", class.vmt);
        if left {
            far.leave_unrelocated(class.vmt + 4);
        }
        let mut app = App::new();
        // So that the same address has no relocation in the first image.
        app.package.leave_unrelocated(class.vmt + 4);
        let cell = app.package.import("far.bpl", "@Far@TFar@");
        let load = Address(EAX_CELL, cell);
        let (_, first) = app.function(&[load, Site(&[0xff, 0x50, 4]), RET]);
        let (_, second) = app.function(&[load, Site(&[0xff, 0x50, 4]), RET]);
        let files = [app.package.build(), far.build()];
        let run = ask(
            &files.each_ref().map(|file| &file[..]),
            &[first, second],
            &VcallOptions::default(),
        );
        for seen in run.answers {
            let seen = seen.unwrap();
            assert_eq!(seen.level, level);
            assert_eq!(seen.missing.is_empty(), !left);
            assert_eq!(seen.rows.len(), 1);
        }
    }
}

/// The relocations of another module are read once for all the calls, and each
/// one pays for its search. A quota that ends in the reading leaves the call
/// without an answer, and never with a candidate.
#[test]
fn the_relocations_of_another_module_are_read_once() {
    let _rest = crate::vcall::entered::Skipped::new();
    const ENTRIES: u64 = 20_000;
    let files = |entries| {
        let mut far = Package::new("far.bpl");
        let methods = [(); 2].map(|()| far.method());
        let class = far.class(Class {
            name: b"TFar",
            methods: &methods,
            ..Class::default()
        });
        far.export("@Far@TFar@", class.vmt);
        far.align();
        for _ in 0..entries {
            far.pointer(methods[0]);
        }
        let mut app = App::new();
        let cell = app.package.import("far.bpl", "@Far@TFar@");
        let code = [Address(EAX_CELL, cell), Site(&[0xff, 0x50, 4]), RET];
        let sites = [(); 3].map(|()| app.function(&code).1);
        ([app.package.build(), far.build()], sites)
    };
    let free = Budget::default().limits();
    // The work and the memory of each number of calls.
    let used = |entries| {
        let (files, sites) = files(entries);
        let files = files.each_ref().map(|file| &file[..]);
        [0, 1, 2, 3].map(|count| {
            let (_, work, memory) = spent(&files, &sites[..count], false, free);
            (work, memory)
        })
    };
    let [none, one, two, three] = used(ENTRIES);
    assert!(one.0 > none.0 + ENTRIES && one.1 > none.1 + 4 * ENTRIES);
    assert!(three.0 < one.0 + ENTRIES);
    let [.., few_two, few_three] = used(0);
    assert_eq!(three.0 - two.0, few_three.0 - few_two.0);
    let (files, sites) = files(ENTRIES);
    let files = files.each_ref().map(|file| &file[..]);
    let level = |limits| {
        let (out, ..) = spent(&files, &sites[..1], true, limits);
        let out = String::from_utf8(out).unwrap();
        let level = out.split("\"evidence\": \"").nth(1).unwrap();
        level.split('"').next().unwrap().to_owned()
    };
    assert_eq!(level(free), "conditional");
    // Most of these end in the relocations of the other module.
    for part in 1..100 {
        let work = one.0 - part * ENTRIES / 100;
        assert_eq!(level(crate::Limits { work, ..free }), "incomplete");
        let memory_bytes = one.1 - part * 4 * ENTRIES / 100;
        let limits = crate::Limits {
            memory_bytes,
            ..free
        };
        assert_eq!(level(limits), "incomplete");
    }
}

/// What is not known to be an instance method gives the list of the class, and
/// says that it is only a candidate.
#[test]
fn a_type_that_may_be_wrong_gives_candidates_of_its_class() {
    let kind = Kind {
        modern: true,
        ..Kind::default()
    };
    let made = shapes(kind, by_self);
    let seen = made.answer(&VcallOptions::default());
    assert_eq!(seen.level, "candidate");
    assert_eq!(seen.missing, ["instance-method"]);
    assert_eq!(seen.assumed, ["declared-types"]);
    assert_eq!(seen.rows, [made.row(0), made.row(1)]);
    let text = made.text(false);
    for line in [
        "; assumes declared-types, known-addresses; missing instance-method\n",
        "    object: maybe TShape or a class below it\n",
        "    candidates of that class at offset 0x4: 2 addresses, 2 classes, and the call may \
         reach any of them or none; more may exist (exported; not given rtl.bpl)\n",
    ] {
        assert!(text.contains(line), "{line} in {text}");
    }
    let json = made.text(true);
    assert!(
        json.contains("\"targets\": [],\n  \"candidates\": [\n"),
        "{json}"
    );
    assert!(json.contains("\"open\": [\"exported\"]"), "{json}");
}

/// A class that ends before the slot may be that of the object, and then the
/// call goes to none of the others. So may one whose end is not known, and
/// what follows its table is then no method.
#[test]
fn a_class_without_the_slot_leaves_only_candidates() {
    let lacking = |more, slot| {
        let kind = Kind {
            more,
            ..Kind::default()
        };
        let made = shapes(kind, |_| vec![TABLE, Site(&[0xff, 0x52, 4]), RET]);
        let at = (made.site - BASE) as usize;
        let (seen, _) = made.with(|_, file| file[at + 2] = slot);
        (seen.level, seen.missing, seen.rows.len())
    };
    assert_eq!(lacking(1, 4), ("conditional", vec![], 2));
    assert_eq!(lacking(1, 8), ("candidate", vec!["slot"], 1));
    assert_eq!(lacking(-1, 4), ("candidate", vec!["table-end"], 1));
    // No class has it, so nothing is listed.
    assert_eq!(lacking(1, 0x40), ("unknown", vec!["slot"], 0));
}

/// Each supposition of a type can be refused. The answer is then the one
/// without a type, and says what it lacks.
#[test]
fn a_refused_supposition_takes_the_whole_type_away() {
    let field = shapes(Kind::default(), |_| {
        // mov eax, [eax+8]; mov edx, [eax]
        vec![EAX_OF, TABLE, BY_EDX, RET]
    });
    let made = shapes(Kind::default(), |cells| {
        // mov dl, 1; mov eax, [cell]; call create
        vec![
            Bytes(&[0xb2, 1]),
            Address(EAX_CELL, cells.other),
            Call(cells.create),
            TABLE,
            BY_EDX,
            RET,
        ]
    });
    let passed = shapes(Kind::default(), |_| {
        // push ebx; mov ebx, eax; call [ecx]; mov edx, [ebx]; pop ebx
        vec![
            Bytes(&[0x53, 0x8b, 0xd8]),
            UNKNOWN_CALL,
            Bytes(&[0x8b, 0x13]),
            BY_EDX,
            Bytes(&[0x5b]),
            RET,
        ]
    });
    let cases = [
        (&field, vec!["declared-types", "published-field"]),
        (
            &made,
            vec!["returns", "declared-types", "plain-new-instance"],
        ),
        (&passed, vec!["returns", "abi-assumed", "declared-types"]),
    ];
    for (made, names) in cases {
        let whole = made.answer(&VcallOptions::default());
        assert_eq!(whole.level, "conditional");
        let rest = names.iter().filter(|&&name| name != "returns");
        assert!(rest.eq(&whole.assumed), "{:?}", whole.assumed);
        assert_eq!(whole.reach, names.contains(&"returns"));
        for name in names {
            let seen = made.answer(&refusing(&[name]));
            assert_eq!(seen.rows.len(), if name == "returns" { 0 } else { 3 });
            assert!(seen.missing.contains(&name), "{name} in {:?}", seen.missing);
            if name != "returns" {
                assert_eq!((seen.level, seen.form), ("candidate", "object"));
                assert_eq!(seen.missing, [name, "object-type"]);
            }
        }
    }
    assert_eq!(field.answer(&VcallOptions::default()).rows, [field.row(2)]);
}

/// The call can be reached without one that may not return, but one of the
/// ways that give the object passes by it.
#[test]
fn the_type_has_the_reach_of_what_gave_it() {
    let made = shapes(Kind::default(), |cells| {
        vec![
            // push ebp; mov ebp, esp; push eax; test ecx, ecx; je over
            Bytes(&[0x55, 0x8b, 0xec, 0x50, 0x85, 0xc9, 0x74, 8]),
            Call(cells.cast),
            // mov eax, [ebp-4]
            Bytes(&[0x8b, 0x45, 0xfc]),
            TABLE,
            BY_EDX,
            // mov esp, ebp; pop ebp
            Bytes(&[0x8b, 0xe5, 0x5d]),
            RET,
        ]
    });
    let seen = made.answer(&VcallOptions::default());
    assert_eq!((seen.level, seen.reach), ("conditional", true));
    let seen = made.answer(&refusing(&["returns"]));
    assert_eq!((seen.level, seen.reach), ("candidate", false));
    assert_eq!(seen.missing, ["returns", "object-type"]);
}

/// Each place that says of what class the object is has a line, from the one
/// nearest to the call.
#[test]
fn a_type_says_where_it_comes_from() {
    let lines = |made: Shapes| {
        let text = made.text(false);
        let from = text.find("    object: ").unwrap();
        let to = text.find("    targets ").unwrap();
        let lines = text[from..to].lines().map(|line| {
            let mut parts = line.trim().split("0x");
            let first = parts.next().unwrap_or_default().to_owned();
            parts.fold(first, |text, part| {
                text + "AT" + part.trim_start_matches(|c: char| c.is_ascii_hexdigit())
            })
        });
        lines.collect::<Vec<_>>()
    };
    let field = shapes(Kind::default(), |_| vec![EAX_OF, TABLE, BY_EDX, RET]);
    assert_eq!(
        lines(field),
        [
            "object: TOther or a class below it".to_owned(),
            "edx is loaded from [eax] at AT".to_owned(),
            "eax is set at AT by mov eax, dword ptr [eax + 8], a published field".to_owned(),
            format!("eax is the eax that the function received, by the name {NAME}"),
        ]
    );
    let create = shapes(Kind::default(), |cells| {
        vec![
            Bytes(&[0xb2, 1]),
            Address(EAX_CELL, cells.other),
            Call(cells.create),
            TABLE,
            BY_EDX,
            RET,
        ]
    });
    assert_eq!(
        lines(create)[2..],
        [
            "eax is the result of call AT @App@TOther@$bctr$qqrv at AT, a constructor",
            "eax is set at AT by mov eax, dword ptr [AT], the reference of a class",
        ]
    );
    let cast = shapes(Kind::default(), |cells| {
        // mov edx, [cell]; call cast
        vec![
            Bytes(&[0x8b]),
            Address(0x15, cells.square),
            Call(cells.cast),
            TABLE,
            BY_EDX,
            RET,
        ]
    });
    assert_eq!(
        lines(cast)[2..],
        [
            "eax is the result of call AT @System@@AsClass$qqrv at AT, the cast of as",
            "edx is set at AT by mov edx, dword ptr [AT], the reference of a class",
        ]
    );
}

/// After as many places as a type has alternatives, the answer only says that
/// there are others.
#[test]
fn a_type_names_only_some_of_the_places_it_comes_from() {
    let kept = |times| {
        let made = shapes(Kind::default(), |cells| {
            // The constructor keeps the object. Each call is xor edx, edx; call create
            let calls = (0..times).flat_map(|_| [Bytes(&[0x33, 0xd2]), Call(cells.create)]);
            calls.chain([TABLE, BY_EDX, RET]).collect()
        });
        let text = made.text(false);
        let others = text.contains("      the type comes from other places too\n");
        (text.matches(", a constructor\n").count(), others)
    };
    // The object that the function received is a place too.
    assert_eq!(kept(3), (3, false));
    assert_eq!(kept(4), (4, true));
    assert_eq!(kept(6), (4, true));
}

/// No call goes through `nil`, unless the offset leads to memory in use. Then
/// the class of the other way is not enough.
#[test]
fn a_way_that_gives_nil_has_no_table() {
    let made = |offset| {
        shapes(Kind::default(), |cells| {
            // test ecx, ecx; mov eax, [cell]; je over xor eax, eax; the call
            vec![
                Bytes(&[0x85, 0xc9]),
                Address(EAX_CELL, cells.square),
                Bytes(&[0x74, 2, 0x33, 0xc0]),
                Site(&[0xff, 0x90, 4, 0, 0, 0]),
                RET,
            ]
        })
        .with(|made, file| {
            let at = (made.site - BASE) as usize;
            file[at + 2..at + 6].copy_from_slice(&u32::to_le_bytes(offset));
        })
    };
    let (seen, text) = made(4);
    assert_eq!((seen.level, seen.rows.len()), ("conditional", 1));
    assert!(
        text.contains("    nil, so no call comes from here\n"),
        "{text}"
    );
    let (seen, text) = made(0x1_0000);
    assert_eq!((seen.level, seen.form), ("candidate", "class-reference"));
    assert!(seen.missing.contains(&"class-value"), "{:?}", seen.missing);
    assert!(!text.contains("nil, so"), "{text}");
}

/// `test ecx, ecx; je over; mov eax, [eax+8]; over: mov edx, [eax]`.
const EITHER: [Code<'static>; 3] = [Bytes(&[0x85, 0xc9, 0x74, 3]), EAX_OF, TABLE];

/// An object that can be of two classes reads the tables of both.
#[test]
fn every_class_of_the_object_is_listed() {
    let made = shapes(Kind::default(), |_| [&EITHER[..], &[BY_EDX, RET]].concat());
    let seen = made.answer(&VcallOptions::default());
    assert_eq!(seen.level, "conditional");
    let mut rows = [made.row(0), made.row(1), made.row(2)];
    rows.sort_unstable();
    let mut listed = seen.rows.clone();
    listed.sort_unstable();
    assert_eq!(listed, rows);
    let text = made.text(false);
    let from = text.find("    object: ").unwrap();
    assert!(
        text[from..].starts_with(
            "    object: TShape or a class below it\n    object: TOther or a class below it\n      \
             edx is loaded"
        ),
        "{text}"
    );
    let json = made.text(true);
    let steps = json.lines().find(|line| line.starts_with("  \"steps\""));
    assert_eq!(steps.unwrap().matches(" is loaded from ").count(), 1);
    assert!(
        json.contains("\"kind\": \"class\",\n  \"type\": null"),
        "{json}"
    );
}

/// `mov edx, [class]; call cast; mov edx, [eax]; call [edx+4]`.
pub(super) fn cast_to(class: u32, cast: u32) -> [Code<'static>; 6] {
    [
        Bytes(&[0x8b]),
        Address(0x15, class),
        Call(cast),
        TABLE,
        BY_EDX,
        RET,
    ]
}

/// A class below the two of the object is listed once, unless the caller
/// refused the line that put it below one of them.
#[test]
fn a_table_of_two_alternatives_is_listed_once() {
    let mut mid = Package::new("mid.bpl");
    let methods = [(); 2].map(|()| mid.method());
    let parent = mid.import("app.bpl", "@App@TTop@");
    let class = mid.class(Class {
        name: b"TMid",
        parent,
        methods: &methods,
        ..Class::default()
    });
    mid.class(Class {
        name: b"TObject",
        ..Class::default()
    });
    mid.export("@Mid@TMid@", class.vmt);
    let mut app = App::new();
    let cast = as_cast(&mut app.package);
    app.package.export("@System@@AsClass$qqrv", cast);
    app.package.export("@App@TTop@", app.leaf.vmt);
    let parent = app.package.import("mid.bpl", "@Mid@TMid@");
    let low = app.package.class(Class {
        name: b"TLow",
        parent,
        methods: &app.methods[..2],
        ..Class::default()
    });
    app.package.class(Class {
        name: b"TObject",
        ..Class::default()
    });
    let site = app.either([app.leaf.cell, low.cell], cast);
    let mut budget = Budget::default();
    let files = [app.package.build(), mid.build()];
    let images = files
        .each_ref()
        .map(|file| PeView::parse(file, &mut budget).unwrap());
    let mut text = |options: &VcallOptions| {
        let mut out = Vec::new();
        let sites = [Va(site.into())];
        run_vcall(&mut out, &images.each_ref(), &sites, options, &mut budget).unwrap();
        String::from_utf8(out).unwrap()
    };
    let all = text(&VcallOptions::default());
    assert!(
        all.contains("    object: TLeaf or a class below it\n"),
        "{all}"
    );
    assert!(
        all.contains("    object: TLow or a class below it\n"),
        "{all}"
    );
    assert!(all.contains(", 3 classes"), "{all}");
    let json = text(&VcallOptions {
        json: true,
        ..VcallOptions::default()
    });
    assert_eq!(json.matches("\"app.bpl\", \"TLow\"").count(), 1, "{json}");
    let own = text(&refusing(&["given-modules"]));
    assert!(own.contains(", 2 classes"), "{own}");
    assert!(own.contains(" TLow at "), "{own}");
}

/// A class is in the text and in the JSON once when it is exactly that of one way
/// to the object and may be that of another. Two that are not one below the other
/// are both there.
#[test]
fn only_a_class_of_two_alternatives_is_left_out() {
    // test ecx, ecx; je to the cast; mov dl, 1; mov eax, [cell]; call create;
    // mov edx, [eax]; jmp to the call; mov edx, [cell]; call cast; mov edx, [eax]
    let made = shapes(Kind::default(), |cells| {
        vec![
            Bytes(&[0x85, 0xc9, 0x74, 16, 0xb2, 1]),
            Address(EAX_CELL, cells.other),
            Call(cells.create),
            TABLE,
            Bytes(&[0xeb, 13, 0x8b]),
            Address(0x15, cells.other),
            Call(cells.cast),
            TABLE,
            BY_EDX,
            RET,
        ]
    });
    let mut app = App::new();
    let cast = as_cast(&mut app.package);
    app.package.export("@System@@AsClass$qqrv", cast);
    let sides = ["TLeft", "TRight"].map(|name| {
        let class = app.package.class(Class {
            name: name.as_bytes(),
            parent: app.base.cell,
            methods: &app.methods[..2],
            ..Class::default()
        });
        class.cell
    });
    app.package.class(Class {
        name: b"TObject",
        ..Class::default()
    });
    let site = app.either(sides, cast);
    for (file, site, count, classes) in [
        (
            made.package.build(),
            made.site,
            ": 1 address, 1 class\n",
            &["TOther"][..],
        ),
        (
            app.package.build(),
            site,
            ", 2 classes",
            &["TLeft", "TRight"],
        ),
    ] {
        let text = written(&file, &[site], false);
        assert!(text.contains(count), "{text}");
        let json = written(&file, &[site], true);
        for class in classes {
            let row = format!("\"app.bpl\", \"{class}\"");
            assert_eq!(json.matches(&row).count(), 1, "{class} in {json}");
        }
    }
}

/// What goes before `cast_to` of the second class, to get there with either:
/// `test ecx, ecx; mov edx, [one]; je over mov edx, [other]`.
fn either_of([one, _]: [u32; 2]) -> [Code<'static>; 3] {
    [
        Bytes(&[0x85, 0xc9, 0x8b]),
        Address(0x15, one),
        Bytes(&[0x74, 6]),
    ]
}

impl App {
    /// A call through an object that `cast` gives, of one of two classes.
    fn either(&mut self, classes: [u32; 2], cast: u32) -> u32 {
        let code = [&either_of(classes)[..], &cast_to(classes[1], cast)].concat();
        self.function(&code).1
    }
}

/// The class of an object rests on the frame of the class constructor that uses it, besides what
/// says the class. Refusing one of the two leaves what the other one gives.
#[test]
fn a_type_inside_a_constructor_assumes_its_frame_too() {
    let mut app = App::new();
    let cast = as_cast(&mut app.package);
    app.package.export("@System@@AsClass$qqrv", cast);
    let code = cast_to(app.leaf.cell, cast);
    let (start, site) = constructor(&mut app, &code[..5]);
    let any = both(&app);
    let file = app.package.build();
    let seen = one(&[&file], site, &VcallOptions::default());
    assert_eq!((seen.level, seen.form), ("conditional", "object"));
    assert_eq!(seen.assumed, ["declared-types", "constructor-frame"]);
    assert_eq!(seen.function, Some(Va(start.into())));
    assert_eq!(seen.rows, [app.row(2, app.leaf)]);
    let untyped = one(&[&file], site, &refusing(&["declared-types"]));
    assert_eq!((untyped.level, &untyped.rows), ("candidate", &any));
    assert_eq!(untyped.assumed, ["constructor-frame"]);
    assert_eq!(untyped.missing, ["declared-types", "object-type"]);
    let refused = one(&[&file], site, &refusing(&["constructor-frame"]));
    assert_eq!((refused.level, refused.form), ("unknown", "unknown"));
    assert_eq!(refused.missing, ["exact-flow"]);
    assert!(refused.assumed.is_empty() && refused.rows.is_empty());
}

/// The class of the row has a line through a module that was given.
#[test]
fn a_class_below_in_another_module_supposes_that_it_is_the_one_loaded() {
    let module = |file: &str, class: &str, parent: (&str, &str)| {
        let mut package = Package::new(file);
        let methods = [(); 2].map(|()| package.method());
        let parent = package.import(parent.0, parent.1);
        let name = format!("@Unit@{class}@");
        let made = package.class(Class {
            name: class.as_bytes(),
            parent,
            methods: &methods,
            ..Class::default()
        });
        package.class(Class {
            name: b"TObject",
            ..Class::default()
        });
        package.export(&name, made.vmt);
        package.build()
    };
    let mut app = App::new();
    let cast = as_cast(&mut app.package);
    app.package.export("@System@@AsClass$qqrv", cast);
    app.package.export("@App@TObject@", app.base.vmt);
    let far = app.package.import("far.bpl", "@Far@TFar@");
    let (_, own) = app.function(&cast_to(app.base.cell, cast));
    let (_, outside) = app.function(&cast_to(far, cast));
    let app = app.package.build();
    let of_app = module("own.bpl", "TOwn", ("app.bpl", "@App@TObject@"));
    let of_far = module("mid.bpl", "TMid", ("far.bpl", "@Far@TFar@"));
    let of_mid = module("low.bpl", "TLow", ("mid.bpl", "@Unit@TMid@"));
    for (site, files, rows) in [
        (own, [&app[..], &of_app, &of_far], 3),
        (outside, [&app[..], &of_far, &of_mid], 2),
    ] {
        let seen = one(&files, site, &VcallOptions::default());
        assert_eq!((seen.level, seen.rows.len()), ("conditional", rows));
        assert!(seen.assumed.contains(&"given-modules"));
        // Only the row that needs the supposition goes.
        let seen = one(&files, site, &refusing(&["given-modules"]));
        assert_eq!(seen.rows.len(), rows - 1);
        assert!(!seen.assumed.contains(&"given-modules"));
        assert!(seen.missing.contains(&"given-modules"));
    }
}

/// Two ways to the object that say the same class read one list.
#[test]
fn a_class_by_two_ways_is_listed_once() {
    let mut app = App::new();
    let cast = as_cast(&mut app.package);
    app.package.export("@System@@AsClass$qqrv", cast);
    let far = app.package.import("far.bpl", "@Far@TFar@");
    app.package.class(Class {
        name: b"TBelow",
        parent: far,
        methods: &app.methods[..2],
        ..Class::default()
    });
    app.package.class(Class {
        name: b"TObject",
        ..Class::default()
    });
    // mov edx, [far]; call cast; mov edx, [eax]; test edx, edx; je to the call
    let load = [Bytes(&[0x8b]), Address(0x15, far), Call(cast), TABLE];
    let again = [Bytes(&[0x85, 0xd2, 0x74, 13])];
    let (_, site) = app.function(&[&load[..], &again, &load, &[BY_EDX, RET]].concat());
    let file = app.package.build();
    let seen = one(&[&file], site, &VcallOptions::default());
    assert_eq!((seen.level, seen.rows.len()), ("conditional", 1));
}

/// The text puts the rows of all the classes of a call in order together, which
/// takes the memory of all of them.
#[test]
fn the_rows_of_two_classes_are_put_in_order_together() {
    let _rest = crate::vcall::entered::Skipped::new();
    const CLASSES: usize = 1024;
    let mut app = App::new();
    let cast = as_cast(&mut app.package);
    app.package.export("@System@@AsClass$qqrv", cast);
    let tops = [(); 2].map(|()| {
        let mut class = |parent| {
            app.package.class(Class {
                name: b"TMany",
                parent,
                methods: &app.methods[..2],
                ..Class::default()
            })
        };
        let top = class(app.leaf.cell).cell;
        for _ in 1..CLASSES {
            class(top);
        }
        top
    });
    app.package.class(Class {
        name: b"TObject",
        ..Class::default()
    });
    let listed = app.either(tops, cast);
    let empty = {
        let mut code = cast_to(tops[1], cast);
        code[4] = Site(&[0xff, 0x52, 0x40]);
        app.function(&[&either_of(tops)[..], &code].concat()).1
    };
    let file = app.package.build();
    let memory = |site| spent(&[&file], &[site], false, Budget::default().limits()).2;
    // What grows by doubling is paid for at each size, from 4 on. The rows of
    // the two lists are kept together, and the targets of one at a time.
    let grown = |rows: usize| 2 * rows - 4;
    let rows = grown(2 * CLASSES) * size_of::<lists::Row<'_, '_>>();
    let targets = grown(CLASSES) * size_of::<crate::slots::SlotTarget>();
    let sorting = write::sorting_memory(2 * CLASSES);
    // The relocations of the image are read for the slots of the rows.
    let view = PeView::parse(&file, &mut Budget::default()).unwrap();
    let index = crate::cfg::RelocationIndex::reserve_bound(&view);
    let more = memory(listed) - memory(empty);
    assert!(
        more.abs_diff((rows + targets) as u64 + sorting + index) < 1024,
        "{more} for {rows}, {targets}, {sorting} and {index}"
    );
}

/// Only an object or what EAX hands over as a class reference gives a table
/// by its type.
#[test]
fn a_pointer_has_no_table_whatever_its_type() {
    // mov edx, [eax+8]; the call
    let object = shapes(Kind::default(), |_| {
        vec![Bytes(&[0x8b, 0x50, 8]), BY_EDX, RET]
    });
    // mov edx, [cell]; the call
    let class = shapes(Kind::default(), |cells| {
        vec![Bytes(&[0x8b]), Address(0x15, cells.square), BY_EDX, RET]
    });
    for made in [object, class] {
        let seen = made.answer(&VcallOptions::default());
        assert_eq!((seen.level, seen.form), ("unknown", "pointer"));
        assert_eq!((seen.missing, seen.rows.len()), (vec!["pointer-value"], 0));
    }
}

/// The class of a module that was not given is known only by its name. The
/// classes given that descend from it are the only ones listed.
#[test]
fn a_class_that_was_not_given_lists_those_below_it() {
    let mut app = App::new();
    let far = app.package.import("far.bpl", "@Far@TFar@");
    let below = app.package.class(Class {
        name: b"TBelow",
        parent: far,
        methods: &app.methods[1..],
        ..Class::default()
    });
    app.package.class(Class {
        name: b"TObject",
        ..Class::default()
    });
    let as_class = as_cast(&mut app.package);
    app.package.export("@System@@AsClass$qqrv", as_class);
    // mov edx, [far]; call as; mov edx, [eax]
    let (_, cast) = app.function(&[
        Bytes(&[0x8b]),
        Address(0x15, far),
        Call(as_class),
        TABLE,
        BY_EDX,
        RET,
    ]);
    // mov eax, [far]
    let (_, exact) = app.function(&[Address(EAX_CELL, far), Site(&[0xff, 0x50, 4]), RET]);
    let file = app.package.build();
    let options = VcallOptions::default();
    let seen = one(&[&file], cast, &options);
    assert_eq!(seen.level, "conditional");
    let row = (0, app.methods[2].into(), below.vmt.into());
    assert_eq!(seen.rows, [row]);
    let text = written(&file, &[cast], false);
    for line in [
        "    object: TFar of far.bpl or a class below it\n",
        "    targets at offset 0x4: 1 address, 1 class; more may exist (class-not-given; not \
         given far.bpl)\n      the table of TFar, of far.bpl, is not known from the files given, so neither is \
         what it has at the slot; give far.bpl with --with\n      0x",
    ] {
        assert!(text.contains(line), "{line} in {text}");
    }
    assert!(written(&file, &[cast], true).contains("\"type\": \"TFar\""));
    // No file has the table of the class itself.
    let seen = one(&[&file], exact, &options);
    assert_eq!((seen.level, seen.rows.len()), ("conditional", 0));
    assert!(seen.missing.is_empty());
    let text = written(&file, &[exact], false);
    assert!(
        text.contains("    class: TFar of far.bpl, exactly\n"),
        "{text}"
    );
    assert!(
        text.contains("targets at offset 0x4: 0 addresses, 0 classes; more may exist (class-not"),
        "{text}"
    );
    let line = "far.bpl)\n      the table of TFar, of far.bpl, is not known from the files given, so \
                neither is what it has at the slot; give far.bpl with --with\n";
    assert!(text.contains(line), "{text}");
    let json = written(&file, &[exact], true);
    for part in [
        "\"module\": \"far.bpl\"}]",
        "\"open\": [\"class-not-given\"]",
        "\"modules\": [\"far.bpl\"]",
    ] {
        assert!(json.contains(part), "{part} in {json}");
    }
}

/// What a class has at the slot is not known when its table is not. The list may
/// still have its method, which a class below inherits, and its module may have
/// been given, without the class or as two different files.
#[test]
fn a_class_without_a_table_may_have_its_method_listed() {
    let mut app = App::new();
    let far = app.package.import("far.bpl", "@Far@TFar@");
    let draw = app.package.import("far.bpl", "@Far@TFar@Draw$qqrv");
    // jmp [draw]
    let inherited = app.package.put(&[0xff, 0x25]);
    app.package.pointer(draw);
    app.package.class(Class {
        name: b"TBelow",
        parent: far,
        methods: &[app.methods[0], inherited],
        ..Class::default()
    });
    app.package.class(Class {
        name: b"TObject",
        ..Class::default()
    });
    let as_class = as_cast(&mut app.package);
    app.package.export("@System@@AsClass$qqrv", as_class);
    // mov edx, [far]; call as; mov edx, [eax]
    let (_, site) = app.function(&[
        Bytes(&[0x8b]),
        Address(0x15, far),
        Call(as_class),
        TABLE,
        BY_EDX,
        RET,
    ]);
    let file = app.package.build();
    // Another version of the module, which does not export the class and so is not used.
    let mut other = Package::new("far.bpl");
    let method = other.method();
    other.export("@Far@Other$qqrv", method);
    let other = other.build();
    let mut known = Package::new("far.bpl");
    let method = known.method();
    let class = known.class(Class {
        name: b"TFar",
        methods: &[method; 2],
        ..Class::default()
    });
    known.export("@Far@TFar@", class.vmt);
    known.export("@Far@TFar@Draw$qqrv", method);
    let known = known.build();
    // A byte that nothing reads, the checksum of the DOS header.
    let mut twin = known.clone();
    twin[0x12] ^= 1;
    let told = |files: &[&[u8]]| {
        let (text, ..) = spent(files, &[site], false, Budget::default().limits());
        String::from_utf8(text).unwrap()
    };
    assert!(!told(&[&file, &known]).contains("is not known from"));
    for files in [
        &[&file[..]][..],
        &[&file, &other],
        &[&file, &known, &twin],
        &[&file, &twin, &known],
    ] {
        let text = told(files);
        let end = match files.len() {
            1 | 2 => "; give far.bpl with --with",
            _ => "",
        };
        let line = format!(
            "      the table of TFar, of far.bpl, is not known from the files given, so neither is \
             what it has at the slot{end}\n"
        );
        for part in [
            &line[..],
            "far.bpl!@Far@TFar@Draw$qqrv, 1 class: TBelow at ",
        ] {
            assert!(text.contains(part), "{part} in {text}");
        }
    }
}

/// The text names the first class without the slot, the one of the object
/// before those below it, on whichever side of the table the slot is.
#[test]
fn the_first_class_without_the_slot_is_named() {
    // `TShape` has two methods and `TSquare` as many and `more`.
    for (more, offset, first) in [
        (1, 8, true),
        (1, 0x40, true),
        (1, 0x80, true),
        (1, 2, true),
        (1, 4, false),
    ] {
        let kind = Kind {
            more,
            ..Kind::default()
        };
        let made = shapes(kind, |_| vec![TABLE, Site(&[0xff, 0x52, 4]), RET]);
        let at = (made.site - BASE) as usize;
        let (_, text) = made.with(|_, file| file[at + 2] = offset);
        let line = format!(
            " no such slot\n      the table of TShape at 0x{:08x} (app.bpl) has no slot there\n",
            made.shape.vmt
        );
        assert_eq!(text.contains(&line), first, "{offset:#x} {text}");
        assert_eq!(text.matches("the table of").count(), usize::from(first));
    }
}

/// The lines that name a class once more, when its table is not known and when it
/// has no such slot, are paid for apart. The text has the name of each class
/// that may be that of the object twice and the JSON once.
#[test]
fn a_long_name_is_paid_for_each_time() {
    let mut app = App::new();
    let far = ["F", "G"].map(|letter| {
        let name = format!("@Far@T{}@", letter.repeat(3000));
        app.package.import("far.bpl", &name)
    });
    let short = app.package.class(Class {
        name: &[b'S'; 200],
        methods: &app.methods[..1],
        ..Class::default()
    });
    app.package.class(Class {
        name: b"TObject",
        ..Class::default()
    });
    // mov eax, [far]; test edx, edx; je over the next one; mov eax, [other]
    let (_, either) = app.function(&[
        Address(EAX_CELL, far[0]),
        Bytes(&[0x85, 0xd2, 0x74, 5]),
        Address(EAX_CELL, far[1]),
        Site(&[0xff, 0x50, 4]),
        RET,
    ]);
    let one = [Address(EAX_CELL, short.cell), Site(&[0xff, 0x50, 4]), RET];
    let (_, one) = app.function(&one);
    let sites = [either, one].map(|site| Va(site.into()));
    let file = app.package.build();
    let mut budget = Budget::default();
    let view = PeView::parse(&file, &mut budget).unwrap();
    let options = VcallOptions::default();
    let then = |_, solved: &Solved<'_, '_>, places: &[usize]| {
        let (traced, lists) = (&solved.traced, &solved.lists);
        let mut out = Vec::new();
        write::write(&mut out, solved, places, false)?;
        let text = String::from_utf8(out).unwrap();
        assert!(text.len() > 12000, "{text}");
        assert!(
            lists.paid as usize >= text.len(),
            "{} for {}",
            lists.paid,
            text.len()
        );
        // The slack of a site covers the other line, so its price is seen in
        // that of a list without rows.
        let line = text
            .lines()
            .find(|line| line.ends_with(" has no slot there"));
        let facts = traced.sites[places[1]].1.facts.as_ref().unwrap();
        let answer = Answer::of(&solved.place(places[1]), facts);
        let [list] = &answer.lists[..] else {
            panic!("{text}")
        };
        assert!(lists.rows(list).is_empty());
        let (paid, _) = write::list_price(lists, list, 0, &mut Budget::default())?;
        assert_eq!(paid as usize, line.unwrap().len() + 1);
        Ok(())
    };
    solve(&[&view], &sites, &options, &mut budget, then).unwrap();
}

/// Looking for the module of a class among those not given is paid for by the
/// byte read, besides the text.
#[test]
fn the_search_for_a_module_not_given_is_paid_for() {
    let name = |at: usize| format!("{}{at:02}.bpl", "m".repeat(230));
    // What the text of the site costs without the names of those modules, and
    // the bytes read by the search.
    let spent = |first: usize| {
        let mut app = App::new();
        let far = (first..40).map(|at| app.package.import(&name(at), "@Far@TFar@"));
        let far = far.last().unwrap();
        let (_, site) = app.function(&[Address(EAX_CELL, far), Site(&[0xff, 0x50, 4]), RET]);
        let file = app.package.build();
        let mut budget = Budget::default();
        let view = PeView::parse(&file, &mut budget).unwrap();
        let options = VcallOptions::default();
        let then = |_, solved: &Solved<'_, '_>, places: &[usize]| {
            let (traced, lists) = (&solved.traced, &solved.lists);
            assert_eq!(lists.missing.len(), 40 - first);
            let mut budget = Budget::default();
            crate::LOOKED.set(0);
            let bytes = write::site_bytes(traced, lists, places[0], &mut budget)?;
            let work = budget.used().work;
            let looked = crate::LOOKED.get();
            let names = write::module_bytes(lists, &mut budget)?;
            Ok([work - names, bytes - names, looked])
        };
        solve(&[&view], &[Va(site.into())], &options, &mut budget, then).unwrap()
    };
    let [one, all] = [39, 0].map(spent);
    let search = |names| search_work(names) * name(39).len() as u64;
    for ([_, _, looked], names) in [(one, 1), (all, 40)] {
        assert!(looked > 0 && looked <= search(names), "{looked}");
    }
    for paid in 0..2 {
        assert_eq!(all[paid] - one[paid], search(40) - search(1));
    }
}

/// Nothing of a call goes out before it is paid for, whatever part of the
/// lists a quota ends in. The class is of the second file.
#[test]
fn a_quota_in_the_lists_writes_nothing_that_is_not_paid_for() {
    let _rest = crate::vcall::entered::Skipped::new();
    let mut far = Package::new("far.bpl");
    let methods = [(); 2].map(|()| far.method());
    let class = far.class(Class {
        name: b"TFar",
        methods: &methods,
        ..Class::default()
    });
    far.export("@Far@TFar@", class.vmt);
    let far = far.build();
    let mut app = App::new();
    let cell = app.package.import("far.bpl", "@Far@TFar@");
    let (_, site) = app.function(&[Address(EAX_CELL, cell), Site(&[0xff, 0x50, 4]), RET]);
    let near = app.package.build();
    let mut free = Budget::default();
    let images = [&near, &far].map(|file| PeView::parse(file, &mut free).unwrap());
    let views = [&images[0], &images[1]];
    let options = VcallOptions::default();
    // The text and the JSON of the answer, what was paid for and the use.
    let run = |limits| {
        let mut budget = Budget::new(limits);
        let sites = [Va(site.into())];
        let then = |_, solved: &Solved<'_, '_>, places: &[usize]| {
            let mut formats = [Vec::new(), Vec::new()];
            for (out, json) in formats.iter_mut().zip([false, true]) {
                write::write(out, solved, places, json)?;
            }
            let formats = formats.map(|out| String::from_utf8(out).unwrap());
            Ok((formats, solved.paid()))
        };
        let (out, paid) = solve(&views, &sites, &options, &mut budget, then).unwrap();
        (out, paid, budget.used())
    };
    let free = free.limits();
    let (whole, _, used) = run(free);
    assert!(whole.iter().all(|out| out.contains("TFar")), "{whole:?}");
    let by_work = |work| crate::Limits { work, ..free };
    let by_memory = |memory_bytes| crate::Limits {
        memory_bytes,
        ..free
    };
    let quotas: [(u64, &dyn Fn(u64) -> crate::Limits); 2] =
        [(used.work, &by_work), (used.memory_bytes, &by_memory)];
    for (needed, limits) in quotas {
        // The first quota with which the flow gives the form of the call. The
        // lists take what is left.
        let (mut below, mut traced) = (0, needed);
        while traced - below > 1 {
            let middle = below.midpoint(traced);
            let (out, ..) = run(limits(middle));
            match out[1].contains("\"form\": \"class-reference\"") {
                true => traced = middle,
                false => below = middle,
            }
        }
        let mut seen = [0; 3];
        let mut quota = traced;
        while quota <= needed {
            let (out, paid, used) = run(limits(quota));
            for (out, whole) in out.iter().zip(&whole) {
                let named = out.contains("TFar");
                assert!(!named || paid as usize >= out.len(), "{paid} for {out}");
                assert!(out == whole || out.contains("incomplete"), "{out}");
                seen[usize::from(named) + usize::from(out == whole)] += 1;
            }
            // The quotas that pay for no more than this one end at the same
            // place.
            let same = |quota| {
                let (.., other) = run(limits(quota));
                (other.work, other.memory_bytes) == (used.work, used.memory_bytes)
            };
            let mut step = 1;
            while quota + step <= needed && same(quota + step) {
                step *= 2;
            }
            let (mut last, mut next) = (quota + step / 2, quota + step);
            while next - last > 1 {
                let middle = last.midpoint(next);
                match middle <= needed && same(middle) {
                    true => last = middle,
                    false => next = middle,
                }
            }
            quota = next;
        }
        assert!(seen.iter().all(|&count| count > 0), "{seen:?}");
    }
}

/// A quota that ends while the types are read leaves the calls without an
/// answer, and not without a type.
#[test]
fn a_quota_never_takes_only_the_type() {
    let made = shapes(Kind::default(), by_self);
    let file = made.package.build();
    let generous = crate::Limits {
        work: 1 << 30,
        ..crate::Limits::default()
    };
    let (whole, work, _) = spent(&[&file], &[made.site], true, generous);
    let whole = String::from_utf8(whole).unwrap();
    assert!(whole.contains("\"conditional\""));
    let mut left = 0;
    for part in 0..400 {
        let limits = crate::Limits {
            work: work * part / 400,
            ..generous
        };
        let (out, ..) = spent(&[&file], &[made.site], true, limits);
        let out = String::from_utf8(out).unwrap();
        assert!(!out.contains("object-type"), "{out}");
        if out.contains("\"incomplete\"") {
            left += 1;
            assert!(out.contains("\"missing\": [\"budget\"]"), "{out}");
        }
    }
    assert!(left > 200, "{left}");
}

#[test]
fn the_name_of_a_described_method_is_escaped() {
    let rtti = Kind {
        modern: true,
        described: true,
        ..Kind::default()
    };
    let made = shapes(rtti, by_self);
    let mut file = made.package.build();
    for at in 0..file.len() - 5 {
        if file[at..].starts_with(b"Paint") {
            file[at + 2] = 0x1b;
        }
    }
    let text = written(&file, &[made.site], false);
    assert!(text.contains("by the RTTI of TShape.Pa\\x1bnt\n"), "{text}");
}

#[test]
fn the_name_of_the_module_without_the_slot_is_escaped() {
    let kind = Kind {
        more: 1,
        ..Kind::default()
    };
    let made = shapes(kind, |_| vec![TABLE, Site(&[0xff, 0x52, 4]), RET]);
    let mut file = made.package.build();
    file[(made.site - BASE) as usize + 2] = 8;
    let name = file.windows(8).position(|name| name == b"app.bpl\0");
    file[name.unwrap() + 2] = 0x1b;
    let text = written(&file, &[made.site], false);
    assert!(
        text.contains(" (ap\\x1b.bpl) has no slot there\n"),
        "{text}"
    );
}
