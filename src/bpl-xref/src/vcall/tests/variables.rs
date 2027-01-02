//! The calls through a variable of another module, whose class only the methods
//! that receive its value show.

use super::received::is_first;
use super::*;
use crate::symbols::ImportTarget;

/// `TShape`, `TSquare` below it and `TOther`, each with a method of its own
/// that the package exports, and a variable of another module.
struct Shapes {
    package: Package,
    classes: [Vmt; 3],
    /// A method of each class.
    own: [u32; 3],
    /// A routine without a name.
    unnamed: u32,
    /// The slot with the address of the variable.
    slot: u32,
}

const SHAPE: usize = 0;
const SQUARE: usize = 1;
const OTHER: usize = 2;
const NAMES: [&str; 3] = ["TShape", "TSquare", "TOther"];

/// What follows the calls that give a class.
const MAY: &str = ", and if the variable is of another class the target may not be in the list";

/// `mov eax, [eax]`.
const VALUE: Code<'static> = Bytes(&[0x8b, 0x00]);
/// `mov eax, [slot]`, before the address.
const EAX_CELL: u8 = 0xa1;

impl Shapes {
    fn new() -> Self {
        Self::of(false)
    }

    /// With `modern`, in the layout of the later compilers.
    fn of(modern: bool) -> Self {
        let mut package = Package::new("app.bpl");
        let first = package.method();
        let object = package.class(Class {
            name: b"TObject",
            methods: &[first],
            modern,
            ..Class::default()
        });
        let mut parent = object.cell;
        let mut classes = Vec::new();
        let own = NAMES.map(|name| {
            let own = package.method();
            let class = package.class(Class {
                name: name.as_bytes(),
                parent: if name == "TOther" {
                    object.cell
                } else {
                    parent
                },
                methods: &[first, own],
                size: 0x20,
                modern,
                ..Class::default()
            });
            parent = class.cell;
            classes.push(class);
            package.export(&format!("@App@{name}@"), class.vmt);
            package.export(&format!("@App@{name}@Show$qqrv"), own);
            own
        });
        package.class(Class {
            name: b"TObject",
            modern,
            ..Class::default()
        });
        let slot = package.import("lib.bpl", "@Lib@Main");
        Self {
            package,
            classes: classes.try_into().unwrap(),
            own,
            unnamed: first,
            slot,
        }
    }

    fn function(&mut self, pieces: &[Code<'_>]) -> (u32, u32) {
        put(&mut self.package, pieces)
    }

    /// Hands the value of the variable to `method`.
    fn hand(&mut self, method: u32) -> u32 {
        let slot = self.slot;
        let (start, _) = self.function(&[Address(EAX_CELL, slot), VALUE, Call(method), RET]);
        start
    }

    /// A call of the second method of the object in the variable.
    fn site(&mut self) -> u32 {
        let slot = self.slot;
        let pieces = [Address(EAX_CELL, slot), VALUE, TABLE, BY_EDX, RET];
        let (start, site) = self.function(&pieces);
        self.package.export(&format!("@App@F{start:x}$qqrv"), start);
        site
    }

    fn row(&self, class: usize) -> (usize, u64, u64) {
        (0, self.own[class].into(), self.classes[class].vmt.into())
    }

    fn rows(&self, classes: &[usize]) -> Vec<(usize, u64, u64)> {
        classes.iter().map(|&class| self.row(class)).collect()
    }

    /// The answer and its text, for a site added after `uses`.
    fn ask(mut self, uses: impl FnOnce(&mut Self)) -> (Seen, String, Self) {
        uses(&mut self);
        let site = self.site();
        let file = self.package.build();
        let seen = one(&[&file], site, &VcallOptions::default());
        (seen, written(&file, &[site], false), self)
    }
}

#[test]
fn the_methods_that_receive_a_variable_give_its_class() {
    for calls in [1, 3] {
        let (mut first, mut site) = (0, 0);
        let (seen, text, made) = Shapes::new().ask(|made| {
            for _ in 0..calls {
                let shape = made.own[SHAPE];
                let start = made.hand(shape);
                first = if first == 0 { start + 7 } else { first };
            }
            site = made.package.here().next_multiple_of(4);
        });
        assert_eq!(seen.level, "candidate");
        assert_eq!(seen.missing, ["variable-type"]);
        assert_eq!(seen.assumed, ["declared-types"]);
        assert_eq!(seen.rows, made.rows(&[SHAPE, SQUARE]));
        let says = match calls {
            1 => format!(
                "1 call in this file gives its value to methods of TShape, at 0x{first:08x}{MAY}"
            ),
            _ => format!(
                "3 calls in this file give its value to methods of TShape, the first at \
                 0x{first:08x}{MAY}"
            ),
        };
        for line in [
            "    object: maybe TShape or a class below it\n".to_owned(),
            ", the address of the variable @Lib@Main of lib.bpl, whose type no file gives\n".into(),
            format!("      {says}\n"),
            "    candidates of that class at offset 0x4: ".into(),
        ] {
            assert!(text.contains(&line), "{line} in {text}");
        }
        assert!(!text.contains("targets"), "{text}");
    }
}

/// Only a call says that the function of the site starts there, which the class
/// that the variable gives takes nothing from.
#[test]
fn the_class_of_a_variable_in_a_called_start_supposes_the_start() {
    let mut made = Shapes::new();
    let shape = made.own[SHAPE];
    made.hand(shape);
    made.package.align();
    made.package.put(b"\x0bABCDEFGHIJK");
    let enters = Bytes(&[0x55, 0x8b, 0xec]);
    let slot = Address(EAX_CELL, made.slot);
    let leaves = Bytes(&[0x5d, 0xc3]);
    let (start, site) = made.function(&[enters, slot, VALUE, TABLE, BY_EDX, leaves]);
    let (caller, _) = made.function(&[Call(start), RET]);
    made.package.export("@App@Run$qqrv", caller);
    let file = made.package.build();
    let seen = one(&[&file], site, &VcallOptions::default());
    assert_eq!(seen.missing, ["variable-type"]);
    assert_eq!(seen.assumed, ["declared-types", "called-start"]);
    assert_eq!(seen.rows, made.rows(&[SHAPE, SQUARE]));
}

/// The way from the start of a function to `call TShape.Show`, by the slot of the
/// variable and the classes.
type Way<'t> = &'t dyn Fn(u32, &Shapes) -> Vec<Code<'static>>;

/// What the answer was before anyone looked for the calls.
fn is_without_a_type(seen: &Seen, made: &Shapes) -> bool {
    let all = made.rows(&[SHAPE, SQUARE, OTHER]);
    seen.missing == ["object-type"] && seen.level == "candidate" && seen.rows == all
}

#[test]
fn a_use_in_a_function_refused_for_a_linked_frame_still_counts() {
    let (seen, _, made) = Shapes::new().ask(|made| {
        // mov fs:[0], esp; ret
        let (linker, _) = made.function(&[Bytes(&[0x64, 0x89, 0x25, 0, 0, 0, 0, 0xc3])]);
        let (slot, shape) = (made.slot, made.own[SHAPE]);
        // the use is read from the code as it is written, not from the flow of this function
        made.function(&[
            Call(linker),
            Address(EAX_CELL, slot),
            VALUE,
            Call(shape),
            RET,
        ]);
    });
    assert_eq!(seen.level, "candidate");
    assert_eq!(seen.missing, ["variable-type"]);
    assert_eq!(seen.rows, made.rows(&[SHAPE, SQUARE]));
}

#[test]
fn only_a_straight_line_to_the_call_is_a_use() {
    let eax = |slot| Address(EAX_CELL, slot);
    let cases: [(&str, bool, Way<'_>); 19] = [
        ("by EDX", true, &|slot, _| {
            // mov edx, [slot]; mov eax, [edx]
            vec![Bytes(&[0x8b]), Address(0x15, slot), Bytes(&[0x8b, 0x02])]
        }),
        ("copies", true, &|slot, _| {
            // mov ecx, eax; mov ebx, [ecx]; mov edx, 1; mov eax, ebx
            let rest = [0x89, 0xc1, 0x8b, 0x19, 0xba, 1, 0, 0, 0, 0x8b, 0xc3];
            vec![eax(slot), Bytes(Box::leak(Box::new(rest)))]
        }),
        ("pushes", true, &|slot, _| {
            vec![Bytes(&[0x53, 0x56]), eax(slot), VALUE, Bytes(&[0x50])]
        }),
        ("the address", false, &|slot, _| vec![eax(slot)]),
        ("a field", false, &|slot, _| {
            vec![eax(slot), Bytes(&[0x8b, 0x40, 4])]
        }),
        ("a field of the object", false, &|slot, _| {
            vec![eax(slot), VALUE, VALUE]
        }),
        ("an index", false, &|slot, _| {
            // mov eax, [eax+edx]
            vec![eax(slot), Bytes(&[0x8b, 0x04, 0x10])]
        }),
        ("another segment", false, &|slot, _| {
            // mov eax, fs:[eax]
            vec![eax(slot), Bytes(&[0x64, 0x8b, 0x00])]
        }),
        ("in EDX", false, &|slot, _| {
            // mov edx, [eax]
            vec![eax(slot), TABLE]
        }),
        ("a new value of EAX", false, &|slot, _| {
            // xor eax, eax
            vec![eax(slot), VALUE, Bytes(&[0x33, 0xc0])]
        }),
        ("a new value of AL", false, &|slot, _| {
            // mov al, 1
            vec![eax(slot), VALUE, Bytes(&[0xb0, 1])]
        }),
        ("a value that may be new", false, &|slot, _| {
            // cmovz eax, edx
            vec![eax(slot), VALUE, Bytes(&[0x0f, 0x44, 0xc2])]
        }),
        ("a value of EAX that may be new", false, &|slot, _| {
            // cmpxchg ecx, edx
            vec![eax(slot), VALUE, Bytes(&[0x0f, 0xb1, 0xd1])]
        }),
        ("an exchange", false, &|slot, _| {
            // xchg eax, edx
            vec![eax(slot), VALUE, Bytes(&[0x92])]
        }),
        ("a jump", false, &|slot, _| {
            // je over nothing
            vec![eax(slot), VALUE, Bytes(&[0x74, 0])]
        }),
        ("another call", false, &|slot, made| {
            // The value is not in a register that the call keeps.
            vec![eax(slot), VALUE, Call(made.unnamed)]
        }),
        ("another slot", false, &|_, made| {
            vec![eax(made.classes[OTHER].cell), VALUE]
        }),
        ("another slot after it", false, &|slot, made| {
            vec![eax(slot), eax(made.classes[OTHER].cell), VALUE]
        }),
        ("no relocation", false, &|slot, _| {
            let bytes = slot.to_le_bytes();
            let code = [&[EAX_CELL][..], &bytes, &[0x8b, 0x00]].concat();
            vec![Bytes(Vec::leak(code))]
        }),
    ];
    for (name, counts, way) in cases {
        let (seen, text, made) = Shapes::new().ask(|made| {
            let mut pieces = way(made.slot, made);
            pieces.extend([Call(made.own[SHAPE]), RET]);
            made.function(&pieces);
        });
        if counts {
            assert_eq!(seen.missing, ["variable-type"], "{name}: {text}");
            assert_eq!(seen.rows, made.rows(&[SHAPE, SQUARE]), "{name}");
        } else {
            assert!(is_without_a_type(&seen, &made), "{name}: {text}");
            assert!(!text.contains("@Lib@Main of"), "{name}: {text}");
        }
    }
}

#[test]
fn only_what_receives_an_object_is_a_use() {
    // The end of the name, and whether its method receives an object for
    // certain in each of the two layouts.
    let cases = [
        ("Hide$qqrv", [true, false]),
        ("$bdtr$qqrv", [true, true]),
        ("$bctr$qqrv", [false, false]),
        ("Name$qqrx17System@TMetaClass", [false, false]),
        ("Turn$qv", [false, false]),
    ];
    for (name, known) in cases {
        for modern in [false, true] {
            let (seen, text, made) = Shapes::of(modern).ask(|made| {
                let method = made.package.method();
                let name = format!("@App@TShape@{name}");
                made.package.export(&name, method);
                made.hand(method);
            });
            match known[usize::from(modern)] {
                true => assert_eq!(seen.missing, ["variable-type"], "{name} {modern}: {text}"),
                false => assert!(is_without_a_type(&seen, &made), "{name} {modern}: {text}"),
            }
        }
    }
}

#[test]
fn uses_of_two_classes_give_none() {
    for (one, other) in [
        (SHAPE, OTHER),
        (OTHER, SHAPE),
        (SHAPE, SQUARE),
        (SQUARE, SHAPE),
    ] {
        let mut calls = [0; 2];
        let (seen, text, made) = Shapes::new().ask(|made| {
            for (at, class) in [one, other, other, one].into_iter().enumerate() {
                let method = made.own[class];
                let start = made.hand(method);
                if at < 2 {
                    calls[at] = start + 7;
                }
            }
        });
        assert!(is_without_a_type(&seen, &made), "{text}");
        let line = format!(
            "    the calls in this file give the value of the variable @Lib@Main of lib.bpl to \
             methods of {} at 0x{:08x} and to methods of {} at 0x{:08x}, which leaves it without a type\n",
            NAMES[one], calls[0], NAMES[other], calls[1]
        );
        assert!(text.contains(&line), "{line} in {text}");
    }
}

/// In the later layout a name does not tell a class method, so that use gives no
/// class. It still shows that the ones that do may have a cast.
#[test]
fn a_use_that_is_not_proven_can_only_deny() {
    for (class, known) in [(SHAPE, true), (OTHER, false), (SQUARE, false)] {
        let (seen, text, made) = Shapes::of(true).ask(|made| {
            let end = made.package.method();
            made.package.export("@App@TShape@$bdtr$qqrv", end);
            made.hand(end);
            let method = made.own[class];
            made.hand(method);
        });
        match known {
            true => {
                assert_eq!(seen.missing, ["variable-type"], "{text}");
                assert!(text.contains(" 1 call in this file "), "{text}");
            }
            false => {
                assert!(is_without_a_type(&seen, &made), "{text}");
                let denies = format!(" and to methods of {} at 0x", NAMES[class]);
                assert!(text.contains(&denies), "{text}");
            }
        }
    }
}

/// A call through the address of the variable, or through one with a class by
/// some paths only.
#[test]
fn only_the_value_of_the_variable_has_the_class() {
    let made = |pieces: &dyn Fn(&mut Shapes) -> Vec<Code<'static>>| {
        let mut made = Shapes::new();
        let shape = made.own[SHAPE];
        made.hand(shape);
        let pieces = pieces(&mut made);
        let (start, site) = made.function(&pieces);
        made.package.export(&format!("@App@F{start:x}$qqrv"), start);
        let file = made.package.build();
        let seen = one(&[&file], site, &VcallOptions::default());
        (seen, written(&file, &[site], false))
    };
    // mov eax, [slot]; mov edx, [eax]
    let (seen, text) = made(&|made| vec![Address(EAX_CELL, made.slot), TABLE, BY_EDX, RET]);
    assert_eq!(seen.missing, ["object-type"], "{text}");
    // mov eax, [slot]; mov eax, [eax+4]
    let (seen, text) = made(&|made| {
        let field = Bytes(&[0x8b, 0x40, 4]);
        vec![Address(EAX_CELL, made.slot), field, TABLE, BY_EDX, RET]
    });
    assert_eq!(seen.missing, ["object-type"], "{text}");
    // Another variable, which nothing uses, by one of the paths:
    // test edx, edx; mov eax, [slot]; je over the next one; mov eax, [slot]
    let (seen, text) = made(&|made| {
        let quiet = made.package.import("lib.bpl", "@Lib@Quiet");
        vec![
            Bytes(&[0x85, 0xd2]),
            Address(EAX_CELL, made.slot),
            Bytes(&[0x74, 5]),
            Address(EAX_CELL, quiet),
            VALUE,
            TABLE,
            BY_EDX,
            RET,
        ]
    });
    assert_eq!(seen.missing, ["object-type"], "{text}");
    assert!(!text.contains("in this file"), "{text}");
    // An object that is known by the other path leaves a candidate too.
    let (seen, text) = made(&|made| {
        let mut second = made.package.import("lib.bpl", "@Lib@Second");
        std::mem::swap(&mut made.slot, &mut second);
        let other = made.own[OTHER];
        made.hand(other);
        std::mem::swap(&mut made.slot, &mut second);
        vec![
            Bytes(&[0x85, 0xd2]),
            Address(EAX_CELL, made.slot),
            Bytes(&[0x74, 5]),
            Address(EAX_CELL, second),
            VALUE,
            TABLE,
            BY_EDX,
            RET,
        ]
    });
    assert_eq!(
        (seen.level, &seen.missing[..]),
        ("candidate", &["variable-type"][..]),
        "{text}"
    );
    assert_eq!(seen.rows.len(), 3, "{text}");
}

#[test]
fn a_refused_declaration_takes_the_class_of_the_variable_away() {
    let mut made = Shapes::new();
    let shape = made.own[SHAPE];
    made.hand(shape);
    let site = made.site();
    let file = made.package.build();
    let seen = one(&[&file], site, &refusing(&["declared-types"]));
    assert!(is_without_a_type(&seen, &made));
    // What only the callers rest on takes nothing from it.
    let seen = one(&[&file], site, &refusing(&["indexed-owners"]));
    assert_eq!(seen.missing, ["variable-type"]);
    assert_eq!(seen.assumed, ["declared-types"]);
}

/// A caller may pass the value of a variable, and a value may be that of one by
/// some paths and what the function received by the others.
#[test]
fn a_variable_and_what_the_callers_pass_give_one_class() {
    // test edx, edx; je over the load of the variable
    let either = Bytes(&[0x85, 0xd2, 0x74, 7]);
    for mixed in [false, true] {
        let mut made = Shapes::new();
        let first = made.slot;
        let second = made.package.import("lib.bpl", "@Lib@Second");
        for (slot, class) in [(first, SHAPE), (second, OTHER)] {
            made.slot = slot;
            let method = made.own[class];
            made.hand(method);
        }
        let mut pieces = vec![TABLE, BY_EDX, RET];
        if mixed {
            pieces.splice(0..0, [either, Address(EAX_CELL, second), VALUE]);
        }
        let (start, site) = made.function(&pieces);
        let caller = [Address(EAX_CELL, first), VALUE, Call(start), RET];
        let (caller, _) = made.function(&caller);
        made.package.export("@App@Caller$qqrv", caller);
        let file = made.package.build();
        let seen = one(&[&file], site, &VcallOptions::default());
        let text = written(&file, &[site], false);
        assert_eq!(seen.missing, ["variable-type"], "{text}");
        assert_eq!(seen.assumed, ["declared-types", "indexed-owners"]);
        let classes = &[SHAPE, SQUARE, OTHER][..2 + usize::from(mixed)];
        assert_eq!(seen.rows, made.rows(classes), "{text}");
        for name in ["indexed-owners", "declared-types"] {
            let seen = one(&[&file], site, &refusing(&[name]));
            assert!(is_without_a_type(&seen, &made), "{name}");
        }
    }
}

/// The callers are not looked for when they cannot give the class, whether what
/// they rest on is refused or the variable that also reaches the call has none.
#[test]
fn a_variable_needs_the_callers_only_for_what_it_lacks() {
    let _direct = crate::vcall::Direct::new();
    // test edx, edx; je over the load of the variable
    let either = Bytes(&[0x85, 0xd2, 0x74, 7]);
    // The work with the callers accepted and refused, by what reaches the call.
    let work = |mixed: bool, used: bool| {
        let mut made = Shapes::new();
        let (shape, slot) = (made.own[SHAPE], made.slot);
        if used {
            made.hand(shape);
        }
        let mut pieces = vec![Address(EAX_CELL, slot), VALUE, TABLE, BY_EDX, RET];
        if mixed {
            pieces.insert(0, either);
        }
        let (start, site) = made.function(&pieces);
        for n in 0..40 {
            let caller = [Address(EAX_CELL, slot), VALUE, Call(start), RET];
            let (caller, _) = made.function(&caller);
            made.package.export(&format!("@App@Caller{n}$qqrv"), caller);
        }
        let file = made.package.build();
        [refusing(&[]), refusing(&["indexed-owners"])].map(|options| {
            let mut budget = Budget::default();
            let view = PeView::parse(&file, &mut budget).unwrap();
            let sites = [Va(site.into())];
            run_vcall(&mut Vec::new(), &[&view], &sites, &options, &mut budget).unwrap();
            budget.used().work
        })
    };
    let [all, refused] = work(true, true);
    assert!(all > refused + 40 * 100, "{all} {refused}");
    let [none, _] = work(true, false);
    assert!(refused < none + 40 * 100, "{refused} {none}");
    for (mixed, used) in [(false, false), (false, true), (true, false)] {
        let [all, refused] = work(mixed, used);
        assert_eq!(all, refused, "{mixed} {used}");
    }
}

/// A function whose callers nobody knows keeps the class that a variable gives.
#[test]
fn a_list_without_a_caller_leaves_the_class_of_a_variable() {
    let mut made = Shapes::new();
    let shape = made.own[SHAPE];
    made.hand(shape);
    let slot = made.slot;
    let body = [Address(EAX_CELL, slot), VALUE, TABLE, BY_EDX, RET];
    let (start, site) = made.function(&body);
    // test edx, edx; je over the load of the variable
    let either = Bytes(&[0x85, 0xd2, 0x74, 7]);
    let (other, mixed) = made.function(&[&[either][..], &body[..]].concat());
    for start in [start, other] {
        made.package.export(&format!("@App@F{start:x}$qqrv"), start);
    }
    let file = made.package.build();
    let run = ask(&[&file], &[site, mixed], &VcallOptions::default());
    let [Ok(seen), Ok(mixed)] = &run.answers[..] else {
        panic!("{:?}", run.answers)
    };
    assert_eq!(seen.missing, ["variable-type"]);
    assert_eq!(seen.assumed, ["declared-types"]);
    assert_eq!(seen.rows, made.rows(&[SHAPE, SQUARE]));
    // Part of this one is what nobody is seen to pass.
    assert!(is_without_a_type(mixed, &made));
}

/// A class that comes through the callers says of what variable it is. Here it is
/// the wrong one, since a static method has the name of one with an object.
#[test]
fn a_class_that_the_callers_pass_names_its_variables() {
    for (callers, others) in [(1, false), (2, false), (2, true)] {
        for far in [false, true] {
            let mut made = Shapes::new();
            let check = made.package.method();
            made.package
                .export("@App@TOther@Check$qqrp10App@TShape", check);
            let first = made.hand(check) + 7;
            let (start, site) = made.function(&[TABLE, BY_EDX, RET]);
            let called = match far {
                // One that only hands on what it received.
                true => made.function(&[Call(start), RET]).0,
                false => start,
            };
            let mut slots = vec![made.slot];
            if others {
                made.slot = made.package.import("lib.bpl", "@Lib@Next");
                made.hand(check);
            }
            if callers == 2 {
                slots.push(made.slot);
            }
            for (at, slot) in slots.into_iter().enumerate() {
                // The second one goes straight to the function with the call.
                let called = if at == 0 { called } else { start };
                let caller = [Address(EAX_CELL, slot), VALUE, Call(called), RET];
                let (caller, _) = made.function(&caller);
                made.package
                    .export(&format!("@App@Caller{at}$qqrv"), caller);
            }
            let file = made.package.build();
            let seen = one(&[&file], site, &VcallOptions::default());
            assert_eq!(seen.missing, ["variable-type"], "{callers} {others} {far}");
            assert_eq!(seen.rows, made.rows(&[OTHER]), "{callers} {others} {far}");
            let text = written(&file, &[site], false);
            let line = format!(
                "      1 call in this file gives the value of the variable @Lib@Main of lib.bpl to \
                 methods of TOther, at 0x{first:08x}{MAY}\n"
            );
            assert!(text.contains(&line), "{line} in {text}");
            let more = "      other variables of other modules give it a class too\n";
            assert_eq!(text.contains(more), others, "{text}");
        }
    }
}

/// The variable is named too when the function between had its own answer in an
/// earlier part of the session.
#[test]
fn a_variable_is_named_after_its_middle_function_was_answered() {
    let mut made = Shapes::new();
    let (shape, slot) = (made.own[SHAPE], made.slot);
    made.hand(shape);
    const NOPS: Code<'static> = Bytes(&[0x90; 32]);
    // mov esi, eax, and mov eax, esi before the call of the function after it
    let (keep, give) = (Bytes(&[0x89, 0xc6]), Bytes(&[0x89, 0xf0]));
    let (middle, first) = made.function(&[keep, TABLE, BY_EDX, give, Call(0), RET]);
    let after = made.package.here() - 1;
    let mut sites = vec![first];
    // The shortest functions go first, and these fill the lot of the first one.
    let long = [Address(EAX_CELL, slot), VALUE, TABLE, BY_EDX, NOPS, RET];
    for _ in 0..FUNCTION_LOT {
        let (other, site) = made.function(&long);
        made.package.export(&format!("@App@F{other:x}$qqrv"), other);
        sites.push(site);
    }
    let (start, site) = made.function(&[TABLE, BY_EDX, NOPS, NOPS, RET]);
    made.package.patch(after - 4, start.wrapping_sub(after));
    let caller = [Address(EAX_CELL, slot), VALUE, Call(middle), RET];
    let (caller, _) = made.function(&caller);
    made.package.export("@App@Caller$qqrv", caller);
    sites.push(site);
    let file = made.package.build();
    let alone = written(&file, &[site], false);
    assert!(alone.contains("the variable @Lib@Main"), "{alone}");
    let all = written(&file, &sites, false);
    assert!(all.contains(&alone), "{alone} in {all}");
}

/// The line of a variable says what a caller that was not found leaves open
/// too, whether the variable is what the callers pass or joins it.
#[test]
fn a_variable_and_a_missing_caller_are_told_in_one_line() {
    // test edx, edx; je over the load of the variable
    let either = Bytes(&[0x85, 0xd2, 0x74, 7]);
    for joined in [false, true] {
        for open in [false, true] {
            let mut made = Shapes::new();
            let (shape, slot) = (made.own[SHAPE], made.slot);
            let first = made.hand(shape) + 7;
            let mut pieces = vec![TABLE, BY_EDX, RET];
            if joined {
                pieces.splice(0..0, [either, Address(EAX_CELL, slot), VALUE]);
            }
            let (start, site) = made.function(&pieces);
            let name = match joined {
                // What a method of the class hands on is of its class.
                true => {
                    let (caller, _) = made.function(&[Call(start), RET]);
                    made.package.export("@App@TShape@Caller$qqrv", caller);
                    "its value"
                }
                false => {
                    let caller = [Address(EAX_CELL, slot), VALUE, Call(start), RET];
                    let (caller, _) = made.function(&caller);
                    made.package.export("@App@Caller$qqrv", caller);
                    "the value of the variable @Lib@Main of lib.bpl"
                }
            };
            if open {
                made.function(&[Call(start), RET]);
            }
            let file = made.package.build();
            let seen = one(&[&file], site, &VcallOptions::default());
            let missing = &["every-caller", "variable-type"][usize::from(!open)..];
            assert_eq!(seen.missing, missing, "{joined}");
            assert_eq!(seen.rows, made.rows(&[SHAPE, SQUARE]), "{joined}");
            let text = written(&file, &[site], false);
            let may = match open {
                true => MAY.replace("class the", "class, or another caller passes one, the"),
                false => MAY.to_owned(),
            };
            let line = format!(
                "      1 call in this file gives {name} to methods of TShape, at \
                 0x{first:08x}{may}\n"
            );
            assert!(text.contains(&line), "{line} in {text}");
            assert_eq!(text.matches("may not be in the list").count(), 1, "{text}");
            let confirmed = text.contains(", by the only confirmed branch to it, at 0x");
            assert_eq!(confirmed, open, "{text}");
        }
    }
}

/// What the callers pass is named too when only a part of it is a variable.
#[test]
fn a_variable_that_joins_what_was_received_is_named() {
    let mut made = Shapes::new();
    let shape = made.own[SHAPE];
    made.hand(shape);
    let slot = made.slot;
    let (start, site) = made.function(&[TABLE, BY_EDX, RET]);
    // test edx, edx; je over the load of the variable
    let either = Bytes(&[0x85, 0xd2, 0x74, 7]);
    let body = [either, Address(EAX_CELL, slot), VALUE, Call(start), RET];
    let (middle, _) = made.function(&body);
    let (caller, _) = made.function(&[Call(middle), RET]);
    made.package.export("@App@TShape@Caller$qqrv", caller);
    let file = made.package.build();
    let seen = one(&[&file], site, &VcallOptions::default());
    assert_eq!(seen.missing, ["variable-type"]);
    assert_eq!(seen.rows, made.rows(&[SHAPE, SQUARE]));
    let text = written(&file, &[site], false);
    assert!(
        text.contains("the value of the variable @Lib@Main of lib.bpl to methods of TShape"),
        "{text}"
    );
}

/// A unit with a dot in its name has routines with names like those of the
/// methods of a class.
#[test]
fn a_routine_of_a_unit_is_not_called_a_method() {
    for class in [false, true] {
        let (seen, text, _) = Shapes::new().ask(|made| {
            let shape = made.own[SHAPE];
            made.hand(shape);
            if class {
                made.package.import("far.bpl", "@My@Un\u{1b}t@");
            }
            let slot = made
                .package
                .import("far.bpl", "@My@Un\u{1b}t@Check$qqrp10App@TShape");
            made.package.align();
            // jmp [slot]
            let jump = made.package.put(&[0xff, 0x25]);
            made.package.pointer(slot);
            made.hand(jump);
        });
        assert_eq!(seen.missing, ["object-type"], "{text}");
        let owner = match class {
            true => " and to methods of Un\\x1bt at 0x",
            false => " and to routines whose names start with @My@Un\\x1bt@ at 0x",
        };
        assert!(text.contains(owner), "{text}");
    }
}

/// The calls that use a variable that a caller passes are not read when what
/// they rest on is refused.
#[test]
fn the_uses_are_not_read_when_the_declarations_are_refused() {
    let _direct = crate::vcall::Direct::new();
    let mut made = Shapes::new();
    let (shape, used) = (made.own[SHAPE], made.slot);
    let quiet = made.package.import("lib.bpl", "@Lib@Quiet");
    for _ in 0..200 {
        made.hand(shape);
    }
    let sites = [used, quiet].map(|slot| {
        let (start, site) = made.function(&[TABLE, BY_EDX, RET]);
        let caller = [Address(EAX_CELL, slot), VALUE, Call(start), RET];
        let (caller, _) = made.function(&caller);
        made.package
            .export(&format!("@App@Caller{slot:x}$qqrv"), caller);
        site
    });
    let file = made.package.build();
    let work = |options: &VcallOptions| {
        sites.map(|site| {
            let mut budget = Budget::default();
            let view = PeView::parse(&file, &mut budget).unwrap();
            let sites = [Va(site.into())];
            run_vcall(&mut Vec::new(), &[&view], &sites, options, &mut budget).unwrap();
            budget.used().work
        })
    };
    let [used, quiet] = work(&refusing(&[]));
    assert!(used > quiet + 200 * 50, "{used} {quiet}");
    let [used, quiet] = work(&refusing(&["declared-types"]));
    assert!(used < quiet + 200, "{used} {quiet}");
}

/// The calls that use a variable are read when every site has its answer. A
/// quota that ends there leaves each one as it was, but for what says so.
#[test]
fn a_quota_in_the_uses_leaves_every_first_answer() {
    let _direct = crate::vcall::Direct::new();
    let _rest = crate::vcall::entered::Skipped::new();
    let mut made = Shapes::new();
    let shape = made.own[SHAPE];
    made.hand(shape);
    let of_one = made.site();
    made.slot = made.package.import("lib.bpl", "@Lib@Second");
    for class in [SHAPE, OTHER] {
        let method = made.own[class];
        made.hand(method);
    }
    let of_two = made.site();
    // One that only the callers could say, which are refused in every run.
    let (start, received) = made.function(&[TABLE, BY_EDX, RET]);
    let (caller, _) = made.function(&[Call(start), RET]);
    made.package.export("@App@TShape@Caller$qqrv", caller);
    let sites = [of_one, of_two, received].map(|site| Va(site.into()));
    let file = made.package.build();
    let mut free = Budget::default();
    let view = PeView::parse(&file, &mut free).unwrap();
    let free = free.limits();
    // What is read after the uses has tests of its own.
    let accepted = refusing(&["indexed-owners", "called-start"]).accepted;
    for json in [false, true] {
        let run = |limits, accepted| {
            let mut budget = Budget::new(limits);
            let options = VcallOptions {
                json,
                accepted,
                ..VcallOptions::default()
            };
            let then = |report: VcallReport, solved: &Solved<'_, '_>, places: &[usize]| {
                let each = places.iter().map(|&at| {
                    let mut out = Vec::new();
                    write::write(&mut out, solved, &[at], json).unwrap();
                    (String::from_utf8(out).unwrap(), solved.place(at).unread)
                });
                Ok((each.collect::<Vec<_>>(), report))
            };
            let (each, report) = solve(&[&view], &sites, &options, &mut budget, then).unwrap();
            (each, report, budget.used())
        };
        let (whole, report, used) = run(free, accepted);
        assert_eq!((report.incomplete.sites, report.unread.sites), (0, 0));
        assert!(whole[0].0.contains("variable-type"), "{}", whole[0].0);
        assert!(
            whole[1].0.contains("the calls in this file"),
            "{}",
            whole[1].0
        );
        let refused_ones = refusing(&["indexed-owners", "called-start", "declared-types"]).accepted;
        let (first, _, before) = run(free, refused_ones);
        assert_ne!(whole[1], first[1]);
        assert_ne!(whole[0], first[0]);
        for (all, by) in [(used.work, true), (used.memory_bytes, false)] {
            let limits = |limit| match by {
                true => crate::Limits {
                    work: limit,
                    ..free
                },
                false => crate::Limits {
                    memory_bytes: limit,
                    ..free
                },
            };
            let refused = match by {
                true => before.work,
                false => before.memory_bytes,
            };
            assert!(refused < all, "{refused} {all}");
            let mut unread = 0;
            let mut short = 0;
            let step = ((all - refused) / 700).max(1) as usize;
            for limit in (refused..all).step_by(step).chain([all]) {
                let (cut, report, _) = run(limits(limit), accepted);
                if report.incomplete.sites != 0 {
                    // What the flows may keep at a time depends on the quota too, and the first
                    // answers do not fit in all of it either.
                    let (_, first, _) = run(limits(limit), refused_ones);
                    assert_ne!(first.incomplete.sites, 0, "{limit}");
                    short += 1;
                    continue;
                }
                for ((cut, whole), first) in cut.iter().zip(&whole).zip(&first) {
                    unread += u32::from(is_first(cut, whole, first, json));
                }
                assert!(cut[2].1.is_none(), "{limit}");
                assert_eq!(limit == all, report.unread.sites == 0, "{limit}");
            }
            assert!(unread > 20 && short < unread / 4, "{unread} {short}");
        }
    }
}

/// What is said of a variable of more than one class is paid for as many times
/// as it is written.
#[test]
fn what_a_divided_variable_says_is_paid_for_each_time() {
    let mut made = Shapes::new();
    let name = format!("@Lib@{}", "M".repeat(3000));
    made.slot = made.package.import("lib.bpl", &name);
    for class in [SHAPE, OTHER] {
        let method = made.own[class];
        made.hand(method);
    }
    let site = Va(made.site().into());
    let file = made.package.build();
    for json in [false, true] {
        let run = |times: usize| {
            let mut budget = Budget::default();
            let view = PeView::parse(&file, &mut budget).unwrap();
            let options = VcallOptions {
                json,
                ..VcallOptions::default()
            };
            let mut out = Vec::new();
            run_vcall(
                &mut out,
                &[&view],
                &vec![site; times],
                &options,
                &mut budget,
            )
            .unwrap();
            assert!(String::from_utf8(out.clone()).unwrap().contains(&name));
            (out.len() as u64, budget.used().work)
        };
        let ((one, paid_one), (many, paid_many)) = (run(1), run(51));
        assert!(many - one > 50 * 3000);
        // The name is measured each time and then written.
        assert!(paid_many - paid_one >= many - one + 50 * 3000, "{json}");
    }
}

/// A quota that ends while the calls are read leaves the call without an
/// answer, and never with that of the uses read so far.
#[test]
fn a_quota_never_leaves_a_part_of_the_uses() {
    let mut made = Shapes::new();
    for class in [SHAPE, SHAPE, OTHER] {
        let method = made.own[class];
        made.hand(method);
    }
    let site = made.site();
    let file = made.package.build();
    let mut free = Budget::default();
    let view = PeView::parse(&file, &mut free).unwrap();
    let run = |limits| {
        let mut budget = Budget::new(limits);
        let mut out = Vec::new();
        let sites = [Va(site.into())];
        let options = VcallOptions::default();
        solve(
            &[&view],
            &sites,
            &options,
            &mut budget,
            |_, solved, places| Ok(write::write(&mut out, solved, places, true)?),
        )
        .unwrap();
        (String::from_utf8(out).unwrap(), budget.used())
    };
    let free = free.limits();
    let (whole, used) = run(free);
    assert!(whole.contains("object-type"), "{whole}");
    let mut stopped = 0;
    // Each instruction pays for more than this.
    for work in (0..used.work).step_by(7) {
        let (out, _) = run(crate::Limits { work, ..free });
        assert!(!out.contains("variable-type"), "{work}: {out}");
        stopped += usize::from(out.contains("incomplete"));
    }
    assert!(stopped > 100);
    for memory_bytes in (0..used.memory_bytes).step_by(97) {
        let (out, _) = run(crate::Limits {
            memory_bytes,
            ..free
        });
        assert!(!out.contains("variable-type"), "{memory_bytes}: {out}");
    }
}

/// The variables of one run, found from the last slot to the first, keep each
/// one its own class.
#[test]
fn each_variable_has_its_own_class() {
    let mut made = Shapes::new();
    let mut slots = vec![(made.slot, "@Lib@Main")];
    for name in ["@Lib@Second", "@Lib@Third", "@Lib@Fourth"] {
        slots.push((made.package.import("lib.bpl", name), name));
    }
    slots.sort_unstable_by(|one, other| other.cmp(one));
    let mut sites = Vec::new();
    for (at, &(slot, name)) in slots.iter().enumerate() {
        made.slot = slot;
        let own = made.own[at % 3];
        made.hand(own);
        sites.push((made.site(), name, NAMES[at % 3]));
    }
    let file = made.package.build();
    let all: Vec<_> = sites.iter().map(|&(site, ..)| site).collect();
    let text = written(&file, &all, false);
    for (site, name, class) in sites {
        let at = text.find(&format!("0x{site:08x}")).unwrap();
        let end = text[at..].find("candidates of").unwrap();
        let own = &text[at..at + end];
        assert!(own.contains(&format!("maybe {class} or")), "{own}");
        assert!(own.contains(&format!("the variable {name} of")), "{own}");
    }
}

/// The uses are read once for all the calls through one variable.
#[test]
fn the_uses_of_a_variable_are_read_once() {
    let work = |uses: usize, sites: usize| {
        let mut made = Shapes::new();
        let shape = made.own[SHAPE];
        for _ in 0..uses {
            made.hand(shape);
        }
        // So that the images are the same size.
        for _ in uses..200 {
            made.function(&[
                Bytes(&[0x33, 0xc0, 0x33, 0xc0, 0x33, 0xc0, 0x33]),
                Call(shape),
                RET,
            ]);
        }
        let all: Vec<_> = (0..40).map(|_| made.site()).collect();
        let file = made.package.build();
        let mut budget = Budget::default();
        let view = PeView::parse(&file, &mut budget).unwrap();
        let all: Vec<_> = all[..sites].iter().map(|&site| Va(site.into())).collect();
        let mut out = Vec::new();
        let options = VcallOptions::default();
        run_vcall(&mut out, &[&view], &all, &options, &mut budget).unwrap();
        let text = String::from_utf8(out).unwrap();
        assert_eq!(text.matches("missing variable-type").count(), sites);
        budget.used().work
    };
    let of = |uses| [1, 40].map(|sites| work(uses, sites));
    let ([few, few_all], [many, many_all]) = (of(1), of(200));
    assert!(many > few + 199 * 50, "{few} {many}");
    // The sites pay for their own flows, which are the same with more uses.
    let (one, other) = (few_all - few, many_all - many);
    assert!(one.abs_diff(other) < (many - few) / 4, "{one} {other}");
}

/// Programs whose variables have a type that the test knows. Each of their uses
/// calls a method that the type has, or one of any class after a cast. The
/// answer is the class that all the uses agree on, by a rule written apart, it
/// is never a proof, and it is wrong only where every use had a cast.
#[test]
fn generated_uses_agree_with_the_declared_type() {
    /// The parent of each class. The first one is below `TObject`.
    const PARENTS: [usize; 7] = [0, 0, 1, 0, 3, 3, 0];
    let above = |mut class: usize| {
        let mut line = vec![class];
        while PARENTS[class] != class {
            class = PARENTS[class];
            line.push(class);
        }
        line
    };
    let mut state = 0x9e37_79b9_u32;
    let mut random = |below: usize| {
        state ^= state << 13;
        state ^= state >> 17;
        state ^= state << 5;
        state as usize % below
    };
    // The variables with a class, those where it is wrong and those without
    // one, each counted by how many uses of ten have a cast.
    let mut counts = [[0; 3]; 4];
    for round in 0..60 {
        let casts = [0, 1, 3, 10][round % 4];
        let mut package = Package::new("app.bpl");
        let first = package.method();
        let object = package.class(Class {
            name: b"TObject",
            methods: &[first],
            ..Class::default()
        });
        let mut made: Vec<(Vmt, u32)> = Vec::new();
        for (class, &parent) in PARENTS.iter().enumerate() {
            let own = package.method();
            let name = format!("T{class}");
            let parent = made
                .get(parent)
                .map_or(object.cell, |(parent, _)| parent.cell);
            let vmt = package.class(Class {
                name: name.as_bytes(),
                parent,
                methods: &[first, own],
                size: 0x20,
                ..Class::default()
            });
            package.export(&format!("@App@{name}@"), vmt.vmt);
            package.export(&format!("@App@{name}@Show$qqrv"), own);
            made.push((vmt, own));
        }
        package.class(Class {
            name: b"TObject",
            ..Class::default()
        });
        let mut variables = Vec::new();
        for at in 0..12 {
            let slot = package.import("lib.bpl", &format!("@Lib@V{at}"));
            variables.push((slot, random(PARENTS.len()), Vec::new()));
        }
        for _ in 0..40 {
            let (slot, declared, uses) = &mut variables[random(12)];
            let line = above(*declared);
            let (class, cast) = match random(10) < casts {
                true => (random(PARENTS.len()), true),
                false => (line[random(line.len())], false),
            };
            uses.push((class, cast));
            let code: &[Code<'_>] = match random(3) {
                0 => &[Address(EAX_CELL, *slot), VALUE],
                // mov ecx, [slot]; push ebx; mov eax, [ecx]
                1 => &[
                    Bytes(&[0x8b]),
                    Address(0x0d, *slot),
                    Bytes(&[0x53, 0x8b, 0x01]),
                ],
                // mov eax, [slot]; mov ebx, [eax]; mov eax, ebx
                _ => &[Address(EAX_CELL, *slot), Bytes(&[0x8b, 0x18, 0x8b, 0xc3])],
            };
            put(&mut package, &[code, &[Call(made[class].1), RET]].concat());
        }
        let sites: Vec<_> = variables
            .iter()
            .map(|&(slot, ..)| {
                let pieces = [Address(EAX_CELL, slot), VALUE, TABLE, BY_EDX, RET];
                let (start, site) = put(&mut package, &pieces);
                package.export(&format!("@App@F{start:x}$qqrv"), start);
                site
            })
            .collect();
        let file = package.build();
        let run = ask(&[&file], &sites, &VcallOptions::default());
        for ((_, declared, uses), seen) in variables.iter().zip(run.answers) {
            let seen = seen.unwrap();
            assert_eq!(seen.level, "candidate");
            let agreed = uses
                .first()
                .filter(|(first, _)| uses.iter().all(|(one, _)| one == first));
            let count = &mut counts[round % 4];
            let Some((class, _)) = agreed else {
                assert_eq!(seen.missing, ["object-type"]);
                count[2] += 1;
                continue;
            };
            assert_eq!(seen.missing, ["variable-type"]);
            let below: Vec<_> = (0..PARENTS.len())
                .filter(|&other| above(other).contains(class))
                .map(|other| (0, u64::from(made[other].1), u64::from(made[other].0.vmt)))
                .collect();
            assert_eq!(seen.rows, below);
            let right = above(*declared).contains(class);
            assert!(right || uses.iter().all(|&(_, cast)| cast));
            count[0] += 1;
            count[1] += usize::from(!right);
        }
    }
    println!("casts of ten uses 0, 1, 3 and 10, with a class, wrong and without one {counts:?}");
    assert_eq!(counts[0][1], 0);
    assert!(counts[3][1] > 0);
}

/// The names of a variable are paid for before they are written, as those of a
/// function are.
#[test]
fn the_names_of_a_variable_are_paid_for_before_they_are_written() {
    let (name, module) = (&b"@App@M\xe9"[..], &b"li\xe9b.bpl"[..]);
    let text = |target, work: u64| {
        let limits = Budget::default().limits();
        let mut budget = Budget::new(crate::Limits { work, ..limits });
        let text = trace::variable(target, module, &mut budget);
        (text.ok(), budget.used().work)
    };
    let named = ImportTarget::Name { hint: 0, name };
    for (target, shown, names) in [
        (named, "@App@M\\xe9", name.len() as u64 + 10),
        (ImportTarget::Ordinal(7), "#7", 0),
    ] {
        let (whole, paid) = text(target, 1 << 40);
        let whole = whole.unwrap();
        assert_eq!(whole, format!("the variable {shown} of li\\xe9b.bpl"));
        assert_eq!(paid, 64 + names + module.len() as u64 + 11);
        assert!(whole.len() as u64 <= paid);
        assert!(text(target, paid).0.is_some());
        assert!(text(target, paid - 1).0.is_none());
    }
}
