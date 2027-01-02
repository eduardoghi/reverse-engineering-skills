//! What a routine receives in EAX, by its record in the RTTI or by its name.
//! Names are synthetic.

#![forbid(unsafe_code)]

use bpl_xref::abi::{EffectEvidence, SelfKind, SigCompleteness, Sourced};
use bpl_xref::classes::ClassWorld;
use bpl_xref::dataflow::HypothesisSet;
use bpl_xref::images::{CellTarget, ImageSet, ImageVa};
use bpl_xref::methods::MethodWorld;
use bpl_xref::program::{ProgramSet, Supposition};
use bpl_xref::types::{
    Alt, Class as TypeClass, ConflictSide, Entry, EntryReader, Level, TypeEvidence, Unknown,
};
use bpl_xref::{Budget, Limits, PeView, Va};

#[path = "support/class_images.rs"]
mod class_images;

use class_images::{Class, Method, Package, Param, Vmt};

struct Reader<'w, 's, 'a> {
    classes: &'w ClassWorld<'s, 'a>,
    entries: EntryReader<'w, 's, 'a>,
}

fn with_reader<R>(files: &[Vec<u8>], check: impl FnOnce(Reader<'_, '_, '_>) -> R) -> R {
    let mut budget = Budget::default();
    let views: Vec<_> = files
        .iter()
        .map(|file| PeView::parse(file, &mut budget).unwrap())
        .collect();
    let views: Vec<_> = views.iter().collect();
    let set = ImageSet::build(&views, &mut budget).unwrap();
    let classes = &ClassWorld::build(&set, &mut budget).unwrap();
    let methods = &MethodWorld::build(classes, &mut budget).unwrap();
    let entries = EntryReader::new(classes, methods, &mut budget).unwrap();
    check(Reader { classes, entries })
}

impl Reader<'_, '_, '_> {
    fn at(&mut self, image: usize, code: u32) -> String {
        let code = ImageVa {
            image,
            va: Va(u64::from(code)),
        };
        let entry = self.entries.at(code, None, &mut Budget::default()).unwrap();
        self.show(&entry)
    }

    /// The routine that the cell at `cell` leads to.
    fn called(&mut self, image: usize, cell: u32) -> String {
        let mut budget = Budget::default();
        let set = self.classes.set();
        let target = set.follow(image, Va(u64::from(cell)), &mut budget).unwrap();
        let entry = self
            .entries
            .called(image, target, None, &mut budget)
            .unwrap();
        self.show(&entry)
    }

    /// The level, the alternatives, what is missing, what is supposed and the
    /// register of the first parameter, with the module when only it supposes
    /// one.
    fn show(&self, entry: &Entry) -> String {
        let first = entry.first.map_or("?".to_owned(), |first| {
            let (register, missing, basis) = first.hint();
            let none = HypothesisSet::EMPTY;
            assert!(basis.values.is_empty() && basis.reach.is_empty());
            let given = basis.program.contains(Supposition::GivenModules);
            let known = match entry.eax.evidence() {
                TypeEvidence::Proven(own) | TypeEvidence::Candidate { basis: own, .. } => {
                    Some(own.program.contains(Supposition::GivenModules))
                }
                _ => None,
            };
            // Only a constructor is of an object and of a class, and whether it is that of a
            // helper says its register.
            let made = entry.eax.hint().is_some_and(|(found, _)| {
                let alts = found.alts().iter();
                let metas = alts.filter(|alt| matches!(alt, Alt::Meta { .. })).count();
                (1..found.alts().len()).contains(&metas)
            });
            let only = if given && known != Some(true) {
                " by given-modules"
            } else if made && known == Some(true) && !given {
                " without given-modules"
            } else {
                ""
            };
            if let Some(missing) = missing {
                let all = Supposition::ALL.into_iter().map(ProgramSet::of);
                let all = all.fold(ProgramSet::EMPTY, ProgramSet::union);
                assert_eq!(first.assert_under(HypothesisSet::ALL, all), None);
                let missing: Vec<_> = missing.iter().map(|missing| missing.as_str()).collect();
                return format!("{register:?}{only} without {}", missing.join("+"));
            }
            assert_eq!(first.assert_under(none, basis.program), Some(register));
            assert!(basis.program.contains(Supposition::Declared));
            for left in basis.program.iter() {
                let others = basis.program.iter().filter(|&other| other != left);
                let others = others.fold(ProgramSet::EMPTY, |set, other| {
                    set.union(ProgramSet::of(other))
                });
                assert_eq!(first.assert_under(none, others), None);
            }
            format!("{register:?}{only}")
        });
        let basis = |basis: bpl_xref::types::Basis| {
            assert!(basis.values.is_empty() && basis.reach.is_empty());
            let names: Vec<_> = basis.program.iter().map(Supposition::as_str).collect();
            names.join("+")
        };
        let Some((found, evidence)) = entry.eax.hint() else {
            return match entry.eax.evidence() {
                TypeEvidence::Unknown(why) => format!("{why:?}, {first}"),
                other => format!("{:?}, {first}", other_name(&other)),
            };
        };
        // Any caller can pass `nil`.
        assert!(found.nil());
        let alts: Vec<_> = found.alts().iter().map(|alt| self.alt(*alt)).collect();
        let alts = alts.join("|");
        match evidence {
            TypeEvidence::Proven(own) => {
                assert_eq!(entry.eax.level(), Level::Conditional);
                format!("{alts} by {}, {first}", basis(own))
            }
            TypeEvidence::Candidate {
                missing,
                basis: own,
            } => {
                let missing: Vec<_> = missing.iter().map(|missing| missing.as_str()).collect();
                format!(
                    "{alts}? without {} by {}, {first}",
                    missing.join("+"),
                    basis(own)
                )
            }
            other => panic!("{other:?}"),
        }
    }

    fn alt(&self, alt: Alt) -> String {
        let (kind, class) = match alt {
            Alt::Instance {
                class,
                exact: false,
            } => ("object", class),
            Alt::Meta {
                class,
                exact: false,
            } => ("class", class),
            other => panic!("{other:?}"),
        };
        let class = match class {
            TypeClass::Known(class) => {
                String::from_utf8(self.classes.entry(class).name.clone()).unwrap()
            }
            TypeClass::External(symbol) => {
                let symbol = self.entries.symbols().get(symbol);
                let text = |bytes: &[u8]| String::from_utf8(bytes.to_vec()).unwrap();
                format!("{}!{}", text(symbol.module), text(symbol.symbol))
            }
        };
        format!("{kind} {class}")
    }
}

fn other_name(evidence: &TypeEvidence) -> &'static str {
    match evidence {
        TypeEvidence::Conflict { .. } => "conflict",
        _ => "other",
    }
}

fn object(app: &mut Package, modern: bool) -> Vmt {
    app.class(Class {
        name: b"TObject",
        modern,
        ..Class::default()
    })
}

/// `TOne` of the unit `Unit`, exported, below `TObject`.
fn one(app: &mut Package, modern: bool, method_table: u32) -> Vmt {
    let root = object(app, modern);
    let class = app.class(Class {
        name: b"TOne",
        parent: root.cell,
        modern,
        method_table,
        ..Class::default()
    });
    app.export("@Unit@TOne@", class.vmt);
    class
}

/// The names of the routines and what the old and the new compilers say of
/// each.
const NAMES: [(&str, &str, &str); 14] = [
    (
        "@Unit@TOne@Run$qqrv",
        "object TOne by declared-types, EDX",
        "object TOne? without instance-method by declared-types, ?",
    ),
    (
        "@Unit@TOne@Run$qqrip17System@TMetaClass",
        "object TOne by declared-types, EDX",
        "object TOne? without instance-method by declared-types, ?",
    ),
    // The class can also be the first parameter of an instance method.
    (
        "@Unit@TOne@Add$qqrp17System@TMetaClass",
        "object TOne|class TOne by declared-types, ?",
        "object TOne|class TOne? without instance-method by declared-types, ?",
    ),
    (
        "@Unit@TOne@$bctr$qqrv",
        "object TOne|class TOne by declared-types, ECX",
        "object TOne|class TOne by declared-types, ECX",
    ),
    (
        "@Unit@TOne@$bdtr$qqrv",
        "object TOne by declared-types, ECX",
        "object TOne by declared-types, ECX",
    ),
    (
        "@Unit@TOne@Run$qqsv",
        "NotInRegister, ?",
        "NotInRegister, ?",
    ),
    ("@Unit@TOne@Run$qv", "NotInRegister, ?", "NotInRegister, ?"),
    ("@Unit@Run$qqrv", "NoSelf, EAX", "NoSelf, EAX"),
    ("@Unit@@Run$qqrv", "NoSignature, ?", "NoSignature, ?"),
    // A record has no VMT.
    ("@Unit@TRecord@Run$qqrv", "NotAClass, ?", "NotAClass, ?"),
    ("@Unit@TRecord@$bctr$qqri", "NotAClass, ?", "NotAClass, ?"),
    ("@Unit@Counter", "NoSignature, ?", "NoSignature, ?"),
    ("Run", "NoSignature, ?", "NoSignature, ?"),
    (
        "@Unit@%TList__1$i%@Add$qqri",
        "object TList<Integer> by declared-types, EDX",
        "object TList<Integer>? without instance-method by declared-types, ?",
    ),
];

#[test]
fn a_name_says_what_its_compiler_marks() {
    for modern in [false, true] {
        let mut app = Package::new("app.bpl");
        let class = one(&mut app, modern, 0);
        let list = app.class(Class {
            name: b"TList<Integer>",
            parent: class.cell,
            modern,
            ..Class::default()
        });
        app.export("@Unit@%TList__1$i%@", list.vmt);
        let codes = NAMES.map(|(name, ..)| {
            let code = app.method();
            app.export(name, code);
            code
        });
        let silent = app.method();
        with_reader(&[app.build()], |mut reader| {
            for ((name, old, new), code) in NAMES.into_iter().zip(codes) {
                let expected = if modern { new } else { old };
                assert_eq!(reader.at(0, code), expected, "{name} {modern}");
            }
            assert_eq!(reader.at(0, silent), "NoSignature, ?");
            assert_eq!(reader.at(0, 4), "NoSignature, ?");
        });
    }
}

/// The body tells apart the two readings of a name with a class first, and
/// nothing else of what the names say changes with it.
#[test]
fn the_body_settles_a_name_with_two_readings() {
    let say = |value, source| Some(Sourced { value, source });
    let body = EffectEvidence::BodyProven;
    let name = EffectEvidence::DecoratedName(SigCompleteness::Complete);
    let both = "object TOne|class TOne";
    for modern in [false, true] {
        let mut app = Package::new("app.bpl");
        one(&mut app, modern, 0);
        let [two, single, maker] = [
            "@Unit@TOne@Add$qqrp17System@TMetaClassi",
            "@Unit@TOne@Run$qqrv",
            "@Unit@TOne@$bctr$qqrp17System@TMetaClass",
        ]
        .map(|name| {
            let code = app.method();
            app.export(name, code);
            code
        });
        let mut user = Package::new("user.bpl");
        let slot = user.import("app.bpl", "@Unit@TOne@Add$qqrp17System@TMetaClassi");
        let far = user.import("far.bpl", "@Unit@TOne@Add$qqrp17System@TMetaClassi");
        with_reader(&[app.build(), user.build()], |mut reader| {
            let mut ask = |code, body| {
                let code = ImageVa {
                    image: 0,
                    va: Va(u64::from(code)),
                };
                let entry = reader
                    .entries
                    .at(code, body, &mut Budget::default())
                    .unwrap();
                reader.show(&entry)
            };
            let open = ask(two, None);
            assert!(open.starts_with(both), "{open}");
            // The effect repeats the names when the body says nothing.
            assert_eq!(ask(two, say(SelfKind::Ambiguous, name)), open);
            assert_eq!(ask(two, say(SelfKind::Instance, name)), open);
            assert_eq!(ask(two, say(SelfKind::Ambiguous, body)), open);
            let object = ask(two, say(SelfKind::Instance, body));
            let class = ask(two, say(SelfKind::MetaclassFirstParam, body));
            if modern {
                // An object and the class of a class method take the same
                // place, and without either the routine is static.
                assert_eq!((object, &*class), (open, "NoSelf, EAX"));
            } else {
                assert_eq!(object, "object TOne by declared-types, EDX");
                assert_eq!(class, "class TOne by declared-types, EDX");
            }
            for code in [single, maker] {
                let alone = ask(code, None);
                for value in [SelfKind::Instance, SelfKind::MetaclassFirstParam] {
                    assert_eq!(ask(code, say(value, body)), alone);
                }
            }
            if modern {
                return;
            }
            // Through an import too, but only when the routine is known.
            for (slot, expected) in [
                (slot, "object TOne by given-modules+declared-types, EDX"),
                (
                    far,
                    "object far.bpl!@Unit@TOne@|class far.bpl!@Unit@TOne@? without \
                     instance-method+not-a-helper by declared-types, ?",
                ),
            ] {
                let mut budget = Budget::default();
                let slot = Va(u64::from(slot));
                let target = reader.classes.set().follow(1, slot, &mut budget).unwrap();
                let body = say(SelfKind::Instance, body);
                let entry = reader.entries.called(1, target, body, &mut budget).unwrap();
                assert_eq!(reader.show(&entry), expected);
            }
        });
    }
}

/// Images whose classes do not settle the layout, which has as many of the old
/// compilers as of the new ones, say only what the names of both say.
#[test]
fn a_layout_that_the_classes_do_not_settle_says_no_kind() {
    // Whether each class of the image is of a new compiler.
    for (classes, old) in [
        (&[][..], false),
        (&[false, true], false),
        (&[true, false], false),
        (&[true, false, true], false),
        (&[false, true, false], true),
        (&[false], true),
    ] {
        let names = [
            "Run$qqri",
            "Add$qqrp17System@TMetaClassi",
            "$bctr$qqri",
            "$bdtr$qqrv",
        ];
        let mut app = Package::new("app.bpl");
        let parent = app.import("lib.bpl", "@Unit@TOne@");
        let slots = names.map(|name| app.import("lib.bpl", &format!("@Unit@TOne@{name}")));
        let codes = names.map(|name| {
            let code = app.method();
            app.export(&format!("@App@TMine@{name}"), code);
            code
        });
        // The one exported is the first of the layout that is read, which is
        // the old one when neither has more.
        let modern = classes.iter().filter(|&&modern| modern).count() > classes.len() / 2;
        let mut exported = false;
        for &class in classes {
            let made = app.class(Class {
                name: b"TMine",
                parent,
                modern: class,
                size: 48,
                ..Class::default()
            });
            if class == modern && !exported {
                app.export("@App@TMine@", made.vmt);
                exported = true;
            }
        }
        // Another image shows that `TOne` is no helper.
        let mut other = Package::new("other.bpl");
        let parent = other.import("lib.bpl", "@Unit@TOne@");
        other.class(Class {
            name: b"TBelow",
            parent,
            modern: true,
            size: 48,
            ..Class::default()
        });
        with_reader(&[app.build(), other.build()], |mut reader| {
            let by = if exported {
                "declared-types"
            } else {
                "given-modules+declared-types"
            };
            let answers = |class: &str, by: &str| {
                let both = format!("object {class}|class {class}");
                let lack = format!("? without instance-method by {by}, ?");
                let [run, add] = if old {
                    [
                        format!("object {class} by {by}, EDX"),
                        format!("{both} by {by}, ?"),
                    ]
                } else {
                    [format!("object {class}{lack}"), format!("{both}{lack}")]
                };
                let made = format!("{both} by {by}, ECX");
                [run, add, made, format!("object {class} by {by}, ECX")]
            };
            let far = slots.map(|slot| reader.called(0, slot));
            assert_eq!(far, answers("lib.bpl!@Unit@TOne@", by), "{classes:?}");
            if !exported {
                return;
            }
            let own = codes.map(|code| reader.at(0, code));
            assert_eq!(own, answers("TMine", "declared-types"), "{classes:?}");
            // Nor does the body, which tells the kind by the layout.
            for value in [SelfKind::Instance, SelfKind::MetaclassFirstParam] {
                let source = EffectEvidence::BodyProven;
                let code = ImageVa {
                    image: 0,
                    va: Va(u64::from(codes[1])),
                };
                let entry = reader
                    .entries
                    .at(
                        code,
                        Some(Sourced { value, source }),
                        &mut Budget::default(),
                    )
                    .unwrap();
                let shown = reader.show(&entry);
                let tied = 2 * classes.iter().filter(|&&modern| modern).count() == classes.len();
                assert_eq!(shown == own[1], tied || !old && value == SelfKind::Instance);
            }
        });
    }
}

/// The names and the VMT of the class have to be of one image.
#[test]
fn a_name_leads_only_to_the_class_of_its_own_image() {
    let mut app = Package::new("app.bpl");
    let class = one(&mut app, false, 0);
    let own = app.method();
    app.export("@Unit@TOne@Run$qqrv", own);
    let mut lib = Package::new("lib.bpl");
    object(&mut lib, false);
    let other = lib.method();
    lib.export("@Unit@TOne@Run$qqrv", other);
    // Two addresses with the name of one class.
    let mut twice = Package::new("twice.bpl");
    let first = one(&mut twice, false, 0);
    let second = twice.class(Class {
        name: b"TOne",
        parent: first.cell,
        ..Class::default()
    });
    twice.export("@Unit@TOne@", second.vmt);
    let code = twice.method();
    twice.export("@Unit@TOne@Run$qqrv", code);
    // The name of a class on something else.
    let mut odd = Package::new("odd.bpl");
    object(&mut odd, false);
    let place = odd.method();
    odd.export("@Unit@TOne@", place);
    odd.export("@Unit@TOne@Run$qqrv", place);
    assert_ne!(class, second);
    let files = [app.build(), lib.build(), twice.build(), odd.build()];
    with_reader(&files, |mut reader| {
        assert_eq!(reader.at(0, own), "object TOne by declared-types, EDX");
        assert_eq!(reader.at(1, other), "NotAClass, ?");
        assert_eq!(reader.at(2, code), "NotAClass, ?");
        assert_eq!(reader.at(3, place), "NotAClass, ?");
    });
}

/// A routine with two names is what both say.
#[test]
fn the_names_of_a_routine_are_joined() {
    let mut app = Package::new("app.bpl");
    let class = one(&mut app, false, 0);
    let two = app.class(Class {
        name: b"TTwo",
        parent: class.cell,
        ..Class::default()
    });
    app.export("@Unit@TTwo@", two.vmt);
    let [same, other, plain] = [(); 3].map(|()| app.method());
    app.export("@Unit@TOne@Run$qqrv", same);
    app.export("@Unit@TTwo@Run$qqrv", same);
    app.export("@Unit@TOne@Go$qqrv", other);
    app.export("@Unit@TTwo@$bdtr$qqrv", other);
    app.export("@Unit@TOne@Stop$qqrv", plain);
    app.export("@Unit@Stop$qqrv", plain);
    with_reader(&[app.build()], |mut reader| {
        let both = "object TOne|object TTwo by declared-types";
        assert_eq!(reader.at(0, same), format!("{both}, EDX"));
        assert_eq!(reader.at(0, other), format!("{both}, ?"));
        assert_eq!(reader.at(0, plain), "NoSelf, ?");
    });
}

const SELF: &str = "Self";

type Signature<'n> = Option<(u8, u32, &'n [Param<'n>])>;

#[test]
fn a_record_says_what_the_name_cannot() {
    let mut app = Package::new("app.bpl");
    let codes = [(); 13].map(|()| app.method());
    let info = app.class_type("TOne", 0);
    let other = app.interface_type("IOne", 0, [1; 16]);
    let untyped: &[Param<'_>] = &[(8, 0, 0, SELF), (0, 0, 1, "One")];
    let typed: &[Param<'_>] = &[(8, info.cell, 0, SELF)];
    let of_record: &[Param<'_>] = &[(9, other.cell, 0, SELF)];
    let unread: &[Param<'_>] = &[(8, 4, 0, SELF)];
    let bare: &[Param<'_>] = &[(0, 0, 0, "One")];
    let moved: &[Param<'_>] = &[(8, 0, 1, SELF)];
    let cases: [(u16, Signature<'_>, &str); 13] = [
        (1, Some((0, 0, bare)), "NoSelf, EAX"),
        (
            2,
            Some((0, 0, untyped)),
            "object TOne by declared-types, EDX",
        ),
        (2, Some((0, 0, typed)), "object TOne by declared-types, EDX"),
        (
            3,
            Some((0, 0, untyped)),
            "class TOne by declared-types, EDX",
        ),
        (
            4,
            Some((0, 0, untyped)),
            "object TOne|class TOne by declared-types, ECX",
        ),
        (5, Some((0, 0, typed)), "object TOne by declared-types, ECX"),
        // `Self` of a record.
        (2, Some((0, 0, of_record)), "NotAClass, EDX"),
        (2, Some((0, 0, unread)), "ClassNotRead, EDX"),
        (2, Some((0, 0, moved)), "NoSelf, ?"),
        // Without `Self` what is in EAX is another parameter.
        (2, Some((0, 0, bare)), "NoSelf, ?"),
        (2, Some((3, 0, untyped)), "NotInRegister, ?"),
        (2, None, "NotInRegister, ?"),
        (6, Some((0, 0, untyped)), "MethodKind, ?"),
    ];
    let mut index = 0;
    let described = cases.map(|(flags, signature, _)| {
        index += 1;
        Method {
            name: "Run",
            code: codes[index - 1],
            // The other flags are not of the kind.
            flags: flags | 0x88,
            signature,
            ..Method::default()
        }
    });
    let table = app.method_table(&[], &described);
    let class = one(&mut app, true, table);
    app.patch(info.info + 2 + 4, class.vmt);
    // Their names are those of instance methods.
    app.export("@Unit@TOne@Run$qqrv", codes[3]);
    app.export("@Unit@TOne@Run$qqri", codes[0]);
    with_reader(&[app.build()], |mut reader| {
        for ((_, _, expected), code) in cases.into_iter().zip(codes) {
            assert_eq!(reader.at(0, code), expected);
        }
    });
}

/// Records of two classes for one routine.
#[test]
fn records_that_disagree_on_the_kind_are_a_conflict() {
    let mut app = Package::new("app.bpl");
    let mixed = app.method();
    let own: &[Param<'_>] = &[(8, 0, 0, SELF)];
    let method = |code, flags| Method {
        name: "Run",
        code,
        flags,
        signature: Some((0, 0, own)),
        ..Method::default()
    };
    let table = app.method_table(&[], &[method(mixed, 2)]);
    let class = one(&mut app, true, table);
    let method_table = app.method_table(&[], &[method(mixed, 3)]);
    app.class(Class {
        name: b"TTwo",
        parent: class.cell,
        modern: true,
        method_table,
        ..Class::default()
    });
    with_reader(&[app.build()], |mut reader| {
        assert_eq!(reader.at(0, mixed), "\"conflict\", ?");
        let code = ImageVa {
            image: 0,
            va: Va(u64::from(mixed)),
        };
        let entry = reader
            .entries
            .at(code, None, &mut Budget::default())
            .unwrap();
        let TypeEvidence::Conflict { first, second } = entry.eax.evidence() else {
            panic!("{entry:?}")
        };
        let shown = [first, second].map(|side| {
            let ConflictSide::Typed { found, basis, .. } = side else {
                panic!("{side:?}")
            };
            assert_eq!(basis.program, ProgramSet::of(Supposition::Declared));
            found
                .alts()
                .iter()
                .map(|&alt| reader.alt(alt))
                .collect::<String>()
        });
        assert_eq!(shown, ["object TOne", "class TTwo"]);
    });
}

/// Two records of one routine are of one method only when all that they say
/// of it is the same. The class with the record is not, since a class can have
/// one for the method that reads a property of the class above it.
#[test]
fn records_of_two_methods_say_nothing() {
    let mut app = Package::new("app.bpl");
    let info = app.class_type("TOne", 0);
    let own: &[Param<'_>] = &[(8, info.cell, 0, SELF)];
    let untyped: &[Param<'_>] = &[(8, 0, 0, SELF)];
    let more: &[Param<'_>] = &[(8, info.cell, 0, SELF), (0, 0, 1, "One")];
    let run = ("Run", Some((0, 0, own)));
    let cases = [
        (run, run, "object TOne by declared-types, EDX"),
        (run, ("Walk", run.1), "NotOneMethod, ?"),
        (run, ("Run", Some((0, 0, more))), "NotOneMethod, ?"),
        (run, ("Run", Some((0, info.cell, own))), "NotOneMethod, ?"),
        (run, ("Run", None), "NotOneMethod, ?"),
        // Without the type each one is of the class that has the record.
        (
            ("Run", Some((0, 0, untyped))),
            ("Run", Some((0, 0, untyped))),
            "NotOneMethod, ?",
        ),
    ];
    let codes = cases.map(|_| app.method());
    let mut table = |second: bool| {
        let methods: Vec<_> = cases
            .iter()
            .zip(codes)
            .map(|(case, code)| {
                let (name, signature) = if second { case.1 } else { case.0 };
                Method {
                    name,
                    code,
                    flags: 2,
                    signature,
                    ..Method::default()
                }
            })
            .collect();
        app.method_table(&[], &methods)
    };
    let tables = [false, true].map(&mut table);
    let class = one(&mut app, true, tables[0]);
    app.patch(info.info + 2 + 4, class.vmt);
    app.class(Class {
        name: b"TTwo",
        parent: class.cell,
        modern: true,
        method_table: tables[1],
        ..Class::default()
    });
    with_reader(&[app.build()], |mut reader| {
        for ((one, two, expected), code) in cases.into_iter().zip(codes) {
            assert_eq!(reader.at(0, code), expected, "{} {}", one.0, two.0);
        }
    });
}

/// A name that cannot be read after its method says nothing against the
/// signature, and does not take the place of one.
#[test]
fn a_name_that_cannot_be_read_leaves_the_convention_to_the_signature() {
    let mut app = Package::new("app.bpl");
    let codes = [(); 2].map(|()| app.method());
    let own: &[Param<'_>] = &[(8, 0, 0, SELF)];
    let signatures = [Some((0, 0, own)), None];
    let methods: Vec<_> = codes
        .into_iter()
        .zip(signatures)
        .map(|(code, signature)| Method {
            name: "Run",
            code,
            flags: 2,
            signature,
            ..Method::default()
        })
        .collect();
    let table = app.method_table(&[], &methods);
    one(&mut app, true, table);
    app.export("@Unit@TOne@Run$q", codes[0]);
    app.export("@Unit@TOne@Run$qq", codes[1]);
    with_reader(&[app.build()], |mut reader| {
        let [signed, bare] = codes;
        assert_eq!(reader.at(0, signed), "object TOne by declared-types, EDX");
        assert_eq!(reader.at(0, bare), "NoSignature, ?");
    });
}

/// Each name is read by three walks over it, whatever it says.
#[test]
fn the_names_of_a_described_routine_are_paid() {
    let work = |length| {
        let mut app = Package::new("app.bpl");
        let code = app.method();
        let own: &[Param<'_>] = &[(8, 0, 0, SELF)];
        let method = Method {
            name: "Run",
            code,
            flags: 2,
            signature: Some((0, 0, own)),
            ..Method::default()
        };
        let table = app.method_table(&[], &[method]);
        one(&mut app, true, table);
        let name = format!("@Unit@TOne@{}$qqrv", "x".repeat(length));
        app.export(&name, code);
        with_reader(&[app.build()], |mut reader| {
            // A name of this length can be cut before its first parameter.
            let cut = OPEN_ONE.replace("TOne?", "TOne|class TOne?");
            assert_eq!(reader.at(0, code), cut);
            let code = ImageVa {
                image: 0,
                va: Va(u64::from(code)),
            };
            let mut budget = Budget::default();
            reader.entries.at(code, None, &mut budget).unwrap();
            budget.used().work
        })
    };
    assert!(work(3000) - work(1000) >= 3 * 2000);
}

/// What a name of a method of `TOne` says without a record.
const OPEN_ONE: &str = "object TOne? without instance-method by declared-types, ?";

/// Each name is read once and compared with every record.
#[test]
fn the_names_of_a_routine_are_paid_for_each_record() {
    let work = |names| {
        let mut app = Package::new("app.bpl");
        let code = app.method();
        let own: &[Param<'_>] = &[(8, 0, 0, SELF)];
        let run = "x".repeat(200);
        let methods = [(); 200].map(|()| Method {
            name: &run,
            code,
            flags: 2,
            signature: Some((0, 0, own)),
            ..Method::default()
        });
        let table = app.method_table(&[], &methods);
        one(&mut app, true, table);
        for name in 0..names {
            app.export(&format!("@Unit@TOne@N{name}$qqrv"), code);
        }
        with_reader(&[app.build()], |mut reader| {
            let code = ImageVa {
                image: 0,
                va: Va(u64::from(code)),
            };
            let mut budget = Budget::default();
            reader.entries.at(code, None, &mut budget).unwrap();
            let used = budget.used();
            // The list of the names stays for the next question.
            reader.entries.at(code, None, &mut budget).unwrap();
            let again = budget.used().memory_bytes - used.memory_bytes;
            assert!(again < used.memory_bytes);
            used.work
        })
    };
    let more = work(11) - work(1);
    // One comparison for each pair, and much less than one more reading.
    assert!((10 * 200 * 200..10 * 200 * 250).contains(&more), "{more}");
}

/// The class of a method is told from those of the arguments of a generic one,
/// at any depth.
#[test]
fn the_class_of_a_name_can_be_generic() {
    let symbols = [
        "@Unit@%TList__1$i%@",
        "@Unit@%TList__1$21Unit@%TPair__2$12Unit@TOther%%@",
        "@Unit@%TMap__1$44Unit@%TPair__2$26Unit@%TList__1$12Unit@TOne%%%@%TKeys$%@",
    ];
    let mut app = Package::new("app.bpl");
    let root = object(&mut app, true);
    let own: &[Param<'_>] = &[(8, 0, 0, SELF)];
    let codes = symbols.map(|symbol| {
        let codes = [(); 2].map(|()| app.method());
        let methods = codes.map(|code| Method {
            name: "Run",
            code,
            flags: 2,
            signature: Some((0, 0, own)),
            ..Method::default()
        });
        let method_table = app.method_table(&[], &methods);
        let class = app.class(Class {
            name: b"TOne",
            parent: root.cell,
            modern: true,
            method_table,
            ..Class::default()
        });
        app.export(symbol, class.vmt);
        app.export(&format!("{symbol}Run$qqrv"), codes[0]);
        app.export(&format!("{symbol}Walk$qqrv"), codes[1]);
        codes
    });
    with_reader(&[app.build()], |mut reader| {
        for [same, other] in codes {
            assert_eq!(reader.at(0, same), "object TOne by declared-types, EDX");
            assert_eq!(reader.at(0, other), OPEN_ONE);
        }
    });
}

/// The names of a routine have to be of the class of `Self`, and not of the one
/// that has the record. Without that class, the rest of them still counts.
#[test]
fn a_name_is_of_the_class_of_self() {
    let mut app = Package::new("app.bpl");
    let [above, below, unread, helped, other] = [(); 5].map(|()| app.method());
    let info = app.class_type("TOne", 0);
    let method = |code, params| Method {
        name: "Run",
        code,
        flags: 2,
        signature: Some((0, 0, params)),
        ..Method::default()
    };
    let own: &[Param<'_>] = &[(8, info.cell, 0, SELF)];
    let lost: &[Param<'_>] = &[(8, 4, 0, SELF)];
    let methods = [
        method(above, own),
        method(below, own),
        method(unread, lost),
        method(helped, lost),
        method(other, lost),
    ];
    let method_table = app.method_table(&[], &methods);
    let class = one(&mut app, true, 0);
    app.patch(info.info + 2 + 4, class.vmt);
    let two = app.class(Class {
        name: b"TTwo",
        parent: class.cell,
        modern: true,
        method_table,
        ..Class::default()
    });
    app.export("@Unit@TTwo@", two.vmt);
    app.export("@Unit@TOne@Run$qqrv", above);
    app.export("@Unit@TTwo@Run$qqrv", below);
    app.export("@Unit@TFar@Run$qqrv", unread);
    app.export("@Unit@TOne@Run$qqrv", helped);
    app.export("@Unit@TFar@Walk$qqrv", other);
    with_reader(&[app.build()], |mut reader| {
        assert_eq!(reader.at(0, above), "object TOne by declared-types, EDX");
        assert_eq!(reader.at(0, below), OPEN_ONE.replace("TOne", "TTwo"));
        for code in [unread, helped] {
            assert_eq!(reader.at(0, code), "ClassNotRead, EDX");
        }
        assert_eq!(reader.at(0, other), "NotAClass, ?");
    });
}

/// A record without the parameters leaves its side of the conflict without a
/// type, which does not say that the routine receives no object.
#[test]
fn a_side_of_a_conflict_without_a_type_is_not_known() {
    let mut app = Package::new("app.bpl");
    let code = app.method();
    let own: &[Param<'_>] = &[(8, 0, 0, SELF)];
    let mut table = |flags, signature| {
        let method = Method {
            code,
            flags,
            signature,
            ..Method::default()
        };
        app.method_table(&[], &[method])
    };
    let tables = [table(2, Some((0, 0, own))), table(3, None)];
    let class = one(&mut app, true, tables[0]);
    app.class(Class {
        name: b"TTwo",
        parent: class.cell,
        modern: true,
        method_table: tables[1],
        ..Class::default()
    });
    with_reader(&[app.build()], |mut reader| {
        let code = ImageVa {
            image: 0,
            va: Va(u64::from(code)),
        };
        let entry = reader.entries.at(code, None, &mut Budget::default());
        let entry = entry.unwrap();
        let TypeEvidence::Conflict { first, second } = entry.eax.evidence() else {
            panic!("{entry:?}")
        };
        assert!(matches!(first, ConflictSide::Typed { .. }));
        assert_eq!(second, ConflictSide::NotKnown);
    });
}

/// The object of the method of a helper is of the class that is helped.
#[test]
fn a_helper_does_not_give_its_own_class() {
    let own: &[Param<'_>] = &[(8, 0, 0, SELF)];
    for modern in [false, true] {
        for imported in [false, true] {
            let mut app = Package::new("app.bpl");
            let codes = [(); 3].map(|()| app.method());
            let root = object(&mut app, modern);
            let parent = if imported {
                app.import("rtl.bpl", "@System@TClassHelperBase@")
            } else {
                let base = app.class(Class {
                    name: b"TClassHelperBase",
                    parent: root.cell,
                    modern,
                    size: helper_size(modern),
                    ..Class::default()
                });
                base.cell
            };
            let info = app.class_type("TObject", root.vmt);
            let typed: &[Param<'_>] = &[(8, info.cell, 0, SELF)];
            let method = |code, params| Method {
                code,
                flags: 2,
                signature: Some((0, 0, params)),
                ..Method::default()
            };
            let method_table =
                app.method_table(&[], &[method(codes[1], own), method(codes[2], typed)]);
            let help = app.class(Class {
                name: b"THelp",
                parent,
                modern,
                size: helper_size(modern),
                method_table,
                ..Class::default()
            });
            let below = app.class(Class {
                name: b"TBelow",
                parent: help.cell,
                modern,
                size: helper_size(modern),
                ..Class::default()
            });
            app.export("@Unit@TBelow@", below.vmt);
            app.export("@Unit@TBelow@Run$qqrv", codes[0]);
            with_reader(&[app.build()], |mut reader| {
                let first = "EDX".to_owned();
                let by_name = if modern { "?" } else { "EDX" };
                assert_eq!(reader.at(0, codes[0]), format!("Helper, {by_name}"));
                if modern {
                    assert_eq!(reader.at(0, codes[1]), format!("Helper, {first}"));
                    // The record can say what the helper is of.
                    assert_eq!(
                        reader.at(0, codes[2]),
                        "object TObject by declared-types, EDX"
                    );
                }
            });
        }
    }
}

/// The constructor of a helper of a record receives no flag, so its first
/// parameter is not where that of a class has it.
#[test]
fn the_constructor_of_a_helper_of_a_record_has_no_flag() {
    for named in [true, false] {
        for described in [true, false] {
            let mut app = Package::new("app.bpl");
            let parent = app.import("rtl.bpl", "@System@TClassHelperBase@");
            let info = app.class_type("TPoint", 0);
            app.overwrite(info.info, &[14]);
            let code = app.method();
            let own: &[Param<'_>] = &[(8, info.cell, 0, SELF), (0, 0, 1, "Value")];
            let method = Method {
                name: "Create",
                code,
                flags: 4,
                signature: Some((0, 0, own)),
                ..Method::default()
            };
            let table = app.method_table(&[], &[method]);
            let help = app.class(Class {
                name: b"THelp",
                parent,
                modern: true,
                size: helper_size(true),
                method_table: if described { table } else { 0 },
                ..Class::default()
            });
            if named {
                app.export("@Unit@THelp@", help.vmt);
                app.export("@Unit@THelp@$bctr$qqri", code);
            }
            let expected = match (described, named) {
                (true, _) => "NotAClass, ?",
                (false, true) => "Helper, ?",
                (false, false) => "NoSignature, ?",
            };
            with_reader(&[app.build()], |mut reader| {
                assert_eq!(reader.at(0, code), expected);
            });
        }
    }
}

/// The name of the method of a class helper has the class of the helper, and
/// its record says the class that is helped. When nothing given shows that the
/// class is a helper, the record may be of another routine, so the name counts
/// too.
#[test]
fn the_record_of_a_helper_is_of_the_name_of_the_helper() {
    let size = helper_size(true);
    // The module of the class above the one with the records.
    let lib = |base: &str| {
        let mut lib = Package::new("lib.bpl");
        let root = object(&mut lib, true);
        let mut class = |name: &str, parent, size| {
            lib.class(Class {
                name: name.as_bytes(),
                parent,
                modern: true,
                size,
                ..Class::default()
            })
        };
        let base = class(base, root.cell, size);
        let above = class("TAbove", base.cell, size);
        let far = class("TFar", root.cell, 40);
        let info = lib.class_type("TFar", far.vmt);
        lib.export("@System@TClassHelperBase@", base.vmt);
        lib.export("@Unit@TAbove@", above.vmt);
        lib.export("@$xp$9Unit@TFar", info.info);
        lib.build()
    };
    for base in [true, false] {
        let mut app = Package::new("app.bpl");
        let parent = if base {
            app.import("lib.bpl", "@System@TClassHelperBase@")
        } else {
            app.import("lib.bpl", "@Unit@TAbove@")
        };
        let near = one(&mut app, true, 0);
        app.export("@App@TOne@", near.vmt);
        let near = app.class_type("TOne", near.vmt).cell;
        let far = app.import("lib.bpl", "@$xp$9Unit@TFar");
        let codes = [(); 4].map(|()| app.method());
        let own = [near, far].map(|kind| [(8, kind, 0, SELF)]);
        let methods = [(0, 2), (1, 2), (0, 4), (1, 4)];
        let methods = std::array::from_fn::<_, 4, _>(|at| Method {
            name: "Run",
            code: codes[at],
            flags: methods[at].1,
            signature: Some((0, 0, &own[methods[at].0])),
            ..Method::default()
        });
        // The name says the class of `Self` itself, so the helper does not matter.
        let itself = app.method();
        let own_name = Method {
            code: itself,
            ..methods[0]
        };
        let [run, far_run, made, far_made] = methods;
        let methods = [run, far_run, made, far_made, own_name];
        let method_table = app.method_table(&[], &methods);
        let help = app.class(Class {
            name: b"THelp",
            parent,
            modern: true,
            size,
            method_table,
            ..Class::default()
        });
        app.export("@App@THelp@", help.vmt);
        for (at, code) in codes.into_iter().enumerate() {
            let member = if at < 2 { "Run" } else { "$bctr" };
            app.export(&format!("@App@THelp@{member}$qqrv"), code);
        }
        app.export("@App@TOne@Run$qqrv", itself);
        let app = app.build();
        for files in [
            vec![app.clone()],
            vec![app.clone(), lib("TClassHelperBase")],
        ] {
            with_reader(&files, |mut reader| {
                let same = "object TOne by declared-types, EDX";
                assert_eq!(reader.at(0, itself), same);
            });
        }
        let shown = |files: &[Vec<u8>]| {
            with_reader(files, |mut reader| codes.map(|code| reader.at(0, code)))
        };
        let helped = [
            "object TOne by declared-types, EDX",
            "object TFar by given-modules+declared-types, EDX",
            "object TOne|class TOne by declared-types, ECX",
            "object TFar|class TFar by given-modules+declared-types, ECX",
        ];
        let given = shown(&[app.clone(), lib("TClassHelperBase")]);
        // The import of the class above every helper is enough, and any other
        // one needs its module.
        let expected = helped.map(|answer| {
            if base || answer.contains("given-modules") {
                answer.to_owned()
            } else {
                answer.replace("by ", "by given-modules+")
            }
        });
        assert_eq!(given, expected);
        let alone = shown(std::slice::from_ref(&app));
        if base {
            let [near, _, made, _] = helped;
            assert_eq!(alone, [near, "ClassNotRead, EDX", made, "ClassNotRead, ?"]);
            continue;
        }
        let open = "not-a-helper by declared-types, ECX without not-a-helper";
        assert_eq!(
            alone,
            [
                "object TOne|object THelp? without instance-method+not-a-helper by declared-types, ?"
                    .to_owned(),
                "ClassNotRead, ?".to_owned(),
                format!("object TOne|object THelp|class TOne|class THelp? without {open}"),
                "ClassNotRead, ?".to_owned(),
            ]
        );
        // The class is a common one, and none of the records is of its names.
        let plain = shown(&[app, lib("TPlain")]);
        let run = "object THelp? without instance-method by given-modules+declared-types, ?";
        let made = "object THelp|class THelp by given-modules+declared-types, ECX";
        assert_eq!(plain, [run, run, made, made]);
    }
}

/// What the record of the helper of a record says does not depend on whether
/// its class is known to be a helper.
#[test]
fn the_record_of_a_helper_of_a_record_stands_without_its_module() {
    let mut lib = Package::new("lib.bpl");
    let mut parent = object(&mut lib, true).cell;
    for (unit, name) in [("System", "TClassHelperBase"), ("Unit", "TAbove")] {
        let class = lib.class(Class {
            name: name.as_bytes(),
            parent,
            modern: true,
            size: helper_size(true),
            ..Class::default()
        });
        lib.export(&format!("@{unit}@{name}@"), class.vmt);
        parent = class.cell;
    }
    let mut app = Package::new("app.bpl");
    let parent = app.import("lib.bpl", "@Unit@TAbove@");
    let info = app.class_type("TPoint", 0);
    app.overwrite(info.info, &[14]);
    let code = app.method();
    let own: &[Param<'_>] = &[(8, info.cell, 0, SELF)];
    let method = Method {
        name: "Run",
        code,
        flags: 2,
        signature: Some((0, 0, own)),
        ..Method::default()
    };
    let method_table = app.method_table(&[], &[method]);
    let help = app.class(Class {
        name: b"THelp",
        parent,
        modern: true,
        size: helper_size(true),
        method_table,
        ..Class::default()
    });
    app.export("@App@THelp@", help.vmt);
    app.export("@App@THelp@Run$qqrv", code);
    let files = [app.build(), lib.build()];
    for given in [1, 2] {
        with_reader(&files[..given], |mut reader| {
            assert_eq!(reader.at(0, code), "NotAClass, EDX");
        });
    }
}

/// A constructor of two names supposes what each of them does.
#[test]
fn the_first_parameter_of_two_names_supposes_what_both_do() {
    let mut lib = Package::new("lib.bpl");
    let root = object(&mut lib, true);
    let above = lib.class(Class {
        name: b"TAbove",
        parent: root.cell,
        modern: true,
        size: 40,
        ..Class::default()
    });
    lib.export("@Unit@TAbove@", above.vmt);
    let lib = lib.build();
    for given in ["TFirst", "TSecond"] {
        let mut app = Package::new("app.bpl");
        let far = app.import("lib.bpl", "@Unit@TAbove@");
        let root = object(&mut app, true);
        let code = app.method();
        for name in ["TFirst", "TSecond"] {
            let class = app.class(Class {
                name: name.as_bytes(),
                parent: if name == given { far } else { root.cell },
                modern: true,
                size: helper_size(true),
                ..Class::default()
            });
            app.export(&format!("@App@{name}@"), class.vmt);
            app.export(&format!("@App@{name}@$bctr$qqrv"), code);
        }
        with_reader(&[app.build(), lib.clone()], |mut reader| {
            let answer = reader.at(0, code);
            assert!(
                answer.ends_with("by given-modules+declared-types, ECX"),
                "{given} {answer}"
            );
        });
    }
}

/// The order of the records of a routine does not matter.
#[test]
fn records_say_the_same_in_any_order() {
    const ORDERS: [[usize; 3]; 6] = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];
    // Two of a type that is not read, which every name can be of, and one that
    // is of a single name, or three of a routine without names.
    for (named, kinds, expected) in [
        (true, [4, 4, 4], "NotOneMethod, ?"),
        (true, [2, 2, 2], "NotOneMethod, ?"),
        (true, [2, 2, 3], "NotOneMethod, ?"),
        (false, [2, 2, 3], "\"conflict\", ?"),
        (false, [2, 2, 2], "NotOneMethod, ?"),
    ] {
        for order in ORDERS {
            let mut app = Package::new("app.bpl");
            let code = app.method();
            let lost: &[Param<'_>] = &[(8, 4, 0, SELF)];
            let more: &[Param<'_>] = &[(8, 4, 0, SELF), (0, 0, 2, "Value")];
            let own: &[Param<'_>] = &[(8, 0, 0, SELF)];
            let methods = order.map(|at| Method {
                name: "Run",
                code,
                flags: kinds[at],
                signature: Some((0, 0, [lost, more, own][at])),
                ..Method::default()
            });
            let table = app.method_table(&[], &methods);
            let class = one(&mut app, true, table);
            let two = app.class(Class {
                name: b"TTwo",
                parent: class.cell,
                modern: true,
                ..Class::default()
            });
            app.export("@Unit@TTwo@", two.vmt);
            if named {
                let member = if kinds[0] == 4 { "$bctr" } else { "Run" };
                for class in ["TOne", "TTwo"] {
                    app.export(&format!("@Unit@{class}@{member}$qqrv"), code);
                }
            }
            with_reader(&[app.build()], |mut reader| {
                assert_eq!(reader.at(0, code), expected, "{order:?}");
            });
        }
    }
}

/// Two classes can have the same record, and the names of the routine have to
/// be of both.
#[test]
fn equal_records_of_two_classes_say_the_same_in_any_order() {
    for helper_first in [false, true] {
        let mut app = Package::new("app.bpl");
        let base = app.import("rtl.bpl", "@System@TClassHelperBase@");
        let code = app.method();
        let class = one(&mut app, true, 0);
        let info = app.class_type("TOne", class.vmt);
        let own: &[Param<'_>] = &[(8, info.cell, 0, SELF)];
        for helper in [helper_first, !helper_first] {
            let method = Method {
                name: "Run",
                code,
                flags: 2,
                signature: Some((0, 0, own)),
                ..Method::default()
            };
            let method_table = app.method_table(&[], &[method]);
            let (name, parent, size) = if helper {
                (&b"THelp"[..], base, helper_size(true))
            } else {
                (&b"TBelow"[..], class.cell, 40)
            };
            let made = app.class(Class {
                name,
                parent,
                modern: true,
                size,
                method_table,
                ..Class::default()
            });
            if helper {
                app.export("@Unit@THelp@", made.vmt);
            }
        }
        for class in ["THelp", "TOne"] {
            app.export(&format!("@Unit@{class}@Run$qqrv"), code);
        }
        with_reader(&[app.build()], |mut reader| {
            assert_eq!(reader.at(0, code), "NotOneMethod, ?", "{helper_first}");
        });
    }
}

/// A class of another unit with the name of the class above every helper is a
/// common one, which its export tells, as in an image that exports nothing it
/// cannot be told.
#[test]
fn a_class_of_another_unit_is_not_above_every_helper() {
    let system = "@System@TClassHelperBase@";
    let other = "@Unit@TClassHelperBase@";
    for modern in [false, true] {
        for (symbols, common) in [
            (&[other][..], true),
            (&[system], false),
            (&[other, system], false),
            (&[system, other], false),
            (&[], false),
        ] {
            let mut app = Package::new("app.bpl");
            let root = object(&mut app, modern);
            let mut class = |name, parent| {
                app.class(Class {
                    name,
                    parent,
                    modern,
                    size: helper_size(modern),
                    ..Class::default()
                })
            };
            let base = class(b"TClassHelperBase", root.cell);
            let below = class(b"TBelow", base.cell);
            for symbol in symbols {
                app.export(symbol, base.vmt);
            }
            let code = app.method();
            app.export("@Unit@TBelow@", below.vmt);
            app.export("@Unit@TBelow@$bctr$qqrv", code);
            // `TObject` has a size of its own, so no line above is a helper.
            let expected = if common {
                "object TBelow|class TBelow by declared-types, ECX"
            } else {
                "Helper, ?"
            };
            with_reader(&[app.build()], |mut reader| {
                assert_eq!(reader.at(0, code), expected, "{symbols:?}");
            });
        }
    }
}

/// A routine of a module that was not given is only its name, and whether the
/// name is of a class is only known when an image imports the class.
#[test]
fn a_routine_of_a_missing_module_is_what_its_name_says() {
    for modern in [false, true] {
        let mut app = Package::new("app.bpl");
        let parent = app.import("Lib.bpl", "@Unit@TOne@");
        let names = [
            "@Unit@TOne@Run$qqrv",
            "@Unit@TOne@$bctr$qqrv",
            "@Unit@TTwo@Run$qqrv",
            "@Unit@TTwo@$bctr$qqrv",
            "@Unit@TOne@Run$qqsv",
            "@Unit@Run$qqrv",
            "@System@TClassHelperBase@Run$qqrv",
        ];
        let slots = names.map(|name| app.import("LIB.BPL", name));
        let ordinal = app.import_ordinal("lib.bpl", 7);
        app.class(Class {
            name: b"TMine",
            parent,
            modern,
            size: 40,
            ..Class::default()
        });
        with_reader(&[app.build()], |mut reader| {
            let one = "Lib.bpl!@Unit@TOne@";
            let two = "LIB.BPL!@Unit@TTwo@";
            let lack = "without instance-method+not-a-helper by declared-types, ?";
            let run = if modern {
                format!("object {one}? without instance-method by declared-types, ?")
            } else {
                format!("object {one} by declared-types, EDX")
            };
            let expected = [
                run,
                format!("object {one}|class {one} by declared-types, ECX"),
                // It can be a record, which has constructors too.
                format!("object {two}? {lack}"),
                format!("object {two}|class {two}? {lack}"),
                "NotInRegister, ?".to_owned(),
                "NoSelf, EAX".to_owned(),
                "Helper, ?".to_owned(),
            ];
            for (slot, expected) in slots.into_iter().zip(expected) {
                assert_eq!(reader.called(0, slot), expected);
            }
            assert_eq!(reader.called(0, ordinal), "NoSignature, ?");
            assert_eq!(reader.called(0, 4), "NoSignature, ?");
        });
    }
}

/// What leads to the routine is part of the answer.
#[test]
fn a_routine_of_a_given_module_supposes_the_module() {
    let mut lib = Package::new("lib.bpl");
    one(&mut lib, false, 0);
    let code = lib.method();
    lib.export("@Unit@TOne@Run$qqrv", code);
    let mut app = Package::new("app.bpl");
    let slot = app.import("lib.bpl", "@Unit@TOne@Run$qqrv");
    with_reader(&[app.build(), lib.build()], |mut reader| {
        assert_eq!(
            reader.called(0, slot),
            "object TOne by given-modules+declared-types, EDX"
        );
        let mut budget = Budget::default();
        let target = CellTarget::Unreadable;
        let entry = reader.entries.called(0, target, None, &mut budget).unwrap();
        assert_eq!(
            entry.eax.evidence(),
            TypeEvidence::Unknown(Unknown::NoSignature)
        );
    });
}

/// Where the first parameter is supposes the module too, when no type says it.
#[test]
fn the_first_parameter_of_a_given_module_supposes_the_module() {
    for modern in [false, true] {
        let mut lib = Package::new("lib.bpl");
        let [fixed, loose, made] = [(); 3].map(|()| lib.method());
        let method = Method {
            name: "Fixed",
            code: fixed,
            flags: 1,
            signature: Some((0, 0, &[])),
            ..Method::default()
        };
        let table = lib.method_table(&[], &[method]);
        let class = one(&mut lib, modern, if modern { table } else { 0 });
        let base = lib.class(Class {
            name: b"TClassHelperBase",
            parent: class.cell,
            modern,
            size: helper_size(modern),
            ..Class::default()
        });
        let help = lib.class(Class {
            name: b"THelp",
            parent: base.cell,
            modern,
            size: helper_size(modern),
            ..Class::default()
        });
        lib.export("@Unit@THelp@", help.vmt);
        let mut app = Package::new("app.bpl");
        let names = [
            ("@Unit@TOne@Fixed$qqrv", fixed),
            ("@Unit@Loose$qqri", loose),
            ("@Unit@THelp@$bctr$qqrv", made),
        ];
        let slots = names.map(|(name, code)| {
            lib.export(name, code);
            app.import("lib.bpl", name)
        });
        with_reader(&[app.build(), lib.build()], |mut reader| {
            let shown = slots.map(|slot| reader.called(0, slot));
            // Only a record says that a method is static.
            let fixed = if modern {
                "NoSelf, EAX by given-modules"
            } else {
                "object TOne by given-modules+declared-types, EDX"
            };
            let loose = "NoSelf, EAX by given-modules";
            assert_eq!(shown, [fixed, loose, "Helper, ?"]);
        });
    }
}

/// A type that is in another module supposes it.
#[test]
fn the_type_of_self_can_be_of_a_given_module() {
    let mut lib = Package::new("lib.bpl");
    let class = one(&mut lib, true, 0);
    let info = lib.class_type("TOne", class.vmt);
    lib.export("@$xp$9Unit@TOne", info.info);
    let mut app = Package::new("app.bpl");
    let slot = app.import("lib.bpl", "@$xp$9Unit@TOne");
    let code = app.method();
    let typed: &[Param<'_>] = &[(8, slot, 0, SELF)];
    let method = Method {
        code,
        flags: 2,
        signature: Some((0, 0, typed)),
        ..Method::default()
    };
    let method_table = app.method_table(&[], &[method]);
    app.class(Class {
        name: b"TObject",
        modern: true,
        method_table,
        ..Class::default()
    });
    let files = [app.build(), lib.build()];
    with_reader(&files, |mut reader| {
        assert_eq!(
            reader.at(0, code),
            "object TOne by given-modules+declared-types, EDX"
        );
    });
    with_reader(&files[..1], |mut reader| {
        assert_eq!(reader.at(0, code), "ClassNotRead, EDX");
    });
}

/// Every question stops at a budget one short of what it pays.
#[test]
fn a_question_that_the_budget_does_not_pay_has_no_answer() {
    let mut app = Package::new("app.bpl");
    one(&mut app, false, 0);
    let code = app.method();
    app.export("@Unit@TOne@Run$qqrv", code);
    with_reader(&[app.build()], |mut reader| {
        let code = ImageVa {
            image: 0,
            va: Va(u64::from(code)),
        };
        let mut budget = Budget::default();
        reader.entries.at(code, None, &mut budget).unwrap();
        let paid = budget.used().work;
        for work in 0..=paid {
            let mut budget = Budget::new(Limits {
                work,
                ..Limits::default()
            });
            let answer = reader.entries.at(code, None, &mut budget);
            assert_eq!(answer.is_ok(), work == paid, "{work}");
        }
    });
}

/// Many classes can name one table, so a routine can have any number of
/// records, and each one is paid even when it says nothing.
#[test]
fn every_record_of_a_routine_is_paid() {
    for flags in [0, 6, 7] {
        let mut app = Package::new("app.bpl");
        let code = app.method();
        let name = "x".repeat(200);
        let info = app.class_type("TOne", 0);
        let own: &[Param<'_>] = &[(8, info.cell, 0, SELF)];
        let methods: Vec<_> = (0..500)
            .map(|_| Method {
                code,
                flags,
                name: &name,
                signature: Some((0, 0, own)),
                ..Method::default()
            })
            .collect();
        let table = app.method_table(&[], &methods);
        let class = one(&mut app, true, table);
        app.patch(info.info + 2 + 4, class.vmt);
        app.class(Class {
            name: b"TTwo",
            parent: class.cell,
            modern: true,
            method_table: table,
            ..Class::default()
        });
        with_reader(&[app.build()], |mut reader| {
            assert_eq!(reader.at(0, code), "MethodKind, ?");
            let code = ImageVa {
                image: 0,
                va: Va(u64::from(code)),
            };
            let mut budget = Budget::default();
            reader.entries.at(code, None, &mut budget).unwrap();
            assert!(
                budget.used().work >= 3 * 200 * 1000,
                "{}",
                budget.used().work
            );
        });
    }
}

/// The size of an instance of `TClassHelperBase`, which is that of every
/// helper.
fn helper_size(modern: bool) -> u32 {
    if modern { 24 } else { 20 }
}

/// Without the module of its parent, a class with the size of a helper may be
/// one, and a class with data below the same import shows that it is not.
#[test]
fn a_class_below_an_import_is_a_helper_until_data_shows_otherwise() {
    const BELOW: &str = "object TBelow|class TBelow";
    const ABOVE: &str = "object lib.bpl!@Unit@TAbove@|class lib.bpl!@Unit@TAbove@";
    for modern in [false, true] {
        let size = helper_size(modern);
        // The size of another class of the same family, and one of the family
        // of another import.
        let app = |mine: Option<u32>, helps: bool| {
            let mut app = Package::new("app.bpl");
            let parent = app.import("lib.bpl", "@Unit@TAbove@");
            let other = app.import("lib.bpl", "@Unit@TOther@");
            let mut class = |name, parent, size| {
                app.class(Class {
                    name,
                    parent,
                    modern,
                    size,
                    ..Class::default()
                })
            };
            let below = class(b"TBelow", parent, size);
            class(b"TOther", other, 40);
            if let Some(size) = mine {
                class(b"TMine", if helps { below.cell } else { parent }, size);
            }
            app.export("@App@TBelow@", below.vmt);
            let code = app.method();
            app.export("@App@TBelow@$bctr$qqrv", code);
            let slot = app.import("LIB.bpl", "@Unit@TAbove@$bctr$qqrv");
            (app.build(), code, slot)
        };
        // Without the type of `Self`, it can be of a record, whose constructor
        // has no flag.
        let lack = "? without not-a-helper by declared-types, ECX without not-a-helper";
        let sure = " by declared-types, ECX";
        for (mine, end) in [
            (None, lack),
            (Some(size), lack),
            (Some(size + 4), sure),
            (Some(8), sure),
        ] {
            for deep in [false, true] {
                let (file, code, slot) = app(mine, deep);
                with_reader(&[file], |mut reader| {
                    assert_eq!(reader.at(0, code), format!("{BELOW}{end}"));
                    assert_eq!(reader.called(0, slot), format!("{ABOVE}{end}"));
                });
            }
        }
        // The parent in its module, a helper or not.
        let lib = |base: &[u8]| {
            let mut lib = Package::new("lib.bpl");
            let root = object(&mut lib, modern);
            let mut class = |name, parent| {
                lib.class(Class {
                    name,
                    parent,
                    modern,
                    size,
                    ..Class::default()
                })
            };
            let base = class(base, root.cell);
            let above = class(b"TAbove", base.cell);
            let other = class(b"TOther", root.cell);
            lib.export("@Unit@TAbove@", above.vmt);
            lib.export("@Unit@TOther@", other.vmt);
            let code = lib.method();
            lib.export("@Unit@TAbove@$bctr$qqrv", code);
            lib.build()
        };
        let (file, code, slot) = app(None, false);
        with_reader(&[file.clone(), lib(b"TClassHelperBase")], |mut reader| {
            assert_eq!(reader.at(0, code), "Helper, ?");
            assert_eq!(reader.called(0, slot), "Helper, ?");
        });
        let given = "by given-modules+declared-types, ECX";
        with_reader(&[file.clone(), lib(b"TPlain")], |mut reader| {
            assert_eq!(reader.at(0, code), format!("{BELOW} {given}"));
            let above = "object TAbove|class TAbove";
            assert_eq!(reader.called(0, slot), format!("{above} {given}"));
        });
        // Another module shows it by a class of its own.
        let mut user = Package::new("user.bpl");
        let parent = user.import("LIB.BPL", "@Unit@TAbove@");
        user.class(Class {
            name: b"TUser",
            parent,
            modern,
            size: 40,
            ..Class::default()
        });
        with_reader(&[file, user.build()], |mut reader| {
            assert_eq!(reader.at(0, code), format!("{BELOW} {given}"));
            assert_eq!(reader.called(0, slot), format!("{ABOVE} {given}"));
        });
    }
}

/// Whatever the order of the classes, each one finds what shows the class that
/// they are below.
#[test]
fn classes_below_many_imports_find_their_own() {
    let names = ["TD", "TB", "TE", "TA", "TC"].map(|name| format!("@Unit@{name}@"));
    let module = |file: &str, sizes: &[u32]| {
        let mut module = Package::new(file);
        let codes = names.each_ref().map(|name| {
            let parent = module.import("lib.bpl", name);
            let classes = sizes.iter().map(|&size| {
                module.class(Class {
                    name: name.trim_matches('@').as_bytes(),
                    parent,
                    modern: true,
                    size,
                    ..Class::default()
                })
            });
            let vmt = classes.collect::<Vec<_>>()[0].vmt;
            let symbol = format!("@App{name}");
            module.export(&symbol, vmt);
            let code = module.method();
            module.export(&format!("{symbol}$bdtr$qqrv"), code);
            code
        });
        (module.build(), codes)
    };
    // The first class of each import has the size of a helper.
    let helper = helper_size(true);
    let (small, codes) = module("small.bpl", &[helper]);
    let (large, own) = module("large.bpl", &[helper, 40]);
    with_reader(std::slice::from_ref(&small), |mut reader| {
        for code in codes {
            assert!(reader.at(0, code).contains("without not-a-helper"));
        }
    });
    with_reader(&[small, large], |mut reader| {
        for (code, own) in codes.into_iter().zip(own) {
            let shown = reader.at(0, code);
            assert!(
                shown.ends_with(" by given-modules+declared-types, ECX"),
                "{shown}"
            );
            let shown = reader.at(1, own);
            assert!(shown.ends_with(" by declared-types, ECX"), "{shown}");
        }
    });
}

/// A class with data below a given module shows what the parent of that module
/// is, also for a class of a third one.
#[test]
fn a_line_through_a_module_shows_the_import_above_it() {
    let module = |file: &str, name: &[u8], parent: [&str; 2], size| {
        let mut module = Package::new(file);
        let parent = module.import(parent[0], parent[1]);
        let class = module.class(Class {
            name,
            parent,
            modern: true,
            size,
            ..Class::default()
        });
        let symbol = format!("@Unit@{}@", std::str::from_utf8(name).unwrap());
        module.export(&symbol, class.vmt);
        let code = module.method();
        module.export(&format!("{symbol}$bdtr$qqrv"), code);
        (module.build(), code)
    };
    let (far, helper) = (["far.bpl", "@Unit@TFar@"], helper_size(true));
    let (third, code) = module("third.bpl", b"TThird", far, helper);
    let (lib, _) = module("lib.bpl", b"TMid", far, helper);
    let (app, _) = module("app.bpl", b"TApp", ["lib.bpl", "@Unit@TMid@"], 40);
    with_reader(&[third.clone(), lib.clone()], |mut reader| {
        assert!(reader.at(0, code).contains("without not-a-helper"));
    });
    with_reader(&[third, lib, app], |mut reader| {
        let given = "object TThird by given-modules+declared-types, ECX";
        assert_eq!(reader.at(0, code), given);
    });
}

/// A class of [`family`], with its module and the position of its parent in
/// the list, itself for the root.
#[derive(Clone, Copy)]
struct Kin {
    module: usize,
    parent: usize,
    helper: bool,
    size: u32,
}

/// Classes that keep the rules of the language, spread over the modules.
fn family(modern: bool, modules: usize, mut random: impl FnMut(u32) -> u32) -> Vec<Kin> {
    let helper = helper_size(modern);
    let mut classes = vec![Kin {
        module: modules - 1,
        parent: 0,
        helper: false,
        size: 4,
    }];
    classes.push(Kin {
        module: modules - 1,
        parent: 0,
        helper: true,
        size: helper,
    });
    for _ in 0..8 {
        let parent = random(classes.len() as u32) as usize;
        let above = classes[parent];
        let size = if above.helper || random(2) == 0 {
            helper.max(above.size)
        } else {
            helper.max(above.size) + 4
        };
        classes.push(Kin {
            module: random(above.module as u32 + 1) as usize,
            parent,
            helper: above.helper,
            size,
        });
    }
    classes
}

/// Giving one more module takes nothing from an answer that supposes none,
/// and no proof is of the method of a helper.
#[test]
fn no_module_changes_a_proof_that_supposes_none() {
    const MODULES: usize = 3;
    let name = |at| match at {
        0 => "TObject".to_owned(),
        1 => "TClassHelperBase".to_owned(),
        _ => format!("T{at}"),
    };
    let symbol = |at| match at {
        0 | 1 => format!("@System@{}@", name(at)),
        _ => format!("@Unit@{}@", name(at)),
    };
    let mut seed = 1u32;
    let mut random = |below: u32| {
        seed ^= seed << 13;
        seed ^= seed >> 17;
        seed ^= seed << 5;
        seed % below
    };
    let (mut alone, mut given, mut open) = (0, 0, 0);
    for round in 0..60 {
        let modern = round % 2 == 1;
        let classes = family(modern, MODULES, &mut random);
        let mut files: Vec<_> = (0..MODULES)
            .map(|at| Package::new(&format!("m{at}.bpl")))
            .collect();
        let mut made: Vec<Vmt> = Vec::new();
        let mut asked = Vec::new();
        for (at, kin) in classes.iter().enumerate() {
            let above = classes[kin.parent].module;
            let file = &mut files[kin.module];
            let parent = match at {
                0 => 0,
                _ if above == kin.module => made[kin.parent].cell,
                _ => file.import(&format!("m{above}.bpl"), &symbol(kin.parent)),
            };
            let class = file.class(Class {
                name: name(at).as_bytes(),
                parent,
                modern,
                size: kin.size,
                ..Class::default()
            });
            made.push(class);
            file.export(&symbol(at), class.vmt);
            let code = file.method();
            let routine = format!("{}$bctr$qqrv", symbol(at));
            file.export(&routine, code);
            asked.push((at, kin.module, code, false));
            for (user, file) in files[..kin.module].iter_mut().enumerate() {
                let slot = file.import(&format!("m{}.bpl", kin.module), &routine);
                asked.push((at, user, slot, true));
            }
        }
        let files: Vec<_> = files.iter().map(Package::build).collect();
        let answers = |modules: u32| {
            let given: Vec<_> = (0..MODULES).filter(|at| modules >> at & 1 != 0).collect();
            let chosen: Vec<_> = given.iter().map(|&at| files[at].clone()).collect();
            with_reader(&chosen, |mut reader| {
                let ask = |&(at, module, place, call): &(usize, usize, u32, bool)| {
                    let image = given.iter().position(|&given| given == module)?;
                    let shown = if call {
                        reader.called(image, place)
                    } else {
                        reader.at(image, place)
                    };
                    // The class has the same name in both ways to say it.
                    let far = format!("m{}.bpl!{}", classes[at].module, symbol(at));
                    Some(shown.replace(&far, &name(at)))
                };
                asked.iter().map(ask).collect::<Vec<_>>()
            })
        };
        let every: Vec<_> = (0..1 << MODULES).map(answers).collect();
        for (few, answers) in every.iter().enumerate() {
            for (at, answer) in answers.iter().enumerate() {
                let Some(answer) = answer else { continue };
                let class = asked[at].0;
                let proven = answer.starts_with("object") && !answer.contains('?');
                assert!(!(proven && classes[class].helper), "{answer}");
                if !proven {
                    open += 1;
                    continue;
                }
                if answer.contains("given-modules") {
                    given += 1;
                    continue;
                }
                alone += 1;
                // The image that has the routine shows all of it by itself.
                assert_eq!(every[1 << asked[at].1][at].as_ref(), Some(answer));
                for more in (few + 1..1 << MODULES).filter(|more| more & few == few) {
                    let other = every[more][at].as_ref().unwrap();
                    let other = other.replace("given-modules+", "");
                    assert_eq!(&other, answer, "round {round}, class {class}");
                }
            }
        }
    }
    assert!(
        alone > 100 && given > 100 && open > 100,
        "{alone} {given} {open}"
    );
}

/// A cycle of parents through another module changes nothing of what the
/// first one shows of its own classes.
#[test]
fn a_cycle_through_a_module_takes_nothing_from_its_image() {
    let mut app = Package::new("app.bpl");
    let parent = app.import("lib.bpl", "@Unit@TFar@");
    let mut class = |name, parent, size| {
        app.class(Class {
            name,
            parent,
            size,
            ..Class::default()
        })
    };
    let below = class(b"TBelow", parent, 20);
    let leaf = class(b"TLeaf", below.cell, 40);
    app.export("@App@TBelow@", below.vmt);
    app.export("@App@TLeaf@", leaf.vmt);
    let code = app.method();
    app.export("@App@TBelow@Run$qqrv", code);
    let mut lib = Package::new("lib.bpl");
    let parent = lib.import("app.bpl", "@App@TLeaf@");
    let far = lib.class(Class {
        name: b"TFar",
        parent,
        ..Class::default()
    });
    lib.export("@Unit@TFar@", far.vmt);
    let files = [app.build(), lib.build()];
    for given in [1, 2] {
        with_reader(&files[..given], |mut reader| {
            assert_eq!(reader.at(0, code), "object TBelow by declared-types, EDX");
        });
    }
}

/// The compiler leaves out the signature of a method that takes an open
/// array, and its name still has the convention.
#[test]
fn a_record_without_a_signature_takes_the_convention_of_its_name() {
    // A record that does not agree with one of the names is of another method.
    let own: &[Param<'_>] = &[(8, 0, 0, SELF)];
    for (signature, open) in [
        (None, "NotInRegister, ?"),
        (Some((0, 0, own)), "NotOneMethod, ?"),
    ] {
        check_names(signature, open);
    }
}

/// `open` is the answer for a routine with the name of the method and another
/// one. A record that is of no name leaves the answer to the name.
fn check_names(signature: Signature<'_>, open: &str) {
    let mut app = Package::new("app.bpl");
    let cases = [
        // The kind, the name in the record and the exported one.
        (4, "CreateFmt", "@Unit@TOne@$bctr$qqrpx14System@TVarRecxi"),
        (5, "Destroy", "@Unit@TOne@$bdtr$qqrv"),
        (2, "Add", "@Unit@TOne@Add$qqrpxixi"),
        (3, "Make", "@Unit@TOne@Make$qqrpxixi"),
        (1, "Fixed", "@Unit@TOne@Fixed$qqrpxixi"),
        (2, "Old", "@Unit@TOne@Old$qqsv"),
        (2, "Loose", "Loose"),
        // The record of a generic method has the address of another routine.
        (3, "Sort", "@Unit@InRange$qqriii"),
        (2, "Push", "@Unit@TOne@Pull$qqrv"),
        (2, "Create", "@Unit@TOne@$bctr$qqrv"),
        (4, "Make", "@Unit@TOne@Make$qqrv"),
        (5, "Free", "@Unit@TOne@Free$qqrv"),
        (2, "Find", "@Unit@TOne@FindAll$qqrv"),
        (2, "Get", "@Unit@TTwo@Get$qqrv"),
    ];
    let codes = cases.map(|(_, _, name)| {
        let code = app.method();
        app.export(name, code);
        code
    });
    // One name of another routine is enough, before or after the other one.
    let twice = [(); 2].map(|()| app.method());
    let same = "@Unit@TOne@Two$qqrv";
    let other = "@Unit@Two$qqrv";
    for (code, names) in twice.into_iter().zip([[same, other], [other, same]]) {
        for name in names {
            app.export(name, code);
        }
    }
    let bare = |(flags, name, _): &(u16, &'static str, &str), code| Method {
        name,
        code,
        flags: *flags,
        signature,
        ..Method::default()
    };
    let mut methods: Vec<_> = cases
        .iter()
        .zip(codes)
        .map(|(case, code)| bare(case, code))
        .collect();
    methods.extend(twice.map(|code| bare(&(2, "Two", ""), code)));
    let table = app.method_table(&[], &methods);
    let class = one(&mut app, true, table);
    let two = app.class(Class {
        name: b"TTwo",
        parent: class.cell,
        modern: true,
        ..Class::default()
    });
    app.export("@Unit@TTwo@", two.vmt);
    let mut user = Package::new("user.bpl");
    let parent = user.import("app.bpl", "@Unit@TOne@");
    user.class(Class {
        name: b"TMine",
        parent,
        modern: true,
        size: 40,
        ..Class::default()
    });
    let slot = user.import("app.bpl", cases[0].2);
    let files = [user.build(), app.build()];
    let made = "object TOne|class TOne by declared-types, ECX";
    with_reader(&files, |mut reader| {
        let expected = [
            made,
            "object TOne by declared-types, ECX",
            "object TOne by declared-types, EDX",
            "class TOne by declared-types, EDX",
            "NoSelf, EAX",
            "NotInRegister, ?",
            "NoSignature, ?",
            "NoSelf, EAX",
            OPEN_ONE,
            made,
            OPEN_ONE,
            OPEN_ONE,
            OPEN_ONE,
            &OPEN_ONE.replace("TOne", "TTwo"),
        ];
        for ((case, code), expected) in cases.iter().zip(codes).zip(expected) {
            assert_eq!(reader.at(1, code), expected, "{case:?}");
        }
        for code in twice {
            assert_eq!(reader.at(1, code), open);
        }
        let given = made.replace("by ", "by given-modules+");
        assert_eq!(reader.called(0, slot), given);
    });
    // Its module takes nothing from what the name says without it.
    with_reader(&files[..1], |mut reader| {
        let far = "app.bpl!@Unit@TOne@";
        let expected = format!("object {far}|class {far} by declared-types, ECX");
        assert_eq!(reader.called(0, slot), expected);
    });
}

/// The record of a generic method can have the address of a constructor. It
/// takes nothing from what the name says, with its module and without it.
#[test]
fn a_record_of_no_name_does_not_count() {
    let own: &[Param<'_>] = &[(8, 0, 0, SELF)];
    let generic = |flags| {
        let params = if flags == 1 { &[] } else { own };
        ("Cast", flags, Some((0, 0, params)))
    };
    let made = ("Create", 4, Some((0, 0, own)));
    let bare = ("Create", 4, None);
    let more: &[Param<'_>] = &[(8, 0, 0, SELF), (0, 0, 2, "One")];
    let cases: [&[(&str, u16, Signature<'_>)]; 8] = [
        &[],
        &[generic(1)],
        &[generic(2), made],
        &[made, generic(3)],
        &[generic(6), generic(3)],
        &[bare, generic(2)],
        // Two that the name can be of say no more than it does.
        &[made, ("Make", 4, Some((0, 0, more)))],
        &[made, bare, generic(2)],
    ];
    for records in cases {
        let mut lib = Package::new("lib.bpl");
        let code = lib.method();
        let methods: Vec<_> = records
            .iter()
            .map(|&(name, flags, signature)| Method {
                name,
                code,
                flags,
                signature,
                ..Method::default()
            })
            .collect();
        let table = lib.method_table(&[], &methods);
        one(&mut lib, true, table);
        lib.export("@Unit@TOne@$bctr$qqrpxixi", code);
        let mut app = Package::new("app.bpl");
        let parent = app.import("lib.bpl", "@Unit@TOne@");
        app.class(Class {
            name: b"TMine",
            parent,
            modern: true,
            size: 48,
            ..Class::default()
        });
        let slot = app.import("lib.bpl", "@Unit@TOne@$bctr$qqrpxixi");
        let files = [app.build(), lib.build()];
        let told = |class: &str| format!("object {class}|class {class} by declared-types, ECX");
        with_reader(&files[..1], |mut reader| {
            assert_eq!(reader.called(0, slot), told("lib.bpl!@Unit@TOne@"));
        });
        with_reader(&files, |mut reader| {
            assert_eq!(reader.at(1, code), told("TOne"), "{records:?}");
        });
    }
}

/// Two names of different methods, each with its record.
#[test]
fn records_of_names_that_disagree_say_nothing() {
    let mut app = Package::new("app.bpl");
    let code = app.method();
    let own: &[Param<'_>] = &[(8, 0, 0, SELF)];
    let methods = ["Run", "Walk"].map(|name| Method {
        name,
        code,
        flags: 2,
        signature: Some((0, 0, own)),
        ..Method::default()
    });
    let table = app.method_table(&[], &methods);
    one(&mut app, true, table);
    app.export("@Unit@TOne@Run$qqrv", code);
    app.export("@Unit@TOne@Walk$qqrv", code);
    with_reader(&[app.build()], |mut reader| {
        assert_eq!(reader.at(0, code), "NotOneMethod, ?");
    });
}

/// Two methods with one name leave the kind to the name, which does not have
/// it.
#[test]
fn records_that_every_name_can_be_of_leave_the_answer_to_the_name() {
    let mut app = Package::new("app.bpl");
    let codes = [(); 2].map(|()| app.method());
    let own: &[Param<'_>] = &[(8, 0, 0, SELF)];
    let method = |code, flags| Method {
        name: "Run",
        code,
        flags,
        signature: Some((0, 0, own)),
        ..Method::default()
    };
    let [named, open] = codes;
    let methods = [
        method(named, 2),
        method(named, 3),
        method(open, 2),
        method(open, 3),
    ];
    let table = app.method_table(&[], &methods);
    one(&mut app, true, table);
    app.export("@Unit@TOne@Run$qqrv", named);
    with_reader(&[app.build()], |mut reader| {
        assert_eq!(reader.at(0, named), OPEN_ONE);
        assert_eq!(reader.at(0, open), "\"conflict\", ?");
    });
}

/// A class with data is a common one, also with the name of the class above
/// every helper or below it, and giving its module does not change that.
#[test]
fn a_class_with_data_is_no_helper_whatever_its_line() {
    for modern in [false, true] {
        for homonym in [false, true] {
            let mut lib = Package::new("lib.bpl");
            let root = object(&mut lib, modern);
            let base = lib.class(Class {
                name: b"TClassHelperBase",
                parent: root.cell,
                modern,
                size: if homonym { 8 } else { helper_size(modern) },
                ..Class::default()
            });
            let class = if homonym {
                base
            } else {
                lib.class(Class {
                    name: b"TFar",
                    parent: base.cell,
                    modern,
                    size: 40,
                    ..Class::default()
                })
            };
            let made = lib.method();
            lib.export("@Unit@TFar@", class.vmt);
            lib.export("@Unit@TFar@$bctr$qqrv", made);
            let mut app = Package::new("app.bpl");
            let parent = app.import("lib.bpl", "@Unit@TFar@");
            let below = app.class(Class {
                name: b"TMine",
                parent,
                modern,
                size: 48,
                ..Class::default()
            });
            let own = app.method();
            app.export("@App@TMine@", below.vmt);
            app.export("@App@TMine@$bctr$qqrv", own);
            let slot = app.import("lib.bpl", "@Unit@TFar@$bctr$qqrv");
            let files = [app.build(), lib.build()];
            let told = |class: &str, by: &str| format!("object {class}|class {class} by {by}, ECX");
            let mine = told("TMine", "declared-types");
            with_reader(&files[..1], |mut reader| {
                let far = told("lib.bpl!@Unit@TFar@", "declared-types");
                assert_eq!(reader.called(0, slot), far);
                assert_eq!(reader.at(0, own), mine);
            });
            with_reader(&files, |mut reader| {
                let name = if homonym { "TClassHelperBase" } else { "TFar" };
                let far = told(name, "declared-types");
                assert_eq!(reader.at(1, made), far);
                assert_eq!(reader.at(0, own), mine);
            });
        }
    }
}

/// A signature that is there and cannot be read is not one that was left out.
#[test]
fn a_damaged_signature_does_not_take_the_convention_of_the_name() {
    let mut app = Package::new("app.bpl");
    let code = app.method();
    app.export("@Unit@TOne@Run$qqrv", code);
    let moved: &[Param<'_>] = &[(8, 0, 5, SELF)];
    let method = Method {
        name: "Run",
        code,
        flags: 2,
        signature: Some((0, 0, moved)),
        ..Method::default()
    };
    let table = app.method_table(&[], &[method]);
    one(&mut app, true, table);
    with_reader(&[app.build()], |mut reader| {
        assert_eq!(reader.at(0, code), "NotInRegister, ?");
    });
}

/// The names of the routines that run with a unit and of the operators of a
/// record are in the form of those of a method.
#[test]
fn a_name_without_self_gives_no_object() {
    for modern in [false, true] {
        let mut app = Package::new("app.bpl");
        one(&mut app, modern, 0);
        let parent = app.import("lib.bpl", "@Unit@TFar@");
        app.class(Class {
            name: b"TMine",
            parent,
            modern,
            size: 40,
            ..Class::default()
        });
        let members = ["$bcctr$qqrv", "$bcdtr$qqrv", "_op_Implicit$qqrrxi"];
        let places = members.map(|member| {
            let code = app.method();
            app.export(&format!("@Unit@TOne@{member}"), code);
            (code, app.import("lib.bpl", &format!("@Unit@TFar@{member}")))
        });
        with_reader(&[app.build()], |mut reader| {
            for (code, slot) in places {
                assert_eq!(reader.at(0, code), "NoSelf, ?");
                assert_eq!(reader.called(0, slot), "NoSelf, ?");
            }
        });
    }
}
