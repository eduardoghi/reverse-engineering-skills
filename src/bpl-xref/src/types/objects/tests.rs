//! The rules over lists made by hand. Names are synthetic.

use super::super::{Class, ConflictSide, Level, Missing};
use super::allocators::STEP_WORK;
use super::calls::PLAIN;
use super::*;
use crate::Limits;
use crate::cfg::{CfgResource, UnresolvedReason, search_work, sort_work};
use crate::class_images::{BASE, Class as ClassParts, Method, Package, Vmt};
use crate::dataflow::{Arguments, Unfollowed};
use crate::dataflow::{Definitions, DegradeCause, GivesBack, Hypothesis, HypothesisSet};
use crate::images::ImageSet;
use crate::locate::Exhaustion;
use crate::program::Supposition;
use crate::rtti::section_work;
use crate::symbols::{Relocations, TableState};
use crate::values::{NotAnalyzed, Refusal};
use crate::x86::Decoder;
use crate::{PeView, test_alloc};

/// The function of the lists that do not look at it.
const FUNCTION: u32 = BASE;

fn site(at: u32, reg: Gpr) -> DefSite {
    DefSite::Operation(Va(u64::from(at)), reg)
}

/// The definitions of EAX by the instructions `ats`.
fn from(ats: &[u32]) -> Reaching {
    let mut sites: Vec<_> = ats.iter().map(|&at| site(at, EAX)).collect();
    sites.sort_unstable();
    Reaching {
        from: Definitions::of(&sites),
        values: HypothesisSet::EMPTY,
    }
}

fn entry(reg: Gpr) -> Reaching {
    Reaching {
        from: Definitions::One(DefSite::Entry(reg)),
        values: HypothesisSet::EMPTY,
    }
}

/// What any of `sites`, which are in order, leaves.
fn any_of(sites: &[DefSite]) -> Reaching {
    Reaching {
        from: Definitions::of(sites),
        values: HypothesisSet::EMPTY,
    }
}

/// `Self` in the body of a constructor whose call of `ClassCreate` is at `at`.
fn past(at: u32) -> Reaching {
    any_of(&[DefSite::Entry(EAX), site(at, EAX)])
}

fn constant(value: u32) -> Origin {
    Origin::Constant {
        value,
        part: Part::Full,
        address: true,
    }
}

fn cell(at: u32) -> Origin {
    Origin::Cell {
        at: Va(u64::from(at)),
        address: true,
    }
}

fn load(base: Reaching, disp: i32) -> Origin {
    Origin::Load { base, disp }
}

/// Where the flag of a call is written, apart from the definitions of EAX.
const FLAG: u32 = 0x9000;

/// The definition of `mov dl, value`.
fn flag(value: u8) -> (DefSite, Origin) {
    let origin = Origin::Constant {
        value: value.into(),
        part: Part::Low8,
        address: false,
    };
    (site(FLAG + u32::from(value), EDX), origin)
}

/// Where `mov dh, 1` is.
const HIGH: u32 = FLAG + 0x100;

fn flagged(values: &[u8]) -> Reaching {
    let sites: Vec<_> = values.iter().map(|&value| flag(value).0).collect();
    Reaching {
        from: Definitions::of(&sites),
        values: HypothesisSet::EMPTY,
    }
}

fn call(target: u32, eax: Reaching, edx: Reaching) -> Origin {
    Origin::Call {
        target: Target::Local(target - BASE),
        arguments: Some(Arguments {
            eax,
            edx,
            gives_eax: crate::dataflow::GivesBack::Unknown,
        }),
    }
}

fn asked(read: Reaching) -> AskedValue {
    AskedValue {
        read,
        reach: HypothesisSet::EMPTY,
        program: ProgramSet::EMPTY,
    }
}

/// The origins `origins`, each one of EAX at its address, with those of the
/// entry and the flags.
fn list(function: u32, reads: &[Reaching], origins: &[(u32, Origin)]) -> Trace {
    let mut all: Vec<_> = origins
        .iter()
        .map(|&(at, origin)| (site(at, EAX), origin))
        .collect();
    all.extend([EAX, ECX, EDX].map(|reg| (DefSite::Entry(reg), Origin::Entry)));
    all.extend([0, 1, 2, 0x7F, 0x80, 0xFF].map(flag));
    let high = Origin::Constant {
        value: 1,
        part: Part::High8,
        address: false,
    };
    all.push((site(HIGH, EDX), high));
    Trace::new(
        Va(u64::from(function)),
        reads.iter().copied().map(asked).collect(),
        all,
        &mut Budget::default(),
    )
    .unwrap()
}

struct Ready<'w, 's, 'a> {
    objects: ObjectReader<'w, 's, 'a>,
    classes: &'w ClassWorld<'s, 'a>,
}

fn with_reader<R>(files: &[Vec<u8>], check: impl FnOnce(Ready<'_, '_, '_>) -> R) -> R {
    let mut budget = Budget::default();
    let views: Vec<_> = files
        .iter()
        .map(|file| PeView::parse(file, &mut budget).unwrap())
        .collect();
    let views: Vec<_> = views.iter().collect();
    let set = ImageSet::build(&views, &mut budget).unwrap();
    let world = ClassWorld::build(&set, &mut budget).unwrap();
    let methods = MethodWorld::build(&world, &mut budget).unwrap();
    check(Ready {
        objects: ObjectReader::new(&world, &methods, &mut budget)
            .unwrap()
            .with_variables(true),
        classes: &world,
    })
}

impl Ready<'_, '_, '_> {
    fn answers(&mut self, trace: &Trace) -> Vec<TypeAnswer> {
        let mut budget = Budget::default();
        let objects = self.objects.read(0, trace, &mut budget).unwrap();
        (0..objects.len()).map(|at| *objects.get(at)).collect()
    }

    /// The answer to the only question.
    fn answer(&mut self, trace: &Trace) -> String {
        let [answer] = self.answers(trace)[..] else {
            panic!()
        };
        self.show(&answer)
    }

    /// That of the value of EAX that the last of `origins` makes, in a
    /// function without a name.
    fn last(&mut self, origins: &[(u32, Origin)]) -> String {
        let last = origins.last().unwrap().0;
        self.answer(&list(FUNCTION, &[from(&[last])], origins))
    }

    fn show(&self, answer: &TypeAnswer) -> String {
        let Some((found, evidence)) = answer.hint() else {
            return match answer.evidence() {
                TypeEvidence::Unknown(why) => format!("{why:?}"),
                TypeEvidence::Conflict { first, second } => {
                    let side = |side| match side {
                        ConflictSide::Typed { found, .. } => self.alternatives(&found),
                        ConflictSide::NotKnown => "?".to_owned(),
                    };
                    format!("{} against {}", side(first), side(second))
                }
                other => format!("{other:?}"),
            };
        };
        let mut shown = self.alternatives(found);
        let basis = match evidence {
            TypeEvidence::Proven(basis) => basis,
            TypeEvidence::Candidate { missing, basis } => {
                for missing in missing.iter() {
                    shown += &format!(" without {}", missing.as_str());
                }
                basis
            }
            _ => panic!("{evidence:?}"),
        };
        for (word, set) in [("values", basis.values), ("reach", basis.reach)] {
            for hypothesis in set.iter() {
                shown += &format!(" {word} {}", hypothesis.as_str());
            }
        }
        for supposition in basis.program.iter() {
            shown += &format!(" +{}", supposition.as_str());
        }
        shown
    }

    fn alternatives(&self, found: &Type) -> String {
        let mut shown: Vec<_> = found
            .alts()
            .iter()
            .map(|alt| {
                let (word, class, exact) = match *alt {
                    Alt::Instance { class, exact } => ("", class, exact),
                    Alt::Meta { class, exact } => ("class ", class, exact),
                    Alt::Interface(_) => return "interface".to_owned(),
                    Alt::Table(_) => return "table".to_owned(),
                    Alt::Variable(class) => ("variable ", class, false),
                };
                let name = match class {
                    Class::Known(class) => &self.classes.entry(class).name,
                    Class::External(symbol) => self.objects.entries().symbols().get(symbol).symbol,
                };
                let name = String::from_utf8_lossy(name);
                format!("{word}{}{name}", if exact { "=" } else { "" })
            })
            .collect();
        if found.nil() {
            shown.push("nil".to_owned());
        }
        shown.join(" | ")
    }
}

/// Where the size of the objects is among the fields of a class.
const SIZE: u32 = 4 * 9;

struct Classes {
    root: Vmt,
    one: Vmt,
    two: Vmt,
    leaf: Vmt,
    other: Vmt,
    plain: u32,
}

/// The stub of the import of `slot`.
fn jump(app: &mut Package, slot: u32) -> u32 {
    let code = app.put(&[0xFF, 0x25]);
    app.pointer(slot);
    code
}

/// `before`, a call of `routine` and `after`.
fn calling(app: &mut Package, before: &[u8], routine: u32, after: &[u8]) -> u32 {
    let code = app.put(before);
    let next = app.put(&[0xE8]) + 5;
    app.put(&routine.wrapping_sub(next).to_le_bytes());
    app.put(after);
    code
}

/// `TObject`, `TOne`, `TTwo` below it, `TLeaf` below that, and `TOther`. Each
/// has 0x20 bytes and the `NewInstance` of `TObject`, except `TOther`, whose
/// is its own. `TOne` publishes a `TTwo` at 8 and `TTwo` a `TOne` at 0xC.
fn classes(app: &mut Package) -> Classes {
    let plain = app.method();
    let own = calling(app, &[], plain, &[0xC3]);
    let class = |app: &mut Package, name, parent, fields, allocator| {
        let class = app.class(ClassParts {
            name,
            parent,
            fields,
            inherited: &[0, 0, allocator],
            ..ClassParts::default()
        });
        app.patch(class.cell + SIZE, 0x20);
        class
    };
    let root = class(app, b"TObject", 0, 0, plain);
    // The fields name cells of classes that come after them.
    let to_two = app.fields(&[(8, "Two", 0)]);
    let one = class(app, b"TOne", root.cell, to_two, plain);
    let to_one = app.fields(&[(0xC, "One", one.cell)]);
    let two = class(app, b"TTwo", one.cell, to_one, plain);
    app.patch(to_two - 4, two.cell);
    let leaf = class(app, b"TLeaf", two.cell, 0, plain);
    let other = class(app, b"TOther", root.cell, 0, own);
    Classes {
        root,
        one,
        two,
        leaf,
        other,
        plain,
    }
}

/// The table of an interface is what its pointer points at, and nothing past
/// it is one.
#[test]
fn only_the_start_of_an_interface_is_its_table() {
    let mut app = Package::new("app.bpl");
    classes(&mut app);
    app.interface_type("IOne", 0, [7; 16]);
    app.put(b"Unit");
    let method = app.method();
    let name = "@Unit@Run$qqr36System@%DelphiInterface$t9Unit@IOne%";
    app.export(name, method);
    with_reader(&[app.build()], |reader| {
        let interfaces = Interfaces::default();
        let methods = MethodWorld::build(reader.classes, &mut Budget::default()).unwrap();
        let asked = |given, origins: &[(u32, Origin)], read| {
            let objects = ObjectReader::new(reader.classes, &methods, &mut Budget::default());
            let mut reader = Ready {
                objects: objects.unwrap().with_interfaces(given),
                classes: reader.classes,
            };
            reader.answer(&list(method, &[read], origins))
        };
        let start = [(1, load(entry(EAX), 0))];
        let given = Some(&interfaces);
        assert_eq!(
            asked(given, &[], entry(EAX)),
            "interface | nil +declared-types"
        );
        assert_eq!(asked(given, &start, from(&[1])), "table +declared-types");
        assert_eq!(asked(None, &start, from(&[1])), "Interface");
        for past in [4, -4] {
            let table = [(1, load(entry(EAX), past))];
            let seen = asked(given, &table, from(&[1]));
            assert!(!seen.contains("table"), "{past} {seen}");
        }
    });
}

#[test]
fn a_constant_is_nil_or_a_class_only_as_an_address() {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    with_reader(&[app.build()], |mut reader| {
        assert_eq!(reader.last(&[(1, constant(0))]), "nil");
        let vmt = made.one.vmt;
        assert_eq!(reader.last(&[(1, constant(vmt))]), "class =TOne");
        assert_eq!(reader.last(&[(1, constant(vmt + 4))]), "NotAnObject");
        // The number stays when the image moves, and the class does not.
        for (part, address) in [(Part::Full, false), (Part::Low16, true), (Part::Low8, true)] {
            let origin = Origin::Constant {
                value: vmt,
                part,
                address,
            };
            assert_eq!(reader.last(&[(1, origin)]), "NotAnObject");
        }
        let low = Origin::Constant {
            value: 0,
            part: Part::Low8,
            address: false,
        };
        assert_eq!(reader.last(&[(1, low)]), "NotAnObject");
    });
}

#[test]
fn a_cell_gives_a_class_only_where_the_program_does_not_write() {
    let mut lib = Package::new("lib.bpl");
    let there = lib.class(ClassParts {
        name: b"TThere",
        ..ClassParts::default()
    });
    lib.export("@Unit@TThere@", there.vmt);
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    // Another address with the VMT of the class can be a variable.
    let variable = app.pointer(made.one.vmt);
    let given = app.import("lib.bpl", "@Unit@TThere@");
    let far = app.import("far.bpl", "@Unit@TFar@");
    let other = app.import("far.bpl", "@Unit@Count");
    with_reader(&[app.build(), lib.build()], |mut reader| {
        let mut shown = |at| reader.last(&[(1, cell(at))]);
        assert_eq!(shown(made.one.cell), "class =TOne");
        assert_eq!(shown(given), "class =TThere +given-modules");
        assert_eq!(shown(far), "class =@Unit@TFar@ +declared-types");
        assert_eq!(shown(other), "ImportedVariable");
        for at in [variable, BASE + 0x80_0000] {
            assert_eq!(shown(at), "Variable");
        }
        let number = Origin::Cell {
            at: Va(u64::from(made.one.cell)),
            address: false,
        };
        assert_eq!(reader.last(&[(1, number)]), "Address");
    });
}

/// A file with one call that hands the value of a variable to a method of
/// `TOne`, and the slot of the variable.
fn handing() -> (Vec<u8>, u32) {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    let slot = app.import("far.bpl", "@Unit@Main");
    let method = app.method();
    app.export("@Unit@TOne@", made.one.vmt);
    app.export("@Unit@TOne@Show$qqrv", method);
    app.align();
    // mov eax, [slot]; mov eax, [eax]; call TOne.Show; ret
    app.put(&[0xA1]);
    app.pointer(slot);
    app.put(&[0x8B, 0x00, 0xE8]);
    let after = app.here() + 4;
    app.dword(method.wrapping_sub(after));
    app.put(&[0xC3]);
    (app.build(), slot)
}

#[test]
fn a_variable_holds_an_object_and_its_address_is_none() {
    let (file, slot) = handing();
    with_reader(&[file], |mut reader| {
        assert_eq!(reader.last(&[(1, cell(slot))]), "Variable");
        // Nothing is said of it by who did not ask for the calls.
        let mut budget = Budget::default();
        let methods = MethodWorld::build(reader.classes, &mut budget).unwrap();
        let plain = ObjectReader::new(reader.classes, &methods, &mut budget).unwrap();
        let mut plain = Ready {
            objects: plain,
            classes: reader.classes,
        };
        let object = [(1, cell(slot)), (2, load(from(&[1]), 0))];
        assert_eq!(plain.last(&object[..1]), "ImportedVariable");
        assert_eq!(plain.last(&object), "ImportedVariable");
        let mut read = |disp| reader.last(&[(1, cell(slot)), (2, load(from(&[1]), disp))]);
        assert_eq!(read(0), "TOne | nil without variable-type +declared-types");
        assert_eq!(read(4), "Variable");
    });
}

/// The calls that use a variable are found by the relocations. When those are
/// not all read, one that denies the class may be missing. No command gets here
/// with such a file, since there the address of the slot is only a number.
#[test]
fn a_damaged_relocation_table_gives_a_variable_no_class() {
    let (mut file, slot) = handing();
    let object = [(1, cell(slot)), (2, load(from(&[1]), 0))];
    let last = |file: &[u8]| with_reader(&[file.to_vec()], |mut reader| reader.last(&object));
    let whole = last(&file);
    assert_eq!(whole, "TOne | nil without variable-type +declared-types");
    // The size of the base relocation directory, with half a block header more.
    let read = |file: &[u8], at: usize| u32::from_le_bytes(file[at..at + 4].try_into().unwrap());
    let size = read(&file, 0x3c) as usize + 24 + 96 + 5 * 8 + 4;
    let more = read(&file, size) + 4;
    file[size..size + 4].copy_from_slice(&more.to_le_bytes());
    let mut budget = Budget::default();
    let view = PeView::parse(&file, &mut budget).unwrap();
    let mut seen = 0;
    let status = Relocations::scan_highlow(&view, &mut budget, |_, _| {
        seen += 1;
        Ok(())
    });
    assert_eq!(status.unwrap().state(), TableState::Partial);
    assert!(seen > 0);
    assert_eq!(last(&file), "ImportedVariable");
}

/// Every address of the image is paid for as it is read, and the search of its
/// slot only when it is among the slots.
#[test]
fn a_variable_pays_for_the_addresses_that_are_read() {
    const COUNT: u64 = 500;
    let read = |target: Option<usize>| {
        let mut app = Package::new("app.bpl");
        let made = classes(&mut app);
        let first = app.import("far.bpl", "@Unit@Main");
        let last = app.import("far.bpl", "@Unit@Other");
        // The second one is in a name between the two slots.
        let targets = [made.one.vmt, last - 4];
        for _ in 0..COUNT {
            match target {
                Some(at) => app.pointer(targets[at]),
                None => app.dword(0),
            };
        }
        let file = app.build();
        let mut budget = Budget::default();
        let view = PeView::parse(&file, &mut budget).unwrap();
        let section = section_work(&view);
        let before = budget.used().work;
        Relocations::scan_highlow(&view, &mut budget, |_, _| Ok(())).unwrap();
        let scan = budget.used().work - before;
        let work = with_reader(std::slice::from_ref(&file), |reader| {
            let mut budget = Budget::default();
            let trace = list(FUNCTION, &[from(&[1])], &[(1, cell(first))]);
            let mut objects = reader.objects;
            objects.read(0, &trace, &mut budget).unwrap();
            budget.used().work
        });
        (work - scan, section)
    };
    let [(none, section), (outside, _), (among, _)] = [None, Some(0), Some(1)].map(read);
    // The four bytes, whose section comes with them.
    assert_eq!(outside, none + COUNT * 4);
    let search = section + 2 * search_work(2);
    assert_eq!(among, outside + COUNT * search);
}

#[test]
fn a_variable_costs_nothing_when_the_calls_are_not_read() {
    let mut app = Package::new("app.bpl");
    let slot = app.import("far.bpl", "@Unit@Main");
    let work = [false, true].map(|wanted| {
        with_reader(&[app.clone().build()], |reader| {
            let cell = ImageVa {
                image: 0,
                va: Va(slot.into()),
            };
            let objects = reader.objects.with_variables(wanted);
            let mut budget = Budget::default();
            assert_eq!(objects.variables.get(cell, &mut budget).unwrap(), None);
            budget.used().work
        })
    });
    assert_eq!(work[0], 0);
    assert!(work[1] > 0);
}

#[test]
fn a_function_starts_with_what_it_declares() {
    let mut lib = Package::new("lib.bpl");
    let there = lib.class(ClassParts {
        name: b"TThere",
        ..ClassParts::default()
    });
    lib.export("@Unit@TThere@", there.vmt);
    // The same name as that of a class which `app` only names.
    let same = lib.class(ClassParts {
        name: b"TNamed",
        ..ClassParts::default()
    });
    lib.export("@Unit@TNamed@", same.vmt);
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    app.export("@Unit@TOne@", made.one.vmt);
    app.import("lib.bpl", "@Unit@TThere@");
    app.import("far.bpl", "@Unit@TFar@");
    let names = [
        "@Unit@TOne@Run$qqrp9Unit@TOnex11Unit@TThere",
        "@Unit@TOne@Two$qqrp9Unit@TOnexp11Unit@TThere",
        "@Unit@Loose$qqrp9Unit@TFarp11Unit@TNamedi",
        "@Unit@TOne@$bctr$qqrp9Unit@TOne",
        "@Unit@By$qqrr9Unit@TOne9Unit@TOne",
        "@Unit@Pushed$qqsp9Unit@TOne",
    ];
    let codes = names.map(|name| {
        let code = app.method();
        app.export(name, code);
        code
    });
    let nameless = app.method();
    with_reader(&[app.build(), lib.build()], |mut reader| {
        let mut shown = |code| {
            let trace = list(code, &[entry(EAX), entry(EDX), entry(ECX)], &[]);
            let answers = reader.answers(&trace);
            answers.iter().map(|answer| reader.show(answer)).collect()
        };
        let mut expect = |code, expected: [&str; 3]| {
            let shown: Vec<String> = shown(code);
            assert_eq!(shown, expected);
        };
        let one = "TOne | nil +declared-types";
        let there = "TThere | nil +given-modules +declared-types";
        let own = "TOne | nil +declared-types";
        // A record takes a register or not by its size, which the name does not say.
        expect(codes[0], [own, one, "NoSignature"]);
        expect(codes[1], [own, one, there]);
        let far = "@Unit@TFar@ | nil +declared-types";
        expect(codes[2], [far, "ClassNotNamed", "NotAnObject"]);
        let made = "TOne | class TOne | nil +declared-types";
        expect(codes[3], [made, "NoSignature", one]);
        expect(codes[4], ["NotAnObject", "NoSignature", "NoSignature"]);
        expect(codes[5], ["NotInRegister"; 3]);
        expect(nameless, ["NoSignature"; 3]);
        let handler = (DefSite::HandlerEntry(Va(7), EAX), Origin::Entry);
        let read = Reaching {
            from: Definitions::One(handler.0),
            values: HypothesisSet::EMPTY,
        };
        let budget = &mut Budget::default();
        let asked = vec![asked(read)];
        let trace = Trace::new(Va(codes[0].into()), asked, vec![handler], budget).unwrap();
        assert_eq!(reader.answer(&trace), "HandlerEntry");
    });
}

/// Only the record of the later compilers says that a method is static, and
/// without it the place of a parameter is not proven.
#[test]
fn a_record_places_the_parameters() {
    let mut app = Package::new("app.bpl");
    let root = app.class(ClassParts {
        name: b"TObject",
        modern: true,
        ..ClassParts::default()
    });
    let info = app.class_type("TObject", root.vmt);
    let [fixed, plain] = [(); 2].map(|()| app.method());
    let own: &[_] = &[(8, info.cell, 0, "Self"), (0, info.cell, 1, "Given")];
    let first: &[_] = &[(0, info.cell, 0, "Given"), (1, info.cell, 1, "Out")];
    let method = |code, flags, params| Method {
        code,
        flags,
        signature: Some((0, 0, params)),
        ..Method::default()
    };
    let method_table = app.method_table(&[], &[method(fixed, 1, first), method(plain, 2, own)]);
    app.class(ClassParts {
        name: b"TOne",
        parent: root.cell,
        modern: true,
        method_table,
        ..ClassParts::default()
    });
    app.export("@Unit@TObject@", root.vmt);
    let named = app.method();
    app.export("@Unit@TObject@Run$qqrp12Unit@TObject", named);
    with_reader(&[app.build()], |mut reader| {
        let mut shown = |code, reg| reader.answer(&list(code, &[entry(reg)], &[]));
        let given = "TObject | nil +declared-types";
        assert_eq!(shown(fixed, EAX), given);
        assert_eq!(shown(fixed, EDX), "NotAnObject");
        assert_eq!(shown(plain, EAX), "TObject | nil +declared-types");
        assert_eq!(shown(plain, EDX), given);
        assert_eq!(shown(plain, ECX), "NoSignature");
        let maybe = "TObject | nil without instance-method +declared-types";
        assert_eq!(shown(named, EDX), maybe);
    });
}

/// The parameters of an operator start where a method has `Self`, and its name
/// is in the form of that of a method.
#[test]
fn the_parameters_of_an_operator_have_no_place() {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    app.export("@Unit@TOne@", made.one.vmt);
    app.export("@Unit@TTwo@", made.two.vmt);
    let [add, plain] = ["_op_Addition", "Add"].map(|name| {
        let code = app.method();
        let name = format!("@Unit@TOne@{name}$qqrp9Unit@TOnep9Unit@TTwo");
        app.export(&name, code);
        code
    });
    with_reader(&[app.build()], |mut reader| {
        for (reg, given) in [(EDX, "TOne"), (ECX, "TTwo")] {
            let given = format!("{given} | nil +declared-types");
            assert_eq!(reader.answer(&list(plain, &[entry(reg)], &[])), given);
            assert_eq!(reader.answer(&list(add, &[entry(reg)], &[])), "NoSelf");
        }
        assert_eq!(reader.answer(&list(add, &[entry(EAX)], &[])), "NoSelf");
    });
}

/// A record of another method than the names of its routine leaves to them what
/// the routine takes and what it gives back.
#[test]
fn a_record_of_another_method_is_not_used() {
    let mut app = Package::new("app.bpl");
    let root = app.class(ClassParts {
        name: b"TObject",
        modern: true,
        ..ClassParts::default()
    });
    let info = app.class_type("TObject", root.vmt);
    let own: &[_] = &[(8, info.cell, 0, "Self"), (0, info.cell, 1, "Given")];
    let made: &[_] = &[(8, info.cell, 0, "Self")];
    let codes = [(); 6].map(|()| app.method());
    let [run, lost, twice, create, other, bare] = codes;
    let method = |code, name, flags, params| Method {
        code,
        name,
        flags,
        signature: Some((0, 0, params)),
        ..Method::default()
    };
    let methods = [
        method(run, "Run", 2, own),
        method(lost, "Run", 2, own),
        method(twice, "Run", 2, own),
        method(twice, "Walk", 2, own),
        method(create, "Create", 4, made),
        method(other, "Create", 4, made),
        Method {
            signature: None,
            ..method(bare, "CreateFmt", 4, made)
        },
    ];
    let method_table = app.method_table(&[], &methods);
    let one = app.class(ClassParts {
        name: b"TOne",
        parent: root.cell,
        modern: true,
        method_table,
        ..ClassParts::default()
    });
    app.export("@Unit@TObject@", root.vmt);
    app.export("@Unit@TOne@", one.vmt);
    app.export("@Unit@TObject@Run$qqrp12Unit@TObject", run);
    app.export("@Unit@TObject@Walk$qqrp12Unit@TObject", lost);
    app.export("@Unit@TObject@$bctr$qqrv", create);
    app.export("@Unit@TObject@Create$qqrv", other);
    app.export("@Unit@TOne@$bctr$qqrpxixi", bare);
    with_reader(&[app.build()], |mut reader| {
        let mut shown = |code| reader.answer(&list(code, &[entry(EDX)], &[]));
        assert_eq!(shown(run), "TObject | nil +declared-types");
        let by_name = "TObject | nil without instance-method +declared-types";
        assert_eq!(shown(lost), by_name);
        assert_eq!(shown(twice), "NotOneMethod");
        assert_eq!(shown(bare), "NotInRegister");
        for (code, given) in [
            (create, "=TOne +declared-types"),
            (other, "NoResult"),
            (bare, "=TOne +declared-types"),
        ] {
            assert_eq!(reader.last(&new(2, code, one.cell)), given);
        }
    });
}

/// Every name of a routine and every record of it has a say in what it is.
#[test]
fn a_routine_is_a_constructor_only_when_nothing_denies_it() {
    let mut app = Package::new("app.bpl");
    let root = app.class(ClassParts {
        name: b"TObject",
        modern: true,
        ..ClassParts::default()
    });
    let own: &[_] = &[(8, 0, 0, "Self")];
    let [plain, pushed, one, two] = [(); 4].map(|()| app.method());
    let method = |code, flags, convention| Method {
        code,
        flags,
        signature: Some((convention, 0, own)),
        ..Method::default()
    };
    let method_table = app.method_table(&[], &[method(plain, 2, 0), method(pushed, 4, 3)]);
    let class = app.class(ClassParts {
        name: b"TOne",
        parent: root.cell,
        modern: true,
        method_table,
        ..ClassParts::default()
    });
    for name in ["@Unit@TOne@$bctr$qqrv", "@Unit@TOne@Run$qqrv"] {
        app.export(name, one);
    }
    for name in ["@Unit@TOne@Run$qqrv", "@Unit@TOne@$bctr$qqrv"] {
        app.export(name, two);
    }
    with_reader(&[app.build()], |mut reader| {
        for code in [plain, pushed, one, two] {
            assert_eq!(reader.last(&new(2, code, class.cell)), "NoResult");
        }
    });
}

/// The constructor of a record and that of a helper of one receive no flag, so
/// the register that their names give is that of another parameter.
#[test]
fn the_name_of_a_constructor_places_its_parameters_only_in_a_class() {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    app.export("@Unit@TOne@", made.one.vmt);
    for (name, module, above) in [
        ("TMaybe", "far.bpl", "@Unit@TAbove@"),
        ("THelp", "rtl.bpl", "@System@TClassHelperBase@"),
    ] {
        let parent = app.import(module, above);
        let class = app.class(ClassParts {
            name: name.as_bytes(),
            parent,
            size: 20,
            ..ClassParts::default()
        });
        app.export(&format!("@Unit@{name}@"), class.vmt);
    }
    let codes = ["TOne", "TMaybe", "THelp", "TRecord"].map(|class| {
        let code = app.method();
        app.export(&format!("@Unit@{class}@$bctr$qqrp9Unit@TOne"), code);
        code
    });
    // Only the stack has a `Double`, a record can take a register or not, and
    // the linker cuts and alters a name that is too long.
    let after = [
        "dp9Unit@TOne",
        "9Unit@TMaybep9Unit@TOne",
        "ip9Unit@TOne",
        &format!("p9Unit@TOne250Unit@{}", "T".repeat(245)),
    ]
    .map(|params| {
        let code = app.method();
        app.export(&format!("@Unit@TOne@$bctr$qqr{params}"), code);
        code
    });
    // The image has the constructors and imports the classes.
    let imported = ["Unit@TAbove", "System@TClassHelperBase"].map(|class| {
        let code = app.method();
        app.export(&format!("@{class}@$bctr$qqrp9Unit@TOne"), code);
        code
    });
    let mut far = Package::new("far.bpl");
    let above = classes(&mut far).one;
    far.export("@Unit@TAbove@", above.vmt);
    let app = app.build();
    for (files, maybe) in [
        (vec![app.clone()], " without not-a-helper +declared-types"),
        (vec![app, far.build()], " +given-modules +declared-types"),
    ] {
        with_reader(&files, |mut reader| {
            let shown = codes.map(|code| reader.answer(&list(code, &[entry(ECX)], &[])));
            let expected = [
                "TOne | nil +declared-types",
                &format!("TOne | nil{maybe}"),
                "Helper",
                "NotAClass",
            ];
            assert_eq!(shown, expected);
            let shown = after.map(|code| reader.answer(&list(code, &[entry(ECX)], &[])));
            assert_eq!(
                shown,
                [expected[0], "NoSignature", "NotAnObject", "NoSignature"]
            );
            let shown = imported.map(|code| reader.answer(&list(code, &[entry(ECX)], &[])));
            assert_eq!(shown, [expected[1], "Helper"]);
            let flag = reader.answer(&list(codes[0], &[entry(EDX)], &[]));
            assert_eq!(flag, "NoSignature");
        });
    }
}

/// An image with as many classes of each layout does not say of which compiler
/// its names are.
#[test]
fn a_name_places_a_parameter_only_as_the_layout_of_its_image_does() {
    for (modern, missing) in [(false, ""), (true, " without instance-method")] {
        let mut app = Package::new("app.bpl");
        for (name, modern) in [("TOne", false), ("TTwo", modern)] {
            let class = app.class(ClassParts {
                name: name.as_bytes(),
                modern,
                ..ClassParts::default()
            });
            app.export(&format!("@Unit@{name}@"), class.vmt);
        }
        let run = app.method();
        app.export("@Unit@TOne@Run$qqrp9Unit@TOne", run);
        with_reader(&[app.build()], |mut reader| {
            let shown = reader.answer(&list(run, &[entry(EDX)], &[]));
            assert_eq!(shown, format!("TOne | nil{missing} +declared-types"));
        });
    }
}

/// A pointer to an object, the parameter `var` and the address of an open array
/// are no object. The `t1` of a name repeats the type with its pointers.
#[test]
fn only_one_pointer_to_a_class_is_an_object() {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    app.export("@Unit@TOne@", made.one.vmt);
    let one = "TOne | nil +declared-types";
    let none = "NotAnObject";
    for (params, eax, edx) in [
        ("p9Unit@TOnet1", one, one),
        ("xp9Unit@TOnexp9Unit@TOne", one, one),
        ("pp9Unit@TOnet1", none, none),
        ("xpp9Unit@TOnep9Unit@TOne", none, one),
        ("p9Unit@TOnept1", one, none),
        ("rxp9Unit@TOnep9Unit@TOne", none, one),
        ("pxp9Unit@TOnei", none, none),
    ] {
        let code = app.method();
        app.export(&format!("@Unit@Loose$qqr{params}"), code);
        with_reader(&[app.clone().build()], |mut reader| {
            let trace = list(code, &[entry(EAX), entry(EDX)], &[]);
            let shown: Vec<_> = reader.answers(&trace);
            let shown: Vec<_> = shown.iter().map(|answer| reader.show(answer)).collect();
            assert_eq!(shown, [eax, edx], "{params}");
        });
    }
}

/// The name of a record and that of a unit with a dot can be where a method has
/// its class, so without a class there the register is not proven.
#[test]
fn a_name_places_a_parameter_only_with_the_class_of_the_method() {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    app.export("@My@Unit@TOne@", made.one.vmt);
    app.import("far.bpl", "@My@Unit@TFar@");
    let mut far = Package::new("far.bpl");
    let there = classes(&mut far).one;
    far.export("@My@Unit@TFar@", there.vmt);
    let codes = ["Loose", "TOne@Run", "TFar@Run", "TRecord@Run"].map(|name| {
        let code = app.method();
        app.export(&format!("@My@Unit@{name}$qqrp12My@Unit@TOnet1"), code);
        code
    });
    let app = app.build();
    let proven = "TOne | nil +declared-types";
    let maybe = "TOne | nil without instance-method +declared-types";
    for (files, imported) in [
        (vec![app.clone()], proven),
        (
            vec![app, far.build()],
            "TOne | nil +given-modules +declared-types",
        ),
    ] {
        with_reader(&files, |mut reader| {
            let shown = codes.map(|code| reader.answer(&list(code, &[entry(EDX)], &[])));
            assert_eq!(shown, [maybe, proven, imported, maybe]);
        });
    }
}

/// The constructor of a record has the name of one of a class. It takes the
/// address of the record and no class, so it gives no object.
#[test]
fn the_constructor_of_a_record_gives_no_object() {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    app.export("@Unit@TOne@", made.one.vmt);
    let create = app.method();
    app.export("@Unit@TRecord@$bctr$qqrp9Unit@TOne", create);
    let far = app.dword(0);
    let given = app.method();
    app.export("@Unit@Loose$qqrp9Unit@TOne", given);
    with_reader(&[app.build()], |mut reader| {
        for flag in [0, 1] {
            // In a variable, and where an object is.
            let object = call(create, from(&[1]), flagged(&[flag]));
            assert_eq!(reader.last(&[(1, cell(far)), (2, object)]), "Variable");
        }
        let object = call(create, entry(EAX), flagged(&[1]));
        let trace = list(given, &[from(&[1])], &[(1, object)]);
        assert_eq!(reader.answer(&trace), "NotAnObject");
        let own = list(create, &[past(1), from(&[1])], &[(1, Origin::Created)]);
        let own = reader.answers(&own);
        let own: Vec<_> = own.iter().map(|answer| reader.show(answer)).collect();
        assert_eq!(own, ["NotAClass"; 2]);
    });
}

/// Past its call of `ClassCreate` a constructor has an object of its class or of one below it,
/// whether that call created it or not. What it received can be the class too, and so can any value
/// that is not from past the call.
#[test]
fn a_constructor_has_an_object_past_the_call_that_gives_it() {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    app.export("@Unit@TOne@", made.one.vmt);
    app.export("@Unit@TTwo@", made.two.vmt);
    let [create, second, run, twice, bare] = [(); 5].map(|()| app.method());
    app.export("@Unit@TOne@$bctr$qqrv", create);
    app.export("@Unit@TTwo@$bctr$qqrp9Unit@TOne", second);
    app.export("@Unit@TOne@Run$qqrv", run);
    app.export("@Unit@TOne@$bctr$qqrpv", twice);
    app.export("@Unit@TOne@Walk$qqrv", twice);
    let own = "TOne | nil +declared-types +plain-new-instance";
    with_reader(&[app.build()], |mut reader| {
        let mut of = |code, reads: &[Reaching], more: &[(u32, Origin)]| {
            let origins = [&[(1, Origin::Created)][..], more].concat();
            let answers = reader.answers(&list(code, reads, &origins));
            let shown = answers.iter().map(|answer| reader.show(answer));
            shown.collect::<Vec<_>>()
        };
        let whole = "TOne | class TOne | nil +declared-types";
        assert_eq!(
            of(create, &[past(1), from(&[1]), entry(EAX)], &[]),
            [own, own, whole]
        );
        assert_eq!(of(second, &[past(1)], &[]), [own.replace("TOne", "TTwo")]);
        // What is read through it, and through what the constructor received.
        let loads = [
            (2, load(past(1), 8)),
            (3, load(past(1), 0)),
            (4, load(entry(EAX), 8)),
        ];
        let reads = [2, 3, 4].map(|at| from(&[at]));
        assert_eq!(
            of(create, &reads, &loads),
            [
                "TTwo | nil +declared-types +published-field +plain-new-instance",
                "class TOne +declared-types +plain-new-instance",
                "NoField",
            ]
        );
        // Another object in the same place, on some way or on every one.
        let other = new(3, create, made.other.cell);
        let three = any_of(&[DefSite::Entry(EAX), site(1, EAX), site(3, EAX)]);
        assert_eq!(
            of(create, &[three, past(3), from(&[3])], &other),
            [
                "TOne | =TOther | nil +declared-types +plain-new-instance",
                "TOne | =TOther | class TOne | nil +declared-types +plain-new-instance",
                "=TOther +declared-types +plain-new-instance",
            ]
        );
        // Only the EAX that the constructor received is that object, and not its parameter.
        let ecx = any_of(&[DefSite::Entry(ECX), site(1, EAX)]);
        let both = "TOne | TTwo | nil +declared-types +plain-new-instance";
        assert_eq!(of(second, &[ecx], &[]), [both]);
        // And only past the call of its own list.
        let next = list(create, &[past(1)], &[(1, constant(0))]);
        assert_eq!(reader.answer(&next), whole);
        // The routine is not known to be a constructor of a class.
        for code in [run, twice, bare] {
            let any = Origin::Call {
                target: Target::Local(run - BASE),
                arguments: None,
            };
            let trace = |origin| list(code, &[past(1), from(&[1])], &[(1, origin)]);
            let answers = reader.answers(&trace(Origin::Created));
            assert!(answers.iter().all(|answer| answer.hint().is_none()));
            assert_eq!(answers, reader.answers(&trace(any)));
        }
    });
}

/// What was stored in a place of the frame past the call is that object too, and so is the part of
/// a value whose other part the callers have to say.
#[test]
fn a_constructor_has_its_object_in_the_frame_too() {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    app.export("@Unit@TOne@", made.one.vmt);
    let create = app.method();
    app.export("@Unit@TOne@$bctr$qqrv", create);
    let stored = |value| Origin::Stored {
        value,
        stores: Definitions::One(site(9, ECX)),
        moved: false,
        nil: false,
        reach: HypothesisSet::EMPTY,
        program: ProgramSet::EMPTY,
    };
    let own = "TOne | nil +declared-types +plain-new-instance";
    let either = any_of(&[DefSite::Entry(EAX), DefSite::Entry(ECX), site(1, EAX)]);
    let origins = [
        (1, Origin::Created),
        (2, stored(past(1))),
        (3, stored(either)),
    ];
    with_reader(&[app.build()], |mut reader| {
        let trace = list(create, &[from(&[2]), either, from(&[3])], &origins);
        let answers = reader.answers(&trace);
        assert_eq!(reader.show(&answers[0]), own);
        let budget = &mut Budget::default();
        for at in [1, 2] {
            assert_eq!(answers[at].evidence(), UNDECLARED);
            let objects = reader.objects.read(0, &trace, budget).unwrap();
            assert_eq!(objects.undeclared(&trace, at, budget).unwrap(), [ECX]);
            let asked = trace.asked()[at].as_ref().unwrap();
            let handed = objects.handed(&trace, asked, budget).unwrap().unwrap();
            assert_eq!(handed.entries, [ECX]);
            assert_eq!(reader.show(&handed.found), own);
        }
    });
}

/// `has_created` tells the definitions that can leave the object of the constructor, or what comes
/// from it, from the others of the list. A reader that does not want that object gives no class to
/// them and tells none.
#[test]
fn a_value_that_comes_from_the_object_of_a_constructor_is_told() {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    app.export("@Unit@TOne@", made.one.vmt);
    let create = app.method();
    app.export("@Unit@TOne@$bctr$qqrv", create);
    let origins = [
        (1, Origin::Created),
        (2, load(past(1), 8)),
        (3, constant(0)),
        (4, load(entry(EAX), 0)),
        // Two loops, and only the first one reads what comes from the object.
        (5, load(from(&[2, 6]), 0xC)),
        (6, load(from(&[5]), 8)),
        (7, load(from(&[3, 8]), 8)),
        (8, load(from(&[7]), 0xC)),
    ];
    let of_self = [1, 2, 5, 6];
    let reads = [1, 2, 3, 4, 5, 6, 7, 8].map(|at| from(&[at]));
    let trace = list(create, &reads, &origins);
    with_reader(&[app.build()], |mut reader| {
        for wanted in [true, false] {
            reader.objects = reader.objects.with_created(wanted);
            let budget = &mut Budget::default();
            let objects = reader.objects.read(0, &trace, budget).unwrap();
            for (at, &(place, _)) in trace.origins().iter().enumerate() {
                let expected = of_self.iter().any(|&of_self| place == site(of_self, EAX));
                assert_eq!(objects.has_created(at), wanted && expected, "{place:?}");
            }
            for at in 1..=8 {
                let why = objects.get(at as usize - 1).evidence();
                let not_asked = why == TypeEvidence::Unknown(Unknown::Created);
                assert_eq!(not_asked, !wanted && of_self.contains(&at), "{at}");
            }
        }
    });
}

/// The search for the call among the definitions of a value is paid, and so is each class that the
/// constructor can receive.
#[test]
fn the_object_of_a_constructor_is_paid_for() {
    let mut far = Package::new("far.bpl");
    let there = far.class(ClassParts {
        name: b"TFar",
        modern: true,
        size: 40,
        ..ClassParts::default()
    });
    let info = far.class_type("TFar", there.vmt);
    far.export("@$xp$9Unit@TFar", info.info);
    let far = far.build();
    // The work to read a list whose routine is known, and how many definitions it has.
    let work = |before, described, read| {
        let mut app = Package::new("app.bpl");
        for _ in 0..before {
            app.class(ClassParts {
                name: b"TOther",
                modern: true,
                ..ClassParts::default()
            });
        }
        let create = app.method();
        let own: &[_] = &[(8, app.import("far.bpl", "@$xp$9Unit@TFar"), 0, "Self")];
        let method = Method {
            name: "Create",
            code: create,
            flags: 4,
            signature: Some((0, 0, own)),
            ..Method::default()
        };
        let method_table = app.method_table(&[], &[method]);
        let parent = app.import("lib.bpl", "@Unit@TAbove@");
        let class = app.class(ClassParts {
            name: b"TMaybe",
            parent,
            modern: true,
            size: 24,
            method_table: if described { method_table } else { 0 },
            ..ClassParts::default()
        });
        app.export("@Unit@TMaybe@", class.vmt);
        app.export("@Unit@TMaybe@$bctr$qqrv", create);
        with_reader(&[app.build(), far.clone()], |mut reader| {
            let trace = list(create, &[read], &[(1, Origin::Created)]);
            let [_, again] = [(); 2].map(|()| {
                let mut budget = Budget::default();
                reader.objects.read(0, &trace, &mut budget).unwrap();
                budget.used().work
            });
            (again, trace.origins().len())
        })
    };
    // The steps to find a kept answer depend on its hash, and so on the number of its class.
    // With some of the numbers each search takes one step.
    let costs = (0..16).map(|before| {
        let (one, len) = work(before, false, from(&[1]));
        let (two, _) = work(before, true, from(&[1]));
        let (both, _) = work(before, false, past(1));
        (two.checked_sub(one), both.checked_sub(one), len)
    });
    let costs: Vec<_> = costs.collect();
    let expected = |&(two, both, len): &(Option<u64>, Option<u64>, usize)| {
        // The record gives another class, each one received as an object or as itself. The type of
        // the definition is made once to settle and once for its reason. The other definition is
        // looked for in the list too, for its reason.
        two == Some(2 * 2 * JOIN_WORK) && both == Some(1 + (search_work(len) + 1))
    };
    assert!(costs.iter().any(expected), "{costs:?}");
}

/// What the object gets to is looked for once in a list, however many ways lead to a definition and
/// however many questions there are, and that is paid for.
#[test]
fn the_object_of_a_constructor_is_followed_once_in_a_list() {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    app.export("@Unit@TOne@", made.one.vmt);
    let [create, other] = [(); 2].map(|()| app.method());
    app.export("@Unit@TOne@$bctr$qqrv", create);
    with_reader(&[app.build()], |mut reader| {
        // What it adds to the looks and to the work of a list with `loads` loads, each one through
        // the two before it, and the work of finding and sorting the reads of that list.
        let mut added = |loads: u32, questions: usize| {
            let result = Origin::Call {
                target: Target::Local(other - BASE),
                arguments: None,
            };
            let mut reads = 0;
            let [with, without] = [Origin::Created, result].map(|object| {
                let mut origins = vec![(1, object), (2, Origin::Unfollowed(Unfollowed::Lost))];
                let through = |at| load(from(&[at - 2, at - 1]), 4);
                origins.extend((3..loads + 3).map(|at| (at, through(at))));
                let trace = list(create, &vec![from(&[loads + 2]); questions], &origins);
                let count = 2 * loads as usize;
                reads = count as u64 * (search_work(trace.origins().len()) + 1) + sort_work(count);
                let [_, again] = [(); 2].map(|()| {
                    let mut budget = Budget::default();
                    let last = trace.position(site(loads + 2, EAX), &mut budget).unwrap();
                    crate::LOOKED.set(0);
                    let objects = reader.objects.read(0, &trace, &mut budget).unwrap();
                    assert_eq!(objects.has_created(last), object == Origin::Created);
                    [crate::LOOKED.get(), budget.used().work]
                });
                again
            });
            [with[0] - without[0], with[1] - without[1], reads]
        };
        for loads in [100, 400] {
            let one = added(loads, 1);
            assert!(one.is_sorted(), "{loads} {one:?}");
            assert_eq!(added(loads, 50), one);
        }
    });
}

/// The search is paid when the value does not come from the call too.
#[test]
fn a_search_that_does_not_find_the_call_is_paid_for() {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    app.export("@Unit@TOne@", made.one.vmt);
    let create = app.method();
    app.export("@Unit@TOne@$bctr$qqrv", create);
    with_reader(&[app.build()], |mut reader| {
        // The work that one question more takes.
        let mut another = |first: Origin| {
            let [one, two] = [1, 2].map(|count| {
                let origins = [(1, first), (2, constant(0))];
                let trace = list(create, &vec![past(2); count], &origins);
                let [_, again] = [(); 2].map(|()| {
                    let mut budget = Budget::default();
                    reader.objects.read(0, &trace, &mut budget).unwrap();
                    budget.used().work
                });
                again
            });
            two - one
        };
        assert_eq!(another(Origin::Created), another(constant(0)) + 1);
    });
}

/// The record of a method of a helper counts for the name with the class of the
/// helper. When nothing shows that the class is one, the name has a say too.
#[test]
fn a_record_counts_as_far_as_its_class_is_a_helper() {
    let class = |package: &mut Package, name: &str, parent, size, method_table| {
        let class = package.class(ClassParts {
            name: name.as_bytes(),
            parent,
            modern: true,
            size,
            method_table,
            ..ClassParts::default()
        });
        package.export(&format!("@Unit@{name}@"), class.vmt);
        class
    };
    let mut app = Package::new("app.bpl");
    let root = class(&mut app, "TObject", 0, 8, 0);
    let one = class(&mut app, "TOne", root.cell, 40, 0);
    let two = class(&mut app, "TTwo", root.cell, 40, 0);
    let [helped, given] =
        [("TOne", one), ("TTwo", two)].map(|(name, class)| app.class_type(name, class.vmt).cell);
    let codes = [(); 3].map(|()| app.method());
    let [run, create, untyped] = codes;
    let place = |kind, at| [(8, kind, 0, "Self"), (0, given, at, "Given")];
    let params = [place(helped, 1), place(helped, 2), place(0, 2)];
    let methods = [("Run", 2), ("Create", 4), ("Create", 4)];
    let methods: [_; 3] = std::array::from_fn(|at| Method {
        name: methods[at].0,
        code: codes[at],
        flags: methods[at].1,
        signature: Some((0, 0, &params[at])),
        ..Method::default()
    });
    let method_table = app.method_table(&[], &methods);
    let above = app.import("lib.bpl", "@Unit@TAbove@");
    class(&mut app, "THelp", above, 24, method_table);
    for (code, member) in [(run, "Run"), (create, "$bctr"), (untyped, "$bctr")] {
        app.export(&format!("@Unit@THelp@{member}$qqrp9Unit@TOne"), code);
    }
    let mut lib = Package::new("lib.bpl");
    let object = class(&mut lib, "TObject", 0, 8, 0);
    let base = class(&mut lib, "TClassHelperBase", object.cell, 24, 0);
    lib.export("@System@TClassHelperBase@", base.vmt);
    class(&mut lib, "TAbove", base.cell, 24, 0);
    let shown = |files: &[Vec<u8>]| {
        with_reader(files, |mut reader| {
            let mut answer = |code, reg| reader.answer(&list(code, &[entry(reg)], &[]));
            let params = [answer(run, EDX), answer(create, ECX)];
            let made = [create, untyped].map(|code| reader.last(&new(2, code, one.cell)));
            let own = [create, untyped].map(|code| {
                let trace = list(code, &[past(1)], &[(1, Origin::Created)]);
                reader.answer(&trace)
            });
            [params, made, own].concat()
        })
    };
    let app = app.build();
    assert_eq!(
        shown(std::slice::from_ref(&app)),
        [
            "TOne | TTwo | nil without instance-method +declared-types",
            "TOne | TTwo | nil without not-a-helper +declared-types",
            "=TOne +declared-types",
            // The object may be a record.
            "NoResult",
            "TOne | THelp | nil without not-a-helper +declared-types +plain-new-instance",
            "NoResult",
        ]
    );
    assert_eq!(
        shown(&[app, lib.build()]),
        [
            "TTwo | nil +given-modules +declared-types",
            "TTwo | nil +given-modules +declared-types",
            "=TOne +given-modules +declared-types",
            "NoResult",
            "TOne | nil +given-modules +declared-types +plain-new-instance",
            "NoResult",
        ]
    );
}

/// What the record of a constructor supposes stays when the name has a say too,
/// and one with a name that is not read to its end may not be one.
#[test]
fn a_constructor_supposes_what_its_record_and_its_name_do() {
    let mut far = Package::new("far.bpl");
    let there = far.class(ClassParts {
        name: b"TFar",
        modern: true,
        size: 40,
        ..ClassParts::default()
    });
    let info = far.class_type("TFar", there.vmt);
    far.export("@$xp$9Unit@TFar", info.info);
    let mut app = Package::new("app.bpl");
    let codes = [(); 2].map(|()| app.method());
    let own: &[_] = &[(8, app.import("far.bpl", "@$xp$9Unit@TFar"), 0, "Self")];
    let methods = codes.map(|code| Method {
        name: "Create",
        code,
        flags: 4,
        signature: Some((0, 0, own)),
        ..Method::default()
    });
    let method_table = app.method_table(&[], &methods);
    let parent = app.import("lib.bpl", "@Unit@TAbove@");
    let class = app.class(ClassParts {
        name: b"TMaybe",
        parent,
        modern: true,
        size: 24,
        method_table,
        ..ClassParts::default()
    });
    app.export("@Unit@TMaybe@", class.vmt);
    for (code, params) in codes.into_iter().zip(["v", &"i".repeat(100)]) {
        app.export(&format!("@Unit@TMaybe@$bctr$qqr{params}"), code);
    }
    with_reader(&[app.build(), far.build()], |mut reader| {
        let made = codes.map(|code| reader.last(&new(2, code, class.cell)));
        let given = "=TMaybe +given-modules +declared-types +plain-new-instance";
        assert_eq!(made, [given, "NoResult"]);
        let own = reader.answer(&list(codes[0], &[entry(EAX)], &[]));
        let both = "TMaybe | TFar | class TMaybe | class TFar | nil without not-a-helper";
        assert_eq!(own, format!("{both} +given-modules +declared-types"));
        let own = codes.map(|code| reader.answer(&list(code, &[past(1)], &[(1, Origin::Created)])));
        let both = "TMaybe | TFar | nil without not-a-helper";
        let both = format!("{both} +given-modules +declared-types +plain-new-instance");
        assert_eq!(own, [&both[..], "NoResult"]);
    });
}

/// What is known of a parameter by a record that does not leave its class in
/// a register, and by names that differ.
#[test]
fn a_parameter_needs_its_place_and_its_class() {
    let mut app = Package::new("app.bpl");
    let root = app.class(ClassParts {
        name: b"TObject",
        modern: true,
        ..ClassParts::default()
    });
    let info = app.class_type("TObject", root.vmt);
    let point = app.class_type("TPoint", 0);
    app.overwrite(point.info, &[14]);
    let own = (8, info.cell, 0, "Self");
    let given = |flags| [own, (flags, info.cell, 1, "Given")];
    let given = [0, 0x20, 0x40].map(given);
    let record = [(8, point.cell, 0, "Self"), (0, info.cell, 1, "Given")];
    let [value, out, result, pushed, both, fixed, helped] = [(); 7].map(|()| app.method());
    let method = |code, flags, convention, params| Method {
        name: "Run",
        code,
        flags,
        signature: Some((convention, 0, params)),
        ..Method::default()
    };
    let methods = [
        method(value, 2, 0, &given[0]),
        method(out, 2, 0, &given[1]),
        method(result, 2, 0, &given[2]),
        method(pushed, 2, 3, &given[0]),
        method(both, 2, 0, &given[0]),
        method(fixed, 1, 0, &given[0]),
        method(helped, 2, 0, &record),
    ];
    let method_table = app.method_table(&[], &methods);
    let one = app.class(ClassParts {
        name: b"TOne",
        parent: root.cell,
        modern: true,
        method_table,
        ..ClassParts::default()
    });
    app.export("@Unit@TObject@", root.vmt);
    app.export("@Unit@TOne@", one.vmt);
    // The record is of the first name and not of the second.
    app.export("@Unit@TObject@Run$qqrp12Unit@TObject", both);
    app.export("@Unit@TObject@Walk$qqrp12Unit@TObject", both);
    with_reader(&[app.build()], |mut reader| {
        let mut shown = |code, reg| reader.answer(&list(code, &[entry(reg)], &[]));
        assert_eq!(shown(value, EDX), "TObject | nil +declared-types");
        for (code, reg, why) in [
            (out, EDX, "NotAnObject"),
            (result, EDX, "NotAnObject"),
            (pushed, EDX, "NotInRegister"),
            (both, EDX, "NotOneMethod"),
            // A static method has no `Self`, whatever the name of a parameter.
            (fixed, EAX, "NoSignature"),
            (helped, EAX, "NotAClass"),
        ] {
            assert_eq!(shown(code, reg), why);
        }
    });
}

#[test]
fn the_names_of_a_routine_give_one_parameter() {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    app.export("@Unit@TOne@", made.one.vmt);
    app.export("@Unit@TOther@", made.other.vmt);
    for module in ["one.bpl", "two.bpl"] {
        app.import(module, "@Unit@TTwice@");
    }
    let [both, reference, broken, twice] = [(); 4].map(|()| app.method());
    app.export("@Unit@Run$qqrp9Unit@TOne", both);
    app.export("@Unit@Walk$qqrp11Unit@TOther", both);
    app.export("@Unit@By$qqrrp9Unit@TOne", reference);
    app.export("@Unit@Broken$qq", broken);
    app.export("@Unit@Twice$qqrp11Unit@TTwice", twice);
    with_reader(&[app.build()], |mut reader| {
        // No register is known without the convention.
        let trace = list(broken, &[entry(EDX)], &[]);
        assert_eq!(reader.answer(&trace), "NoSignature");
        let mut shown = |code| reader.answer(&list(code, &[entry(EAX)], &[]));
        assert_eq!(shown(both), "TOne | TOther | nil +declared-types");
        assert_eq!(shown(reference), "NotAnObject");
        // It is one of two classes, which is not the same as none.
        assert_eq!(shown(twice), "ClassNotRead");
    });
}

/// Every way through a given module supposes it.
#[test]
fn what_a_given_module_shows_supposes_it() {
    let mut lib = Package::new("lib.bpl");
    let allocator = lib.method();
    let root = lib.class(ClassParts {
        name: b"TObject",
        inherited: &[0, 0, allocator],
        ..ClassParts::default()
    });
    lib.export("@Unit@TObject@", root.vmt);
    lib.export("@Unit@Allocate", allocator);
    let there = lib.class(ClassParts {
        name: b"TThere",
        parent: root.cell,
        ..ClassParts::default()
    });
    lib.export("@Unit@TThere@", there.vmt);
    let fields = lib.fields(&[(8, "There", there.cell)]);
    let above = lib.class(ClassParts {
        name: b"TAbove",
        parent: root.cell,
        fields,
        ..ClassParts::default()
    });
    lib.export("@Unit@TAbove@", above.vmt);
    for name in ["@Unit@TOne@$bctr$qqrv", "@System@@AsClass$qqrv"] {
        let code = lib.method();
        lib.export(name, code);
    }
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    let [create, cast, allocate] = [
        "@Unit@TOne@$bctr$qqrv",
        "@System@@AsClass$qqrv",
        "@Unit@Allocate",
    ]
    .map(|name| {
        let slot = app.import("lib.bpl", name);
        jump(&mut app, slot)
    });
    let [root, above, there] = ["TObject", "TAbove", "TThere"]
        .map(|name| app.import("lib.bpl", &format!("@Unit@{name}@")));
    let fields = app.fields(&[(0x10, "There", there)]);
    let mut class = |name, parent, fields| {
        app.class(ClassParts {
            name,
            parent,
            fields,
            inherited: &[0, 0, allocate],
            ..ClassParts::default()
        })
    };
    let mine = class(b"TMine", root, 0);
    let below = class(b"TBelow", above, 0);
    let near = class(b"TNear", made.root.cell, fields);
    app.export("@Unit@TMine@", mine.vmt);
    let near_create = app.method();
    app.export("@Unit@TMine@$bctr$qqrv", near_create);
    let codes = [below, near].map(|class| {
        let name = if class == below { "TBelow" } else { "TNear" };
        app.export(&format!("@Unit@{name}@"), class.vmt);
        let code = app.method();
        app.export(&format!("@Unit@{name}@Run$qqrv"), code);
        code
    });
    with_reader(&[app.build(), lib.build()], |mut reader| {
        let object = "TOne +given-modules +declared-types";
        assert_eq!(
            reader.last(&new(2, create, made.one.cell)),
            format!("={object}")
        );
        let origins = [
            (1, cell(made.one.cell)),
            (2, call(cast, entry(EAX), from(&[1]))),
        ];
        let expected = "TOne | nil +given-modules +declared-types";
        assert_eq!(reader.last(&origins), expected);
        // The root, which says that nothing else is allocated, is there.
        let expected = "=TMine +given-modules +declared-types";
        for create in [create, near_create] {
            assert_eq!(reader.last(&new(2, create, mine.cell)), expected);
        }
        let field = "TThere | nil +given-modules +declared-types +published-field";
        for (code, disp) in codes.into_iter().zip([8, 0x10]) {
            let origins = [(1, load(entry(EAX), disp))];
            let shown = reader.answer(&list(code, &[from(&[1])], &origins));
            assert_eq!(shown, field);
        }
    });
}

/// Only the class itself has the `NewInstance` that its table shows.
#[test]
fn an_object_of_a_class_read_from_another_can_be_of_one_below() {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    let create = app.method();
    app.export("@Unit@TOne@", made.one.vmt);
    app.export("@Unit@TOne@$bctr$qqrv", create);
    let run = app.method();
    app.export("@Unit@TOne@Run$qqrv", run);
    with_reader(&[app.build()], |mut reader| {
        let origins = [
            (1, load(entry(EAX), 0)),
            (2, call(create, from(&[1]), flagged(&[1]))),
        ];
        let shown = reader.answer(&list(run, &[from(&[2])], &origins));
        assert_eq!(shown, "TOne +declared-types +plain-new-instance");
    });
}

/// What the frame kept has the type of the parameter, under what kept it.
#[test]
fn a_place_of_the_frame_has_the_type_of_the_entry_in_it() {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    app.export("@Unit@TOne@", made.one.vmt);
    let run = app.method();
    app.export("@Unit@TOne@Run$qqrv", run);
    let held = |reg, values, reach| {
        let entry = Reaching {
            values,
            ..entry(reg)
        };
        [(1, Origin::Held { entry, reach })]
    };
    let kept = HypothesisSet::of(Hypothesis::AbiAssumed);
    let returns = HypothesisSet::of(Hypothesis::Returns);
    with_reader(&[app.build()], |mut reader| {
        let answers = reader.answers(&list(run, &[from(&[1])], &held(EAX, kept, returns)));
        let answer = answers[0];
        let (values, reach) = (answer.basis().values, answer.basis().reach);
        assert_eq!((values, reach), (kept, returns));
        let program = answer.basis().program;
        // Whether the point is reached is no part of what is asserted of it.
        for (accepted, asserted) in [
            (kept, true),
            (HypothesisSet::EMPTY, false),
            (returns, false),
        ] {
            assert_eq!(answer.assert_under(accepted, program).is_some(), asserted);
        }
        let reads = held(ECX, HypothesisSet::EMPTY, HypothesisSet::EMPTY);
        let straight = reader.answer(&list(run, &[entry(ECX)], &[]));
        assert_eq!(reader.answer(&list(run, &[from(&[1])], &reads)), straight);
    });
}

/// What was stored in a place that the dataflow lost has the types of the registers that it came
/// from, `nil` when zero was stored too, and rests on what the place does. So does the part of it
/// that the callers have to say.
#[test]
fn a_lost_place_has_the_type_of_what_was_stored_there() {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    app.export("@Unit@TOne@", made.one.vmt);
    let [run, bare] = [(); 2].map(|()| app.method());
    app.export("@Unit@TOne@Run$qqrv", run);
    let kept = HypothesisSet::of(Hypothesis::AbiAssumed);
    let returns = HypothesisSet::of(Hypothesis::Returns);
    let private = ProgramSet::of(Supposition::PrivateLocals);
    let stored = |value: Reaching, nil| Origin::Stored {
        value: Reaching {
            values: kept,
            ..value
        },
        stores: Definitions::One(site(9, ECX)),
        moved: false,
        nil,
        reach: returns,
        program: private,
    };
    with_reader(&[app.build()], |mut reader| {
        for nil in [false, true] {
            let last = if nil { "TOne | nil" } else { "TOne" };
            let origins = [(1, stored(entry(EAX), nil))];
            let answer = reader.answers(&list(run, &[from(&[1])], &origins))[0];
            let basis = answer.basis();
            assert_eq!((basis.values, basis.reach), (kept, returns));
            assert!(private.is_subset(basis.program));
            assert!(reader.show(&answer).starts_with(last), "{answer:?}");

            // What a method receives may be `nil` anyway. The address of a class is not.
            let origins = [(1, constant(made.other.vmt)), (2, stored(from(&[1]), nil))];
            let answer = reader.answers(&list(bare, &[from(&[2])], &origins))[0];
            assert_eq!(answer.hint().unwrap().0.nil(), nil);

            // The other part is a class whose address is a constant.
            let origins = [
                (1, constant(made.other.vmt)),
                (2, stored(from(&[1]), false)),
                (3, stored(entry(EAX), nil)),
            ];
            let mut budget = Budget::default();
            let trace = list(bare, &[from(&[2, 3])], &origins);
            let objects = reader.objects.read(0, &trace, &mut budget).unwrap();
            assert_eq!(objects.undeclared(&trace, 0, &mut budget).unwrap(), [EAX]);
            let asked = trace.asked()[0].as_ref().unwrap();
            let handed = objects.handed(&trace, asked, &mut budget).unwrap().unwrap();
            assert_eq!(handed.entries, [EAX]);
            let basis = handed.found.basis();
            assert_eq!((basis.values, basis.reach), (kept, returns));
            assert!(private.is_subset(basis.program));
            assert_eq!(handed.found.hint().unwrap().0.nil(), nil);
        }
        let quota = Exhaustion::Cfg(CfgResource::SessionWork);
        let shown = reader.last(&[(1, Origin::Unfollowed(Unfollowed::Unread(quota)))]);
        assert_eq!(shown, format!("{:?}", TypeEvidence::Incomplete(quota)));
        let shown = reader.last(&[(1, Origin::Unfollowed(Unfollowed::Lost))]);
        assert_eq!(shown, "LostPlace");
    });
}

/// Of the reasons for having no type, the one that no order changes.
#[test]
fn the_farthest_reason_is_given() {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    let create = app.method();
    app.export("@Unit@TOne@$bctr$qqrv", create);
    let far = app.import("far.bpl", "@Unit@TFar@");
    let endless = app.fields(&[(8, "One", made.one.cell)]);
    app.overwrite(endless, &[0xFF, 0xFF]);
    let endless = app.class(ClassParts {
        name: b"TEndless",
        parent: made.root.cell,
        fields: endless,
        ..ClassParts::default()
    });
    with_reader(&[app.build()], |mut reader| {
        let [first, second] = new(2, create, made.leaf.cell);
        // A dword that objects of the class do not have, and a lost value.
        let conflict = (3, load(from(&[2]), 0x40));
        let lost = Origin::Unfollowed(Unfollowed::Frame);
        for (at, reads) in [(4, [3, 4]), (0, [0, 3])] {
            let origins = [
                first,
                second,
                conflict,
                (at, lost),
                (9, load(from(&reads), 8)),
            ];
            assert_eq!(reader.last(&origins), "Frame");
        }
        let answers = reader.answers(&list(FUNCTION, &[from(&[3])], &[first, second, conflict]));
        let TypeEvidence::Conflict { first: side, .. } = answers[0].evidence() else {
            panic!("{answers:?}")
        };
        let ConflictSide::Typed { basis, .. } = side else {
            panic!("{side:?}")
        };
        assert_eq!(basis.program, ProgramSet::of(Supposition::Declared));
        // One of the objects has a conflict there and the other has nothing.
        let [third, fourth] = new(12, create, far);
        let origins = [
            first,
            second,
            third,
            fourth,
            (13, load(from(&[2, 12]), 0x40)),
        ];
        assert_eq!(reader.last(&origins), "NoField");
        // The class of an object that has too many definitions.
        let many = call(create, from(&[1, 2, 11, 12, 13]), flagged(&[1]));
        let mut origins = origins.to_vec();
        origins.push((14, many));
        assert_eq!(reader.last(&origins), "ManyDefinitions");
        let [first, second] = new(2, create, endless.cell);
        let field = (3, load(from(&[2]), 8));
        assert_eq!(reader.last(&[first, second, field]), "NoField");
    });
}

/// The origins of a new object of the class of `cell`, by the constructor
/// `made`, at `at` and the address before it.
fn new(at: u32, made: u32, class: u32) -> [(u32, Origin); 2] {
    let object = call(made, from(&[at - 1]), flagged(&[1]));
    [(at - 1, cell(class)), (at, object)]
}

#[test]
fn a_published_field_has_nil_or_its_class() {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    let create = app.method();
    app.export("@Unit@TOne@$bctr$qqrv", create);
    let run = app.method();
    app.export("@Unit@TTwo@", made.two.vmt);
    app.export("@Unit@TTwo@Run$qqrv", run);
    let far = app.import("far.bpl", "@Unit@TFar@");
    with_reader(&[app.build()], |mut reader| {
        let mut field = |disp| {
            let origins = [(1, load(entry(EAX), disp))];
            reader.answer(&list(run, &[from(&[1])], &origins))
        };
        assert_eq!(field(0), "class TTwo +declared-types");
        let one = "TOne | nil +declared-types +published-field";
        assert_eq!(field(0xC), one);
        // That of the parent is one of the class.
        let two = "TTwo | nil +declared-types +published-field";
        assert_eq!(field(8), two);
        // A class below it can be larger.
        for disp in [4, 0x10, 0x40, -4] {
            assert_eq!(field(disp), "NoField");
        }
        // The class of a new object is known, and so is its size.
        let mut of_new = |class, disp| {
            let [first, second] = new(2, create, class);
            reader.last(&[first, second, (3, load(from(&[2]), disp))])
        };
        assert_eq!(of_new(made.leaf.cell, 0), "class =TLeaf +declared-types");
        assert_eq!(of_new(made.leaf.cell, 0xC), one);
        assert_eq!(of_new(made.leaf.cell, 0x1C), "NoField");
        assert_eq!(of_new(made.leaf.cell, 0x1D), "=TLeaf against ?");
        assert_eq!(of_new(made.leaf.cell, 0x40), "=TLeaf against ?");
        assert_eq!(of_new(far, 8), "NoField");
        // Neither a class nor `nil` has fields, and `nil` stops the program.
        let origins = [(1, cell(made.one.cell)), (2, load(from(&[1]), 8))];
        assert_eq!(reader.last(&origins), "NoField");
        let origins = [(1, constant(0)), (2, load(from(&[1]), 8))];
        assert_eq!(reader.last(&origins), "NoValue");
        let origins = [(1, constant(0)), (2, load(from(&[1]), NIL_REACH))];
        assert_eq!(reader.last(&origins), "NoField");
    });
}

/// Two fields at one offset, of a class and of its parent, with one class or
/// two.
#[test]
fn two_fields_at_one_offset_are_a_conflict() {
    for same in [true, false] {
        let mut app = Package::new("app.bpl");
        let made = classes(&mut app);
        let class = if same { made.two.cell } else { made.other.cell };
        let fields = app.fields(&[(8, "Again", class)]);
        let below = app.class(ClassParts {
            name: b"TBelow",
            parent: made.one.cell,
            fields,
            ..ClassParts::default()
        });
        let run = app.method();
        app.export("@Unit@TBelow@", below.vmt);
        app.export("@Unit@TBelow@Run$qqrv", run);
        with_reader(&[app.build()], |mut reader| {
            let origins = [(1, load(entry(EAX), 8))];
            let shown = reader.answer(&list(run, &[from(&[1])], &origins));
            let expected = if same {
                "TTwo | nil +declared-types +published-field"
            } else {
                "TOther | nil against TTwo | nil"
            };
            assert_eq!(shown, expected);
        });
    }
}

#[test]
fn a_constructor_gives_the_class_of_its_cell() {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    // That of the parent creates the class that it is given.
    let create = app.method();
    app.export("@Unit@TOne@", made.one.vmt);
    app.export("@Unit@TOne@$bctr$qqrv", create);
    let run = app.method();
    app.export("@Unit@TOne@Run$qqrv", run);
    let reach = app.import("far.bpl", "@Unit@TFar@$bctr$qqrv");
    let through = jump(&mut app, reach);
    let far = app.import("far.bpl", "@Unit@TFar@");
    with_reader(&[app.build()], |mut reader| {
        // DH says nothing of DL.
        let high = Reaching {
            from: Definitions::One(site(HIGH, EDX)),
            values: HypothesisSet::EMPTY,
        };
        let object = call(create, from(&[1]), high);
        let shown = reader.last(&[(1, cell(made.two.cell)), (2, object)]);
        assert_eq!(shown, "ConstructorFlag");
        let mut created = |class, by, flags: &[u8]| {
            let object = call(by, from(&[1]), flagged(flags));
            reader.last(&[(1, cell(class)), (2, object)])
        };
        // The routine is a constructor that gives back what it created only
        // because its name says so.
        for by in [create, through] {
            let two = "=TTwo +declared-types";
            assert_eq!(created(made.two.cell, by, &[1]), two);
            assert_eq!(created(made.two.cell, by, &[1, 2, 0x7F]), two);
        }
        let other = "=TOther +declared-types +plain-new-instance";
        assert_eq!(created(made.other.cell, create, &[1]), other);
        let there = "=@Unit@TFar@ +declared-types +plain-new-instance";
        assert_eq!(created(far, create, &[1]), there);
        for flags in [&[0x80][..], &[0xFF], &[0, 1], &[]] {
            assert_eq!(created(made.two.cell, create, flags), "ConstructorFlag");
        }
        assert_eq!(created(made.two.cell, create, &[0]), "NotAnObject");
        assert_eq!(created(made.two.cell, run, &[1]), "NoResult");
        // Without the flag it works on the object that it receives.
        let mut kept = |flags: &[u8], eax| {
            let origins = [(1, constant(0)), (2, call(create, eax, flagged(flags)))];
            reader.answer(&list(run, &[from(&[2])], &origins))
        };
        assert_eq!(kept(&[0], entry(EAX)), "TOne | nil +declared-types");
        assert_eq!(kept(&[1], entry(EAX)), "NotAnObject");
        assert_eq!(kept(&[0], from(&[1])), "nil +declared-types");
        assert_eq!(kept(&[1], from(&[1])), "NoValue");
        // The same call, whose arguments nobody asked for.
        let origin = Origin::Call {
            target: Target::Local(create - BASE),
            arguments: None,
        };
        assert_eq!(reader.last(&[(1, origin)]), "NoResult");
        let budget = &mut Budget::default();
        for (target, wanted) in [
            (Target::Local(create - BASE), true),
            (Target::Local(through - BASE), true),
            (Target::Import(reach - BASE), true),
            (Target::Local(run - BASE), false),
            (Target::Import(far - BASE), false),
            (Target::AmbiguousImport(reach - BASE), false),
            (Target::Unresolved(UnresolvedReason::OutsideCode), false),
        ] {
            assert_eq!(reader.objects.wants(0, target, budget).unwrap(), wanted);
        }
    });
}

/// The `NewInstance` of the RTL is known by its name, or by the class without
/// a parent when there are no names.
#[test]
fn a_plain_allocator_is_not_supposed() {
    let mut lib = Package::new("rtl.bpl");
    let there = lib.method();
    lib.export("@System@TInterfacedObject@NewInstance$qqrv", there);
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    let create = app.method();
    app.export("@Unit@TOne@$bctr$qqrv", create);
    let mut below = |module, name| {
        let slot = app.import(module, name);
        let stub = jump(&mut app, slot);
        app.class(ClassParts {
            name: b"TBelow",
            parent: made.root.cell,
            inherited: &[0, 0, stub],
            ..ClassParts::default()
        })
        .cell
    };
    let given = below("rtl.bpl", "@System@TInterfacedObject@NewInstance$qqrv");
    let named = below("far.bpl", "@System@TObject@NewInstance$qqrv");
    let other = below("far.bpl", "@Unit@TOther@NewInstance$qqrv");
    assert_ne!(made.plain, 0);
    with_reader(&[app.build(), lib.build()], |mut reader| {
        let mut created = |class| reader.last(&new(2, create, class));
        assert_eq!(created(made.root.cell), "=TObject +declared-types");
        assert_eq!(created(given), "=TBelow +given-modules +declared-types");
        assert_eq!(created(named), "=TBelow +declared-types");
        let supposed = "=TBelow +declared-types +plain-new-instance";
        assert_eq!(created(other), supposed);
    });
}

/// The type of a new object of a class below `TObject` whose `NewInstance` is what `write` gives, for
/// the one of `TObject`.
fn made_by(write: impl FnOnce(&mut Package, &Classes) -> u32) -> String {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    let create = app.method();
    app.export("@Unit@TOne@$bctr$qqrv", create);
    let own = write(&mut app, &made);
    let class = app.class(ClassParts {
        name: b"TBelow",
        parent: made.root.cell,
        inherited: &[0, 0, own],
        ..ClassParts::default()
    });
    with_reader(&[app.build()], |mut reader| {
        reader.last(&new(2, create, class.cell))
    })
}

const MADE: &str = "=TBelow +declared-types +plain-new-instance";

/// The first ones are what the compiler gives for an override that calls the inherited one and writes
/// in the object, without and with a frame, and for one with memory of its own.
#[test]
fn an_allocator_that_gives_an_object_of_its_class_makes_one() {
    let after = |before: &[u8], after: &[u8]| {
        let (before, after) = (before.to_vec(), after.to_vec());
        made_by(move |app, made| calling(app, &before, made.plain, &after))
    };
    let cases: [(&str, &[u8], &[u8]); 9] = [
        ("only the call", &[], &[0xC3]),
        // mov dword [eax+4], 1; ret
        ("a field", &[], &[0xC7, 0x40, 4, 1, 0, 0, 0, 0xC3]),
        (
            "through a frame",
            // push ebp; mov ebp, esp; add esp, -8; mov [ebp-4], eax; mov eax, [ebp-4]
            &[
                0x55, 0x8B, 0xEC, 0x83, 0xC4, 0xF8, 0x89, 0x45, 0xFC, 0x8B, 0x45, 0xFC,
            ],
            // mov [ebp-8], eax; mov eax, [ebp-8]; mov dword [eax+8], 1; mov eax, [ebp-8]
            // pop ecx; pop ecx; pop ebp; ret
            &[
                0x89, 0x45, 0xF8, 0x8B, 0x45, 0xF8, 0xC7, 0x40, 8, 1, 0, 0, 0, 0x8B, 0x45, 0xF8,
                0x59, 0x59, 0x5D, 0xC3,
            ],
        ),
        // push eax; mov eax, 7; pop eax
        ("the class back", &[0x50, 0xB8, 7, 0, 0, 0, 0x58], &[0xC3]),
        // mov ebx, eax; xor eax, eax; mov eax, ebx
        ("by ebx", &[0x8B, 0xD8, 0x33, 0xC0, 0x8B, 0xC3], &[0xC3]),
        // push ebx; mov ebx, eax; xor eax, eax; mov byte [ebx+4], 1; mov eax, ebx; pop ebx; ret
        (
            "the object by ebx",
            &[0x53],
            &[
                0x8B, 0xD8, 0x33, 0xC0, 0xC6, 0x43, 4, 1, 0x8B, 0xC3, 0x5B, 0xC3,
            ],
        ),
        // sub esp, 4; mov [esp], eax; add esp, 4
        (
            "by esp",
            &[0x83, 0xEC, 4, 0x89, 0x04, 0x24, 0x83, 0xC4, 4],
            &[0xC3],
        ),
        // mov ecx, [eax-28h]
        ("the class read", &[0x8B, 0x48, 0xD8], &[0xC3]),
        // xor edx, edx; xor ebx, ebx; nop
        ("nothing of it", &[0x33, 0xD2, 0x33, 0xDB, 0x90], &[0xC3]),
    ];
    for (name, before, code) in cases {
        assert_eq!(after(before, code), MADE, "{name}");
    }
    // `InitInstance` by its first bytes and by its name, by a jump and by a call, with the memory of
    // another routine. push eax; mov eax, 7; the call; mov edx, eax; pop eax; the jump
    let init = [
        0x53, 0x56, 0x57, 0x89, 0xC3, 0x89, 0xD7, 0xAB, 0x8B, 0x4B, 0xD8, 0xC3,
    ];
    for named in [false, true] {
        for jumps in [false, true] {
            let seen = made_by(|app, _| {
                let memory = app.method();
                let init = app.put(if named { &init[..1] } else { &init });
                if named {
                    app.export("@System@TObject@InitInstance$qqrpv", init);
                }
                let before = [0x50, 0xB8, 7, 0, 0, 0];
                let own = calling(app, &before, memory, &[0x8B, 0xD0, 0x58]);
                match jumps {
                    true => {
                        let next = app.put(&[0xE9]) + 5;
                        app.put(&init.wrapping_sub(next).to_le_bytes());
                    }
                    false => drop(calling(app, &[], init, &[0xC3])),
                }
                own
            });
            assert_eq!(seen, MADE, "{named} {jumps}");
        }
    }
    // One of a module that was not given is not read.
    let far = |name| {
        made_by(|app, _| {
            let slot = app.import("far.bpl", name);
            let stub = jump(app, slot);
            calling(app, &[], stub, &[0xC3])
        })
    };
    assert_eq!(far("@Unit@TOther@NewInstance$qqrv"), MADE);
    assert_eq!(far("@System@TObject@InitInstance$qqrpv"), MADE);
    assert_eq!(far("@Unit@TOther@Run$qqrv"), "NoResult");
}

/// The two of the RTL that make objects of the class are told by their names too.
#[test]
fn an_allocator_with_the_name_of_a_plain_one_makes_one() {
    for name in PLAIN {
        let seen = made_by(|app, _| {
            let code = app.method();
            app.export(std::str::from_utf8(name).unwrap(), code);
            code
        });
        assert_eq!(seen, "=TBelow +declared-types", "{name:?}");
    }
}

/// Each one does what no common one does with the class, the object or the frame.
#[test]
fn an_allocator_that_may_give_something_else_makes_nothing() {
    let after = |before: &[u8], after: &[u8]| {
        let (before, after) = (before.to_vec(), after.to_vec());
        made_by(move |app, made| calling(app, &before, made.plain, &after))
    };
    let cases: [(&str, &[u8], &[u8]); 23] = [
        // push eax; push ecx; mov eax, [esp+2]; the call; pop ecx; pop ecx; ret
        (
            "between two words",
            &[0x50, 0x51, 0x8B, 0x44, 0x24, 2],
            &[0x59, 0x59, 0xC3],
        ),
        // push cx; the call; add esp, 4; ret
        ("half a word", &[0x66, 0x51], &[0x83, 0xC4, 4, 0xC3]),
        // push ecx; mov byte [esp], 1; pop ecx
        (
            "a byte of the frame",
            &[0x51, 0xC6, 0x04, 0x24, 1, 0x59],
            &[0xC3],
        ),
        // cli
        ("for the system", &[0xFA], &[0xC3]),
        // xchg ecx, esp; xchg ecx, esp
        ("another stack", &[0x87, 0xCC, 0x87, 0xCC], &[0xC3]),
        // xor eax, eax
        ("of no class", &[0x33, 0xC0], &[0xC3]),
        // mov eax, [eax-24h]
        ("of the class above", &[0x8B, 0x40, 0xDC], &[0xC3]),
        // mov eax, ecx; ret
        ("gives something else", &[], &[0x8B, 0xC1, 0xC3]),
        // mov ebx, eax; xor ebx, ebx; mov eax, ebx; ret
        (
            "gives what is lost",
            &[],
            &[0x8B, 0xD8, 0x33, 0xDB, 0x8B, 0xC3, 0xC3],
        ),
        // mov al, 1; ret
        ("gives a part of it", &[], &[0xB0, 1, 0xC3]),
        // mov dword [eax], 1; ret
        ("another table", &[], &[0xC7, 0, 1, 0, 0, 0, 0xC3]),
        // mov byte [eax+3], 1; ret
        ("a part of the table", &[], &[0xC6, 0x40, 3, 1, 0xC3]),
        // mov dword [eax-1], 1; ret
        (
            "before the object",
            &[],
            &[0xC7, 0x40, 0xFF, 1, 0, 0, 0, 0xC3],
        ),
        // mov dword [eax+edx+4], 1; ret
        ("by an index", &[], &[0xC7, 0x44, 0x10, 4, 1, 0, 0, 0, 0xC3]),
        // add dword [eax], 4; ret
        ("adds to the table", &[], &[0x83, 0, 4, 0xC3]),
        // mov edi, eax; stosd; ret
        ("by a string", &[], &[0x8B, 0xF8, 0xAB, 0x8B, 0xC7, 0xC3]),
        // test eax, eax; je to the ret; ret
        ("two ways", &[], &[0x85, 0xC0, 0x74, 0, 0xC3]),
        // push ebx; ret
        ("returns elsewhere", &[], &[0x53, 0xC3]),
        // mov [esp], ecx; ret
        ("changes the return", &[], &[0x89, 0x0C, 0x24, 0xC3]),
        // push eax; pop ecx; the call; mov eax, [esp-4]; ret
        (
            "below the stack",
            &[0x50, 0x59],
            &[0x8B, 0x44, 0x24, 0xFC, 0xC3],
        ),
        // push eax; mov byte [esp], 1; pop eax
        (
            "a part of the word",
            &[0x50, 0xC6, 0x04, 0x24, 1, 0x58],
            &[0xC3],
        ),
        // mov eax, fs:[eax]
        ("by a segment", &[0x64, 0x8B, 0], &[0xC3]),
        // mov dword fs:[eax+4], 1; ret
        (
            "in a segment",
            &[],
            &[0x64, 0xC7, 0x40, 4, 1, 0, 0, 0, 0xC3],
        ),
    ];
    for (name, before, code) in cases {
        assert_eq!(after(before, code), "NoResult", "{name}");
    }
    assert_eq!(made_by(|app, _| app.method()), "NoResult");
    // A second object of what a call left in ECX, or in EAX.
    let left = |first: fn(&mut Package, &Classes) -> u32, before: &[u8], between: &[u8]| {
        made_by(|app, made| {
            let first = first(app, made);
            let own = calling(app, before, first, between);
            calling(app, &[], made.plain, &[0xC3]);
            own
        })
    };
    // mov ecx, eax; the call; mov eax, ecx
    assert_eq!(
        left(|_, made| made.plain, &[0x8B, 0xC8], &[0x8B, 0xC1]),
        "NoResult"
    );
    assert_eq!(left(|app, _| app.method(), &[], &[]), "NoResult");
    // push eax; the call; pop eax
    assert_eq!(left(|app, _| app.method(), &[0x50], &[0x58]), MADE);
    // A jump to a routine that makes none, and one with no class for the one that makes it.
    let jumping = |before: &[u8], makes: bool| {
        made_by(|app, made| {
            let to = if makes { made.plain } else { app.method() };
            let own = app.put(before);
            let next = app.put(&[0xE9]) + 5;
            app.put(&to.wrapping_sub(next).to_le_bytes());
            own
        })
    };
    assert_eq!(jumping(&[], true), MADE);
    assert_eq!(jumping(&[], false), "NoResult");
    // xor eax, eax
    assert_eq!(jumping(&[0x33, 0xC0], true), "NoResult");
    // Another routine that receives the object, or an address of the frame, can change it. After
    // mov ebx, eax there is nothing, mov edx, esp; mov eax, ecx, or push eax before it and
    // mov eax, ecx after it. What the routine leaves in EBX comes back.
    let given: [&[u8]; 3] = [
        &[0x8B, 0xD8],
        &[0x8B, 0xD8, 0x8B, 0xD4, 0x8B, 0xC1],
        &[0x50, 0x8B, 0xD8, 0x8B, 0xC1],
    ];
    for hands in given {
        let seen = made_by(|app, made| {
            let other = app.method();
            let own = calling(app, &[], made.plain, hands);
            // mov eax, ebx; pop ecx when the object is there; ret
            let last: &[u8] = match hands[0] {
                0x50 => &[0x8B, 0xC3, 0x59, 0xC3],
                _ => &[0x8B, 0xC3, 0xC3],
            };
            calling(app, &[], other, last);
            own
        });
        assert_eq!(seen, "NoResult", "{hands:02X?}");
    }
    // push eax; pop ecx; mov ebx, eax; xor eax, eax; xor ecx, ecx, which leaves the object only below
    // the stack
    let seen = made_by(|app, made| {
        let other = app.method();
        let hands = [0x50, 0x59, 0x8B, 0xD8, 0x33, 0xC0, 0x33, 0xC9];
        let own = calling(app, &[], made.plain, &hands);
        calling(app, &[], other, &[0x8B, 0xC3, 0xC3]);
        own
    });
    assert_eq!(seen, MADE);
    // The same without any of them.
    let seen = made_by(|app, made| {
        let other = app.method();
        let own = calling(app, &[], made.plain, &[0x8B, 0xD8, 0x8B, 0xC1]);
        calling(app, &[], other, &[0x8B, 0xC3, 0xC3]);
        own
    });
    assert_eq!(seen, MADE);
}

/// What is read has an end, and an allocator past it is one that is not known.
#[test]
fn an_allocator_is_read_up_to_its_limits() {
    let padded = |more: usize| {
        made_by(|app, made| {
            let before = vec![0x90; more];
            calling(app, &before, made.plain, &[0xC3])
        })
    };
    // The call and the return.
    assert_eq!(padded(62), MADE);
    assert_eq!(padded(63), "NoResult");
    let chain = |more: usize| {
        made_by(|app, made| (0..more).fold(made.plain, |to, _| calling(app, &[], to, &[0xC3])))
    };
    assert_eq!(chain(4), MADE);
    assert_eq!(chain(5), "NoResult");
    // push ecx and pop ecx, as many times
    let deep = |more: usize| {
        made_by(|app, made| {
            calling(
                app,
                &vec![0x51; more],
                made.plain,
                &[&vec![0x59; more][..], &[0xC3]].concat(),
            )
        })
    };
    assert_eq!(deep(16), MADE);
    assert_eq!(deep(17), "NoResult");
    // One that calls itself gives nothing.
    let seen = made_by(|app, _| app.put(&[0xE8, 0xFB, 0xFF, 0xFF, 0xFF, 0xC3]));
    assert_eq!(seen, "NoResult");
}

/// An object of a class or of one below it can be of any of those. A class next to it says nothing.
#[test]
fn an_object_of_a_class_that_is_not_exact_can_be_by_any_allocator_below() {
    let shown = |odd_at: usize| {
        let mut app = Package::new("app.bpl");
        let made = classes(&mut app);
        let create = app.method();
        app.export("@Unit@TOne@$bctr$qqrv", create);
        let odd = app.method();
        app.export("@Unit@TOne@", made.one.vmt);
        let run = app.method();
        app.export("@Unit@TOne@Run$qqrv", run);
        let parent = [made.root, made.one, made.leaf][odd_at].cell;
        app.class(ClassParts {
            name: b"TOdd",
            parent,
            inherited: &[0, 0, odd],
            ..ClassParts::default()
        });
        with_reader(&[app.build()], |mut reader| {
            // The class of the object that the method received, and that class itself.
            let class = [(1, load(entry(EAX), 0)), new(3, create, made.one.cell)[0]];
            let below = call(create, from(&[1]), flagged(&[1]));
            let exact = call(create, from(&[2]), flagged(&[1]));
            [below, exact].map(|object| {
                let origins = [&class[..], &[(3, object)]].concat();
                reader.answer(&list(run, &[from(&[3])], &origins))
            })
        })
    };
    let exact = "=TOne +declared-types";
    let below = "TOne +declared-types +plain-new-instance";
    assert_eq!(shown(0), [below, exact]);
    for at in [1, 2] {
        assert_eq!(shown(at), ["NoResult", exact]);
    }
}

/// The allocators of all the classes are read once, however many objects are asked about.
#[test]
fn the_allocators_are_read_once() {
    let paid = |more: u32, are_odd: bool| {
        let mut app = Package::new("app.bpl");
        let made = classes(&mut app);
        let create = app.method();
        app.export("@Unit@TOne@$bctr$qqrv", create);
        app.export("@Unit@TOne@", made.one.vmt);
        let own = if are_odd { app.method() } else { made.plain };
        let run = app.method();
        app.export("@Unit@TOne@Run$qqrv", run);
        for _ in 0..more {
            app.class(ClassParts {
                name: b"TMany",
                parent: made.other.cell,
                inherited: &[0, 0, own],
                ..ClassParts::default()
            });
        }
        with_reader(&[app.build()], |mut reader| {
            let class = (1, load(entry(EAX), 0));
            let object = (2, call(create, from(&[1]), flagged(&[1])));
            let trace = list(run, &[from(&[2])], &[class, object]);
            [(); 2].map(|()| {
                let mut budget = Budget::default();
                crate::LOOKED.set(0);
                reader.objects.read(0, &trace, &mut budget).unwrap();
                assert!(crate::LOOKED.get() <= budget.used().work);
                budget.used().work
            })
        })
    };
    let ([first, again], [many, many_again]) = (paid(100, false), paid(1000, false));
    assert!(many > first + 900, "{first} {many}");
    assert!(many < 12 * first, "{first} {many}");
    assert_eq!(again, many_again);
    // Each one that is odd is looked at for every object.
    let ([_, few], [_, more]) = (paid(100, true), paid(1000, true));
    assert!(more >= few + 900, "{few} {more}");
}

/// Every instruction is paid for as it is decoded and as it is followed.
#[test]
fn an_allocator_pays_for_its_instructions() {
    let paid = |more: usize| {
        let mut app = Package::new("app.bpl");
        let made = classes(&mut app);
        let create = app.method();
        app.export("@Unit@TOne@$bctr$qqrv", create);
        let own = calling(&mut app, &vec![0x90; more], made.plain, &[0xC3]);
        let class = app.class(ClassParts {
            name: b"TBelow",
            parent: made.root.cell,
            inherited: &[0, 0, own],
            ..ClassParts::default()
        });
        with_reader(&[app.build()], |mut reader| {
            let trace = list(FUNCTION, &[from(&[2])], &new(2, create, class.cell));
            let mut budget = Budget::default();
            reader.objects.read(0, &trace, &mut budget).unwrap();
            budget.used().work
        })
    };
    let decoded = |count: u32| {
        let mut app = Package::new("app.bpl");
        let code = app.put(&[0x90; 32]);
        let file = app.build();
        let mut budget = Budget::default();
        let view = PeView::parse(&file, &mut budget).unwrap();
        let mut decoder = Decoder::new(&view, &mut budget).unwrap();
        for at in 0..count {
            let at = Va((code + at).into());
            decoder.decode(at, &mut budget).unwrap();
        }
        budget.used().work
    };
    let one = decoded(32) - decoded(31);
    assert_eq!(paid(40) - paid(8), 32 * (one + STEP_WORK));
}

/// A constructor that keeps what it receives gives back nil for nil, and one that shows something else
/// does not.
#[test]
fn a_constructor_gives_nil_back_only_when_it_gives_what_it_received() {
    let mut app = Package::new("app.bpl");
    classes(&mut app);
    let create = app.method();
    app.export("@Unit@TOne@$bctr$qqrv", create);
    with_reader(&[app.build()], |mut reader| {
        for (gives_eax, expected) in [
            (GivesBack::Unknown, "nil +declared-types"),
            (GivesBack::Received, "nil +declared-types"),
            (GivesBack::Number(5), "NoValue"),
            (GivesBack::Unshown, "NoValue"),
        ] {
            let object = Origin::Call {
                target: Target::Local(create - BASE),
                arguments: Some(Arguments {
                    eax: from(&[1]),
                    edx: flagged(&[0]),
                    gives_eax,
                }),
            };
            let seen = reader.last(&[(1, constant(0)), (2, object)]);
            assert_eq!(seen, expected, "{gives_eax:?}");
        }
    });
}

#[test]
fn a_cast_gives_nil_or_the_class_that_it_checks() {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    let cast = app.method();
    app.export(
        "@System@@AsClass$qqrx14System@TObjectp17System@TMetaClass",
        cast,
    );
    let test = app.method();
    app.export("@System@@IsClass$qqrv", test);
    with_reader(&[app.build()], |mut reader| {
        let mut shown = |by, class| {
            let object = call(by, entry(EAX), from(&[1]));
            reader.last(&[(1, class), (2, object)])
        };
        let one = "TOne | nil +declared-types";
        assert_eq!(shown(cast, cell(made.one.cell)), one);
        assert_eq!(shown(cast, constant(made.one.vmt)), one);
        assert_eq!(shown(cast, constant(5)), "NotAnObject");
        assert_eq!(shown(test, cell(made.one.cell)), "NoResult");
    });
}

/// `p := p.Next` from an object of one class, and a loop that no value enters.
#[test]
fn a_loop_has_the_smallest_type_that_agrees() {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    let create = app.method();
    app.export("@Unit@TOne@$bctr$qqrv", create);
    with_reader(&[app.build()], |mut reader| {
        let [first, second] = new(2, create, made.one.cell);
        // `TOne` leads to `TTwo` at 8, which leads to itself.
        let next = (3, load(from(&[2, 3]), 8));
        let shown = reader.last(&[first, second, next]);
        assert_eq!(shown, "TTwo | nil +declared-types +published-field");
        let trace = list(FUNCTION, &[from(&[2, 3])], &[first, second, next]);
        assert_eq!(
            reader.answer(&trace),
            "=TOne | TTwo | nil +declared-types +published-field"
        );
        assert_eq!(reader.last(&[(1, load(from(&[1]), 8))]), "NoValue");
        // One way into the loop without a type leaves all of it without one.
        let lost = (4, Origin::Unfollowed(Unfollowed::Frame));
        let next = (3, load(from(&[2, 3, 4]), 8));
        let trace = list(
            FUNCTION,
            &[from(&[2]), from(&[3]), from(&[2, 3])],
            &[first, second, next, lost],
        );
        let answers = reader.answers(&trace);
        let shown: Vec<_> = answers.iter().map(|answer| reader.show(answer)).collect();
        assert_eq!(shown, ["=TOne +declared-types", "Frame", "Frame"]);
    });
}

#[test]
fn a_join_has_what_every_part_supposes() {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    let create = app.method();
    app.export("@Unit@TOne@$bctr$qqrv", create);
    with_reader(&[app.build()], |mut reader| {
        let mut origins = Vec::new();
        let all = [made.one, made.two, made.leaf, made.other, made.root];
        for (at, class) in (2..).step_by(2).zip(all) {
            origins.extend(new(at, create, class.cell));
        }
        origins.push((20, constant(0)));
        let mut shown = |ats: &[u32]| reader.answer(&list(FUNCTION, &[from(ats)], &origins));
        assert_eq!(shown(&[2, 4]), "=TOne | =TTwo +declared-types");
        assert_eq!(
            shown(&[2, 8, 20]),
            "=TOne | =TOther | nil +declared-types +plain-new-instance"
        );
        let four = "=TOne | =TTwo | =TLeaf | =TOther +declared-types +plain-new-instance";
        assert_eq!(shown(&[2, 4, 6, 8]), four);
        // Five of them come together only through another definition.
        origins.push((30, load(from(&[2, 4, 6, 8]), 0)));
        origins.push((31, load(from(&[10]), 0)));
        let five = reader.answers(&list(FUNCTION, &[from(&[30, 31])], &origins));
        assert_eq!(five[0].evidence(), TypeEvidence::TooMany);
        let trace = list(FUNCTION, &[from(&[1, 2, 3, 4, 5])], &origins);
        assert_eq!(reader.answer(&trace), "ManyDefinitions");
        // So does an object read through too many definitions.
        origins.push((32, load(from(&[1, 2, 3, 4, 5]), 8)));
        assert_eq!(reader.last(&origins), "ManyDefinitions");
    });
}

/// Each hypothesis of a value on the way stays, and that of reaching a point
/// only when it is the one asked.
#[test]
fn the_hypotheses_of_every_link_are_kept() {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    let create = app.method();
    app.export("@Unit@TOne@$bctr$qqrv", create);
    let cast = app.method();
    app.export("@System@@AsClass$qqrv", cast);
    let each: Vec<_> = Hypothesis::ALL.into_iter().map(HypothesisSet::of).collect();
    let under = |read: Reaching, at: usize| Reaching {
        values: each[at],
        ..read
    };
    with_reader(&[app.build()], |mut reader| {
        let origins = [
            (1, cell(made.one.cell)),
            (
                2,
                call(create, under(from(&[1]), 0), under(flagged(&[1]), 1)),
            ),
            (3, load(under(from(&[2]), 2), 0)),
            (4, call(cast, entry(EAX), under(from(&[3]), 3))),
        ];
        let trace = list(FUNCTION, &[under(from(&[4]), 4)], &origins);
        let [answer] = reader.answers(&trace)[..] else {
            panic!()
        };
        let basis = answer.basis();
        let all = each[..5]
            .iter()
            .fold(HypothesisSet::EMPTY, |all, &one| all.union(one));
        assert_eq!((basis.values, basis.reach), (all, HypothesisSet::EMPTY));
        for &one in &each[..5] {
            let others = each[..5].iter().filter(|&&other| other != one);
            let others = others.fold(HypothesisSet::EMPTY, |all, &one| all.union(one));
            assert!(answer.assert_under(others, basis.program).is_none());
        }
        assert!(answer.assert_under(all, basis.program).is_some());
        let mut all = list(FUNCTION, &[], &origins).origins().to_vec();
        all.reverse();
        let asked = AskedValue {
            read: from(&[4]),
            reach: each[5],
            program: ProgramSet::of(Supposition::GivenModules),
        };
        let budget = &mut Budget::default();
        let trace = Trace::new(Va(FUNCTION.into()), vec![asked], all, budget).unwrap();
        let basis = reader.answers(&trace)[0].basis();
        assert_eq!(basis.reach, each[5]);
        assert!(!basis.values.contains(Hypothesis::ALL[4]));
        assert!(basis.program.contains(Supposition::GivenModules));
    });
}

#[test]
fn a_candidate_leads_only_to_candidates() {
    let mut app = Package::new("app.bpl");
    let root = app.class(ClassParts {
        name: b"TObject",
        modern: true,
        ..ClassParts::default()
    });
    app.export("@Unit@TObject@", root.vmt);
    let run = app.method();
    app.export("@Unit@TObject@Run$qqrv", run);
    with_reader(&[app.build()], |mut reader| {
        let origins = [(1, load(entry(EAX), 0)), (2, constant(0))];
        let trace = list(run, &[from(&[1]), from(&[1, 2])], &origins);
        for answer in reader.answers(&trace) {
            assert_eq!(answer.level(), Level::Candidate);
            let missing = answer.missing().unwrap();
            assert!(missing.contains(Missing::InstanceMethod));
        }
    });
}

#[test]
fn a_function_without_a_list_says_why() {
    let cause = Exhaustion::Cfg(CfgResource::ParentWork);
    let refused = [
        (
            Refusal::Degraded(DegradeCause::Traps),
            TypeEvidence::Degraded(DegradeCause::Traps),
        ),
        (Refusal::Incomplete(cause), TypeEvidence::Incomplete(cause)),
        (
            Refusal::NotAnalyzed(NotAnalyzed::NotInFlow),
            TypeEvidence::NotAnalyzed(NotAnalyzed::NotInFlow),
        ),
    ];
    for (why, evidence) in refused {
        let answer = TypeAnswer::refused(why);
        assert_eq!(answer.evidence(), evidence);
        assert!(answer.hint().is_none());
    }
}

/// Lists drawn at random, where each load and each cast reads up to four
/// definitions. A question has the same answer alone, among others, and when
/// the definitions are at other addresses.
#[test]
fn an_answer_does_not_depend_on_the_order() {
    const COUNT: u32 = 12;
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    let create = app.method();
    app.export("@Unit@TOne@$bctr$qqrv", create);
    let mut state = 1_u64;
    let mut next = |below: u32| {
        state = state
            .wrapping_mul(0x5851_F42D_4C95_7F2D)
            .wrapping_add(0x1405_7B7E_F767_814F);
        (state >> 33) as u32 % below
    };
    let (mut typed, mut none, mut many) = (0, 0, 0);
    with_reader(&[app.build()], |mut reader| {
        for _ in 0..500 {
            // The addresses in one order and in another one.
            let mut moved: Vec<u32> = (0..COUNT).collect();
            for at in (1..COUNT).rev() {
                moved.swap(at as usize, next(at + 1) as usize);
            }
            let mut lists = [Vec::new(), Vec::new()];
            for at in 0..COUNT {
                let mut reads: Vec<_> = (0..=next(3)).map(|_| next(COUNT)).collect();
                reads.sort_unstable();
                reads.dedup();
                let class = [made.one, made.two, made.leaf, made.other][next(4) as usize].cell;
                let (kind, disp) = (next(12), [0, 8, 0xC][next(3) as usize]);
                for (list, place) in lists.iter_mut().zip([None, Some(&moved)]) {
                    let to = |at: u32| 1 + place.map_or(at, |moved| moved[at as usize]);
                    let reads: Vec<_> = reads.iter().map(|&at| to(at)).collect();
                    let origin = match kind {
                        0 => constant(0),
                        1..4 => cell(class),
                        4..7 => call(create, from(&reads), flagged(&[1])),
                        7..11 => load(from(&reads), disp),
                        _ if next_is_lost(at) => Origin::Unfollowed(Unfollowed::Frame),
                        _ => cell(class),
                    };
                    list.push((to(at), origin));
                }
            }
            let reads: Vec<_> = (0..COUNT).map(|at| from(&[at + 1])).collect();
            let there: Vec<_> = moved.iter().map(|&at| from(&[at + 1])).collect();
            let answers = reader.answers(&list(FUNCTION, &reads, &lists[0]));
            let others = reader.answers(&list(FUNCTION, &there, &lists[1]));
            for (at, (one, other)) in answers.iter().zip(&others).enumerate() {
                match (one.evidence(), other.evidence()) {
                    // Of two conflicts, the first one is given.
                    (TypeEvidence::Conflict { .. }, TypeEvidence::Conflict { .. }) => {}
                    _ => assert_eq!(one, other),
                }
                let alone = reader.answers(&list(FUNCTION, &reads[at..=at], &lists[0]));
                assert_eq!(alone, [*one]);
                match one.evidence() {
                    TypeEvidence::TooMany => many += 1,
                    _ if one.hint().is_some() => typed += 1,
                    _ => none += 1,
                }
            }
        }
    });
    assert!(
        typed > 1000 && none > 1000 && many > 0,
        "{typed} {none} {many}"
    );
}

fn next_is_lost(at: u32) -> bool {
    at.is_multiple_of(2)
}

#[test]
fn a_list_has_one_origin_for_each_definition() {
    let one = (site(1, EAX), constant(0));
    let read = (site(2, EAX), load(from(&[1]), 8));
    let new = |reads: &[u32], origins: &[_]| {
        let reads = reads.iter().map(|&at| asked(from(&[at]))).collect();
        let budget = &mut Budget::default();
        Trace::new(Va(1), reads, origins.to_vec(), budget)
    };
    let stored = Origin::Stored {
        value: from(&[1]),
        stores: Definitions::One(site(9, ECX)),
        moved: false,
        nil: false,
        reach: HypothesisSet::EMPTY,
        program: ProgramSet::of(Supposition::PrivateLocals),
    };
    let stored = (site(2, EAX), stored);
    assert!(new(&[2], &[read, one]).is_ok());
    assert!(new(&[2], &[stored, one]).is_ok());
    for (reads, origins) in [
        (&[1][..], &[one, one][..]),
        (&[], &[read]),
        (&[], &[stored]),
        (&[3], &[one, read]),
    ] {
        assert!(matches!(
            new(reads, origins),
            Err(crate::Error::Malformed(_))
        ));
    }
}

/// A chain of `count` objects, each one in a field of the one before.
fn chain(count: u32, run: u32) -> Trace {
    let mut origins = vec![(1, load(entry(EAX), 8))];
    origins.extend((2..count + 1).map(|at| (at, load(from(&[at - 1]), 8))));
    list(run, &[from(&[count])], &origins)
}

/// A method of `TOne`, by its name.
fn run_of_one(app: &mut Package, made: &Classes) -> u32 {
    let run = app.method();
    app.export("@Unit@TOne@", made.one.vmt);
    app.export("@Unit@TOne@Run$qqrv", run);
    run
}

#[test]
fn a_list_is_paid_and_its_buffers_only_once() {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    let run = run_of_one(&mut app, &made);
    with_reader(&[app.build()], |mut reader| {
        let mut paid = Vec::new();
        for count in [100, 1000] {
            let trace = chain(count, run);
            let mut memory = Vec::new();
            for _ in 0..3 {
                let mut budget = Budget::default();
                crate::LOOKED.set(0);
                test_alloc::start();
                reader.objects.read(0, &trace, &mut budget).unwrap();
                let peak = test_alloc::stop().peak_real;
                let used = budget.used();
                assert!(peak <= used.memory_bytes as i64);
                assert!(crate::LOOKED.get() > 0 && crate::LOOKED.get() <= used.work);
                memory.push(used.memory_bytes);
                paid.push(used.work);
            }
            assert!(memory[0] > 0 && memory[1..] == [0, 0], "{memory:?}");
        }
        // Ten times the list is ten times the work and three or four more
        // steps in each search.
        assert!(paid[5] < 16 * paid[2], "{paid:?}");
        // The routine and the fields of a class are read at the first question
        // only.
        assert!(paid[0] > paid[1], "{paid:?}");
        let object = "TTwo | nil +declared-types +published-field";
        assert_eq!(reader.answer(&chain(3, run)), object);
    });
}

/// A routine can have any number of records, which are read for its first call
/// and for the first question about each of its registers.
#[test]
fn the_records_of_a_routine_are_read_once() {
    let mut app = Package::new("app.bpl");
    let create = app.method();
    let own: &[_] = &[(8, 0, 0, "Self")];
    let methods: Vec<_> = (0..1000)
        .map(|_| Method {
            name: "Create",
            code: create,
            flags: 4,
            signature: Some((0, 0, own)),
            ..Method::default()
        })
        .collect();
    let method_table = app.method_table(&[], &methods);
    let class = app.class(ClassParts {
        name: b"TMany",
        modern: true,
        method_table,
        ..ClassParts::default()
    });
    with_reader(&[app.build()], |mut reader| {
        let calls = |count: u32| {
            let mut origins = vec![(1, cell(class.cell))];
            origins.extend((2..count + 2).map(|at| (at, call(create, from(&[1]), flagged(&[1])))));
            list(FUNCTION, &[from(&[2])], &origins)
        };
        let starts = list(create, &[entry(EAX), entry(EDX), entry(ECX)], &[]);
        for (trace, more) in [(calls(1), calls(50)), (starts.clone(), starts)] {
            let mut paid = |trace| {
                let mut budget = Budget::default();
                crate::LOOKED.set(0);
                reader.objects.read(0, trace, &mut budget).unwrap();
                let used = budget.used().work;
                assert!(crate::LOOKED.get() <= used);
                used
            };
            let (first, again) = (paid(&trace), paid(&more));
            assert!(first > 1000 * 6 && again < first / 2, "{first} {again}");
        }
    });
}

/// A function can call one import from anywhere, and the name of the import can
/// have any length. Only the first call pays for it, by the slot or by a jump
/// through it.
#[test]
fn the_name_of_an_import_is_read_once() {
    for jumps in [false, true] {
        a_name_is_read_once(jumps);
    }
}

fn a_name_is_read_once(jumps: bool) {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    let long = "i".repeat(2000);
    let names = ["Run$qqri", &format!("Run$qqr{long}"), "$bctr$qqrv"];
    let targets = names.map(|name| {
        let slot = app.import("far.bpl", &format!("@Unit@TOne@{name}"));
        match jumps {
            true => Target::Local(jump(&mut app, slot) - BASE),
            false => Target::Import(slot - BASE),
        }
    });
    with_reader(&[app.build()], |mut reader| {
        let paid = targets.map(|target| {
            let calls = (2..52).map(|at| {
                let arguments = Some(Arguments {
                    eax: from(&[1]),
                    edx: flagged(&[1]),
                    gives_eax: crate::dataflow::GivesBack::Unknown,
                });
                (at, Origin::Call { target, arguments })
            });
            let origins: Vec<_> = calls.chain([(1, cell(made.one.cell))]).collect();
            let trace = list(FUNCTION, &[from(&[51])], &origins);
            let paid = [(); 2].map(|()| {
                let mut budget = Budget::default();
                reader.objects.read(0, &trace, &mut budget).unwrap();
                budget.used().work
            });
            (paid, reader.answer(&trace))
        });
        let [([_, short], _), ([first, again], other), (_, made)] = paid;
        // The search for one of the two may pass by the other in each of the 50 calls.
        assert!(again.abs_diff(short) <= 50, "{again} {short}");
        let name = long.len() as u64;
        assert!((again + name..again + 6 * name).contains(&first), "{first}");
        assert_eq!([other, made], ["NoResult", "=TOne +declared-types"]);
    });
}

/// A package can export a jump by the name of another method. A call of it
/// there goes to the import, and one from another file to that name, whichever
/// is asked first.
#[test]
fn a_jump_is_not_the_routine_that_its_address_names() {
    let mut far = Package::new("far.bpl");
    let slot = far.import("last.bpl", "@Unit@TOne@Run$qqrv");
    let code = jump(&mut far, slot);
    far.export("@Unit@TOne@$bctr$qqrv", code);
    let mut app = Package::new("app.bpl");
    let made = app.import("far.bpl", "@Unit@TOne@$bctr$qqrv");
    let files = [app.build(), far.build()];
    let asked = [
        (0, Target::Import(made - BASE), true),
        (1, Target::Local(code - BASE), false),
    ];
    for order in [[0, 1, 0], [1, 0, 1]] {
        with_reader(&files, |mut reader| {
            for (image, target, makes) in order.map(|at| asked[at]) {
                let wants = reader.objects.wants(image, target, &mut Budget::default());
                assert_eq!(wants.unwrap(), makes);
            }
        });
    }
}

/// A class can publish any number of fields, and a loop can load all of them.
/// The table is read once, and each load looks only for its own.
#[test]
fn a_load_does_not_pay_for_the_other_fields_of_the_class() {
    let paid = |count: u32| {
        let mut app = Package::new("app.bpl");
        let made = classes(&mut app);
        let offset = |at: u32| 8 + 4 * at;
        // From the last to the first, and the last one again with another class.
        let mut fields: Vec<_> = (0..count)
            .rev()
            .map(|at| (offset(at), "Field", made.one.cell))
            .collect();
        fields.push((offset(count - 1), "Again", made.other.cell));
        let fields = app.fields(&fields);
        let class = app.class(ClassParts {
            name: b"TMany",
            parent: made.root.cell,
            fields,
            ..ClassParts::default()
        });
        app.export("@Unit@TMany@", class.vmt);
        let run = app.method();
        app.export("@Unit@TMany@Run$qqrv", run);
        with_reader(&[app.build()], |mut reader| {
            let loads: Vec<_> = (0..100)
                .map(|at| (at + 1, load(entry(EAX), offset(at) as i32)))
                .collect();
            let trace = list(run, &[from(&[100])], &loads);
            assert_eq!(
                reader.answer(&trace),
                "TOne | nil +declared-types +published-field"
            );
            let last = [(1, load(entry(EAX), offset(count - 1) as i32))];
            let twice = list(run, &[from(&[1])], &last);
            assert_eq!(reader.answer(&twice), "TOne | nil against TOther | nil");
            let mut budget = Budget::default();
            crate::LOOKED.set(0);
            reader.objects.read(0, &trace, &mut budget).unwrap();
            assert!(crate::LOOKED.get() <= budget.used().work);
            budget.used().work
        })
    };
    let (few, many) = (paid(200), paid(200 * 16));
    // Four more steps of a search, in each load.
    assert!(few < many && many <= few + 100 * 4 * 2, "{few} {many}");
}

/// A file can give one offset to any number of fields. To put them in order is
/// paid once, and to look at each of them is paid by each load.
#[test]
fn a_load_pays_for_each_field_at_its_offset() {
    let mut app = Package::new("app.bpl");
    let fields = app.fields(&[(8, "Field", 0); 1000]);
    let class = app.class(ClassParts {
        name: b"TMany",
        fields,
        ..ClassParts::default()
    });
    app.export("@Unit@TMany@", class.vmt);
    let run = app.method();
    app.export("@Unit@TMany@Run$qqrv", run);
    with_reader(&[app.build()], |mut reader| {
        let trace = list(run, &[from(&[1])], &[(1, load(entry(EAX), 8))]);
        let [first, again] = [(); 2].map(|()| {
            let mut budget = Budget::default();
            crate::LOOKED.set(0);
            reader.objects.read(0, &trace, &mut budget).unwrap();
            budget.used().work
        });
        assert!((1000..=again).contains(&crate::LOOKED.get()));
        let mut table = Budget::default();
        let image = &reader.objects.classes().set().images()[0];
        let vmt = Va(u64::from(class.vmt));
        image
            .classes()
            .published_fields(image.view(), image.imports(), vmt, &mut table)
            .unwrap();
        let order = crate::cfg::sort_work(1000);
        assert!(
            first >= again + table.used().work + order,
            "{first} {again}"
        );
        assert_eq!(reader.answer(&trace), "ClassNotRead");
    });
}

/// What is kept of a routine is not taken for that of another, nor for that of
/// the same address of another image.
#[test]
fn the_routines_that_are_kept_stay_apart() {
    let files = [0, 1].map(|makes| {
        let mut app = Package::new(&format!("app{makes}.bpl"));
        let class = app.class(ClassParts {
            name: b"TOne",
            ..ClassParts::default()
        });
        app.export("@Unit@TOne@", class.vmt);
        let codes: Vec<_> = (0..64)
            .map(|at| {
                let code = app.method();
                if at % 2 == makes {
                    app.export("@Unit@TOne@$bctr$qqrv", code);
                }
                code
            })
            .collect();
        (app.build(), codes)
    });
    let [(first, codes), (second, same)] = files;
    assert_eq!(codes, same);
    with_reader(&[first, second], |mut reader| {
        let budget = &mut Budget::default();
        for _ in 0..2 {
            for (at, &code) in codes.iter().enumerate() {
                for image in [0, 1] {
                    let makes = at % 2 == image;
                    let target = Target::Local(code - BASE);
                    assert_eq!(reader.objects.wants(image, target, budget).unwrap(), makes);
                    let trace = list(code, &[entry(EAX)], &[]);
                    let objects = reader.objects.read(image, &trace, budget).unwrap();
                    assert_eq!(objects.get(0).hint().is_some(), makes);
                }
            }
        }
    });
}

/// A budget that ends leaves no answer, and the reader goes on well.
#[test]
fn a_list_that_the_budget_does_not_pay_has_no_answer() {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    let run = run_of_one(&mut app, &made);
    let trace = chain(6, run);
    let file = [app.build()];
    let paid = with_reader(&file, |mut reader| {
        let mut budget = Budget::default();
        reader.objects.read(0, &trace, &mut budget).unwrap();
        budget.used()
    });
    with_reader(&file, |mut reader| {
        let whole = reader.answers(&trace);
        for work in 0..paid.work {
            let mut budget = Budget::new(Limits {
                work,
                ..Limits::default()
            });
            if let Ok(objects) = reader.objects.read(0, &trace, &mut budget) {
                assert_eq!(*objects.get(0), whole[0]);
            }
        }
        assert_eq!(reader.answers(&trace), whole);
    });
    for memory in (0..paid.memory_bytes).step_by(64) {
        with_reader(&file, |mut reader| {
            let mut budget = Budget::new(Limits {
                memory_bytes: memory,
                ..Limits::default()
            });
            assert!(reader.objects.read(0, &trace, &mut budget).is_err());
        });
    }
}

/// What gives the class of a value goes back from the value to what the
/// function received or to a reference, one line for each and `nil` in none.
#[test]
fn a_type_has_what_gives_it() {
    use Source::{Cast, Constructor, Created, Field, Received, Reference};
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    app.export("@Unit@TTwo@", made.two.vmt);
    let run = app.method();
    app.export("@Unit@TTwo@Run$qqrv", run);
    let create = app.method();
    app.export("@Unit@TOne@$bctr$qqrv", create);
    let cast = app.method();
    app.export("@System@@AsClass$qqrv", cast);
    let self_ = DefSite::Entry(EAX);
    let eax = |at| site(at, EAX);
    let held = Origin::Held {
        entry: entry(EAX),
        reach: HypothesisSet::EMPTY,
    };
    let field = [(1, load(entry(EAX), 0xC))];
    type Sources = Vec<(DefSite, Source)>;
    let cases: Vec<(Vec<(u32, Origin)>, Sources)> = vec![
        (vec![(1, load(entry(EAX), 0))], vec![(self_, Received)]),
        (vec![(1, held)], vec![(self_, Received)]),
        (vec![(1, Origin::Created)], vec![(eax(1), Created)]),
        (field.to_vec(), vec![(eax(1), Field), (self_, Received)]),
        (vec![(1, constant(0))], vec![]),
        (vec![(1, constant(made.one.vmt))], vec![(eax(1), Reference)]),
        (
            new(2, create, made.one.cell).to_vec(),
            vec![(eax(2), Constructor), (eax(1), Reference)],
        ),
        (
            vec![
                (1, cell(made.one.cell)),
                (2, call(cast, entry(EAX), from(&[1]))),
            ],
            vec![(eax(2), Cast), (eax(1), Reference)],
        ),
        // A loop gets to each definition once.
        (
            vec![(2, held), (1, load(from(&[1, 2]), 0xC))],
            vec![(eax(1), Field), (self_, Received)],
        ),
    ];
    with_reader(&[app.build()], |mut reader| {
        let budget = &mut Budget::default();
        for (origins, sources) in cases {
            let last = eax(origins.last().unwrap().0);
            let trace = list(run, &[from(&[1])], &origins);
            let objects = reader.objects.read(0, &trace, budget).unwrap();
            let found = objects.sources(&trace, last, budget).unwrap();
            assert_eq!((found.found, found.more), (sources, false), "{origins:?}");
        }
        // Four references and the fields read through them.
        let mut origins: Vec<_> = (1..=4)
            .map(|at| {
                (
                    at,
                    constant([made.one, made.two, made.leaf, made.other][at as usize - 1].vmt),
                )
            })
            .collect();
        let of =
            |reader: &mut Ready<'_, '_, '_>, origins: &[(u32, Origin)], budget: &mut Budget| {
                let last = eax(origins.last().unwrap().0);
                let trace = list(run, &[], origins);
                let objects = reader.objects.read(0, &trace, budget).unwrap();
                objects.sources(&trace, last, budget).unwrap()
            };
        origins.push((5, call(create, from(&[1, 2, 3, 4]), flagged(&[1]))));
        let found = of(&mut reader, &origins, budget);
        assert_eq!(found.found.len(), crate::types::MAX_ALTS);
        assert_eq!(found.found[0], (eax(5), Constructor));
        assert!(found.more);
        origins[4].1 = load(from(&[1, 2, 3, 4]), 0);
        let found = of(&mut reader, &origins, budget);
        assert_eq!((found.found.len(), found.more), (4, false));
    });
}

/// A definition has its own type, and none when a part of it has none.
#[test]
fn a_definition_has_the_type_of_what_it_leaves() {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    with_reader(&[app.build()], |mut reader| {
        let origins = [
            (1, constant(made.one.vmt)),
            (2, constant(0)),
            (3, Origin::Unfollowed(Unfollowed::Calculated)),
            (4, load(from(&[2, 3]), 8)),
        ];
        let budget = &mut Budget::default();
        let trace = list(FUNCTION, &[from(&[1, 2])], &origins);
        let mut found = Vec::new();
        for at in 1..=4 {
            let objects = reader.objects.read(0, &trace, budget).unwrap();
            let left = objects.left(&trace, site(at, EAX), budget).unwrap();
            found.push(left.map(|left| reader.show(&left)));
        }
        assert_eq!(
            found,
            [
                Some("class =TOne".to_owned()),
                Some("nil".to_owned()),
                None,
                None
            ]
        );
    });
}

/// Every type of a list supposes what the analysis of its flow does, the one of a definition too.
/// That no value enters a loop is said without a type, so a constructor keeps the doubt of its flow
/// there, as in a point that the list refuses.
#[test]
fn a_type_inside_a_constructor_supposes_its_frame() {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    let create = app.method();
    app.export("@Unit@TOne@$bctr$qqrv", create);
    let orphan = DegradeCause::FrameOrphans;
    with_reader(&[app.build()], |mut reader| {
        let [first, second] = new(2, create, made.one.cell);
        let origins = [
            first,
            second,
            (3, load(from(&[2]), 8)),
            (4, load(from(&[4]), 8)),
            (5, Origin::Unfollowed(Unfollowed::Calculated)),
        ];
        let budget = &mut Budget::default();
        let mut shown = |program| {
            let reads = [2, 3, 4, 5].map(|at| AskedValue {
                program,
                ..asked(from(&[at]))
            });
            let all = list(FUNCTION, &[], &origins).origins().to_vec();
            let trace = Trace::new(Va(FUNCTION.into()), reads.to_vec(), all, budget).unwrap();
            let answers = reader.answers(&trace);
            let objects = reader.objects.read(0, &trace, budget).unwrap();
            let left = [1, 2, 3, 4, 5].map(|at| objects.left(&trace, site(at, EAX), budget));
            let left = left.map(|left| left.unwrap().map(|left| reader.show(&left)));
            let answers = answers.iter().map(|answer| reader.show(answer));
            let answers: Vec<_> = answers.collect();
            // The point that the list refuses, and the others as before.
            let refused = reader.answers(&trace.refusing(0, Refusal::Degraded(orphan)));
            assert_eq!(refused[0].evidence(), TypeEvidence::Degraded(orphan));
            let others = refused[1..].iter().map(|answer| reader.show(answer));
            assert!(others.eq(answers[1..].iter().cloned()));
            (answers, left)
        };
        let (plain, left) = shown(ProgramSet::EMPTY);
        let two = "TTwo | nil +declared-types +published-field";
        let made = "=TOne +declared-types";
        assert_eq!(plain, [made, two, "NoValue", "Calculated"]);
        let frame = "+constructor-frame";
        let some = |text: &str| Some(text.to_owned());
        assert_eq!(left[1..3], [some(made), some(two)]);
        let supposing = |text: &Option<String>| text.as_ref().map(|text| format!("{text} {frame}"));
        let (inside, behind) = shown(ProgramSet::of(Supposition::ConstructorFrame));
        assert_eq!(behind, left.each_ref().map(supposing));
        assert_eq!(
            inside[..2],
            [made, two].map(|text| format!("{text} {frame}"))
        );
        assert_eq!(
            inside[2..],
            [format!("Degraded({orphan:?})"), plain[3].clone()]
        );
    });
}

/// Each side of a conflict supposes what the analysis of the flow does, as a type does.
#[test]
fn a_conflict_inside_a_constructor_supposes_its_frame() {
    let mut app = Package::new("app.bpl");
    let made = classes(&mut app);
    let fields = app.fields(&[(8, "Again", made.other.cell)]);
    let below = app.class(ClassParts {
        name: b"TBelow",
        parent: made.one.cell,
        fields,
        ..ClassParts::default()
    });
    let run = app.method();
    app.export("@Unit@TBelow@", below.vmt);
    app.export("@Unit@TBelow@Run$qqrv", run);
    with_reader(&[app.build()], |mut reader| {
        let field = [(1, load(entry(EAX), 8))];
        for program in [
            ProgramSet::EMPTY,
            ProgramSet::of(Supposition::ConstructorFrame),
        ] {
            let read = AskedValue {
                program,
                ..asked(from(&[1]))
            };
            let all = list(run, &[], &field).origins().to_vec();
            let budget = &mut Budget::default();
            let trace = Trace::new(Va(run.into()), vec![read], all, budget).unwrap();
            let TypeEvidence::Conflict { first, second } = reader.answers(&trace)[0].evidence()
            else {
                panic!()
            };
            let own = ProgramSet::of(Supposition::Declared);
            let own = own.union(ProgramSet::of(Supposition::PublishedField));
            for side in [first, second] {
                let ConflictSide::Typed { basis, .. } = side else {
                    panic!("{side:?}")
                };
                assert_eq!(basis, Basis::on(own.union(program)));
            }
        }
    });
}

/// What says what a routine receives is the record, the names, or both when
/// it is not known which of them counts.
#[test]
fn a_declaration_is_the_record_or_the_names() {
    let mut app = Package::new("app.bpl");
    let codes = [(); 4].map(|()| app.method());
    let [described, named, twice, bare] = codes;
    let method = Method {
        name: "Run",
        code: described,
        flags: 2,
        signature: Some((0, 0, &[])),
        ..Method::default()
    };
    let method_table = app.method_table(&[], &[method]);
    let root = app.class(ClassParts {
        name: b"TObject",
        modern: true,
        method_table,
        ..ClassParts::default()
    });
    app.export("@Unit@TObject@", root.vmt);
    app.export("@Unit@TObject@Run$qqrv", described);
    app.export("@Unit@TObject@Walk$qqrv", named);
    app.export("@Unit@TObject@Step$qqrv", twice);
    app.export("@Unit@TObject@Stop$qqrv", twice);
    with_reader(&[app.build()], |mut reader| {
        let class = reader.classes.classes().next().unwrap();
        let mut said = |code: u32| {
            let code = ImageVa {
                image: 0,
                va: Va(code.into()),
            };
            let budget = &mut Budget::default();
            reader.objects.declaration(code, budget).unwrap()
        };
        let by = |record, name: Option<&'static [u8]>, others| Declaration {
            record,
            name,
            others,
        };
        assert_eq!(said(described), by(Some((class, b"Run")), None, 0));
        let walk: &[u8] = b"@Unit@TObject@Walk$qqrv";
        assert_eq!(said(named), by(None, Some(walk), 0));
        assert_eq!(said(twice).others, 1);
        assert_eq!(said(bare), Declaration::default());
    });
}
