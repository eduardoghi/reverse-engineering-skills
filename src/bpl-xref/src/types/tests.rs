//! The laws of the join over every answer of a small domain, and what the
//! questions about a routine pay. Names are synthetic.

use super::*;
use crate::cfg::CfgResource;
use crate::class_images::{Class as ClassParts, Package};
use crate::dataflow::{DegradeCause, Hypothesis, HypothesisSet};
use crate::images::{ImageSet, ImageVa};
use crate::interfaces::Guid;
use crate::locate::Exhaustion;
use crate::methods::MethodWorld;
use crate::program::Supposition;
use crate::values::NotAnalyzed;
use crate::{Budget, PeView, test_alloc};

/// `TObject`, two classes below it and one below the first of them, in the
/// order of `ClassId`.
fn with_classes<R>(check: impl FnOnce(&ClassWorld<'_, '_>, &[ClassId]) -> R) -> R {
    let mut app = Package::new("app.bpl");
    let mut class = |name, parent| {
        app.class(ClassParts {
            name,
            parent,
            ..ClassParts::default()
        })
    };
    let root = class(b"TObject", 0);
    let one = class(b"TOne", root.cell);
    class(b"TTwo", root.cell);
    class(b"TLeaf", one.cell);
    let file = app.build();
    let mut budget = Budget::default();
    let view = PeView::parse(&file, &mut budget).unwrap();
    let set = ImageSet::build(&[&view], &mut budget).unwrap();
    let world = ClassWorld::build(&set, &mut budget).unwrap();
    let classes: Vec<_> = world.classes().collect();
    check(&world, &classes)
}

fn externals() -> [Class; 2] {
    let mut budget = Budget::default();
    let mut symbols = Symbols::build(Vec::new(), &mut budget).unwrap();
    [&b"@One@TFar@"[..], b"@Two@TFar@"].map(|symbol| {
        let symbol = ClassSymbol {
            module: b"far.bpl",
            symbol,
        };
        Class::External(symbols.number(symbol, &mut budget).unwrap())
    })
}

const GUID: Guid = [7; 16];

/// Alternatives of every kind, some of which cover others.
fn alternatives(classes: &[ClassId]) -> Vec<Alt> {
    let known = classes.iter().map(|&class| Class::Known(class));
    let mut alts = Vec::new();
    for class in known.chain(externals()) {
        for exact in [false, true] {
            alts.push(Alt::Instance { class, exact });
        }
    }
    let class = Class::Known(classes[1]);
    alts.extend([false, true].map(|exact| Alt::Meta { class, exact }));
    alts.push(Alt::Interface(None));
    alts.push(Alt::Interface(Some(InterfaceKey::Guid(GUID))));
    alts
}

/// The types of up to `most` alternatives, with and without `nil`.
fn types(alts: &[Alt], most: usize) -> Vec<Type> {
    let mut found = vec![Type::NONE, Type::NIL];
    let mut last = vec![Type::NONE];
    for _ in 0..most {
        let mut next = Vec::new();
        for one in &last {
            for alt in alts {
                if one.alts().last().is_none_or(|last| last < alt) {
                    next.push(one.join(&Type::of(*alt)).unwrap());
                }
            }
        }
        for one in &next {
            found.extend([*one, one.join(&Type::NIL).unwrap()]);
        }
        last = next;
    }
    found
}

/// The instances and class references that a type has among `classes`, by
/// the meaning of each alternative.
fn holds(found: &Type, class: ClassId, meta: bool, classes: &ClassWorld<'_, '_>) -> bool {
    found.alts().iter().any(|alt| {
        let (of, exact) = match *alt {
            Alt::Instance { class, exact } if !meta => (class, exact),
            Alt::Meta { class, exact } if meta => (class, exact),
            _ => return false,
        };
        let Class::Known(of) = of else { return false };
        let below = classes.descends(class, of);
        of == class || (!exact && below.is_some_and(|below| below.fact))
    })
}

#[test]
fn the_join_of_types_is_a_union() {
    with_classes(|world, classes| {
        let types = types(&alternatives(classes), 2);
        for one in &types {
            assert_eq!(one.join(one), Some(*one));
            assert_eq!(one.join(&Type::NONE), Some(*one));
            for two in &types {
                let joined = one.join(two);
                assert_eq!(joined, two.join(one));
                let joined = joined.expect("two and two are within the limit");
                assert_eq!(joined.nil(), one.nil() || two.nil());
                for alt in one.alts().iter().chain(two.alts()) {
                    assert!(joined.alts().contains(alt));
                }
                assert!(joined.alts().is_sorted_by(|one, two| one < two));
                for &class in classes {
                    for meta in [false, true] {
                        let either = [one, two].map(|one| holds(one, class, meta, world));
                        assert_eq!(holds(&joined, class, meta, world), either[0] || either[1]);
                    }
                }
            }
        }
    });
}

/// The limit stops a join by what it joins, and not by the order.
#[test]
fn the_join_of_types_is_associative_at_the_limit_too() {
    with_classes(|_, classes| {
        let types = types(&alternatives(classes)[..7], 2);
        let join = |one: Option<Type>, two: Option<Type>| one?.join(&two?);
        let (mut within, mut beyond) = (0, 0);
        for &one in &types {
            for &two in &types {
                for &three in &types {
                    let first = join(one.join(&two), Some(three));
                    assert_eq!(first, join(Some(one), two.join(&three)));
                    *(if first.is_some() {
                        &mut within
                    } else {
                        &mut beyond
                    }) += 1;
                }
            }
        }
        assert!(within > 0 && beyond > 0);
    });
}

#[test]
fn a_type_is_read_without_what_another_alternative_covers() {
    with_classes(|world, classes| {
        let types = types(&alternatives(classes), 2);
        for one in &types {
            let reduced = one.reduced(world);
            assert_eq!(reduced.nil(), one.nil());
            assert_eq!(reduced.reduced(world), reduced);
            assert!(reduced.alts().iter().all(|alt| one.alts().contains(alt)));
            for alt in one.alts() {
                assert!(reduced.alts().iter().any(|kept| kept.covers(alt, world)));
            }
            for &class in classes {
                for meta in [false, true] {
                    let whole = holds(one, class, meta, world);
                    assert_eq!(holds(&reduced, class, meta, world), whole);
                }
            }
            // Reading before a join gives what reading after it does.
            for two in &types {
                let late = one.join(two).unwrap().reduced(world);
                let early = reduced.join(&two.reduced(world)).unwrap().reduced(world);
                assert_eq!(early, late);
            }
        }
    });
}

#[test]
fn an_alternative_covers_what_it_has_and_nothing_else() {
    with_classes(|world, classes| {
        let [root, one, two, leaf] = *classes else {
            panic!()
        };
        let known = |class, exact| Alt::Instance {
            class: Class::Known(class),
            exact,
        };
        let covers = |one: Alt, other: Alt| one.covers(&other, world);
        // The exact class and the one above it, which can be any below it.
        assert!(covers(known(one, false), known(leaf, true)));
        assert!(covers(known(one, false), known(leaf, false)));
        assert!(covers(known(one, false), known(one, true)));
        assert!(!covers(known(one, true), known(one, false)));
        assert!(!covers(known(one, true), known(leaf, true)));
        assert!(!covers(known(two, false), known(leaf, true)));
        assert!(!covers(known(leaf, false), known(one, false)));
        assert!(covers(known(root, false), known(two, true)));
        let meta = Alt::Meta {
            class: Class::Known(one),
            exact: true,
        };
        assert!(!covers(known(root, false), meta) && !covers(meta, known(one, true)));
        let [far, other] = externals().map(|class| Alt::Instance {
            class,
            exact: false,
        });
        assert!(covers(far, far) && !covers(far, other));
        assert!(!covers(known(root, false), far) && !covers(far, known(one, true)));
        let interface = Alt::Interface(Some(InterfaceKey::Guid(GUID)));
        assert!(covers(Alt::Interface(None), interface));
        assert!(!covers(interface, Alt::Interface(None)));
        assert!(!covers(known(root, false), interface));
    });
}

/// Different hypotheses in each part of the basis.
fn bases() -> [Basis; 4] {
    let values = HypothesisSet::of(Hypothesis::Returns);
    let reach = HypothesisSet::of(Hypothesis::NoAlias);
    [
        Basis::FILES,
        Basis {
            values,
            ..Basis::FILES
        },
        Basis {
            reach,
            ..Basis::FILES
        },
        Basis::on(ProgramSet::of(Supposition::Declared)),
    ]
}

/// Answers of every kind. Of those without a type, no two that only their
/// order tells apart.
fn answers(classes: &[ClassId]) -> Vec<TypeAnswer> {
    let known = |class: usize, exact| {
        Type::of(Alt::Instance {
            class: Class::Known(classes[class]),
            exact,
        })
    };
    let mut wide = Type::NIL;
    for class in 0..3 {
        wide = wide.join(&known(class, true)).unwrap();
    }
    let mut found = Vec::new();
    for one in [Type::NONE, Type::NIL, known(1, false), known(3, true), wide] {
        for basis in bases() {
            found.push(TypeAnswer::proven(one, basis));
            for missing in Missing::ALL {
                found.push(TypeAnswer::proven(one, basis).lacking(missing));
            }
        }
    }
    found.extend(without_type());
    found
}

fn without_type() -> [TypeAnswer; 7] {
    let side = TypeAnswer::unknown(Unknown::NoSelf).side();
    let too_many = (0..=MAX_ALTS as u8)
        .map(|last| Type::of(Alt::Interface(Some(InterfaceKey::Guid([last; 16])))))
        .map(|found| TypeAnswer::proven(found, Basis::FILES))
        .reduce(TypeAnswer::join)
        .unwrap();
    assert_eq!(too_many.evidence(), TypeEvidence::TooMany);
    [
        too_many,
        TypeAnswer::conflict(side, side),
        TypeAnswer::unknown(Unknown::NoSignature),
        TypeAnswer::unknown(Unknown::NoSelf),
        TypeAnswer::degraded(DegradeCause::Traps),
        TypeAnswer::not_analyzed(NotAnalyzed::Unreached),
        TypeAnswer::incomplete(Exhaustion::Cfg(CfgResource::Edges)),
    ]
}

/// Every hypothesis, supposition and lack of an answer with a type.
fn rests_on(answer: &TypeAnswer) -> (Basis, Vec<Missing>) {
    match answer.evidence() {
        TypeEvidence::Proven(basis) => (basis, Vec::new()),
        TypeEvidence::Candidate { missing, basis } => (basis, missing.iter().collect()),
        other => panic!("{other:?}"),
    }
}

#[test]
fn a_join_of_answers_drops_nothing_of_either() {
    with_classes(|_, classes| {
        let answers = answers(classes);
        for &one in &answers {
            assert_eq!(one.join(one), one);
            for &two in &answers {
                let joined = one.join(two);
                assert_eq!(joined, two.join(one));
                assert!(joined.level() >= one.level().max(two.level()));
                let (Some((first, _)), Some((second, _))) = (one.hint(), two.hint()) else {
                    assert!(joined.hint().is_none());
                    continue;
                };
                let Some((found, _)) = joined.hint() else {
                    assert_eq!(joined.evidence(), TypeEvidence::TooMany);
                    assert_eq!(first.join(second), None);
                    continue;
                };
                assert_eq!(Some(*found), first.join(second));
                let (basis, missing) = rests_on(&joined);
                for part in [one, two] {
                    let (own, lacks) = rests_on(&part);
                    assert!(own.is_subset(basis));
                    assert!(lacks.iter().all(|lack| missing.contains(lack)));
                }
                // And nothing is there that neither has.
                let (one, two) = (rests_on(&one), rests_on(&two));
                assert_eq!(basis, one.0.union(two.0));
                assert!(
                    missing
                        .iter()
                        .all(|lack| one.1.contains(lack) || two.1.contains(lack))
                );
            }
        }
    });
}

#[test]
fn a_join_of_answers_is_associative_and_grows_with_each_part() {
    with_classes(|_, classes| {
        let answers = answers(classes);
        for &one in &answers {
            for &two in &answers {
                let first = one.join(two);
                for &three in &answers {
                    let joined = first.join(three);
                    assert_eq!(joined, one.join(two.join(three)));
                    // What rests on more never joins into what rests on less.
                    if joined.hint().is_some() {
                        assert!(rests_on(&first).0.is_subset(rests_on(&joined).0));
                    }
                }
            }
        }
    });
}

/// Two causes that stopped the same work have no order between them, and the
/// first one stays.
#[test]
fn the_reason_further_from_a_type_is_the_one_that_stays() {
    let reasons = without_type();
    for (at, one) in reasons.iter().enumerate() {
        for two in &reasons[at..] {
            assert_eq!(one.join(*two), *two);
            assert_eq!(two.join(*one), *two);
        }
    }
    let other = TypeAnswer::incomplete(Exhaustion::BatchFlows);
    let own = TypeAnswer::incomplete(Exhaustion::Cfg(CfgResource::Edges));
    assert_eq!(other.join(own), other);
    assert_eq!(own.join(other), own);
}

#[test]
fn only_a_proof_is_asserted_and_only_under_what_it_supposes() {
    let declared = ProgramSet::of(Supposition::Declared);
    let given = ProgramSet::of(Supposition::GivenModules);
    let both = declared.union(given);
    for basis in bases() {
        let proven = TypeAnswer::proven(Type::NIL, basis);
        let none = HypothesisSet::EMPTY;
        let proof = proven.assert_under(basis.values, both).unwrap();
        assert_eq!((*proof.found, proof.basis), (Type::NIL, basis));
        let supposes = !basis.program.is_empty();
        for refused in [ProgramSet::EMPTY, given] {
            let answer = proven.assert_under(basis.values, refused);
            assert_eq!(answer.is_none(), supposes);
        }
        // The hypotheses of the reach go with the proof and do not refuse it.
        let rests = !basis.values.is_empty();
        for refused in [none, HypothesisSet::of(Hypothesis::NoAlias)] {
            assert_eq!(proven.assert_under(refused, both).is_none(), rests);
        }
        let level = if basis == Basis::FILES {
            Level::Proven
        } else {
            Level::Conditional
        };
        assert_eq!(proven.level(), level);
        for missing in Missing::ALL {
            let candidate = proven.lacking(missing);
            assert_eq!(candidate.assert_under(basis.values, both), None);
            assert_eq!(candidate.level(), Level::Candidate);
            let (found, evidence) = candidate.hint().unwrap();
            assert_eq!(*found, Type::NIL);
            let missing = MissingSet::of(missing);
            assert_eq!(evidence, TypeEvidence::Candidate { missing, basis });
        }
    }
    let levels = without_type().map(|answer| {
        let proof = answer.assert_under(HypothesisSet::EMPTY, both);
        assert!(proof.is_none() && answer.hint().is_none());
        // Without a type, a side of a conflict says nothing.
        assert_eq!(answer.side(), ConflictSide::NotKnown);
        answer.level()
    });
    let unknown = Level::Unknown;
    assert_eq!(
        levels,
        [
            unknown,
            unknown,
            unknown,
            unknown,
            unknown,
            unknown,
            Level::Incomplete
        ]
    );
}

#[test]
fn what_an_answer_rests_on_reaches_every_part_of_it() {
    let [_, values, reach, program] = bases();
    let whole = values.union(reach).union(program);
    let lacking = |missing, basis| ConflictSide::Typed {
        found: Type::NIL,
        missing,
        basis,
    };
    let side = |basis| lacking(None, basis);
    for (own, more) in [
        (values, reach.union(program)),
        (program, values.union(reach)),
    ] {
        let proven = TypeAnswer::proven(Type::NIL, own);
        assert_eq!(proven.under(more), TypeAnswer::proven(Type::NIL, whole));
        for missing in Missing::ALL {
            let expected = TypeAnswer::proven(Type::NIL, whole).lacking(missing);
            assert_eq!(proven.lacking(missing).under(more), expected);
        }
        let conflict = TypeAnswer::conflict(side(own), side(Basis::FILES)).under(more);
        assert_eq!(conflict, TypeAnswer::conflict(side(whole), side(more)));
        let not_known = TypeAnswer::conflict(ConflictSide::NotKnown, side(own));
        assert_eq!(
            not_known.under(more),
            TypeAnswer::conflict(ConflictSide::NotKnown, side(whole))
        );
    }
    let lacks = TypeAnswer::proven(Type::NIL, values)
        .lacking(Missing::InstanceMethod)
        .lacking(Missing::NotHelper)
        .lacking(Missing::ParameterHome)
        .lacking(Missing::EveryCaller)
        .lacking(Missing::VariableType);
    let all = Missing::ALL
        .map(MissingSet::of)
        .into_iter()
        .reduce(MissingSet::union);
    assert_eq!(lacks.side(), lacking(all, values));
    assert_eq!(rests_on(&lacks), (values, Missing::ALL.to_vec()));
    assert_eq!(
        Missing::ALL.map(Missing::as_str),
        [
            "instance-method",
            "not-a-helper",
            "parameter-home",
            "every-caller",
            "variable-type"
        ]
    );
}

fn counted<R>(query: impl FnOnce(&mut Budget) -> R) -> (u64, u64, R) {
    let mut budget = Budget::default();
    crate::LOOKED.set(0);
    let answer = query(&mut budget);
    (budget.used().work, crate::LOOKED.get(), answer)
}

/// Building a reader and asking about each routine pay for the searches that
/// they make, whatever the number of names, and for the memory.
#[test]
fn a_reader_and_its_questions_pay_before_they_run() {
    let mut asked = Vec::new();
    for count in [50, 400] {
        let mut app = Package::new("app.bpl");
        let class = app.class(ClassParts {
            name: b"TObject",
            ..ClassParts::default()
        });
        app.export("@Unit@TObject@", class.vmt);
        let codes: Vec<_> = (0..count).map(|_| app.method()).collect();
        for (at, &code) in codes.iter().enumerate() {
            app.export(&format!("@Unit@TObject@Run{at:03}$qqrv"), code);
        }
        for at in 0..count {
            app.import("Lib.bpl", &format!("@Unit@TFar{at:03}@"));
            app.import("lib.bpl", &format!("@Unit@TFar{at:03}@"));
        }
        let new = app.import("lib.bpl", "@Unit@TNew@Run$qqrv");
        let file = app.build();
        let mut budget = Budget::default();
        let view = PeView::parse(&file, &mut budget).unwrap();
        let set = ImageSet::build(&[&view], &mut budget).unwrap();
        let world = ClassWorld::build(&set, &mut budget).unwrap();
        let methods = MethodWorld::build(&world, &mut budget).unwrap();
        let mut budget = Budget::default();
        crate::LOOKED.set(0);
        test_alloc::start();
        let mut reader = EntryReader::new(&world, &methods, &mut budget).unwrap();
        let peak = test_alloc::stop().peak_real;
        assert!(peak > 0 && peak <= budget.used().memory_bytes as i64);
        assert!(crate::LOOKED.get() > 0 && crate::LOOKED.get() <= budget.used().work);
        // The names of the modules have no case.
        assert_eq!(reader.symbols().len(), count);
        let mut most = 0;
        for &code in &codes {
            let code = ImageVa {
                image: 0,
                va: crate::Va(u64::from(code)),
            };
            let (paid, looked, entry) = counted(|budget| reader.at(code, None, budget).unwrap());
            assert_eq!(entry.eax.level(), Level::Conditional);
            assert!(looked > 0 && looked <= paid, "{looked} for {paid}");
            most = most.max(paid);
        }
        asked.push(most);
        let target = set
            .follow(0, crate::Va(u64::from(new)), &mut budget)
            .unwrap();
        for _ in 0..2 {
            let (paid, looked, _) =
                counted(|budget| reader.called(0, target, None, budget).unwrap());
            assert!(looked > 0 && looked <= paid, "{looked} for {paid}");
            assert_eq!(reader.symbols().len(), count + 1);
        }
    }
    // Eight times the names are three more steps of each search. Two are for
    // the address, one for the ordinal and one for the class.
    assert_eq!(asked[1] - asked[0], 3 * 4, "{asked:?}");
}

/// Which classes may be helpers is found in one look at each line, however
/// long, and paid with its memory.
#[test]
fn the_classes_that_may_be_helpers_pay_once_for_each_class() {
    let paid = [100, 200, 400].map(|count: usize| {
        let mut app = Package::new("app.bpl");
        let mut parent = app.import("lib.bpl", "@Unit@TFar@");
        for at in 0..count {
            let class = app.class(ClassParts {
                name: format!("T{at:03}").as_bytes(),
                parent,
                ..ClassParts::default()
            });
            parent = class.cell;
        }
        let file = app.build();
        let mut budget = Budget::default();
        let view = PeView::parse(&file, &mut budget).unwrap();
        let set = ImageSet::build(&[&view], &mut budget).unwrap();
        let world = ClassWorld::build(&set, &mut budget).unwrap();
        let methods = MethodWorld::build(&world, &mut budget).unwrap();
        let mut budget = Budget::default();
        crate::LOOKED.set(0);
        test_alloc::start();
        let reader = EntryReader::new(&world, &methods, &mut budget).unwrap();
        let peak = test_alloc::stop().peak_real;
        drop(reader);
        let (paid, looked) = (budget.used().work, crate::LOOKED.get());
        assert!(peak <= budget.used().memory_bytes as i64);
        assert!(looked > 5 * count as u64 && looked <= paid, "{looked}");
        for work in [paid / 2, paid - 1] {
            let mut budget = Budget::new(crate::Limits {
                work,
                ..crate::Limits::default()
            });
            assert!(EntryReader::new(&world, &methods, &mut budget).is_err());
        }
        paid
    });
    // The searches for a class or a section take the same steps in the three.
    let [first, second] = [paid[1] - paid[0], paid[2] - paid[1]];
    assert!(second < 2 * first + first / 4, "{paid:?}");
}

/// The names of an image are put in the order of their ordinals.
#[test]
fn a_reader_pays_to_sort_the_names() {
    let paid = [50, 400].map(|count: u32| {
        let mut app = Package::new("app.bpl");
        app.class(ClassParts {
            name: b"TObject",
            ..ClassParts::default()
        });
        for at in 0..count {
            let code = app.method();
            app.export(&format!("@Unit@Run{at:03}$qqrv"), code);
        }
        let file = app.build();
        let mut budget = Budget::default();
        let view = PeView::parse(&file, &mut budget).unwrap();
        let set = ImageSet::build(&[&view], &mut budget).unwrap();
        let world = ClassWorld::build(&set, &mut budget).unwrap();
        let methods = MethodWorld::build(&world, &mut budget).unwrap();
        let (paid, ..) = counted(|budget| {
            EntryReader::new(&world, &methods, budget).unwrap();
        });
        assert!(paid >= u64::from(count * count.ilog2()), "{paid}");
        paid
    });
    assert!(paid[1] < 16 * paid[0], "{paid:?}");
}

/// Each name of the image is looked at to know whose a class with the name of
/// the one above every helper is, and all of them are paid. One with data is
/// no helper whatever its symbol is.
#[test]
fn a_reader_pays_to_look_for_the_symbol_of_the_class_above_every_helper() {
    let cases = [
        (&b"TClassHelperBase"[..], 20),
        (b"TClassHelperBass", 20),
        (b"TClassHelperBase", 400),
    ];
    let [helper, other, large] = cases.map(|(name, size)| {
        let mut app = Package::new("app.bpl");
        app.class(ClassParts {
            name,
            size,
            ..ClassParts::default()
        });
        for at in 0..400 {
            let code = app.method();
            app.export(&format!("@Unit@Run{at:03}$qqrv"), code);
        }
        for at in 0..64 {
            app.forward(&format!("@Unit@Far{at:02}$qqrv"), "far.Run");
        }
        let file = app.build();
        let mut budget = Budget::default();
        let view = PeView::parse(&file, &mut budget).unwrap();
        let set = ImageSet::build(&[&view], &mut budget).unwrap();
        let world = ClassWorld::build(&set, &mut budget).unwrap();
        let methods = MethodWorld::build(&world, &mut budget).unwrap();
        let (paid, looked, ()) = counted(|budget| {
            EntryReader::new(&world, &methods, budget).unwrap();
        });
        (paid, looked)
    });
    let names = helper.1 - other.1;
    // Each name can have to be compared whole, and its ordinal searched among
    // those of the 64 forwarders.
    let whole = 464 * ("@System@TClassHelperBase@".len() + 6) as u64;
    assert!(
        names >= 464 && helper.0 - other.0 >= whole,
        "{helper:?} {other:?}"
    );
    assert!(large.0 < other.0 + 464, "{large:?} {other:?}");
}

/// The place of a new symbol is paid with those that move for it.
#[test]
fn a_new_symbol_pays_for_the_ones_after_it() {
    let names: Vec<_> = (0..64).map(|at| format!("@Unit@T{at:02}@")).collect();
    let symbol = |name| ClassSymbol {
        module: b"lib.bpl",
        symbol: name,
    };
    let all = names.iter().map(|name| symbol(name.as_bytes())).collect();
    let mut symbols = Symbols::build(all, &mut Budget::default()).unwrap();
    let mut paid = |name| {
        let (paid, looked, _) = counted(|budget| symbols.number(symbol(name), budget).unwrap());
        assert!(looked <= paid);
        paid
    };
    let (last, first) = (paid(b"@Unit@TZZ@"), paid(b"@Unit@T//@"));
    assert_eq!(first - last, 65);
    // Found, so nothing moves. One more symbol than for `last`.
    assert_eq!(paid(b"@Unit@TZZ@"), last);
}

/// The bytes that the comparisons of the sort can read are paid.
#[test]
fn the_order_of_the_symbols_pays_for_their_length() {
    const COUNT: usize = 64;
    let build = |length| {
        let names: Vec<_> = (0..COUNT)
            .map(|at| format!("{at:0length$}").into_bytes())
            .collect();
        let symbols = names.iter().map(|symbol| ClassSymbol {
            module: b"lib.bpl",
            symbol,
        });
        let symbols = symbols.collect();
        counted(|budget| Symbols::build(symbols, budget).unwrap().len())
    };
    let ((short, ..), (long, _, count)) = (build(10), build(1010));
    assert_eq!(count, COUNT);
    let compared = u64::from(COUNT.ilog2()) * COUNT as u64;
    assert!(long - short >= compared * 1000, "{short} {long}");
}

/// A symbol is one name in one module, whose name has no case, and keeps its
/// number whatever the order in which the others come.
#[test]
fn a_symbol_has_one_number() {
    let names = [&b"@U@TB@"[..], b"@U@TD@", b"@U@TA@", b"@U@TC@", b"@u@tb@"];
    let modules = [&b"two.bpl"[..], b"one.bpl", b"six.bpl"];
    let upper = [&b"TWO.BPL"[..], b"ONE.BPL", b"SIX.BPL"];
    let all: Vec<_> = names
        .iter()
        .flat_map(|&symbol| modules.map(|module| ClassSymbol { module, symbol }))
        .collect();
    for first in [0, 4, all.len()] {
        let budget = &mut Budget::default();
        // The ones from the start can repeat.
        let start = [&all[..first], &all[..first]].concat();
        let mut symbols = Symbols::build(start, budget).unwrap();
        assert_eq!(symbols.len(), first);
        let ids: Vec<_> = all
            .iter()
            .map(|&symbol| symbols.number(symbol, budget).unwrap())
            .collect();
        assert_eq!(symbols.len(), all.len());
        for ((at, &symbol), id) in all.iter().enumerate().zip(ids) {
            let (found, module) = (symbols.get(id), upper[at % modules.len()]);
            assert_eq!((found.module, found.symbol), (symbol.module, symbol.symbol));
            assert_eq!(symbols.is_first(id), at < first);
            let again = ClassSymbol { module, ..symbol };
            assert_eq!(symbols.number(again, budget).unwrap(), id);
        }
    }
}

/// The image given for the module of a parent can be of another version, so
/// the class below it stays apart from the one above.
#[test]
fn a_descent_through_an_import_covers_nothing() {
    let mut lib = Package::new("lib.bpl");
    let root = lib.class(ClassParts {
        name: b"TObject",
        ..ClassParts::default()
    });
    lib.export("@Unit@TObject@", root.vmt);
    let mut app = Package::new("app.bpl");
    let parent = app.import("lib.bpl", "@Unit@TObject@");
    let one = app.class(ClassParts {
        name: b"TOne",
        parent,
        ..ClassParts::default()
    });
    app.class(ClassParts {
        name: b"TLeaf",
        parent: one.cell,
        ..ClassParts::default()
    });
    let files = [lib.build(), app.build()];
    let mut budget = Budget::default();
    let views = files
        .each_ref()
        .map(|file| PeView::parse(file, &mut budget).unwrap());
    let set = ImageSet::build(&views.each_ref(), &mut budget).unwrap();
    let world = ClassWorld::build(&set, &mut budget).unwrap();
    let below = |class| Alt::Instance {
        class: Class::Known(class),
        exact: false,
    };
    let [root, one, leaf] = world.classes().map(below).collect::<Vec<_>>()[..] else {
        panic!()
    };
    assert!(one.covers(&leaf, &world));
    assert!(!root.covers(&one, &world) && !root.covers(&leaf, &world));
    let both = Type::of(root).join(&Type::of(leaf)).unwrap();
    assert_eq!(both.reduced(&world), both);
}

/// Two types that declare one GUID are one interface, and one without a GUID
/// is only itself.
#[test]
fn an_interface_is_its_guid_when_it_has_one() {
    let mut app = Package::new("app.bpl");
    app.class(ClassParts {
        name: b"TObject",
        ..ClassParts::default()
    });
    let infos = [("IOne", GUID), ("ITwo", GUID), ("IBare", [0; 16])]
        .map(|(name, guid)| app.interface_type(name, 0, guid).info);
    let file = app.build();
    let mut budget = Budget::default();
    let view = PeView::parse(&file, &mut budget).unwrap();
    let set = ImageSet::build(&[&view], &mut budget).unwrap();
    let world = ClassWorld::build(&set, &mut budget).unwrap();
    let interfaces = InterfaceWorld::build(&world, &mut budget).unwrap();
    let kinds = infos.map(|info| {
        let info = ImageVa {
            image: 0,
            va: crate::Va(u64::from(info)),
        };
        InterfaceKey::Type(interfaces.find(info, &mut budget).unwrap().unwrap())
    });
    let [one, two, bare] = kinds.map(|kind| Alt::interface(kind, &interfaces));
    let guid = InterfaceKey::Guid(GUID);
    assert_eq!(one, Alt::Interface(Some(guid)));
    assert_eq!((one, one), (two, Alt::interface(guid, &interfaces)));
    assert_eq!(bare, Alt::Interface(Some(kinds[2])));
}
