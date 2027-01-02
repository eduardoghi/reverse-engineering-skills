//! The charges of the slots against counts made where the work is done.
//! Names are synthetic.

use super::*;
use crate::class_images::{Class, Interface, Package};
use crate::images::ImageSet;
use crate::interfaces::IUNKNOWN;
use crate::{PeView, test_alloc};

/// Runs `query` with a new budget and returns the work it paid, the looks it
/// took and its answer.
fn counted<R>(query: impl FnOnce(&mut Budget) -> R) -> (u64, u64, R) {
    let mut budget = Budget::default();
    crate::LOOKED.set(0);
    let answer = query(&mut budget);
    (budget.used().work, crate::LOOKED.get(), answer)
}

fn with_set(files: &[Vec<u8>], check: impl FnOnce(&ImageSet<'_>)) {
    let mut budget = Budget::default();
    let views: Vec<_> = files
        .iter()
        .map(|file| PeView::parse(file, &mut budget).unwrap())
        .collect();
    let views: Vec<_> = views.iter().collect();
    check(&ImageSet::build(&views, &mut budget).unwrap());
}

fn with_worlds(file: Vec<u8>, check: impl FnOnce(&ClassWorld<'_, '_>, &InterfaceWorld<'_>)) {
    with_set(&[file], |set| {
        let classes = ClassWorld::build(set, &mut Budget::default()).unwrap();
        let interfaces = InterfaceWorld::build(&classes, &mut Budget::default()).unwrap();
        check(&classes, &interfaces);
    });
}

/// `classes` classes of two methods, the first one above the others, in an
/// image with as many `imports` and `sections` more.
fn package(classes: usize, imports: usize, sections: u32) -> Vec<u8> {
    let mut app = Package::new("app.bpl");
    app.more_sections = sections;
    let method = app.method();
    for _ in 0..imports {
        app.import("lib.bpl", "X");
    }
    let mut parent = 0;
    for _ in 0..classes {
        let class = app.class(Class {
            name: if parent == 0 { b"TObject" } else { b"TClass" },
            parent,
            methods: &[method, method],
            ..Class::default()
        });
        if parent == 0 {
            parent = class.cell;
        }
    }
    app.class(Class {
        name: b"TObject",
        ..Class::default()
    });
    app.build()
}

/// Bytes of a slot.
const DWORD: u64 = 4;

/// Reading a slot and finding the end of a table pay before they run for the
/// looks of their searches and for the bytes. Each package has one table large
/// enough that one search in it costs more than what the charge has to spare,
/// so that every search is needed.
#[test]
fn a_slot_and_the_end_of_a_table_pay_for_each_search() {
    for (count, imports, sections) in [(1, 0, 0), (2048, 0, 0), (1, 2048, 0), (1, 1, 64)] {
        with_worlds(package(count, imports, sections), |classes, interfaces| {
            let reader = SlotReader::new(classes, interfaces, &mut Budget::default()).unwrap();
            for class in classes.classes().take(count.min(40)) {
                for offset in [-0x24, -0x20, -4, 0, 4, 8, 0x7fff_fffc] {
                    let (paid, looked, slot) =
                        counted(|budget| reader.vmt_slot(class, offset, budget).unwrap());
                    let read = DWORD * u64::from(slot != Slot::Absent);
                    assert!(looked + read <= paid, "{offset:#x}, {looked} for {paid}");
                    let spare = paid - looked - read;
                    let code = matches!(slot, Slot::Code { .. });
                    assert!(!code || spare <= 8, "{looked} for {paid}");
                }
                let vmt = classes.vmt(class);
                let tables = &classes.set().images()[vmt.image];
                let (paid, looked, end) = counted(|budget| tables.vmt_end(vmt.va, budget).unwrap());
                // From the interface table to the name.
                let read = 8 * DWORD;
                assert!(end.is_some() && (looked + read..=looked + read + 4).contains(&paid));
            }
        });
    }
}

/// Forgetting the ends that are slots pays for each class, each relocation
/// and each search, and one search serves the relocations between two ends.
#[test]
fn the_relocations_are_looked_at_once_for_every_table() {
    let mut works = Vec::new();
    for (count, backwards) in [(64u32, false), (128, false), (64, true)] {
        let mut app = Package::new("app.bpl");
        app.backwards = backwards;
        let first = app.put(&[0; 4 * 4 * 128]);
        let end = |at: u32| first + 16 * at;
        for at in 0..count {
            // Three before each end and, in one of four, the end itself.
            let dwords = if at % 4 == 0 { 1..=4 } else { 1..=3 };
            dwords.for_each(|dword| app.relocate(end(at) + 4 * dword));
        }
        let data = app.build();
        let view = PeView::parse(&data, &mut Budget::default()).unwrap();
        // Two tables can have one end, and some have none.
        let ends = (0..count).flat_map(|at| [Some(end(at + 1)), None, Some(end(at + 1))]);
        let mut ends: Vec<_> = ends.collect();
        let scan = counted(|budget| Relocations::scan_highlow(&view, budget, |_, _| Ok(())));
        let (paid, looked, ()) =
            counted(|budget| forget_relocated(&view, &mut ends, budget).unwrap());
        for (at, ends) in (0..).zip(ends.as_chunks::<3>().0) {
            let end = (at % 4 != 0).then_some(end(at + 1));
            assert_eq!(ends, &[end, None, end]);
        }
        let count = u64::from(count);
        let relocations = 3 * count + count / 4;
        let searches = count + count / 4;
        let search = search_work(count as usize);
        let own = 9 * count + relocations + searches * search;
        assert_eq!(paid - scan.0, own);
        assert!(looked - relocations <= searches * search);
        works.push((own - searches * search, search));
    }
    assert_eq!(works[1], (2 * works[0].0, works[0].1 + 1));
}

/// The work of a list is the same for each table that it reads, and its
/// memory is paid once for every question.
#[test]
fn a_list_pays_for_each_table_and_keeps_its_buffer() {
    let mut works = Vec::new();
    for count in [300, 600] {
        with_worlds(package(count, 0, 0), |classes, interfaces| {
            let mut budget = Budget::default();
            test_alloc::start();
            let mut reader = SlotReader::new(classes, interfaces, &mut budget).unwrap();
            let base = classes.classes().next().unwrap();
            let vmt = classes.vmt(base);
            let tables = &classes.set().images()[vmt.image];
            let (each, ..) = counted(|budget| tables.vmt_end(vmt.va, budget));
            let end = |class| {
                let end = tables.vmt_end(classes.vmt(class).va, &mut Budget::default());
                end.unwrap().map(|end| end.0 as u32)
            };
            let mut ends: Vec<_> = classes.classes().map(end).collect();
            let (relocations, ..) =
                counted(|budget| forget_relocated(tables.view(), &mut ends, budget));
            let tables = (count as u64 + 1) * (each + 3);
            assert_eq!(budget.used().work, tables + relocations);
            let end = size_of::<Option<u32>>() + size_of::<(u64, bool)>() + size_of::<u32>();
            let ends = (count + 1) * end;
            let decoder = size_of::<Decoder<'_>>() + Decoder::factory_bytes();
            let built = (ends + decoder) as u64;
            assert_eq!(budget.used().memory_bytes, built);
            let mut paid = Vec::new();
            for _ in 0..2 {
                for (receiver, offset, targets) in [
                    (Receiver::Below(base), 0, count),
                    (Receiver::AnyClass, 4, count),
                    (Receiver::Below(base), 8, 0),
                ] {
                    let before = budget.used().work;
                    crate::LOOKED.set(0);
                    let answer = reader.targets(receiver, offset, &mut budget).unwrap();
                    assert_eq!(answer.targets.len(), targets, "{receiver:?}");
                    let work = budget.used().work - before;
                    assert!(crate::LOOKED.get() + DWORD * targets as u64 <= work);
                    paid.push(work);
                }
            }
            let peak = test_alloc::stop().peak_real;
            let memory = budget.used().memory_bytes;
            assert!(peak <= memory as i64, "{peak} bytes for {memory}");
            let (first, second) = paid.split_at(3);
            assert_eq!(first, second);
            let targets = memory - built;
            // The buffer grows by halves, and none is paid again.
            assert!(targets <= (4 * (count + 1) * size_of::<SlotTarget>()) as u64);
            works.push(first.to_vec());
        });
    }
    // Each table costs the same. `TLast` is only in the list of any class.
    let [small, large] = [&works[0], &works[1]];
    let each = (large[0] - small[0]) / 300;
    assert_eq!((small[0], large[0]), (300 * each, 600 * each));
    assert_eq!(large[1] - small[1], 300 * each);
    assert_eq!((small[2], large[2]), (300, 600));
}

/// What a question passes over is paid too, each line that leaves the images
/// by the symbols compared.
#[test]
fn a_list_pays_for_the_lines_that_it_passes_over() {
    const COUNT: usize = 50;
    const MODULE: &str = "lib.bpl";
    let mut app = Package::new("app.bpl");
    let parent = app.import(MODULE, "@Lib@TBase@");
    for _ in 0..COUNT {
        app.class(Class {
            name: b"TClass",
            parent,
            ..Class::default()
        });
    }
    with_worlds(app.build(), |classes, interfaces| {
        let mut reader = SlotReader::new(classes, interfaces, &mut Budget::default()).unwrap();
        for name in [&b"@Lib@TBasf@"[..], b"X"] {
            let base = External {
                symbol: ImportTarget::Name { hint: 0, name },
                ..classes.external()[0].1
            };
            let (paid, _, targets) = counted(|budget| {
                let answer = reader.targets(Receiver::BelowImport(base), 0, budget);
                answer.unwrap().targets.len()
            });
            assert_eq!(targets, 0);
            assert_eq!(paid, (COUNT * (MODULE.len() + name.len() + 2)) as u64);
        }
        let by_ordinal = External {
            symbol: ImportTarget::Ordinal(1),
            ..classes.external()[0].1
        };
        assert_eq!(by_ordinal.compare_work(), MODULE.len() as u64 + 2);
        assert!(by_ordinal.same_symbol(&by_ordinal));
        assert!(!by_ordinal.same_symbol(&classes.external()[0].1));
    });
}

/// Asking for a symbol pays for the search of its name and for those of each
/// entry that has it. A short name does not hide them behind its comparisons.
#[test]
fn a_symbol_pays_for_its_searches() {
    const NAME: &str = "S";
    for (others, copies) in [(0, 1), (3000, 1), (0, 400)] {
        let mut lib = Package::new("lib.bpl");
        let [method, last] = [(); 2].map(|()| lib.method());
        for _ in 0..others {
            // Only the ordinals of these are searched.
            lib.forward("Other", "rtl.Symbol");
        }
        for copy in 0..copies {
            lib.export(NAME, if copy + 1 == copies { last } else { method });
        }
        with_set(&[lib.build()], |set| {
            let mut asked = Vec::new();
            for code in [last, method, last + 1] {
                let at = ImageVa {
                    image: 0,
                    va: Va(u64::from(code)),
                };
                let (paid, looked, found) =
                    counted(|budget| set.exports_as(at, NAME.as_bytes(), budget).unwrap());
                assert!(looked <= paid, "{looked} looks for {paid}");
                asked.push(found);
            }
            assert_eq!(asked, [true, copies > 1, false]);
        });
    }
}

/// Reading the jump of an import stub pays for its searches, and the mark of
/// an abstract method for the comparison of the symbol too.
#[test]
fn an_import_jump_pays_for_its_searches() {
    for (slots, sections) in [(1, 0), (2048, 0), (1, 64)] {
        let mut app = Package::new("app.bpl");
        app.more_sections = sections;
        let cells: Vec<_> = (0..slots).map(|_| app.import("lib.bpl", "X")).collect();
        app.align();
        let mut codes = vec![app.method(), app.put(&[0xff, 0x25])];
        app.dword(cells[0]);
        // A jump through a dword that is no import.
        codes.push(app.put(&[0xff, 0x25]));
        app.dword(codes[0]);
        app.class(Class {
            name: b"TObject",
            ..Class::default()
        });
        with_worlds(app.build(), |classes, interfaces| {
            let set = classes.set();
            let reader = SlotReader::new(classes, interfaces, &mut Budget::default()).unwrap();
            for (code, jump) in codes.into_iter().zip([false, true, false]) {
                let code = ImageVa {
                    image: 0,
                    va: Va(u64::from(code)),
                };
                let (paid, looked, target) =
                    counted(|budget| set.import_jump(code, budget).unwrap());
                assert_eq!(target.is_some(), jump);
                assert!(looked + 6 <= paid, "{looked} looks for {paid}");
                let target = SlotTarget {
                    code: code.va,
                    class: classes.classes().next().unwrap(),
                    path: Path::Vmt,
                    bounded: true,
                    program: ProgramSet::EMPTY,
                };
                let (marked, looked, _) =
                    counted(|budget| reader.is_known_abstract(&target, budget).unwrap());
                assert!(looked + 6 <= marked);
                assert!(!jump || marked == paid + ABSTRACT_ERROR.len() as u64);
            }
        });
    }
}

/// A reader pays for the decoder of each image and for the list of them.
#[test]
fn a_reader_pays_for_a_decoder_of_each_image() {
    let files =
        ["a.bpl", "b.bpl", "c.bpl", "d.bpl", "e.bpl"].map(|name| Package::new(name).build());
    with_set(&files, |set| {
        let classes = ClassWorld::build(set, &mut Budget::default()).unwrap();
        let interfaces = InterfaceWorld::build(&classes, &mut Budget::default()).unwrap();
        let mut budget = Budget::default();
        SlotReader::new(&classes, &interfaces, &mut budget).unwrap();
        let each = size_of::<Decoder<'_>>() + Decoder::factory_bytes();
        assert_eq!(budget.used().memory_bytes, (files.len() * each) as u64);
    });
}

/// `count` classes with one interface each, below the first one. The first
/// stub jumps to a method and the second one calls the first virtual method.
fn holders(count: usize, sections: u32) -> Vec<u8> {
    let mut app = Package::new("app.bpl");
    app.more_sections = sections;
    let method = app.method();
    let jump = app.jump(&[0x83, 0xc0, 0xf8], method);
    let call = app.put(&[
        0x83, 0xc0, 0xf8, 0x50, 0x8b, 0, 0x8b, 0, 0x87, 4, 0x24, 0xc3,
    ]);
    let mut parent = 0;
    for _ in 0..count {
        let methods = app.table(&[jump, call]);
        let interfaces = app.interfaces(&[Interface {
            guid: IUNKNOWN,
            methods,
            ioffset: 8,
            ..Interface::default()
        }]);
        let class = app.class(Class {
            name: if parent == 0 { b"TObject" } else { b"TClass" },
            parent,
            interfaces,
            methods: &[method],
            ..Class::default()
        });
        if parent == 0 {
            parent = class.cell;
        }
    }
    app.class(Class {
        name: b"TObject",
        ..Class::default()
    });
    app.build()
}

/// A stub pays for its instructions and for the two searches that say whether
/// its target is code.
#[test]
fn a_stub_pays_for_asking_whether_its_target_is_code() {
    with_worlds(holders(1, 64), |classes, interfaces| {
        let mut reader = SlotReader::new(classes, interfaces, &mut Budget::default()).unwrap();
        let methods = interfaces.entries()[0].methods.unwrap();
        let tables = &classes.set().images()[0];
        let slot = tables.slot_code(methods.start, &mut Budget::default());
        let va = slot.unwrap().unwrap();
        let (paid, looked, stub) = counted(|budget| reader.read_stub(0, va, 8, budget).unwrap());
        assert!(matches!(stub, Stub::Method(_)));
        // The same instructions without the question.
        let (alone, alone_looked, ()) = counted(|budget| {
            for at in [va, Va(va.0 + 3)] {
                reader.decoders[0].decode(at, budget).unwrap();
            }
        });
        let asked = looked - alone_looked;
        assert!(asked > 0 && asked <= paid - alone, "{asked} looks");
        assert!(paid - alone < asked + section_work(tables.view()));
    });
}

/// Each entry of an interface costs the same, and those that the question
/// passes over pay for the question about their type.
#[test]
fn a_list_of_interfaces_pays_for_each_entry() {
    let mut works = Vec::new();
    let mut virtual_method = 0;
    for count in [300, 600] {
        with_worlds(holders(count, 0), |classes, interfaces| {
            // The first read of a process builds the tables of the decoder,
            // which no budget pays.
            let mut first = SlotReader::new(classes, interfaces, &mut Budget::default()).unwrap();
            let asked = first.targets(Receiver::AnyInterface, 0, &mut Budget::default());
            assert_eq!(asked.unwrap().targets.len(), count);
            let mut budget = Budget::default();
            test_alloc::start();
            let mut reader = SlotReader::new(classes, interfaces, &mut budget).unwrap();
            let mut paid = Vec::new();
            for _ in 0..2 {
                for (receiver, offset, targets) in [
                    // One target for each entry.
                    (Receiver::AnyInterface, 0, count),
                    // Every class for the first entry and one for the others.
                    (Receiver::AnyInterface, 4, 2 * count - 1),
                    (Receiver::Interface(InterfaceKey::Guid(IUNKNOWN)), 0, count),
                    (Receiver::Interface(InterfaceKey::Guid([1; 16])), 0, 0),
                ] {
                    let before = budget.used().work;
                    crate::LOOKED.set(0);
                    let answer = reader.targets(receiver, offset, &mut budget).unwrap();
                    assert_eq!(answer.targets.len(), targets, "{receiver:?}");
                    let work = budget.used().work - before;
                    let stubs = if targets == 0 { 0 } else { count as u64 };
                    let read = DWORD * (stubs + targets as u64 - u64::from(offset == 0) * stubs);
                    assert!(crate::LOOKED.get() + read <= work);
                    paid.push(work);
                }
            }
            let peak = test_alloc::stop().peak_real;
            let memory = budget.used().memory_bytes as i64;
            assert!(peak <= memory, "{peak} bytes for {memory}");
            let (first, second) = paid.split_at(4);
            assert_eq!(first, second);
            works.push(first.to_vec());
            // The entry and the question about its type.
            let key = InterfaceKey::Guid([1; 16]);
            let entry = &interfaces.entries()[0];
            let (asked, ..) =
                counted(|budget| interfaces.standing(entry, key, &[], budget).unwrap());
            assert_eq!(first[3], count as u64 * (asked + 1));
            let class = classes.classes().next().unwrap();
            let (slot, ..) = counted(|budget| reader.vmt_slot(class, 0, budget));
            virtual_method = slot + 1;
        });
    }
    // Twice the entries cost twice as much, but `n` of them lead to `2n - 1`
    // virtual methods.
    let more: Vec<_> = works[0]
        .iter()
        .zip(&works[1])
        .map(|(small, large)| large - 2 * small)
        .collect();
    assert_eq!(more, [0, virtual_method, 0, 0]);
}
