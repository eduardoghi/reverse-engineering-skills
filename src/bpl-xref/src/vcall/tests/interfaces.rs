//! The calls through a parameter that the name of its function says to be an
//! interface.

use super::received::{each_of, is_first};
use super::*;

const NO_GUID: [u8; 16] = [0; 16];

/// `mov eax, esi`, `mov eax, [ebp-4]` and `mov eax, edi` in the constructors of
/// [`Made::constructor`].
const SELF: Code<'static> = Bytes(&[0x8b, 0xc6]);
const KEPT: Code<'static> = Bytes(&[0x8b, 0x45, 0xfc]);
const GIVEN: Code<'static> = Bytes(&[0x8b, 0xc7]);
/// `test ecx, ecx; je` over [`KEPT`].
const EITHER: Code<'static> = Bytes(&[0x85, 0xc9, 0x74, 3]);

fn guid(first: u8) -> [u8; 16] {
    let mut guid = [7; 16];
    guid[0] = first;
    guid
}

/// What follows `$qqr` in the name of a function that takes an interface, with
/// `before` for its modifiers. `named` has the unit before the name.
fn takes(before: &str, named: &str) -> String {
    let text = format!("System@%DelphiInterface$t{}{named}%", named.len());
    format!("{before}{}{text}", text.len())
}

/// A package whose classes have three methods for the interface that each one
/// implements.
struct Made {
    package: Package,
    object: Vmt,
    names: usize,
}

impl Made {
    fn new(module: &str) -> Self {
        let mut package = Package::new(module);
        let object = package.class(Class {
            name: b"TObject",
            ..Class::default()
        });
        Self {
            package,
            object,
            names: 0,
        }
    }

    /// An interface of `unit` below the one of the cell `parent`. Gives the cell
    /// of its type info.
    fn declare(&mut self, unit: &str, name: &str, parent: u32, guid: [u8; 16]) -> u32 {
        let kind = self.package.interface_type(name, parent, guid);
        self.package.put(&[unit.len() as u8]);
        self.package.put(unit.as_bytes());
        kind.cell
    }

    /// A class that implements an interface with `slots` methods, and the row
    /// that each one of them gives.
    fn implement(
        &mut self,
        name: &str,
        guid: [u8; 16],
        kind: u32,
        slots: usize,
    ) -> Vec<(u64, u64)> {
        // add eax, -8
        let methods: Vec<_> = (0..slots).map(|_| self.package.method()).collect();
        let stubs: Vec<_> = methods
            .iter()
            .map(|&method| self.package.jump(&[0x83, 0xc0, 0xf8], method))
            .collect();
        let methods_at = self.package.table(&stubs);
        let interfaces = self.package.interfaces(&[Interface {
            guid,
            methods: methods_at,
            ioffset: 8,
            kind,
            ..Interface::default()
        }]);
        let class = self.package.class(Class {
            name: name.as_bytes(),
            parent: self.object.cell,
            interfaces,
            ..Class::default()
        });
        let row = |&method: &u32| (u64::from(method), u64::from(class.vmt));
        methods.iter().map(row).collect()
    }

    /// A class with an entry of `kind` whose table of methods has `slots`, none
    /// for one that a property gives.
    fn holds(&mut self, name: &str, guid: [u8; 16], kind: u32, slots: &[u32]) {
        let methods = match slots {
            [] => 0,
            _ => self.package.table(slots),
        };
        let interfaces = self.package.interfaces(&[Interface {
            guid,
            methods,
            ioffset: 8,
            kind,
            ..Interface::default()
        }]);
        self.package.class(Class {
            name: name.as_bytes(),
            parent: self.object.cell,
            interfaces,
            ..Class::default()
        });
    }

    /// The same for one whose stubs call the first method of its VMT.
    fn implement_by_vmt(&mut self, name: &str, guid: [u8; 16], kind: u32) -> Vec<(u64, u64)> {
        let method = self.package.method();
        // add eax, -8; push eax; mov eax, [eax]; mov eax, [eax]; xchg [esp], eax; ret
        let stub = self.package.put(&[
            0x83, 0xc0, 0xf8, 0x50, 0x8b, 0, 0x8b, 0, 0x87, 4, 0x24, 0xc3,
        ]);
        let methods = self.package.table(&[stub; 3]);
        let interfaces = self.package.interfaces(&[Interface {
            guid,
            methods,
            ioffset: 8,
            kind,
            ..Interface::default()
        }]);
        let class = self.package.class(Class {
            name: name.as_bytes(),
            parent: self.object.cell,
            interfaces,
            methods: &[method],
            ..Class::default()
        });
        vec![(method.into(), class.vmt.into()); 3]
    }

    /// Adds a function that the package exports with `parameters`, and gives its
    /// last site.
    fn function(&mut self, parameters: &str, pieces: &[Code<'_>]) -> u32 {
        let (start, site) = put(&mut self.package, pieces);
        self.names += 1;
        let name = format!("@App@F{}$qqr{parameters}", self.names);
        self.package.export(&name, start);
        site
    }

    /// One that calls the second method of its first parameter.
    fn calls(&mut self, parameters: &str) -> u32 {
        self.function(parameters, &[TABLE, BY_EDX, RET])
    }

    /// One whose start only its call shows, with `piece` before its own call.
    /// Gives the start too.
    fn called(&mut self, piece: Code<'_>) -> (u32, u32) {
        self.package.align();
        self.package.put(b"\x0bABCDEFGHIJK");
        let (first, last) = (Bytes(&[0x55, 0x8b, 0xec]), Bytes(&[0x5d, 0xc3]));
        put(&mut self.package, &[first, piece, BY_EDX, last])
    }

    /// Adds a constructor of `TLeaf` that receives `parameters` and an object, and
    /// gives its last site. Past the call that gives its own, `inner` has that one
    /// in esi and [`KEPT`], and the first parameter in edi.
    fn constructor(&mut self, parameters: &str, inner: &[Code<'_>]) -> u32 {
        // mov [ebp-4], eax
        let inner = [&[Bytes(&[0x89, 0x45, 0xfc])], inner].concat();
        let body = framed(&mut self.package, &inner);
        // Its flow is not exhaustive, so what is next to it could be of it.
        let fence = |made: &mut Self| (0..4).for_each(|_| _ = made.function("v", &[RET]));
        fence(self);
        // push ebp; mov ebp, esp; push ecx; push edi; mov edi, ecx
        let first = Bytes(&[0x55, 0x8b, 0xec, 0x51, 0x57, 0x8b, 0xf9]);
        // pop edi; pop ecx; pop ebp; ret
        let last = Bytes(&[0x5f, 0x59, 0x5d, 0xc3]);
        let (start, site) = put(&mut self.package, &[&[first][..], &body, &[last]].concat());
        // Each one has another name.
        let other = format!("App@T{}", self.names);
        let name = format!("$bctr$qqr{parameters}p{}{other}", other.len());
        self.package.export(&format!("@App@TLeaf@{name}"), start);
        fence(self);
        site
    }

    fn build(mut self) -> Vec<u8> {
        // The end of the last table.
        self.package.class(Class {
            name: b"TObject",
            ..Class::default()
        });
        self.package.build()
    }
}

/// The rows of the first image at the slot `slot` of each one of `classes`.
fn rows(classes: &[&Vec<(u64, u64)>], slot: usize) -> Vec<(usize, u64, u64)> {
    let row = |class: &&Vec<(u64, u64)>| (0, class[slot].0, class[slot].1);
    let mut rows: Vec<_> = classes.iter().map(row).collect();
    rows.sort_unstable();
    rows
}

fn text(files: &[&[u8]], site: u32, options: &VcallOptions) -> String {
    let mut budget = Budget::default();
    let images: Vec<_> = files
        .iter()
        .map(|file| PeView::parse(file, &mut budget).unwrap())
        .collect();
    let views: Vec<_> = images.iter().collect();
    let mut out = Vec::new();
    run_vcall(&mut out, &views, &[Va(site.into())], options, &mut budget).unwrap();
    String::from_utf8(out).unwrap()
}

fn json(files: &[&[u8]], site: u32) -> String {
    let options = VcallOptions {
        json: true,
        ..VcallOptions::default()
    };
    text(files, site, &options)
}

fn work_of(file: &[u8], sites: &[u32], options: &VcallOptions) -> u64 {
    let mut budget = Budget::default();
    let view = PeView::parse(file, &mut budget).unwrap();
    let sites: Vec<_> = sites.iter().map(|&site| Va(site.into())).collect();
    let before = budget.used().work;
    crate::LOOKED.set(0);
    run_vcall(&mut Vec::new(), &[&view], &sites, options, &mut budget).unwrap();
    let work = budget.used().work - before;
    assert!(crate::LOOKED.get() <= work);
    work
}

/// What is said of a call whose interface nothing gives.
fn is_without_a_type(seen: &Seen) -> bool {
    seen.level == "candidate" && seen.missing == ["object-type"] && seen.assumed.is_empty()
}

/// `IShape` of `App`, `ISquare` below it and `IOther`, each with a class.
fn shapes() -> (Made, [Vec<(u64, u64)>; 3]) {
    let mut made = Made::new("app.bpl");
    let shape = made.declare("App", "IShape", 0, guid(1));
    let square = made.declare("App", "ISquare", shape, guid(2));
    let other = made.declare("App", "IOther", 0, guid(3));
    let classes = [
        made.implement("TShape", guid(1), shape, 3),
        made.implement("TSquare", guid(2), square, 3),
        made.implement("TOther", guid(3), other, 3),
    ];
    (made, classes)
}

/// `IShape` with one class, `TLeaf` and the cast of `as`.
fn with_leaf() -> (Made, Vmt, u32) {
    let mut app = App::new();
    let cast = as_cast(&mut app.package);
    app.package.export("@System@@AsClass$qqrv", cast);
    let (object, leaf) = (app.base, app.leaf);
    app.package.export("@App@TLeaf@", leaf.vmt);
    let mut made = Made {
        package: app.package,
        object,
        names: 0,
    };
    let shape = made.declare("App", "IShape", 0, guid(1));
    made.implement("TShape", guid(1), shape, 3);
    (made, leaf, cast)
}

/// The class below `IShape` counts, since a value of it is one of `IShape` too.
#[test]
fn the_name_of_a_function_gives_the_interface_that_it_receives() {
    for modifiers in ["", "x"] {
        let (mut made, [shape, square, _]) = shapes();
        let site = made.calls(&takes(modifiers, "App@IShape"));
        let file = made.build();
        let seen = one(&[&file], site, &VcallOptions::default());
        assert_eq!(seen.level, "conditional", "{seen:?}");
        assert_eq!(seen.form, "object");
        assert_eq!(seen.assumed, ["declared-types"]);
        assert_eq!(seen.rows, rows(&[&shape, &square], 1));
        let text = written(&file, &[site], false);
        for part in [
            "    object: IShape, an interface, or one below it\n",
            "is the eax that the function received, by the name @App@F1$qqr",
            "    targets at offset 0x4: 2 addresses, 2 classes; more may exist (other-modules)",
        ] {
            assert!(text.contains(part), "{part} in {text}");
        }
        let json = json(&[&file], site);
        for part in [
            "\"kind\": \"interface\", \"type\": \"IShape\", \"exact\": false",
            "\"module\": \"app.bpl\"",
            "\"open\": [\"other-modules\"]",
        ] {
            assert!(json.contains(part), "{part} in {json}");
        }
    }
}

/// What the function may put over the table of the methods takes the interface away, as it does the
/// class of an object.
#[test]
fn a_write_over_the_table_of_the_methods_takes_the_interface_away() {
    // test edx, edx; je past; mov dword [eax+at], 5
    for (at, expected) in [(0, "candidate"), (4, "conditional")] {
        let (mut made, _) = shapes();
        let write = Bytes(vec![0x85, 0xd2, 0x74, 7, 0xc7, 0x40, at, 5, 0, 0, 0].leak());
        let code = [write, TABLE, BY_EDX, RET];
        let site = made.function(&takes("", "App@IShape"), &code);
        let seen = one(&[&made.build()], site, &VcallOptions::default());
        assert_eq!((seen.level, seen.form), (expected, "object"), "{at}");
    }
}

/// `QueryInterface`, `_AddRef` and `_Release` are slots as any other.
#[test]
fn every_slot_of_the_interface_has_its_own_methods() {
    let calls = [
        &[0xff, 0x12][..],
        &[0xff, 0x52, 4],
        &[0xff, 0x52, 8],
        &[0xff, 0x52, 12],
    ];
    for (slot, call) in calls.into_iter().enumerate() {
        let (mut made, [shape, square, _]) = shapes();
        let pieces = [TABLE, Site(call), RET];
        let site = made.function(&takes("", "App@IShape"), &pieces);
        let seen = one(&[&made.build()], site, &VcallOptions::default());
        if slot < 3 {
            assert_eq!(seen.level, "conditional", "{slot}");
            assert_eq!(seen.rows, rows(&[&shape, &square], slot));
        } else {
            // No table has it.
            assert_eq!((seen.level, seen.missing), ("unknown", vec!["slot"]));
        }
    }
}

/// One by reference is the address of a variable.
#[test]
fn only_an_interface_given_by_value_or_as_const_counts() {
    for modifiers in ["r", "rx", "p", "px"] {
        let (mut made, _) = shapes();
        let site = made.calls(&takes(modifiers, "App@IShape"));
        let file = made.build();
        let seen = one(&[&file], site, &VcallOptions::default());
        assert!(is_without_a_type(&seen), "{modifiers} {seen:?}");
        assert!(!written(&file, &[site], false).contains("receives an interface"));
    }
}

/// The parameter is what the function received, and not what the register has
/// later.
#[test]
fn a_register_with_another_value_has_no_interface() {
    // mov edx, [ecx], then mov eax, ecx before the load
    let others = [
        vec![Bytes(&[0x8b, 0x11]), BY_EDX, RET],
        vec![Bytes(&[0x8b, 0xc1]), TABLE, BY_EDX, RET],
    ];
    for pieces in others {
        let (mut made, _) = shapes();
        let site = made.function(&format!("{}i", takes("", "App@IShape")), &pieces);
        let seen = one(&[&made.build()], site, &VcallOptions::default());
        assert!(is_without_a_type(&seen), "{seen:?}");
    }
    // What is past the start of the object is not its table, by mov edx, [eax + 4].
    let (mut made, _) = shapes();
    let pieces = [Bytes(&[0x8b, 0x50, 4]), BY_EDX, RET];
    let site = made.function(&takes("", "App@IShape"), &pieces);
    let seen = one(&[&made.build()], site, &VcallOptions::default());
    assert_eq!(
        (seen.level, seen.missing),
        ("unknown", vec!["pointer-value"])
    );
    // The second parameter, by mov edx, [edx].
    let (mut made, [_, _, other]) = shapes();
    let site = made.function(
        &format!("{}{}", takes("", "App@IShape"), takes("", "App@IOther")),
        &[Bytes(&[0x8b, 0x12]), BY_EDX, RET],
    );
    let seen = one(&[&made.build()], site, &VcallOptions::default());
    assert_eq!(seen.rows, rows(&[&other], 1));
}

/// A slot of the interface that no class of the files implements is of a class
/// that they do not have.
#[test]
fn an_interface_without_classes_leaves_an_open_list_without_rows() {
    let mut made = Made::new("app.bpl");
    made.declare("App", "IShape", 0, guid(1));
    let other = made.declare("App", "IOther", 0, guid(3));
    made.implement("TOther", guid(3), other, 3);
    let site = made.calls(&takes("", "App@IShape"));
    let file = made.build();
    let seen = one(&[&file], site, &VcallOptions::default());
    assert_eq!(seen.level, "conditional", "{seen:?}");
    assert!(seen.missing.is_empty() && seen.rows.is_empty());
    assert!(json(&[&file], site).contains("\"open\": [\"other-modules\"]"));
}

/// The only class implements an interface below the one of the parameter.
#[test]
fn an_interface_below_it_counts_only_when_its_line_is_known() {
    let mut made = Made::new("app.bpl");
    let shape = made.declare("App", "IShape", 0, guid(1));
    let square = made.declare("App", "ISquare", shape, guid(2));
    let class = made.implement("TSquare", guid(2), square, 3);
    let site = made.calls(&takes("", "App@IShape"));
    let file = made.build();
    let seen = one(&[&file], site, &VcallOptions::default());
    assert_eq!((seen.level, seen.rows), ("conditional", rows(&[&class], 1)));
    // The line of `ISquare` goes on in a module that is not given.
    let mut made = Made::new("app.bpl");
    made.declare("App", "IShape", 0, guid(1));
    let middle = made.package.import("lib.bpl", "@$xp$11Lib@IMiddle");
    let square = made.declare("App", "ISquare", middle, guid(2));
    let class = made.implement("TSquare", guid(2), square, 3);
    let site = made.calls(&takes("", "App@IShape"));
    let file = made.build();
    let seen = one(&[&file], site, &VcallOptions::default());
    assert_eq!((seen.level, seen.rows), ("candidate", rows(&[&class], 1)));
    let text = written(&file, &[site], false);
    let open = "more may exist (other-modules, unknown-interface; not given lib.bpl)";
    assert!(text.contains(open), "{text}");
}

/// The answer of a call through `IShape` of `App` when a second file declares
/// an `IShape` of `unit` with `second`, and the classes that are found.
fn with_two(first: [u8; 16], unit: &str, second: [u8; 16]) -> (Seen, String, usize) {
    let mut made = Made::new("app.bpl");
    let shape = made.declare("App", "IShape", 0, first);
    made.implement("TShape", first, shape, 3);
    let site = made.calls(&takes("", "App@IShape"));
    let mut other = Made::new("other.bpl");
    let shape = other.declare(unit, "IShape", 0, second);
    other.implement("TAnother", second, shape, 3);
    let (file, other) = (made.build(), other.build());
    let options = VcallOptions::default();
    let seen = one(&[&file, &other], site, &options);
    let from = seen.rows.iter().filter(|row| row.0 == 1).count();
    let text = text(&[&file, &other], site, &options);
    (seen, text, from)
}

#[test]
fn two_types_of_one_name_are_told_apart_by_the_unit() {
    for unit in ["Other", "Ap", "Appl", "App.More"] {
        let (seen, _, from_other) = with_two(guid(1), unit, guid(2));
        assert_eq!(seen.level, "conditional", "{unit}");
        assert_eq!((seen.rows.len(), from_other), (1, 0), "{unit}");
    }
}

#[test]
fn two_types_of_one_unit_and_name_are_one_only_by_their_guid() {
    // Two versions of one package, or two modules with one unit.
    let (seen, _, from_other) = with_two(guid(1), "App", guid(1));
    assert_eq!(
        (seen.level, seen.rows.len(), from_other),
        ("conditional", 2, 1)
    );
    assert_eq!(seen.assumed, ["declared-types"]);
    for (first, second) in [
        (guid(1), guid(2)),
        (NO_GUID, NO_GUID),
        (guid(1), NO_GUID),
        (NO_GUID, guid(1)),
    ] {
        let (seen, text, _) = with_two(first, "App", second);
        assert!(is_without_a_type(&seen), "{seen:?}");
        let why = "      the function receives an interface, by the name @App@F1$qqr";
        assert!(text.contains(why.trim_start()), "{text}");
        let why = ", and the files given have more than one type of that unit and name\n";
        assert!(text.contains(why), "{text}");
    }
}

/// An interface without a GUID is that of the type that the table names.
#[test]
fn an_interface_without_a_guid_is_found_by_its_type() {
    let mut made = Made::new("app.bpl");
    let shape = made.declare("App", "IShape", 0, NO_GUID);
    let other = made.declare("App", "IOther", 0, NO_GUID);
    let class = made.implement("TShape", NO_GUID, shape, 3);
    made.implement("TOther", NO_GUID, other, 3);
    let site = made.calls(&takes("", "App@IShape"));
    let seen = one(&[&made.build()], site, &VcallOptions::default());
    assert_eq!((seen.level, seen.rows), ("conditional", rows(&[&class], 1)));
}

/// The name has the unit that declares the interface. One that an alias, a
/// generic or a name without a unit gives is no interface of the files, even
/// when they have one of the same name.
#[test]
fn a_name_that_no_type_info_has_gives_no_interface() {
    let generic = "System@%DelphiInterface$t27Lists@%IList__1$t10App@IShape%%";
    for parameters in [
        takes("", "Alias@IShape"),
        takes("", "App@ISHAPE"),
        takes("", "App@IShap"),
        takes("", "IShape"),
        takes("", "App@TOuter@IShape"),
        format!("{}{generic}", generic.len()),
    ] {
        let (mut made, _) = shapes();
        let site = made.calls(&parameters);
        let file = made.build();
        let seen = one(&[&file], site, &VcallOptions::default());
        assert!(is_without_a_type(&seen), "{parameters} {seen:?}");
        let text = written(&file, &[site], false);
        let why = ", and no file given has its type by the unit and the name\n";
        assert!(text.contains(why), "{parameters} {text}");
    }
}

/// A unit has dots in its type info and `@` in a name, and its case is that of
/// the source that names it.
#[test]
fn a_unit_with_dots_is_the_same_in_a_name() {
    let mut made = Made::new("app.bpl");
    let shape = made.declare("App.Shapes", "IShape", 0, guid(1));
    let class = made.implement("TShape", guid(1), shape, 3);
    let sites =
        ["App@Shapes@IShape", "app@shapes@IShape"].map(|named| made.calls(&takes("", named)));
    let file = made.build();
    for site in sites {
        let seen = one(&[&file], site, &VcallOptions::default());
        assert_eq!(seen.level, "conditional", "{seen:?}");
        assert_eq!(seen.rows, rows(&[&class], 1));
    }
}

/// The type info of another file is that of the module that the program loads
/// only if that file is.
#[test]
fn an_interface_of_another_file_supposes_that_file() {
    let mut made = Made::new("app.bpl");
    super::apart(&mut made.package);
    let site = made.calls(&takes("", "Lib@IShape"));
    let mut lib = Made::new("lib.bpl");
    let shape = lib.declare("Lib", "IShape", 0, guid(1));
    lib.implement("TShape", guid(1), shape, 3);
    let (file, lib) = (made.build(), lib.build());
    let files = [&file[..], &lib];
    let seen = one(&files, site, &VcallOptions::default());
    assert_eq!(seen.level, "conditional", "{seen:?}");
    assert_eq!(seen.assumed, ["given-modules", "declared-types"]);
    let seen = one(&files, site, &refusing(&["given-modules"]));
    assert!(is_without_a_type(&seen), "{seen:?}");
}

/// The line that ties a class to the interface through another file is taken
/// away with the file, and the rest of the list stays.
#[test]
fn only_the_rows_that_need_a_refused_file_go_away() {
    let mut made = Made::new("app.bpl");
    let shape = made.declare("App", "IShape", 0, guid(1));
    let middle = made.package.import("lib.bpl", "@$xp$11Lib@IMiddle");
    let square = made.declare("App", "ISquare", middle, guid(2));
    let own = made.implement("TShape", guid(1), shape, 3);
    let below = made.implement("TSquare", guid(2), square, 3);
    let inherited = made.implement_by_vmt("TRound", guid(2), square);
    super::apart(&mut made.package);
    let site = made.calls(&takes("", "App@IShape"));
    made.package.export("@$xp$10App@IShape", shape + 4);
    let mut lib = Made::new("lib.bpl");
    let shape = lib.package.import("app.bpl", "@$xp$10App@IShape");
    let middle = lib.declare("Lib", "IMiddle", shape, guid(4));
    lib.package.export("@$xp$11Lib@IMiddle", middle + 4);
    let (file, lib) = (made.build(), lib.build());
    let files = [&file[..], &lib];
    let seen = one(&files, site, &VcallOptions::default());
    assert_eq!(seen.rows, rows(&[&own, &below, &inherited], 1));
    assert_eq!(seen.assumed, ["given-modules", "declared-types"]);
    let seen = one(&files, site, &refusing(&["given-modules"]));
    assert_eq!(seen.rows, rows(&[&own], 1));
    assert_eq!(seen.assumed, ["declared-types"]);
    assert_eq!(seen.missing, ["given-modules"]);
}

/// Two ways to the call that give one interface give a list, and those of an
/// interface and something else do not.
#[test]
fn a_value_of_two_kinds_has_no_interface() {
    // test ecx, ecx; je over the next one; mov eax, edx
    let pieces = [
        Bytes(&[0x85, 0xc9, 0x74, 2, 0x8b, 0xc2]),
        TABLE,
        BY_EDX,
        RET,
    ];
    let shape = takes("", "App@IShape");
    let class = "p10App@TClass";
    for (second, given) in [
        (shape.clone(), true),
        (takes("", "App@IOther"), false),
        (class.to_owned(), false),
    ] {
        let (mut made, _) = shapes();
        let vmt = made.object.vmt;
        made.package.export("@App@TClass@", vmt);
        let site = made.function(&format!("{shape}{second}i"), &pieces);
        let seen = one(&[&made.build()], site, &VcallOptions::default());
        assert_eq!(seen.level == "conditional", given, "{second} {seen:?}");
        assert_eq!(is_without_a_type(&seen), !given, "{second} {seen:?}");
    }
}

/// Every name of an address has to agree.
#[test]
fn two_names_of_one_function_have_to_give_one_interface() {
    for (second, given) in [("App@IShape", true), ("App@IOther", false)] {
        let (mut made, _) = shapes();
        let (start, site) = put(&mut made.package, &[TABLE, BY_EDX, RET]);
        for (at, named) in ["App@IShape", second].into_iter().enumerate() {
            let name = format!("@App@Same{at}$qqr{}", takes("", named));
            made.package.export(&name, start);
        }
        let seen = one(&[&made.build()], site, &VcallOptions::default());
        assert_eq!(is_without_a_type(&seen), !given, "{second} {seen:?}");
    }
}

/// A function without a name receives what its only caller did.
#[test]
fn an_interface_goes_on_to_a_function_without_a_name() {
    let (mut made, [shape, square, _]) = shapes();
    let (start, site) = put(&mut made.package, &[TABLE, BY_EDX, RET]);
    made.function(&takes("", "App@IShape"), &[Call(start), RET]);
    let seen = one(&[&made.build()], site, &VcallOptions::default());
    assert_eq!(seen.missing, ["every-caller"], "{seen:?}");
    assert_eq!(seen.rows, rows(&[&shape, &square], 1));
}

#[test]
fn nothing_is_read_when_the_declarations_are_refused() {
    let _direct = crate::vcall::Direct::new();
    let (mut made, _) = shapes();
    let site = made.calls(&takes("", "App@IShape"));
    let nameless = made.calls(&takes("r", "App@IShape"));
    let file = made.build();
    let options = refusing(&["declared-types"]);
    let mut seen = [site, nameless].map(|site| one(&[&file], site, &options));
    assert!(is_without_a_type(&seen[0]), "{:?}", seen[0]);
    seen[0].function = seen[1].function;
    assert_eq!(seen[0], seen[1]);
    let run = ask(&[&file], &[site], &options);
    assert_eq!(run.report.functions, 1);
}

/// The callers are read all the same, and what one of them received has no
/// interface.
#[test]
fn a_caller_gives_no_interface_when_the_declarations_are_refused() {
    let _direct = crate::vcall::Direct::new();
    let (mut made, _) = shapes();
    let (start, site) = put(&mut made.package, &[TABLE, BY_EDX, RET]);
    made.function(&takes("", "App@IShape"), &[Call(start), RET]);
    let file = made.build();
    // Alone and with the interface that its caller received.
    let every = ask(&[&file], &[site], &VcallOptions::default());
    assert_eq!(every.report.functions, 2);
    let options = refusing(&["declared-types"]);
    assert_eq!(ask(&[&file], &[site], &options).report.functions, 1);
    assert!(is_without_a_type(&one(&[&file], site, &options)));
}

/// The interfaces are looked for when every site has its answer. A quota that
/// ends there leaves each one as it was, but for what says so. In every limit
/// that is enough for the first answers they are all there.
#[test]
fn a_quota_in_the_interfaces_leaves_every_first_answer() {
    let _direct = crate::vcall::Direct::new();
    let _rest = crate::vcall::entered::Skipped::new();
    let (mut made, _) = shapes();
    for number in 0..40 {
        made.declare("App", &format!("IMore{number}"), 0, guid(100 + number));
    }
    let sites = [
        takes("", "App@IShape"),
        takes("", "App@INone"),
        takes("r", "App@IShape"),
    ]
    .map(|parameters| Va(made.calls(&parameters).into()));
    let file = made.build();
    let mut free = Budget::default();
    let view = PeView::parse(&file, &mut free).unwrap();
    let free = free.limits();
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
        assert!(whole[0].0.contains("IShape"), "{}", whole[0].0);
        assert!(
            whole[1].0.contains("receives an interface"),
            "{}",
            whole[1].0
        );
        let refused = refusing(&["indexed-owners", "called-start", "declared-types"]).accepted;
        let (first, _, before) = run(free, refused);
        assert_eq!(whole[2], first[2]);
        for (all, refused, by_work) in [
            (used.work, before.work, true),
            (used.memory_bytes, before.memory_bytes, false),
        ] {
            assert!(refused < all, "{refused} {all}");
            let mut unread = 0;
            let step = ((all - refused) / 700).max(1) as usize;
            for limit in (refused..all).step_by(step).chain([all]) {
                let mut limits = free;
                if by_work {
                    limits.work = limit;
                } else {
                    limits.memory_bytes = limit;
                }
                let (cut, report, _) = run(limits, accepted);
                assert_eq!(report.incomplete.sites, 0, "{limit}");
                for ((cut, whole), first) in cut.iter().zip(&whole).zip(&first) {
                    unread += u32::from(is_first(cut, whole, first, json));
                }
                assert!(cut[2].1.is_none(), "{limit}");
                assert_eq!(limit == all, report.unread.sites == 0, "{limit}");
            }
            assert!(unread > 20, "{unread}");
        }
    }
}

/// The interface types are read once for the first answers and the second ones,
/// whatever the calls, and each call pays for looking at each of them.
#[test]
fn the_types_are_read_once_for_every_call() {
    let work = |types: u8, calls: usize, named: &str| {
        let (mut made, _) = shapes();
        for number in 0..types {
            made.declare("App", &format!("IMore{number:03}"), 0, guid(100 + number));
        }
        let sites: Vec<_> = (0..calls).map(|_| made.calls(&takes("", named))).collect();
        let file = made.build();
        work_of(
            &file,
            &sites,
            &refusing(&["indexed-owners", "called-start"]),
        )
    };
    // One more call costs the same whatever was read before it, but for the
    // searches and the sorts among the calls.
    let one_more = |types| work(types, 5, "App@IShape") - work(types, 4, "App@IShape");
    let (few, many) = (one_more(0), one_more(120));
    let bytes: u64 = 120 * 60;
    assert!(many - few < bytes, "{few} {many}");
}

/// Three calls of an interface that a function received with `modifiers`, in it,
/// in one that it calls and in another whose start only its call shows. Then
/// one of a class that a caller passes, and one that needs nothing more than
/// such a start. The file has `types` interfaces more.
fn five(modifiers: &str, types: u16) -> (Vec<u8>, [u32; 5]) {
    let mut app = App::new();
    let cast = as_cast(&mut app.package);
    app.package.export("@System@@AsClass$qqrv", cast);
    let (object, leaf) = (app.base, app.leaf);
    let mut made = Made {
        package: app.package,
        object,
        names: 0,
    };
    let shape = made.declare("App", "IShape", 0, guid(1));
    made.implement("TShape", guid(1), shape, 3);
    for number in 0..types {
        let mut id = [9; 16];
        id[..2].copy_from_slice(&number.to_le_bytes());
        made.declare("App", &format!("IMore{number:04}"), 0, id);
    }
    let takes = takes(modifiers, "App@IShape");
    let received = made.calls(&takes);
    let called = |made: &mut Made, piece, parameters: &str| {
        let (start, site) = made.called(piece);
        made.function(parameters, &[Call(start), RET]);
        site
    };
    let by_start = called(&mut made, Address(0xba, leaf.vmt), "v");
    let passed_on = called(&mut made, TABLE, &takes);
    let (start, by_caller) = put(&mut made.package, &[TABLE, BY_EDX, RET]);
    let [load, of, call, ..] = typed::cast_to(leaf.cell, cast);
    made.function("v", &[load, of, call, Call(start), RET]);
    let (start, passed) = put(&mut made.package, &[TABLE, BY_EDX, RET]);
    made.function(&takes, &[Call(start), RET]);
    let sites = [received, passed, passed_on, by_caller, by_start];
    (made.build(), sites)
}

/// The same file with the parameter by `var` has the answers without the types.
/// In every limit, those that need no interface are the same in both, and the
/// others are never of a lower level.
#[test]
fn the_interfaces_take_nothing_from_any_other_answer() {
    for types in [40, 600] {
        take_nothing([five("x", types), five("r", types)], 3);
    }
}

/// So has a function that receives an interface and an object of a class that
/// its caller passes, with a call on each.
#[test]
fn an_interface_takes_nothing_from_a_class_of_the_same_function() {
    take_nothing(["x", "r"].map(two_parameters), 1);
}

fn two_parameters(modifiers: &str) -> (Vec<u8>, [u32; 2]) {
    let mut app = App::new();
    let cast = as_cast(&mut app.package);
    app.package.export("@System@@AsClass$qqrv", cast);
    let (object, leaf) = (app.base, app.leaf);
    let mut made = Made {
        package: app.package,
        object,
        names: 0,
    };
    let shape = made.declare("App", "IShape", 0, guid(1));
    made.implement("TShape", guid(1), shape, 3);
    for number in 0..40 {
        made.declare("App", &format!("IMore{number}"), 0, guid(100 + number));
    }
    // push ebx; mov ebx, eax; mov ecx, [edx]; call [ecx + 4]; mov edx, [ebx]
    let (start, on_interface) = put(
        &mut made.package,
        &[
            Bytes(&[0x53, 0x8b, 0xd8, 0x8b, 0x0a]),
            Bytes(&[0xff, 0x51, 4]),
            Bytes(&[0x8b, 0x13]),
            BY_EDX,
            Bytes(&[0x5b, 0xc3]),
        ],
    );
    let takes = takes(modifiers, "App@IShape");
    let name = format!("@App@Both$qqr{takes}p9App@TLeaf");
    made.package.export(&name, start);
    let [load, of, call, ..] = typed::cast_to(leaf.cell, cast);
    // mov edx, eax; xor eax, eax
    let swap = Bytes(&[0x8b, 0xd0, 0x33, 0xc0]);
    made.function("v", &[load, of, call, swap, Call(start), RET]);
    (made.build(), [on_interface, start + 5])
}

/// Compares the answers of two files that differ only in what tells the
/// interface of the first `interfaces` sites, which the second one lacks.
fn take_nothing<const N: usize>(files: [(Vec<u8>, [u32; N]); 2], interfaces: usize) {
    let _rest = crate::vcall::entered::Skipped::new();
    // The limits of the session are far, so that only the one of the run ends the work.
    let options = VcallOptions {
        session_limits: Some(CfgLimits::for_budget(&Budget::default(), 32 << 20)),
        ..VcallOptions::default()
    };
    let run = |view: &PeView<'_>, sites: &[u32; N], limits| {
        let sites = sites.map(|site| Va(site.into()));
        let mut budget = Budget::new(limits);
        let then = |report: VcallReport, solved: &Solved<'_, '_>, places: &[usize]| {
            let each = places.iter().map(|&at| {
                let place = solved.place(at);
                let facts = place.traced.sites[place.at].1.facts.unwrap();
                let level = Answer::of(&place, &facts).level;
                let mut out = Vec::new();
                write::write(&mut out, solved, &[at], false).unwrap();
                (
                    level,
                    String::from_utf8(out).unwrap().replace("$qqrx", "$qqrr"),
                )
            });
            Ok((each.collect::<Vec<_>>(), report))
        };
        let (each, report) = solve(&[view], &sites, &options, &mut budget, then).unwrap();
        (each, report, budget.used())
    };
    let rank = |level| match level {
        Level::Incomplete => 0,
        Level::Unknown => 1,
        Level::Candidate => 2,
        Level::Conditional => 3,
        Level::Proven => 4,
    };
    let [(with, sites), (without, same)] = files;
    assert_eq!((with.len(), sites), (without.len(), same));
    let mut free = Budget::default();
    let with = PeView::parse(&with, &mut free).unwrap();
    let without = PeView::parse(&without, &mut free).unwrap();
    let free = free.limits();
    let (whole, report, all) = run(&with, &sites, free);
    assert_eq!((report.incomplete.sites, report.unread.sites), (0, 0));
    assert!(whole.iter().all(|(level, _)| *level != Level::Incomplete));
    for (level, text) in &whole[..interfaces] {
        assert!(text.contains("IShape, an interface"), "{level:?} {text}");
    }
    let (_, _, first) = run(&without, &sites, free);
    for (all, first, by_work) in [
        (all.work, first.work, true),
        (all.memory_bytes, first.memory_bytes, false),
    ] {
        assert!(first < all);
        let (mut cut, mut better) = (0, 0);
        let from = first / 2;
        let step = ((all - from) / 300).max(1) as usize;
        for limit in (from..all).step_by(step).chain([first, all]) {
            let mut limits = free;
            if by_work {
                limits.work = limit;
            } else {
                limits.memory_bytes = limit;
            }
            let (seen, report, _) = run(&with, &sites, limits);
            let (base, before, _) = run(&without, &sites, limits);
            assert!(report.incomplete.sites <= before.incomplete.sites);
            for (at, (seen, base)) in seen.iter().zip(&base).enumerate() {
                assert!(rank(seen.0) >= rank(base.0), "{limit} {seen:?}");
                // A cut answer may have come further, since what the caller
                // received is not looked at twice.
                let is_cut = base.0 == Level::Incomplete || base.1.contains("; quota ");
                let same = at < interfaces || is_cut || seen == base;
                assert!(same, "{limit} {seen:?} {base:?}");
                let is_whole = *seen == whole[at] || seen.1.contains("; quota ");
                assert!(is_whole, "{limit} {seen:?} {:?}", whole[at]);
            }
            better += u32::from(rank(seen[0].0) > rank(base[0].0));
            let is_cut = limit >= first && limit < all;
            cut += u32::from(is_cut);
            assert!(!is_cut || report.unread.sites > 0, "{limit}");
        }
        assert!(cut > 1 && better > 0, "{cut} {better}");
    }
}

/// The object of a constructor is looked for after the interfaces too. In every
/// limit the other answers are those of a request that does not look for it, and
/// a quota that ends there leaves the answer that this one has.
#[test]
fn the_objects_of_constructors_take_nothing_from_any_other_answer() {
    let _direct = crate::vcall::Direct::new();
    let _rest = crate::vcall::entered::Skipped::new();
    let (mut made, leaf, cast) = with_leaf();
    let takes = takes("", "App@IShape");
    // One constructor has the call of its object before that of the interface,
    // and another has it after.
    let call = Bytes(&[0xff, 0x52, 4]);
    let given = made.constructor(&takes, &[KEPT, TABLE, call, GIVEN, TABLE, BY_EDX]);
    let kept = made.constructor(&takes, &[GIVEN, TABLE, call, KEPT, TABLE, BY_EDX]);
    let twice = made.constructor("", &[SELF, EITHER, KEPT, TABLE, BY_EDX]);
    let (start, passed) = put(&mut made.package, &[TABLE, BY_EDX, RET]);
    made.constructor("", &[SELF, Call(start)]);
    let (start, passed_on) = made.called(TABLE);
    made.constructor("", &[SELF, Call(start)]);
    let constructors = [given - 7, kept, twice, passed, passed_on];
    let (start, by_caller) = put(&mut made.package, &[TABLE, BY_EDX, RET]);
    let [load, of, call, ..] = typed::cast_to(leaf.cell, cast);
    made.function("v", &[load, of, call, Call(start), RET]);
    let (start, called) = made.called(TABLE);
    made.function(&takes, &[Call(start), RET]);
    let received = made.calls(&takes);
    let others = [given, kept - 8, by_caller, called, received];
    let sites = [constructors, others].concat();
    let file = made.build();
    let mut free = Budget::default();
    let view = PeView::parse(&file, &mut free).unwrap();
    let free = free.limits();
    let without = refusing(&["plain-new-instance"]).accepted;
    for json in [false, true] {
        let run = |limits, accepted| {
            let options = VcallOptions {
                json,
                accepted,
                ..VcallOptions::default()
            };
            each_of(&view, &sites, limits, &options)
        };
        let (first, _, before) = run(free, without);
        let (whole, _, after) = run(free, Assumptions::ALL);
        for (at, (whole, first)) in whole.iter().zip(&first).enumerate() {
            assert!(whole.1.is_none() && first.1.is_none(), "{at}");
            assert!(!whole.0.contains("object-type"), "{}", whole.0);
            assert_eq!(whole != first, at < constructors.len(), "{}", whole.0);
        }
        for (before, after, by_work) in [
            (before.work, after.work, true),
            (before.memory_bytes, after.memory_bytes, false),
        ] {
            assert!(before < after);
            let (mut early, mut cut, mut some) = (0, 0, 0);
            let from = before / 2;
            let step = ((after - from) / 120).max(1) as usize;
            for limit in (from..after).step_by(step).chain([before, after]) {
                let mut limits = free;
                if by_work {
                    limits.work = limit;
                } else {
                    limits.memory_bytes = limit;
                }
                let (seen, report, _) = run(limits, Assumptions::ALL);
                let (alone, base, _) = run(limits, without);
                assert_eq!(report.incomplete.sites, base.incomplete.sites, "{limit}");
                let mut unread = 0;
                for (at, (seen, alone)) in seen.iter().zip(&alone).enumerate() {
                    if at >= constructors.len() || alone.0 != first[at].0 {
                        assert_eq!(seen, alone, "{limit}");
                    } else {
                        unread += usize::from(is_first(seen, &whole[at], &first[at], json));
                    }
                }
                early += usize::from(base.unread.sites > 0);
                cut += usize::from(unread > 0);
                some += usize::from((1..constructors.len()).contains(&unread));
                // Nothing says that the quota ended a pass that was not made.
                assert!(limit < before || base.unread.sites == 0, "{limit}");
                assert!(limit < after || report.unread.sites == 0, "{limit}");
            }
            assert!(early > 0 && cut > 0 && some > 0, "{early} {cut} {some}");
        }
    }
}

/// The types are sorted by name once. So the callers do not multiply them.
#[test]
fn the_callers_do_not_multiply_the_types() {
    let work = |callers: u32, types: u16| {
        let (mut made, _) = shapes();
        for number in 0..types {
            let mut id = [9; 16];
            id[..2].copy_from_slice(&number.to_le_bytes());
            let name = format!("IMore{number:04}");
            let units = ["App", &name];
            made.declare(units[usize::from(number % 2)], "IShapX", 0, id);
            made.declare("App", &name, 0, id);
        }
        let (start, site) = put(&mut made.package, &[TABLE, BY_EDX, RET]);
        for _ in 0..callers {
            made.function(&takes("", "App@IShape"), &[Call(start), RET]);
        }
        work_of(&made.build(), &[site], &VcallOptions::default())
    };
    let more = |types| work(40, types) - work(20, types);
    let (few, many) = (more(100), more(400));
    // The search of each caller has two comparisons more.
    assert!(many <= few + 20 * 2 * 16, "{few} {many}");
}

/// What was read of the frame and of the callers is not lost when only the
/// interface is left to ask.
#[test]
fn an_interface_kept_in_the_frame_is_known_when_it_is_loaded_again() {
    let (mut made, [shape, square, _]) = shapes();
    let pieces = [
        // push ebp; mov ebp, esp; add esp, -20h; mov [ebp-8], eax
        Bytes(&[0x55, 0x8b, 0xec, 0x83, 0xc4, 0xe0, 0x89, 0x45, 0xf8]),
        // lea edx, [ebp-4]
        Bytes(&[0x8d, 0x55, 0xfc]),
        UNKNOWN_CALL,
        // mov eax, [ebp-8]
        Bytes(&[0x8b, 0x45, 0xf8]),
        TABLE,
        BY_EDX,
        // mov esp, ebp; pop ebp; ret
        Bytes(&[0x8b, 0xe5, 0x5d, 0xc3]),
    ];
    let site = made.function(&takes("", "App@IShape"), &pieces);
    let file = made.build();
    let seen = one(&[&file], site, &VcallOptions::default());
    assert_eq!(seen.level, "conditional", "{seen:?}");
    assert_eq!(seen.rows, rows(&[&shape, &square], 1));
    for name in ["declared-types", "private-locals"] {
        assert!(seen.assumed.contains(&name), "{seen:?}");
        let refused = one(&[&file], site, &refusing(&[name]));
        assert_eq!(refused.missing, ["object-type"], "{refused:?}");
    }
}

/// The classes that a package has besides one of another interface, and what is
/// said of a call of `IShape`.
struct Form {
    guid: [u8; 16],
    /// Gets the cell of `IShape`.
    fill: fn(&mut Made, u32),
    level: &'static str,
    missing: &'static [&'static str],
    /// The names of the classes listed.
    listed: &'static [&'static str],
    /// Why there may be others, besides those of other modules.
    open: &'static [&'static str],
    /// What the text says of the classes, without the count.
    line: &'static str,
}

const UNTIED: &str = " for an interface that the files do not tell from this one";
const NOBODY: &str = "no class that the files show has an entry for it, and one that they do not \
                      show can have one for itself and for the ones below it";

fn forms() -> Vec<Form> {
    // The files do not say of what interface an entry is up to Delphi 2010, when
    // it has no GUID, when no type has its GUID and when its line leaves them.
    let in_doubt: [fn(&mut Made, u32); 4] = [
        |made, _| _ = made.implement("TShape", NO_GUID, 0, 3),
        |made, shape| {
            made.declare("App", "ISquare", shape, NO_GUID);
            made.implement("TShape", NO_GUID, 0, 3);
        },
        |made, _| _ = made.implement("TShape", guid(9), 0, 3),
        |made, _| {
            let middle = made.package.import("lib.bpl", "@$xp$11Lib@IMiddle");
            let square = made.declare("App", "ISquare", middle, guid(2));
            made.implement("TShape", guid(2), square, 3);
        },
    ];
    let mut forms = Vec::new();
    for (at, fill) in in_doubt.into_iter().enumerate() {
        forms.push(Form {
            guid: if at == 0 { NO_GUID } else { guid(1) },
            fill,
            level: "candidate",
            missing: &["entry-type"],
            listed: &["TShape"],
            open: &["unknown-interface"],
            line: "1 class has",
        });
    }
    let known = |guid, fill, open, line| Form {
        guid,
        fill,
        level: "conditional",
        missing: &[],
        listed: &[],
        open,
        line,
    };
    let nobody = known(guid(1), |_, _| (), &[], NOBODY);
    let by_property = known(
        guid(1),
        |made, shape| made.holds("TShape", guid(1), shape, &[]),
        &["method-table-missing"],
        "a class of the files given gives it by a property",
    );
    let may_by_property = known(
        NO_GUID,
        |made, _| made.holds("TShape", NO_GUID, 0, &[]),
        &["unknown-interface", "method-table-missing"],
        "a class of the files given may give it by a property",
    );
    let unread = known(
        guid(1),
        |made, _| {
            // More entries than a table can have.
            made.package.align();
            let interfaces = made.package.dword(u32::MAX);
            made.package.class(Class {
                name: b"TShape",
                parent: made.object.cell,
                interfaces,
                ..Class::default()
            });
        },
        &["unread-interfaces"],
        "the interfaces of some class cannot be read",
    );
    forms.extend([nobody, by_property, may_by_property, unread]);
    forms.extend([
        // One that calls a virtual method, and a table too short for the call.
        Form {
            guid: NO_GUID,
            fill: |made, _| {
                made.implement("TShape", NO_GUID, 0, 3);
                made.implement_by_vmt("TOther", NO_GUID, 0);
                let method = made.package.method();
                made.holds("TShort", NO_GUID, 0, &[method]);
            },
            level: "candidate",
            missing: &["entry-type"],
            listed: &["TShape", "TOther"],
            open: &["unknown-interface"],
            line: "2 classes have",
        },
        // A class counts once.
        Form {
            guid: NO_GUID,
            fill: |made, _| {
                let first = made.package.method();
                let last = made.package.method();
                let entries = [first, last].map(|method| Interface {
                    guid: NO_GUID,
                    methods: made.package.table(&[method; 3]),
                    ..Interface::default()
                });
                let interfaces = made.package.interfaces(&entries);
                made.package.class(Class {
                    name: b"TShape",
                    parent: made.object.cell,
                    interfaces,
                    ..Class::default()
                });
            },
            level: "candidate",
            missing: &["entry-type"],
            listed: &["TShape"],
            open: &["unknown-interface"],
            line: "1 class has",
        },
        // A known one leaves them out.
        Form {
            guid: guid(1),
            fill: |made, _| {
                made.implement("TOther", NO_GUID, 0, 3);
                made.implement("TShape", guid(1), 0, 3);
            },
            level: "conditional",
            missing: &[],
            listed: &["TShape"],
            open: &["unknown-interface"],
            line: "1 class has",
        },
        // The slot of the only one does not have code.
        Form {
            guid: NO_GUID,
            fill: |made, _| made.holds("TShape", NO_GUID, 0, &[0; 3]),
            level: "candidate",
            missing: &["entry-type", "table-end"],
            listed: &[],
            open: &["unread-slot", "unknown-interface"],
            line: "1 class has",
        },
        Form {
            guid: guid(1),
            fill: |made, shape| made.holds("TShape", guid(1), shape, &[0; 3]),
            level: "candidate",
            missing: &["table-end"],
            listed: &[],
            open: &["unread-slot"],
            line: "",
        },
    ]);
    forms
}

/// What is paid for the list of `site`, and for one of the same rows that says
/// nothing of the classes.
fn prices_of_the_list(file: &[u8], site: u32) -> (u64, u64) {
    let mut budget = Budget::default();
    let image = PeView::parse(file, &mut budget).unwrap();
    let (sites, options) = ([Va(site.into())], VcallOptions::default());
    let then = |_, solved: &Solved<'_, '_>, places: &[usize]| {
        let place = solved.place(places[0]);
        let facts = place.traced.sites[place.at].1.facts.as_ref().unwrap();
        let answer = Answer::of(&place, facts);
        let list = answer.lists[0];
        let mut silent = list.clone();
        silent.untied = 0;
        silent.open = OpenSet::CLOSED;
        let mut free = Budget::default();
        // The order of so many rows costs more than the longer rows of the JSON.
        let mut price = |list| write::list_price(place.lists, list, 1 << 40, &mut free);
        Ok((price(list)?.0, price(&silent)?.0))
    };
    solve(&[&image], &sites, &options, &mut budget, then).unwrap()
}

/// An answer lists the classes known to have the interface, and without any the
/// ones that may have it. No list loses a class that the files do not prove to
/// have something else, unless a line says so.
#[test]
fn a_class_that_may_have_the_interface_is_not_lost() {
    for (at, form) in forms().into_iter().enumerate() {
        let mut made = Made::new("app.bpl");
        let shape = made.declare("App", "IShape", 0, form.guid);
        let other = made.declare("App", "IElse", 0, guid(3));
        made.implement("TElse", guid(3), other, 3);
        (form.fill)(&mut made, shape);
        let site = made.calls(&takes("", "App@IShape"));
        let file = made.build();
        let seen = one(&[&file], site, &VcallOptions::default());
        let text = written(&file, &[site], false);
        let context = format!("{at} {text}");
        assert_eq!(seen.level, form.level, "{context}");
        assert_eq!(seen.missing, form.missing, "{context}");
        assert_eq!(seen.assumed, ["declared-types"], "{context}");
        assert!(text.contains("object: IShape, an interface, or one below it\n"));
        let open: Vec<_> = ["other-modules"].iter().chain(form.open).copied().collect();
        let listed = json(&[&file], site);
        let quoted: Vec<_> = open.iter().map(|one| format!("\"{one}\"")).collect();
        for cause in &quoted {
            assert!(listed.contains(cause), "{cause} {context}");
        }
        let opened = text.split("more may exist (").nth(1).unwrap();
        let opened = opened.split([')', ';']).next().unwrap();
        assert_eq!(opened.split(", ").count(), open.len(), "{context}");
        let is_count = form.line.ends_with("has") || form.line.ends_with("have");
        assert_eq!(text.contains(UNTIED), is_count, "{context}");
        let line = match form.line {
            "" => String::new(),
            line if is_count => {
                let is_left_out = form.level == "conditional";
                let entry = if is_left_out {
                    "an unlisted entry"
                } else {
                    "an entry"
                };
                format!("      {line} {entry}{UNTIED}\n")
            }
            line => format!("      {line}\n"),
        };
        assert!(text.contains(&line), "{line} {context}");
        assert_eq!(text.contains(NOBODY), form.line == NOBODY, "{context}");
        assert!(!text.contains("no such slot") && !text.contains("no slot there"));
        for name in ["TShape", "TOther", "TShort", "TElse"] {
            let is_listed = text.contains(&format!(": {name} at 0x"));
            assert_eq!(is_listed, form.listed.contains(&name), "{name} {context}");
        }
        // Without the type of the parameter the list has every class with the
        // slot.
        let every = one(&[&file], site, &refusing(&["declared-types"]));
        let lost: Vec<_> = every
            .rows
            .iter()
            .filter(|row| !seen.rows.contains(row))
            .collect();
        assert_eq!(every.rows.len(), seen.rows.len() + lost.len(), "{context}");
        let left_out = usize::from(line.contains("unlisted"));
        assert_eq!(lost.len(), 1 + left_out, "{context}");
        let (paid, silent) = prices_of_the_list(&file, site);
        let line = line.len() as u64;
        // A list without rows costs its two brackets in the JSON.
        let price = if seen.rows.is_empty() {
            line.max(2)
        } else {
            silent + line
        };
        assert_eq!(paid, price, "{context}");
    }
}

/// Whether a class is known to have the interface is what the caller accepts
/// that says.
#[test]
fn a_refused_file_leaves_the_classes_that_may_have_the_interface() {
    for has_old in [true, false] {
        let mut made = Made::new("app.bpl");
        let shape = made.declare("App", "IShape", 0, guid(1));
        let middle = made.package.import("lib.bpl", "@$xp$11Lib@IMiddle");
        let square = made.declare("App", "ISquare", middle, guid(2));
        let known = made.implement("TSquare", guid(2), square, 3);
        let mut in_doubt = Vec::new();
        if has_old {
            in_doubt.push(made.implement("TOld", NO_GUID, 0, 3));
        }
        let site = made.calls(&takes("", "App@IShape"));
        made.package.export("@$xp$10App@IShape", shape + 4);
        let mut lib = Made::new("lib.bpl");
        let shape = lib.package.import("app.bpl", "@$xp$10App@IShape");
        let middle = lib.declare("Lib", "IMiddle", shape, guid(4));
        lib.package.export("@$xp$11Lib@IMiddle", middle + 4);
        let (file, lib) = (made.build(), lib.build());
        let files = [&file[..], &lib];
        let seen = one(&files, site, &VcallOptions::default());
        assert_eq!((seen.level, seen.rows), ("conditional", rows(&[&known], 1)));
        let options = refusing(&["given-modules"]);
        let seen = one(&files, site, &options);
        let in_doubt: Vec<_> = in_doubt.iter().collect();
        assert_eq!((seen.level, seen.rows), ("candidate", rows(&in_doubt, 1)));
        let missing = &["given-modules", "entry-type"][..1 + usize::from(has_old)];
        assert_eq!(seen.missing, missing);
        let text = text(&files, site, &options);
        let line = format!("1 class has an entry{UNTIED}\n");
        assert_eq!(text.contains(&line), has_old, "{text}");
        assert!(!text.contains(NOBODY), "{text}");
    }
}

/// An entry without a table of methods has no slot to lack.
#[test]
fn a_property_is_no_table_without_the_slot() {
    let ask = |by_property: bool| {
        let mut made = Made::new("app.bpl");
        if by_property {
            made.holds("TShape", guid(1), 0, &[]);
        } else {
            made.package.class(Class {
                name: b"TShape",
                parent: made.object.cell,
                ..Class::default()
            });
        }
        let site = made.function("v", &[TABLE, BY_EDX, RET]);
        json(&[&made.build()], site)
    };
    let [with, without] = [true, false].map(ask);
    let count = |text: &str| {
        let (_, after) = text.split_once("\"without_slot\": ").unwrap();
        after.split(',').next().unwrap().to_owned()
    };
    assert_eq!(count(&with), count(&without));
    let open = "\"method-table-missing\"";
    assert!(with.contains(open) && !without.contains(open), "{with}");
}

/// A class that has the interface and is not listed is no reason to say that
/// none has it.
#[test]
fn a_list_without_its_only_class_does_not_say_that_none_implements_it() {
    let mut made = Made::new("app.bpl");
    let shape = made.declare("App", "IShape", 0, guid(1));
    let method = made.package.method();
    made.holds("TShape", guid(1), shape, &[method]);
    let site = made.calls(&takes("", "App@IShape"));
    let file = made.build();
    let said = text(&[&file], site, &VcallOptions::default());
    assert!(said.contains("the table of TShape at"), "{said}");
    assert!(!said.contains(NOBODY), "{said}");
}

/// The slot of the table of an interface has to follow the image too, and so has
/// the one of the VMT that its stub reads.
#[test]
fn the_slots_of_an_interface_need_a_relocation() {
    // The first method of the VMT is behind every slot of its stub.
    for (by_vmt, slot, moves) in [
        (false, None, false),
        (false, Some(4), true),
        (false, Some(0), false),
        (true, None, false),
        (true, Some(0), true),
        (true, Some(4), false),
    ] {
        let mut made = Made::new("app.bpl");
        let shape = made.declare("App", "IShape", 0, guid(1));
        let table = if by_vmt {
            made.implement_by_vmt("TShape", guid(1), shape)[0].1 as u32
        } else {
            let method = made.package.method();
            made.package.align();
            let table = made.package.here();
            made.holds("TShape", guid(1), shape, &[method; 3]);
            table
        };
        let site = made.calls(&takes("", "App@IShape"));
        if let Some(slot) = slot {
            made.package.leave_unrelocated(table + slot);
        }
        let seen = one(&[&made.build()], site, &VcallOptions::default());
        let missing: &[&str] = if moves { &["slot-relocation"] } else { &[] };
        assert_eq!(seen.missing, missing, "{by_vmt} {slot:?}");
        assert_eq!(seen.level == "candidate", moves, "{by_vmt} {slot:?}");
        assert_eq!(seen.rows.len(), 1, "{by_vmt} {slot:?}");
    }
}

/// The class leads to that table by two addresses, which have to follow the image
/// as well. Those of an entry that the call does not use change nothing.
#[test]
fn the_way_to_the_table_of_an_interface_needs_a_relocation() {
    // The table of the class starts with a count, an entry has 28 bytes and the
    // address is after the GUID. The first entry leads to no methods.
    let entry = |at: u32| 4 + 28 * at + 16;
    for (left, moves) in [
        (None, false),
        (Some(entry(0)), false),
        (Some(entry(1)), true),
        (Some(entry(2)), false),
    ] {
        for by_field in [false, true] {
            let mut made = Made::new("app.bpl");
            let shape = made.declare("App", "IShape", 0, guid(1));
            let other = made.declare("App", "IOther", 0, guid(2));
            let method = made.package.method();
            let methods = [0, 1, 2].map(|_| made.package.table(&[method; 3]));
            let of = |guid, methods, kind| Interface {
                guid,
                methods,
                ioffset: 8,
                kind,
                ..Interface::default()
            };
            let interfaces = made.package.interfaces(&[
                of(guid(3), 0, other),
                of(guid(1), methods[1], shape),
                of(guid(2), methods[2], other),
            ]);
            let vmt = made.package.class(Class {
                name: b"TShape",
                parent: made.object.cell,
                interfaces,
                ..Class::default()
            });
            let site = made.calls(&takes("", "App@IShape"));
            if let Some(at) = left {
                made.package.leave_unrelocated(interfaces + at);
            }
            if by_field {
                // The field is right after the cell of the class.
                made.package.leave_unrelocated(vmt.cell + 4);
            }
            let seen = one(&[&made.build()], site, &VcallOptions::default());
            let moves = moves || by_field;
            let missing: &[&str] = if moves { &["slot-relocation"] } else { &[] };
            assert_eq!(seen.missing, missing, "{left:?} {by_field}");
            assert_eq!(seen.level == "candidate", moves, "{left:?} {by_field}");
            assert_eq!(seen.rows.len(), 1, "{left:?} {by_field}");
        }
    }
}

/// What the types and the last pass cost besides all the rest, to the unit. The
/// steps to find a kept answer move it as in the costs of the callers.
#[cfg(target_pointer_width = "64")]
#[test]
fn the_costs_of_the_interfaces() {
    let _rest = crate::vcall::entered::Skipped::new();
    let [with, without] = ["x", "r"].map(|modifiers| {
        let (file, sites) = five(modifiers, 40);
        let (_, work, memory) = spent(&[&file], &sites, false, Budget::default().limits());
        [work, memory]
    });
    assert_eq!(
        [with[0] - without[0], with[1] - without[1]],
        [19_110, 66_546]
    );
}

/// What the object of eight constructors costs besides all the rest, to the unit,
/// where only the last pass gets to it. The steps to find a kept answer move it
/// as above.
#[cfg(target_pointer_width = "64")]
#[test]
fn the_costs_of_the_objects_of_constructors() {
    let _direct = crate::vcall::Direct::new();
    let _rest = crate::vcall::entered::Skipped::new();
    let (mut made, ..) = with_leaf();
    let sites = [(); 8].map(|()| made.constructor("", &[KEPT, TABLE, BY_EDX]));
    let file = made.build();
    let mut free = Budget::default();
    let view = PeView::parse(&file, &mut free).unwrap();
    let [with, without] = [&[][..], &["plain-new-instance"]].map(|refused| {
        let (_, _, used) = each_of(&view, &sites, free.limits(), &refusing(refused));
        [used.work, used.memory_bytes]
    });
    assert_eq!(
        [with[0] - without[0], with[1] - without[1]],
        [87_095, 59_794]
    );
}

/// A known table without the slot counts once, though the classes that may have
/// the interface are looked for after it.
#[test]
fn a_table_without_the_slot_counts_once_beside_the_classes_in_doubt() {
    let mut made = Made::new("app.bpl");
    let shape = made.declare("App", "IShape", 0, guid(1));
    let method = made.package.method();
    made.holds("TShape", guid(1), shape, &[method]);
    let in_doubt = made.implement("TOld", NO_GUID, 0, 3);
    let site = made.calls(&takes("", "App@IShape"));
    let file = made.build();
    let seen = one(&[&file], site, &VcallOptions::default());
    assert_eq!(seen.rows, rows(&[&in_doubt], 1));
    assert_eq!(seen.missing, ["entry-type", "slot"]);
    assert!(json(&[&file], site).contains("\"without_slot\": 1"));
}

/// A class can have an entry known to be of the interface and another one that
/// may be. What is left out is that entry, and the class is in the list.
#[test]
fn a_class_with_a_known_entry_and_one_in_doubt_is_listed_by_the_known_one() {
    let mut made = Made::new("app.bpl");
    let shape = made.declare("App", "IShape", 0, guid(1));
    let methods = [(); 2].map(|()| made.package.method());
    let [known, in_doubt] = methods.map(|method| made.package.table(&[method; 3]));
    let entry = |guid, kind, methods| Interface {
        guid,
        kind,
        methods,
        ..Interface::default()
    };
    let entries = [entry(guid(1), shape, known), entry(NO_GUID, 0, in_doubt)];
    let interfaces = made.package.interfaces(&entries);
    let class = made.package.class(Class {
        name: b"TShape",
        parent: made.object.cell,
        interfaces,
        ..Class::default()
    });
    let site = made.calls(&takes("", "App@IShape"));
    let file = made.build();
    let seen = one(&[&file], site, &VcallOptions::default());
    assert_eq!(seen.level, "conditional");
    assert_eq!(seen.rows, [(0, methods[0].into(), class.vmt.into())]);
    let text = written(&file, &[site], false);
    let line = format!("      1 class has an unlisted entry{UNTIED}\n");
    assert!(text.contains(&line), "{text}");
}

/// The class above the one of the file has the entry, in a module that is not
/// given, and the target is a method of the file.
#[test]
fn a_class_below_one_that_is_not_given_can_have_its_interface() {
    let mut made = Made::new("app.bpl");
    made.declare("App", "IShape", 0, guid(1));
    let parent = made.package.import("lib.bpl", "@Lib@TBase@");
    let method = made.package.method();
    let class = made.package.class(Class {
        name: b"TChild",
        parent,
        methods: &[method],
        ..Class::default()
    });
    let site = made.calls(&takes("", "App@IShape"));
    let mut lib = Made::new("lib.bpl");
    let base = lib.implement_by_vmt("TBase", guid(1), 0);
    lib.package.export("@Lib@TBase@", base[0].1 as u32);
    let (file, lib) = (made.build(), lib.build());
    let options = VcallOptions::default();
    let alone = one(&[&file], site, &options);
    assert_eq!((alone.level, alone.rows), ("conditional", vec![]));
    let said = text(&[&file], site, &options);
    assert!(said.contains(&format!("      {NOBODY}\n")), "{said}");
    let both = [&file[..], &lib];
    let row = (0, u64::from(method), u64::from(class.vmt));
    assert!(one(&both, site, &options).rows.contains(&row));
    assert!(!text(&both, site, &options).contains(NOBODY));
}

/// The last byte is missing, so the file can have classes that nothing found.
#[test]
fn an_empty_list_of_a_cut_file_says_why() {
    let mut made = Made::new("app.bpl");
    made.declare("App", "IShape", 0, guid(1));
    let site = made.calls(&takes("", "App@IShape"));
    let file = made.build();
    let file = &file[..file.len() - 1];
    let seen = one(&[file], site, &VcallOptions::default());
    assert_eq!((seen.level, seen.rows), ("conditional", vec![]));
    let said = text(&[file], site, &VcallOptions::default());
    assert!(said.contains("more may exist (unseen-classes, other-modules)"));
    assert!(said.contains(&format!("      {NOBODY}\n")), "{said}");
}

/// No table of an interface has a slot at some offsets, in any module. So the
/// answer is the one of a class without the slot, and says nothing of who has an
/// entry.
#[test]
fn an_offset_outside_every_slot_is_not_a_lack_of_classes() {
    for offset in [2, 0xfc] {
        let (mut made, _) = shapes();
        let site = made.function(
            &takes("", "App@IShape"),
            &[TABLE, Site(&[0xff, 0x52, offset]), RET],
        );
        let file = made.build();
        let seen = one(&[&file], site, &VcallOptions::default());
        assert_eq!((seen.level, seen.rows), ("unknown", vec![]));
        assert_eq!(seen.missing, ["slot"]);
        let said = text(&[&file], site, &VcallOptions::default());
        let line = "      the table of an interface has no slot there\n";
        assert!(said.contains(line) && !said.contains(NOBODY), "{said}");
    }
}

/// The slot asked about is not code and may be past the end of the only table,
/// so the class has the entry and no row.
#[test]
fn a_table_without_a_known_end_is_an_entry_of_the_interface() {
    let mut made = Made::new("app.bpl");
    let shape = made.declare("App", "IShape", 0, guid(1));
    let method = made.package.method();
    // What comes after the table is not at a whole number of slots from it, so
    // nothing ends it.
    made.package.align();
    made.package.put(&[0; 2]);
    let methods = made.package.pointer(method);
    made.package.put(&[0; 10]);
    let interfaces = made.package.interfaces(&[Interface {
        guid: guid(1),
        methods,
        kind: shape,
        ..Interface::default()
    }]);
    made.package.class(Class {
        name: b"TShape",
        parent: made.object.cell,
        interfaces,
        ..Class::default()
    });
    let site = made.calls(&takes("", "App@IShape"));
    let file = made.build();
    let seen = one(&[&file], site, &VcallOptions::default());
    assert_eq!((seen.level, seen.rows), ("candidate", vec![]));
    assert_eq!(seen.missing, ["table-end"]);
    let said = text(&[&file], site, &VcallOptions::default());
    assert!(said.contains("table-end-unknown") && !said.contains(NOBODY));
}

/// The answer of a call is looked for as many times as is paid, once to be
/// listed, once to be counted and once to be written, in each pass that has it.
#[test]
fn an_answer_is_looked_for_as_many_times_as_is_paid() {
    let _rest = crate::vcall::entered::Skipped::new();
    type Put = fn(&mut Made, Vmt, u32, &str) -> u32;
    let by_caller: Put = |made, leaf, cast, _| {
        let (start, site) = put(&mut made.package, &[TABLE, BY_EDX, RET]);
        let [load, of, call, ..] = typed::cast_to(leaf.cell, cast);
        made.function("v", &[load, of, call, Call(start), RET]);
        site
    };
    let by_caller_with_interface: Put = |made, _, _, takes| {
        let (start, site) = put(&mut made.package, &[TABLE, BY_EDX, RET]);
        made.function(takes, &[Call(start), RET]);
        site
    };
    fn called(made: &mut Made, piece: Code<'_>, parameters: &str) -> u32 {
        let (start, site) = made.called(piece);
        made.function(parameters, &[Call(start), RET]);
        site
    }
    let kinds: [(&str, u64, Put); 10] = [
        ("no pass", 0, |made, leaf, _, _| {
            made.function("v", &[Address(0xba, leaf.vmt), BY_EDX, RET])
        }),
        ("the others", 3, by_caller),
        ("the interfaces", 3, |made, _, _, takes| made.calls(takes)),
        // One search more, to know that the first of them leaves it to the last.
        ("both", 7, by_caller_with_interface),
        ("the second examination", 3, |made, leaf, _, _| {
            called(made, Address(0xba, leaf.vmt), "v")
        }),
        ("it and both", 10, |made, _, _, takes| {
            called(made, TABLE, takes)
        }),
        ("a constructor", 7, |made, _, _, _| {
            made.constructor("", &[KEPT, TABLE, BY_EDX])
        }),
        // Only the last pass has it.
        ("a constructor that has it twice", 3, |made, _, _, _| {
            made.constructor("", &[SELF, EITHER, KEPT, TABLE, BY_EDX])
        }),
        ("a constructor that passes it", 7, |made, _, _, _| {
            let (start, site) = put(&mut made.package, &[TABLE, BY_EDX, RET]);
            made.constructor("", &[SELF, Call(start)]);
            site
        }),
        ("it and a constructor", 10, |made, _, _, _| {
            let (start, site) = made.called(TABLE);
            made.constructor("", &[SELF, Call(start)]);
            site
        }),
    ];
    for (kind, each, add) in kinds {
        for count in [1, 8, 64] {
            let (mut made, leaf, cast) = with_leaf();
            let takes = takes("", "App@IShape");
            let sites: Vec<_> = (0..count)
                .map(|_| Va(add(&mut made, leaf, cast, &takes).into()))
                .collect();
            let file = made.build();
            for json in [false, true] {
                let options = VcallOptions {
                    json,
                    ..VcallOptions::default()
                };
                let mut budget = Budget::default();
                let view = PeView::parse(&file, &mut budget).unwrap();
                let mut out = Vec::new();
                super::super::trace::second::SEARCHED.set(0);
                run_vcall(&mut out, &[&view], &sites, &options, &mut budget).unwrap();
                let searched = super::super::trace::second::SEARCHED.get();
                assert_eq!(searched, each * count, "{kind} {count} {json}");
                let out = String::from_utf8(out).unwrap();
                assert!(!out.contains("object-type"), "{kind} {out}");
            }
        }
    }
}

/// A request that needs both of the last passes looks for each of its calls in
/// the two, once to know which are for that pass and once to list them. Each
/// pass pays for both, and asks only the calls that are for it.
#[test]
fn each_of_the_last_passes_looks_for_every_call() {
    let _rest = crate::vcall::entered::Skipped::new();
    let (mut made, ..) = with_leaf();
    let mut sites = Vec::new();
    for _ in 0..8 {
        let (start, site) = put(&mut made.package, &[TABLE, BY_EDX, RET]);
        made.function(&takes("", "App@IShape"), &[Call(start), RET]);
        let kept = made.constructor("", &[KEPT, TABLE, BY_EDX]);
        sites.extend([site, kept]);
    }
    let file = made.build();
    super::super::trace::second::SEARCHED.set(0);
    let text = written(&file, &sites, false);
    let searched = super::super::trace::second::SEARCHED.get();
    assert!(!text.contains("object-type"), "{text}");
    // Seven of them are of a request with only one of the passes.
    assert_eq!(searched, (7 + 2) * sites.len() as u64);
    let sites: Vec<_> = sites.iter().map(|&site| Va(site.into())).collect();
    let mut budget = Budget::default();
    let view = PeView::parse(&file, &mut budget).unwrap();
    let options = VcallOptions::default();
    let then = |_, solved: &Solved<'_, '_>, places: &[usize]| {
        for (number, &at) in places.iter().enumerate() {
            let came = |pass: &Option<(Second, _)>| pass.as_ref().unwrap().0.outcome(at).1;
            let mut wanted = [Outcome::Better, Outcome::Same];
            wanted.rotate_left(number % 2);
            assert_eq!(solved.last.each_ref().map(came), wanted, "{number}");
        }
        Ok(())
    };
    solve(&[&view], &sites, &options, &mut budget, then).unwrap();
}

/// Joining the types of one name looks at each of them, and nothing is looked
/// at before it is paid for.
#[test]
fn a_quota_ends_before_the_types_of_one_name_are_joined() {
    let types = 50;
    let mut made = Made::new("app.bpl");
    for number in 0..types {
        made.declare("App", &format!("IMore{number}"), 0, guid(100 + number));
    }
    let file = made.build();
    let mut free = Budget::default();
    let view = PeView::parse(&file, &mut free).unwrap();
    let set = ImageSet::build(&[&view], &mut free).unwrap();
    let classes = ClassWorld::build(&set, &mut free).unwrap();
    let looks_at = |work| {
        let mut budget = Budget::new(crate::Limits {
            work,
            ..free.limits()
        });
        let interfaces = Interfaces::default();
        interfaces.get(&classes, &mut budget).unwrap();
        crate::LOOKED.set(0);
        let named = interfaces.named(&classes, (b"App", b""), &mut budget);
        (named.is_ok(), crate::LOOKED.get(), budget.used().work)
    };
    let (found, _, all) = looks_at(free.limits().work);
    assert!(found);
    // The search comes last.
    let joined = all - crate::cfg::search_work(types.into()) * 4;
    let (cut, enough) = (looks_at(joined - 1), looks_at(joined));
    assert!(!cut.0 && !enough.0);
    assert_eq!(enough.1 - cut.1, u64::from(types) - 1);
}

/// The text that says why the interface is not known is paid for, with its
/// memory.
#[cfg(target_pointer_width = "64")]
#[test]
fn the_cost_of_saying_why_an_interface_is_not_known() {
    let [with, without] = ["x", "r"].map(|modifiers| {
        let mut made = Made::new("app.bpl");
        made.declare("App", "IShape", 0, guid(1));
        let site = made.calls(&takes(modifiers, "App@INone"));
        let file = made.build();
        let (out, work, memory) = spent(&[&file], &[site], false, Budget::default().limits());
        let out = String::from_utf8(out).unwrap();
        let told = out.contains("the function receives an interface");
        assert_eq!(told, modifiers == "x", "{out}");
        [work, memory]
    });
    assert_eq!(
        [with[0] - without[0], with[1] - without[1]],
        [1_495, 12_276]
    );
}
