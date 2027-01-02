//! The exit status of an answer that is not whole. Each row of the table in
//! the README has a run of every command that it applies to.

use std::path::Path;

use bpl_xref::analysis::Analysis;
use bpl_xref::case::case_maps;
use bpl_xref::cfg::{CfgLimits, CfgResource};
use bpl_xref::locate::Exhaustion;
use bpl_xref::{Budget, Limits, PeView, Va};

use super::class_images::{BASE, Class, Package, SECTIONS, put32};
use super::probe_image::{
    DAMAGED_FORM, FORM, OUTSIDE, Probe, RESOURCES, case_of_two, probe, with_forms, with_resources,
};
use super::{CLOSED_PIPE, Sink, run, text};

/// A file in the temporary folder, removed at the end of the test.
pub(super) struct File(std::path::PathBuf);

impl File {
    pub(super) fn new(name: &str, data: &[u8]) -> Self {
        let name = format!("bpl-cli-status-{}-{name}.exe", std::process::id());
        let path = std::env::temp_dir().join(name);
        std::fs::write(&path, data).unwrap();
        Self(path)
    }
}

impl std::ops::Deref for File {
    type Target = Path;

    fn deref(&self) -> &Path {
        &self.0
    }
}

impl Drop for File {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

/// The status, stdout and stderr of a run. A status 2 without a reason on
/// stderr is an error in every test.
pub(super) fn told(file: &Path, args: &[&str]) -> (i32, String, String) {
    let ran = run(file, args, Sink::Read, Sink::Read);
    let status = ran.status.unwrap();
    let (stdout, stderr) = (text(&ran.stdout), text(&ran.stderr));
    assert!(status != 2 || !stderr.is_empty(), "{args:?}");
    (status, stdout, stderr)
}

#[test]
fn a_whole_answer_ends_with_0() {
    let probe = probe();
    let file = File::new("whole", &with_forms(probe.package.clone(), &[Some(FORM)]));
    for args in probe.commands() {
        let (status, stdout, stderr) = told(&file, &args);
        assert_eq!(status, 0, "{args:?} {stderr}");
        assert!(!stdout.is_empty(), "{args:?}");
    }
}

/// `damage` changes the probe, and each of `commands` says that `table` was
/// read in part and ends with 2.
fn check_table(table: &str, commands: &[&str], damage: impl Fn(&mut Probe) -> Vec<u8>) {
    let mut probe = probe();
    let data = damage(&mut probe);
    let file = File::new(table, &data);
    let mut asked = Vec::new();
    for args in probe.commands() {
        let (status, stdout, stderr) = told(&file, &args);
        let warned = stderr
            .lines()
            .any(|line| line == format!("bpl-xref: {table}: partial"));
        assert_eq!(warned, commands.contains(&args[0]), "{args:?} {stderr}");
        assert_eq!(status, if warned { 2 } else { 0 }, "{args:?} {stderr}");
        assert!(!stdout.is_empty(), "{args:?} {stderr}");
        if warned && !asked.contains(&args[0]) {
            asked.push(args[0]);
        }
    }
    assert_eq!(asked, commands);
}

#[test]
fn a_table_read_in_part_ends_every_command_that_reads_it_with_2() {
    let whole: &[Option<&[u8]>] = &[Some(FORM)];
    check_table(
        "exports",
        &[
            "strings",
            "str",
            "calls",
            "dfm",
            "case",
            "fingerprint",
            "vcall",
        ],
        |probe| {
            probe.package.missing_names = 1;
            with_forms(probe.package.clone(), whole)
        },
    );
    check_table(
        "imports",
        &[
            "flags",
            "dfm",
            "vmt",
            "enum",
            "case",
            "fingerprint",
            "vcall",
        ],
        |probe| {
            // A second name, which is outside the image.
            let at = probe.lookup + 4;
            probe.package.overwrite(at, &OUTSIDE.to_le_bytes());
            with_forms(probe.package.clone(), whole)
        },
    );
    check_table(
        "relocations",
        &[
            "strings",
            "str",
            "calls",
            "flags",
            "dfm",
            "vmt",
            "case",
            "fingerprint",
            "vcall",
        ],
        |probe| {
            probe.package.damaged_relocations = true;
            with_forms(probe.package.clone(), whole)
        },
    );
    check_table("resources", &["strings", "str", "dfm"], |probe| {
        with_forms(probe.package.clone(), &[Some(FORM), None])
    });
}

/// A command that reads the classes says which of their tables it could not
/// read.
#[test]
fn a_table_of_a_class_that_is_not_read_ends_with_2() {
    const LIST: &[&str] = &["vmt", "{file}"];
    const CLASS: &[&str] = &["vmt", "{file}", "TForm1"];
    const NAMES: &[&str] = &["vmt", "{file}", "--names"];
    const EVENTS: &[&str] = &["dfm", "{file}", "--events"];
    let far = Class {
        name: b"TForm1",
        size: 8,
        ..Class::default()
    };
    for (table, readers, class) in [
        (
            "method tables",
            &[LIST, CLASS, NAMES, EVENTS][..],
            Class {
                method_table: OUTSIDE,
                ..far
            },
        ),
        (
            "field tables",
            &[LIST, CLASS],
            Class {
                fields: OUTSIDE,
                ..far
            },
        ),
        ("field class tables", &[LIST, CLASS], far),
        (
            "interface tables",
            &[LIST, CLASS, NAMES],
            Class {
                interfaces: OUTSIDE,
                ..far
            },
        ),
        (
            "ancestry",
            &[LIST, CLASS, EVENTS],
            Class {
                parent: OUTSIDE,
                ..far
            },
        ),
    ] {
        let mut package = probe().package;
        let mut class = class;
        if table == "field class tables" {
            // The field has a class that its table does not have.
            class.fields = package.fields(&[(4, "Field", 0)]);
            package.overwrite(class.fields + 10, &[1]);
        }
        package.class(class);
        let file = File::new("class-table", &with_forms(package, &[Some(FORM)]));
        for args in [LIST, CLASS, NAMES, EVENTS] {
            let (status, stdout, stderr) = told(&file, args);
            let expected = if readers.contains(&args) { 2 } else { 0 };
            assert_eq!(status, expected, "{table} {args:?} {stderr}");
            let about = format!("bpl-xref: {table}");
            assert!(
                stderr.lines().all(|line| line.starts_with(&about)),
                "{args:?} {stderr}"
            );
            assert!(!stdout.is_empty(), "{table} {args:?}");
        }
    }
}

/// Relocations with only the terminator and a resource directory of size 0
/// without entries are whole. With anything else in them, both are damaged.
#[test]
fn a_table_that_is_empty_is_not_missing_from_the_answer() {
    let mut probe = probe();
    probe.package.fixed = true;
    probe.package.align();
    let empty = probe.package.put(&[0; 16]);
    let build = |package: &Package| {
        let mut data = package.build();
        for (directory, size) in [(RESOURCES, 0), (RESOURCES + 3 * 8, 16)] {
            put32(&mut data, directory, empty - BASE);
            put32(&mut data, directory + 4, size);
        }
        data
    };
    let whole = File::new("empty-tables", &build(&probe.package));
    // One entry with a name in the root, after the terminator.
    probe.package.overwrite(empty + 12, &[1]);
    let damaged = File::new("filled-tables", &build(&probe.package));
    for (args, expected, tables) in [
        (&["strings", "{file}"][..], 0, 2),
        (&["str", "{file}", "absent"], 1, 2),
        (&["flags", "{file}"], 0, 1),
        // No relocation is at the address that a class has of itself.
        (&["vmt", "{file}"], 1, 1),
        (&["dfm", "{file}"], 1, 1),
    ] {
        let warnings = |stderr: &str| stderr.matches(": invalid\n").count();
        let (status, _, stderr) = told(&whole, args);
        assert_eq!((status, warnings(&stderr)), (expected, 0), "{stderr}");
        let (status, _, stderr) = told(&damaged, args);
        assert_eq!((status, warnings(&stderr)), (2, tables), "{stderr}");
    }
}

/// Every command answers as for the file without the directory. The search for
/// classes reads the directory apart from the parser of its entries.
#[test]
fn a_relocation_directory_without_a_size_answers_as_none() {
    let probe = probe();
    let mut data = probe.package.build();
    let directory = RESOURCES + 3 * 8;
    assert_ne!(data[directory..directory + 4], [0; 4]);
    put32(&mut data, directory + 4, 0);
    let file = File::new("sizeless-relocations", &data);
    let sizeless: Vec<_> = probe
        .commands()
        .iter()
        .map(|args| told(&file, args))
        .collect();
    put32(&mut data, directory, 0);
    std::fs::write(&*file, &data).unwrap();
    for (args, sizeless) in probe.commands().iter().zip(sizeless) {
        assert_eq!(sizeless, told(&file, args), "{args:?}");
    }
}

/// Only relocations of size 0 are none. A table of exports so declared stays
/// damage, so that it does not vanish without a word.
#[test]
fn an_export_directory_without_a_size_is_damage() {
    let mut data = probe().package.build();
    let directory = RESOURCES - 2 * 8;
    assert_ne!(data[directory..directory + 4], [0; 4]);
    put32(&mut data, directory + 4, 0);
    let file = File::new("sizeless-exports", &data);
    let (status, _, stderr) = told(&file, &["strings", "{file}"]);
    let said = stderr
        .lines()
        .any(|line| line == "bpl-xref: exports: invalid");
    assert_eq!((status, said), (2, true), "{stderr}");
}

/// Each query finds nothing, with its last line on stderr.
const ABSENT: &[(&[&str], &str)] = &[
    (&["str", "{file}", "absent"], "bpl-xref: no match"),
    (
        &["calls", "{file}", "absent"],
        "bpl-xref: 'absent' is neither a hex address nor an export name",
    ),
    (
        &["fingerprint", "{file}", "absent"],
        "bpl-xref: 'absent' is neither a hex address nor an export name",
    ),
    (
        &["dfm", "{file}", "absent"],
        "bpl-xref: no form with that resource, class or object name (run without FORM to list them)",
    ),
    (
        &["vmt", "{file}", "absent"],
        "bpl-xref: no class with that name (run without CLASS to list them)",
    ),
    (
        &["enum", "{file}", "absent"],
        "bpl-xref: no enumerated type with that name (the name is matched whole or as the part after the class, any case)",
    ),
];

/// An absence is proven only when all that could show the contrary was read.
#[test]
fn nothing_found_ends_with_1_in_a_whole_search_and_with_2_in_a_partial_one() {
    let probe = probe();
    let whole = File::new("absent", &with_forms(probe.package.clone(), &[Some(FORM)]));
    let mut package = probe.package.clone();
    package.overwrite(probe.lookup + 4, &OUTSIDE.to_le_bytes());
    package.damaged_relocations = true;
    package.missing_names = 1;
    let partial = File::new("absent-partial", &with_forms(package, &[Some(FORM), None]));
    for (file, expected) in [(&whole, 1), (&partial, 2)] {
        for &(args, last) in ABSENT {
            let (status, stdout, stderr) = told(file, args);
            assert_eq!(
                (status, stdout.as_str(), stderr.lines().last()),
                (expected, "", Some(last)),
                "{args:?} {stderr}"
            );
        }
    }
    // No form and no class at all.
    let bare = |forms: &[Option<&[u8]>], damaged: bool| {
        let mut package = Package::new("Bare.bpl");
        let start = package.method();
        package.export("Start", start);
        package.damaged_relocations = damaged;
        with_forms(package, forms)
    };
    let whole = File::new("bare", &bare(&[], false));
    let partial = File::new("bare-partial", &bare(&[None], true));
    for (file, expected) in [(&whole, 1), (&partial, 2)] {
        for (command, last) in [
            (
                "dfm",
                "bpl-xref: no form resources (RCDATA starting with TPF0)",
            ),
            (
                "vmt",
                "bpl-xref: no VMTs found with the Delphi 2 to 2007 or the Delphi 2009 layout",
            ),
        ] {
            let (status, stdout, stderr) = told(file, &[command, "{file}"]);
            assert_eq!(
                (status, stdout.as_str(), stderr.lines().last()),
                (expected, "", Some(last)),
                "{command} {stderr}"
            );
        }
    }
}

#[test]
fn a_form_that_cannot_be_read_ends_with_2_when_the_answer_needs_it() {
    let forms = [Some(DAMAGED_FORM), Some(FORM), Some(DAMAGED_FORM)];
    let file = File::new("form", &with_forms(probe().package, &forms));
    let unread = |count: u32| format!("bpl-xref: dfm: {count} forms could not be read\n");
    for (args, count) in [
        (&["dfm", "{file}"][..], 2),
        (&["dfm", "{file}", "--all"], 2),
        (&["dfm", "{file}", "--events"], 2),
        (&["dfm", "{file}", "--json"], 2),
        // The resource with the name 3, and the forms with either name.
        (&["dfm", "{file}", "3"], 1),
        (&["dfm", "{file}", "3", "--json"], 1),
        (&["dfm", "{file}", "TForm1", "1"], 1),
    ] {
        let (status, stdout, stderr) = told(&file, args);
        assert_eq!((status, stderr), (2, unread(count)), "{args:?}");
        assert!(!stdout.is_empty(), "{args:?}");
    }
    // A form that is read whole, whatever the others are.
    for args in [
        &["dfm", "{file}", "TForm1"][..],
        &["dfm", "{file}", "Form1", "--events"],
        &["dfm", "{file}", "2", "--json"],
    ] {
        let (status, _, stderr) = told(&file, args);
        assert_eq!((status, stderr.as_str()), (0, ""), "{args:?}");
    }
    // One of those that were not read may be the form that is asked for.
    let (status, _, stderr) = told(&file, &["dfm", "{file}", "TForm2"]);
    assert_eq!(status, 2);
    assert!(stderr.starts_with(&unread(2)), "{stderr}");
}

#[test]
fn a_structure_that_enum_or_vmt_skips_ends_with_2() {
    // The type of `TState` says that it has two values and has the name of
    // none. The code of `Lost` is an import slot.
    let mut probe = probe();
    let package = &mut probe.package;
    package.put(b"\x03\x06TState\x01\0\0\0\0\x01\0\0\0\0\0\0\0\0\0");
    let slot = probe.lookup + 8;
    let method = package.method();
    let table = package.method_table(&[(slot, "Lost"), (method, "Kept")], &[]);
    package.class(Class {
        name: b"TOther",
        method_table: table,
        size: 8,
        ..Class::default()
    });
    let file = File::new("skipped", &probe.package.build());
    let (status, stdout, stderr) = told(&file, &["enum", "{file}", "TState"]);
    assert_eq!(
        (status, stderr.as_str()),
        (
            2,
            "bpl-xref: enum: 1 structures have no recoverable names or base type\n"
        ),
        "{stdout}"
    );
    let (status, stdout, stderr) = told(&file, &["vmt", "{file}", "--names"]);
    assert_eq!(
        (status, stderr.as_str()),
        (
            2,
            "bpl-xref: vmt names: 1 published methods with no direct code target were skipped\n"
        )
    );
    assert!(stdout.contains("Kept"), "{stdout}");
    // Neither counts for a name that does not ask for it.
    for args in [
        ["enum", "{file}", "TColor"].as_slice(),
        &["vmt", "{file}", "TThing", "--names"],
        &["vmt", "{file}"],
    ] {
        let (status, _, stderr) = told(&file, args);
        assert_eq!((status, stderr.as_str()), (0, ""), "{args:?}");
    }
}

/// Delphi 2009 and later take letters outside ASCII in a name, which these
/// commands do not read.
#[test]
fn a_name_outside_ascii_that_the_answer_needs_ends_with_2() {
    let form = "TPF0\x07TFormé\x05Form1\x07OnClick\x07\x05Click\0\0".as_bytes();
    let build = |class: &str, method: &str, kind: &str| {
        let mut package = probe().package;
        let code = package.method();
        let method_table = package.method_table(&[(code, method)], &[]);
        package.class(Class {
            name: class.as_bytes(),
            method_table,
            size: 8,
            ..Class::default()
        });
        let mut bytes = vec![3, kind.len() as u8];
        bytes.extend_from_slice(kind.as_bytes());
        bytes.extend_from_slice(b"\x01\0\0\0\0\0\0\0\0\0\0\0\0\x04kOne");
        package.put(&bytes);
        with_forms(package, &[Some(form)])
    };
    let classes = "bpl-xref: 1 classes have names outside ASCII and were skipped";
    let methods = "bpl-xref: vmt names: 1 published methods have names that are not ASCII identifiers and were skipped";
    let types = "bpl-xref: enum: 1 structures have names outside ASCII and were skipped";
    let queries: [(&[&str], Option<&str>); 17] = [
        (&["vmt", "{file}"], Some(classes)),
        (&["vmt", "{file}", "--names"], Some(classes)),
        (&["vmt", "{file}", "tFormé"], Some(classes)),
        (&["vmt", "{file}", "TFormé", "--names"], Some(classes)),
        (&["vmt", "{file}", "TFORMÉ"], Some(classes)),
        (&["vmt", "{file}", "TThing"], None),
        (&["vmt", "{file}", "TThing", "--names"], None),
        (&["dfm", "{file}", "--events"], Some(classes)),
        (&["enum", "{file}", "TColor", "TFormé.tÉtat"], None),
        (&["enum", "{file}", "TColor", "tÉtat"], Some(types)),
        (
            &["enum", "{file}", "TColor", "TClássico.TÉtat"],
            Some(types),
        ),
        (&["enum", "{file}", "TColor", "TKind"], None),
        (&["enum", "{file}", "TColor", "Étét"], None),
        (&["enum", "{file}", "TColor", "Etat"], None),
        (&["enum", "{file}", "TColor", "TéTAT"], Some(types)),
        (&["enum", "{file}", "tÉtat"], Some(types)),
        (&["enum", "{file}", "TColor"], None),
    ];
    let file = File::new("names", &build("TFormé", "Click", "TClássico.TÉtat"));
    for (args, missing) in queries {
        let (status, _, stderr) = told(&file, args);
        assert_eq!(
            (status, stderr.lines().next()),
            (if missing.is_some() { 2 } else { 0 }, missing),
            "{args:?} {stderr}"
        );
    }
    // The class of the type is the part of its name that is not ASCII.
    let file = File::new("names", &build("TForm", "Botão", "TClássico.TKind"));
    for (args, missing) in [
        (&["enum", "{file}", "TKind"][..], Some(types)),
        (&["vmt", "{file}", "--names"], Some(methods)),
        (&["vmt", "{file}", "TForm", "--names"], Some(methods)),
        (&["vmt", "{file}", "TThing", "--names"], None),
        (&["vmt", "{file}"], None),
        (&["dfm", "{file}", "--events"], None),
    ] {
        let (status, stdout, stderr) = told(&file, args);
        assert_eq!(
            (status, stderr.lines().next()),
            (if missing.is_some() { 2 } else { 0 }, missing),
            "{args:?} {stdout}{stderr}"
        );
    }
    // Bytes with the shape of a class or of a type and no name.
    let mut package = probe().package;
    for name in [&b"T\xc3"[..], "T é".as_bytes(), "1é".as_bytes()] {
        package.class(Class {
            name,
            size: 8,
            ..Class::default()
        });
    }
    let file = File::new("no-names", &package.build());
    let (status, _, stderr) = told(&file, &["vmt", "{file}"]);
    assert_eq!((status, stderr.as_str()), (0, ""));
}

/// What is after the image counts only when the image does not say the same.
#[test]
fn a_copy_of_a_type_after_the_image_is_not_missing_from_the_answer() {
    let whole = probe().package.build();
    let name = whole.windows(6).position(|bytes| bytes == b"TColor");
    let name = name.unwrap();
    let twice = [&whole[..], &whole[..]].concat();
    // The last byte of the name of the second value, `clBlue`.
    let changed = whole.len() + name + 6 + 13 + 6 + 6;
    let mut other = twice.clone();
    other[changed] = b'f';
    assert_eq!(twice[changed], b'e');
    let answer = told(&File::new("once", &whole), &["enum", "{file}", "TColor"]);
    for (data, expected) in [(&twice, 0), (&other, 2)] {
        let file = File::new("twice", data);
        let (status, stdout, stderr) = told(&file, &["enum", "{file}", "TColor"]);
        assert_eq!((status, &stdout), (expected, &answer.1), "{stderr}");
        let said = "bpl-xref: enum: 1 structures have no single mapped region and were skipped\n";
        assert_eq!(stderr, if expected == 0 { "" } else { said });
    }
}

/// A literal of 65,536 characters is in the answer, and one more leaves it
/// out.
#[test]
fn a_literal_that_is_too_long_ends_with_2() {
    const LIMIT: usize = 1 << 16;
    let warning =
        |count| format!("bpl-xref: {count} literals of more than 65536 characters were skipped\n");
    for (length, end, long) in [(LIMIT, 0, 0), (LIMIT + 1, 0, 2), (LIMIT + 1, b'!', 0)] {
        let mut package = Package::new("Long.bpl");
        let mut literals = Vec::new();
        for (prefix, unit) in [(&[][..], &b"a"[..]), (&[2, 0], b"b\0")] {
            package.align();
            package.put(&[0; 2][..prefix.len()]);
            package.put(prefix);
            package.put(&[0xff; 4]);
            package.dword(length as u32);
            literals.push(package.put(&unit.repeat(length)));
            package.put(&[end, 0]);
        }
        let first = package.table(&literals);
        let range = [first, package.here()].map(|va| format!("{va:x}"));
        let file = File::new("long", &package.build());
        for (args, found) in [
            (&["strings", "{file}"][..], 0),
            (&["flags", "{file}"], 0),
            (&["flags", "{file}", &range[0], &range[1]], 0),
            (&["str", "{file}", "absent"], 1),
        ] {
            let (status, stdout, stderr) = told(&file, args);
            assert_eq!(
                status,
                if long == 0 { found } else { 2 },
                "{args:?} {stderr}"
            );
            assert_eq!(stderr.contains(&warning(2)), long == 2, "{args:?} {stderr}");
            assert_eq!(stderr.contains(" characters were skipped"), long == 2);
            let whole = length == LIMIT && args[0] != "str";
            assert_eq!(stdout.contains("aaaaaaaa"), whole, "{args:?}");
        }
    }
}

/// The terminator of a PChar has to be in its first 4,096 bytes, and a
/// PWideChar has at most as many characters.
#[test]
fn a_pchar_that_is_too_long_ends_with_2() {
    const LIMIT: usize = 4096;
    for (unit, length, end, long) in [
        (&b"a"[..], LIMIT - 1, 0, false),
        (b"a", LIMIT, 0, true),
        (b"a", 3 * LIMIT, 0, true),
        (b"a", LIMIT, 0xff, false),
        (b"a\0", LIMIT, 0, false),
        (b"a\0", LIMIT + 1, 0, true),
        (b"a\0", LIMIT + 1, 0xff, false),
    ] {
        let mut package = Package::new("Pchar.bpl");
        package.align();
        let mut text = unit.repeat(length);
        if unit.len() == 1 {
            // So that the text is not the short string of a name.
            text[1] = b'1';
        }
        let text = package.put(&text);
        package.put(&[end, end, 1]);
        let first = package.table(&[text]);
        let range = [first, package.here()].map(|va| format!("{va:x}"));
        let file = File::new("pchar", &package.build());
        let whole = !long && end == 0;
        for (args, found) in [
            (&["strings", "{file}"][..], 0),
            (&["flags", "{file}"], 0),
            (&["flags", "{file}", &range[0], &range[1]], 0),
            (&["str", "{file}", "absent"], 1),
        ] {
            let (status, stdout, stderr) = told(&file, args);
            let said = "bpl-xref: 1 strings were skipped, each a PChar of more than 4095 characters or a PWideChar of more than 4096\n";
            assert_eq!(status, if long { 2 } else { found }, "{args:?} {length}");
            assert_eq!(stderr.contains(said), long, "{args:?} {length} {stderr}");
            let printed = stdout.contains("aaaaaaaa");
            assert_eq!(printed, whole && args[0] != "str", "{args:?} {length}");
        }
    }
}

/// What is read only to count what is missing does not take the answer away.
#[test]
fn a_long_text_with_many_addresses_leaves_the_short_ones() {
    let mut package = Package::new("Pchar.bpl");
    package.align();
    let mut texts: Vec<u32> = (0..500)
        .map(|at| package.put(format!("short text {at}\0").as_bytes()))
        .collect();
    let long = package.put(&b"another line of a text, with fifty bytes in it. \r\n".repeat(1_310));
    package.put(&[0]);
    texts.extend((0..200).map(|at| long + 250 * at));
    package.align();
    package.table(&texts);
    let file = File::new("pchars", &package.build());
    let (status, stdout, stderr) = told(&file, &["strings", "{file}"]);
    assert_eq!(stdout.matches("short text").count(), 500, "{stderr}");
    let said = "bpl-xref: 200 strings were skipped, each a PChar of more than 4095 characters or a PWideChar of more than 4096\n";
    assert_eq!((status, stderr.as_str()), (2, said));
}

/// The bytes of a type that no single address of the image has give no answer.
#[test]
fn a_type_without_one_address_ends_enum_with_2() {
    let mut package = Package::new("Types.bpl");
    let kind = |name: &str| {
        let mut bytes = vec![3, name.len() as u8];
        bytes.extend_from_slice(name.as_bytes());
        bytes.extend_from_slice(b"\x01\0\0\0\0\0\0\0\0\0\0\0\0\x04kOne");
        bytes
    };
    package.put(&kind("TTwice"));
    package.more_sections = 1;
    let mut data = package.build();
    // The last section maps the same bytes of the file as the first one.
    let last = SECTIONS + 40 * (usize::from(data[0x86]) - 1);
    let first = data[SECTIONS + 20..SECTIONS + 24].to_vec();
    data[last + 20..last + 24].copy_from_slice(&first);
    for size in [last + 8, last + 16] {
        put32(&mut data, size, 0x40);
    }
    // No section has the bytes at the end of the file.
    data.extend(kind("TAfter"));
    let file = File::new("addresses", &data);
    for (name, reason) in [
        ("TTwice", "map to more than one RVA"),
        ("TAfter", "have no single mapped region"),
    ] {
        let (status, _, stderr) = told(&file, &["enum", "{file}", name]);
        let said = format!("bpl-xref: enum: 1 structures {reason} and were skipped\n");
        assert_eq!(status, 2, "{stderr}");
        assert!(stderr.starts_with(&said), "{stderr}");
    }
}

/// Every command says in its answer what it does not prove, and nothing is
/// missing from it.
#[test]
fn a_doubt_that_the_answer_describes_ends_with_0() {
    let mut package = Package::new("Doubt.bpl");
    package.put(&[0xff, 0xff, 0xff, 0xff, 5, 0, 0, 0]);
    let literal = package.put(b"Hello\0");
    // jmp eax, a path that no flow follows.
    let jump = case_of_two(&mut package, "Open", &[0xff, 0xe0]);
    let open = jump - 8;
    package.align();
    let pointers = package.pointer(literal);
    package.pointer(open);
    package.export("Pointers", pointers);
    let file = File::new("doubt", &package.build());
    let (open, jump) = (format!("{open:x}"), format!("{jump:x}"));
    for (args, doubt) in [
        (["str", "{file}", "Hello"], "ref? "),
        (["calls", "{file}", &open], "ptr? "),
        (["case", "{file}", &jump], "evidence: flow is partial"),
        (["fingerprint", "{file}", &open], "partial: open path"),
    ] {
        let (status, stdout, stderr) = told(&file, &args);
        assert_eq!(status, 0, "{args:?} {stdout}{stderr}");
        assert!(stdout.contains(doubt), "{args:?} {stdout}");
    }
}

/// Functions of 60,000 `nop`, each with a call to `Target`, a use of the
/// literal and an indirect call, more than one run can follow. Returns the
/// address of the first indirect call and the starts.
fn large(functions: u32) -> (Vec<u8>, String, Vec<String>) {
    let mut package = Package::new("Large.bpl");
    package.put(&[0xff, 0xff, 0xff, 0xff, 5, 0, 0, 0]);
    let literal = package.put(b"Hello\0");
    let target = package.method();
    package.export("Target", target);
    let mut starts = Vec::new();
    let mut calls = Vec::new();
    for at in 0..functions {
        let start = package.put(&[0x55, 0x8b, 0xec]);
        package.export(&format!("Large{at}"), start);
        starts.push(format!("{start:x}"));
        package.put(&[0x90; 60_000]);
        let call = package.put(&[0xe8]);
        package.dword(target.wrapping_sub(call + 5));
        package.put(&[0xb8]);
        package.pointer(literal);
        calls.push(package.put(&[0xff, 0x50, 0x04]));
        package.put(&[0x5d, 0xc3]);
    }
    let last = format!("{:x}", calls[calls.len() - 1]);
    (package.build(), last, starts)
}

#[test]
fn a_quota_that_ends_before_the_answer_ends_with_2() {
    let (data, call, starts) = large(10);
    let file = File::new("quota", &data);
    let mut fingerprint = vec!["fingerprint", "{file}"];
    fingerprint.extend(starts.iter().map(String::as_str));
    let mut unknown = fingerprint.clone();
    unknown.push("absent");
    let calls: Vec<_> = starts
        .iter()
        .map(|start| u32::from_str_radix(start, 16).unwrap() + 3 + 60_000)
        .map(|call| (format!("{call:x}"), format!("{:x}", call + 10)))
        .collect();
    let mut case = vec!["case", "{file}"];
    case.extend(calls.iter().map(|(call, _)| call.as_str()));
    let mut vcall = vec!["vcall", "{file}"];
    vcall.extend(calls.iter().map(|(_, call)| call.as_str()));
    assert_eq!(vcall.last(), Some(&call.as_str()));
    for (args, reason) in [
        (&["str", "{file}", "Hello"][..], " not analyzed (budget "),
        (&["calls", "{file}", "Target"], " not analyzed (budget "),
        (&case, "bpl-xref: case: "),
        (&fingerprint, "bpl-xref: fingerprint: "),
        // What the lines before the unknown name lack comes first.
        (&unknown, "bpl-xref: fingerprint: "),
        (&vcall, "bpl-xref: vcall: "),
    ] {
        let (status, stdout, stderr) = told(&file, args);
        assert_eq!(status, 2, "{} {stderr}", args[0]);
        assert!(stderr.contains(reason), "{} {stderr}", args[0]);
        assert!(!stdout.is_empty(), "{}", args[0]);
    }
    // The line names the first function that has no digest.
    let (_, stdout, stderr) = told(&file, &fingerprint);
    let without: Vec<_> = stdout
        .lines()
        .filter(|line| line.contains(": partial: "))
        .collect();
    assert!(without.len() > 1, "{stdout}");
    let (first, _) = without[0].split_once([':', ' ']).unwrap();
    assert!(
        stderr.contains(&format!("(first {first}, partial: ")),
        "{first} {stderr}"
    );
}

/// A function whose flow the recovery rounds cut short before the table of its
/// jump, which the bytes bound, and an exported function that calls it.
/// `before` is what precedes it. Returns the image and the jump.
fn cut_short_after_a_bound(before: &[u8; 4]) -> (Vec<u8>, u32) {
    let mut package = Package::new("Bound.bpl");
    package.put(before);
    let start = package.here();
    let mut code = vec![0xcc; 0x302];
    for (at, bytes) in [
        // push ebp; mov ebp, esp; cmp eax, 3; ja; jmp [eax * 4 + table]
        (
            0x00,
            &[
                0x55, 0x8b, 0xec, 0x83, 0xf8, 0x03, 0x77, 0x70, 0xff, 0x24, 0x85,
            ][..],
        ),
        (0x78, &[0xc3]),
        (0x80, &[0x83, 0xf8, 0x01, 0x77, 0xf3, 0xff, 0x24, 0x85]),
        (0x300, &[0xc3, 0xc3]),
    ] {
        code[at..at + bytes.len()].copy_from_slice(bytes);
    }
    for (at, to) in [
        (0x0b, 0x200),
        (0x88, 0x208),
        (0x200, 0x80),
        (0x204, 0x80),
        (0x208, 0x300),
        (0x20c, 0x301),
    ] {
        code[at as usize..][..4].copy_from_slice(&(start + to).to_le_bytes());
        package.relocate(start + at);
    }
    assert_eq!(package.put(&code), start);
    package.align();
    let caller = package.here();
    let mut body = vec![0x55, 0x8b, 0xec, 0xe8];
    body.extend_from_slice(&start.wrapping_sub(caller + 8).to_le_bytes());
    body.extend_from_slice(&[0x5d, 0xc3]);
    package.put(&body);
    package.export("Caller", caller);
    (package.build(), start + 8)
}

/// The cut counts also when a map read from the bytes answers the site. After
/// bytes that end as no function does, only the call says that the function
/// starts there, and the second examination finds its flow behind a map. After
/// a `ret` the first one answers with the refusal of the table.
#[test]
fn a_map_of_the_bytes_does_not_hide_a_flow_that_a_limit_cuts_short() {
    for (name, before, says) in [
        ("called", b"\x03ABC", "gives no map there"),
        ("bounded", b"\xc3\xcc\xcc\xcc", "jump table refused"),
    ] {
        let (data, jump) = cut_short_after_a_bound(before);
        let file = File::new(name, &data);
        let (status, stdout, stderr) = told(&file, &["case", "{file}", &format!("{jump:x}")]);
        assert_eq!(status, 2, "{name} {stdout}{stderr}");
        assert!(stdout.contains(says), "{name} {stdout}");
        assert!(
            stderr.starts_with(
                "bpl-xref: case: 1 of 1 sites whose flow or table a limit cut short (limit "
            ),
            "{name} {stderr}"
        );
    }
}

/// The limits of the search for the bound of a table. `code` is a function, or
/// bytes that no function has when `owned` is false, and `X` is a `ret` after it.
/// The jump goes through a table of the first `cases` returns after that.
fn at_a_table_limit(owned: bool, code: &[&[u8]], to_x: &[usize], cases: u32) -> (Vec<u8>, u32) {
    let mut package = Package::new("Limit.bpl");
    package.put(&[0xc3, 0xcc, 0xcc, 0xcc]);
    let start = package.here();
    let mut bytes = code.concat();
    let x = bytes.len() + 7;
    for &at in to_x {
        bytes[at] = u8::try_from(x - at - 1).unwrap();
    }
    package.put(&bytes);
    let jump = package.put(&[0xff, 0x24, 0x85]);
    let table = package.dword(0);
    let ret = package.put(&[0xc3]);
    package.align();
    package.patch(table, package.here());
    package.relocate(table);
    for _ in 0..cases {
        package.pointer(ret);
    }
    if owned {
        package.export("Limit", start);
    }
    (package.build(), jump)
}

#[test]
fn a_table_that_a_limit_leaves_without_a_map_ends_with_2() {
    const GUARD: [u8; 5] = [0x83, 0xf8, 0x01, 0x77, 0x00];
    // cmp eax, 0x1000 / ja X
    const LARGE: [u8; 7] = [0x3d, 0x00, 0x10, 0x00, 0x00, 0x77, 0x00];
    const NEXT: [u8; 2] = [0xeb, 0x00];
    let few = [0x90; 28];
    let many = [0x90; 29];
    let search = "not analyzed (limit BoundSearch)";
    let stopped = "bpl-xref: case: 1 of 1 sites not analyzed (limit BoundSearch, stopped at site ";
    let entries = "not analyzed (limit TableEntries)";
    let none = "no owner was found for this address";
    let cut = "bpl-xref: case: 1 of 1 sites whose flow or table a limit cut short (limit TableEntries, first at site ";
    let of_entries =
        "bpl-xref: case: 1 of 1 sites not analyzed (limit TableEntries, stopped at site ";
    // Whether a function has the code, the code, where it goes to X, what the
    // answer says and the reason of a status 2.
    type Row<'r> = (bool, &'r [&'r [u8]], &'r [usize], &'r str, &'r str);
    let rows: [Row<'_>; 7] = [
        (true, &[&GUARD, &NEXT, &few], &[4], "case on eax (0..1)", ""),
        (true, &[&GUARD, &NEXT, &many], &[4], search, stopped),
        (true, &[&LARGE], &[6], "the bound exceeds 4096 entries", cut),
        (true, &[&LARGE, &NEXT], &[6], entries, of_entries),
        (false, &[&LARGE], &[6], entries, of_entries),
        (false, &[&[0x90; 30]], &[], "no cmp and ja", ""),
        (false, &[&[0x90; 33]], &[], search, stopped),
    ];
    for (row, (owned, code, to_x, says, reason)) in rows.into_iter().enumerate() {
        let (data, jump) = at_a_table_limit(owned, code, to_x, 2);
        let file = File::new(&format!("table-limit-{row}"), &data);
        let (status, stdout, stderr) = told(&file, &["case", "{file}", &format!("{jump:x}")]);
        assert!(stdout.contains(says), "{row} {stdout}{stderr}");
        assert!(!stdout.contains(none), "{row} {stdout}");
        if reason.is_empty() {
            assert_eq!((status, &*stderr), (0, ""), "{row} {stdout}");
        } else {
            assert_eq!(status, 2, "{row} {stdout}{stderr}");
            assert_eq!(stderr, format!("{reason}0x{jump:08x})\n"), "{row} {stdout}");
        }
    }
}

/// The span of a flow, for a jump through a table that no flow holds because the
/// one of its function ends before it, or because every start is too far.
#[test]
fn a_jump_past_the_span_of_every_flow_ends_with_2() {
    // A jump with no bound before it, and one with a map read from the bytes.
    let plain = &[][..];
    let bounded = &[0x83, 0xf8, 0x01, 0x77, 0x07][..];
    // A function that only goes `to` bytes after its start, and `len` bytes.
    let jump = |to: i32, len: usize| {
        let mut code = vec![0xe9];
        code.extend_from_slice(&(to - 5).to_le_bytes());
        code.resize(len, 0xcc);
        code
    };
    for (name, code, limit) in [
        ("inside", jump(0x3_ff00, 0x3_ff00), None),
        ("before the start", jump(-4, 0x100), None),
        ("outside", jump(0x4_0100, 0x100), Some("Span")),
        ("too far", vec![0xcc; 0x4_0100], Some("Span")),
    ] {
        for (guard, map) in [(plain, false), (bounded, true)] {
            let mut package = Package::new("Long.bpl");
            package.put(&[0xc3, 0xcc, 0xcc, 0xcc]);
            let start = package.put(&code);
            package.put(guard);
            let site = package.put(&[0xff, 0x24, 0x85]);
            let table = package.dword(0);
            let ret = package.put(&[0xc3]);
            package.align();
            package.patch(table, package.here());
            package.relocate(table);
            package.pointer(ret);
            package.pointer(ret);
            package.export("Long", start);
            package.put(&vec![0xcc; 0x4_0100]);
            let file = File::new(&format!("flow-{name}-{map}"), &package.build());
            let (status, stdout, stderr) = told(&file, &["case", "{file}", &format!("{site:x}")]);
            let whole = format!("{name} {map} {stdout}{stderr}");
            assert_eq!(status, if limit.is_some() { 2 } else { 0 }, "{whole}");
            assert_eq!(stdout.contains("case on eax (0..1)"), map, "{whole}");
            let Some(limit) = limit else {
                assert!(!stdout.contains("limit"), "{whole}");
                continue;
            };
            let says = if map {
                format!("since the limit {limit} ended before the flow of a function could answer")
            } else {
                format!("not analyzed (limit {limit})")
            };
            assert!(stdout.contains(&says), "{whole}");
            assert!(stderr.contains(&format!("limit {limit}")), "{whole}");
        }
    }
}

/// The instructions of a flow, with quotas that let it get to that limit.
#[test]
fn a_jump_past_the_instructions_of_its_flow_names_that_limit() {
    let limit = Some(Exhaustion::Cfg(CfgResource::Instructions));
    for (nops, limit) in [(0x10, None), (0x1_0000, limit)] {
        let mut package = Package::new("Long.bpl");
        let start = package.put(&vec![0x90; nops]);
        package.put(&[0xc3]);
        let site = package.put(&[0xff, 0x24, 0x85]);
        package.dword(0);
        package.export("Long", start);
        let data = package.build();
        let mut budget = Budget::new(Limits {
            memory_bytes: 1 << 30,
            work: 1 << 32,
            ..Limits::default()
        });
        let view = PeView::parse(&data, &mut budget).unwrap();
        let mut limits = CfgLimits::for_budget(&budget, 1 << 30);
        limits.flow_work = limits.session_work;
        let mut analysis = Analysis::with_session_limits(&view, &mut budget, limits);
        let site = Va(u64::from(site));
        let report = case_maps(&mut analysis, &[site]).unwrap();
        assert_eq!(report.stopped_at, limit.map(|limit| (site, limit)));
    }
}

/// A map from a flow that a limit cut short is there, and the ways into its
/// jump may not be all.
#[test]
fn a_map_of_a_flow_with_a_table_past_the_limit_ends_with_2() {
    let mut package = Package::new("Partial.bpl");
    package.put(&[0xc3, 0xcc, 0xcc, 0xcc]);
    // cmp edx, last / ja over the jump / jmp [edx*4+T], and the other jump
    let shape = |package: &mut Package, last: u32| {
        let start = package.put(&[0x81, 0xfa]);
        package.dword(last);
        package.put(&[0x77, 0x07, 0xff, 0x24, 0x95]);
        let first = package.dword(0);
        package.put(&[0x83, 0xf8, 0x01, 0x77, 0x07]);
        let jump = package.put(&[0xff, 0x24, 0x85]);
        let second = package.dword(0);
        let ret = package.put(&[0xc3]);
        package.align();
        for table in [first, second] {
            package.patch(table, package.here());
            package.relocate(table);
        }
        package.pointer(ret);
        package.pointer(ret);
        (start, jump)
    };
    let (whole, first) = shape(&mut package, 1);
    let (cut, second) = shape(&mut package, 0x1000);
    package.export("Whole", whole);
    package.export("Cut", cut);
    let file = File::new("partial-limit", &package.build());
    let ask = |jump: u32| told(&file, &["case", "{file}", &format!("{jump:x}")]);
    let (status, stdout, stderr) = ask(first);
    assert_eq!((status, &*stderr), (0, ""), "{stdout}");
    let (status, stdout, stderr) = ask(second);
    assert!(
        stdout.contains("path left open at JumpTableTooLarge"),
        "{stdout}"
    );
    assert!(stdout.contains("case on eax (0..1)"), "{stdout}");
    let reason = "bpl-xref: case: 1 of 1 sites whose flow or table a limit cut short (limit \
                  TableEntries, first at site ";
    assert_eq!(status, 2);
    assert_eq!(stderr, format!("{reason}0x{second:08x})\n"));
}

/// The rounds that settle the tables of a flow are a limit, not a quota of the
/// run, but what they leave out is missing all the same.
#[test]
fn a_flow_that_a_limit_cuts_short_leaves_no_digest_and_no_refusal_of_a_table() {
    let mut package = Package::new("Long.bpl");
    // The entries of the first table reach a second one inside it, and
    // without the second the first is good again, so no round settles them.
    let start = package.here();
    let mut code = vec![0xcc; 0x302];
    for (at, bytes) in [
        (0x00, &[0x83, 0xe0, 0x03, 0xff, 0x24, 0x85][..]),
        (0x78, &[0xc3]),
        (0x80, &[0x83, 0xf8, 0x01, 0x77, 0xf3, 0xff, 0x24, 0x85]),
        (0x300, &[0xc3, 0xc3]),
    ] {
        code[at..at + bytes.len()].copy_from_slice(bytes);
    }
    for (at, to) in [
        (0x06, 0x200),
        (0x88, 0x208),
        (0x200, 0x80),
        (0x204, 0x80),
        (0x208, 0x300),
        (0x20c, 0x301),
    ] {
        code[at as usize..][..4].copy_from_slice(&(start + to).to_le_bytes());
        package.relocate(start + at);
    }
    assert_eq!(package.put(&code), start);
    let jump = start + 3;
    package.export("Long", start);
    let file = File::new("limit", &package.build());
    let (start, jump) = (format!("{start:x}"), format!("{jump:x}"));
    let (status, stdout, stderr) = told(&file, &["case", "{file}", &jump, &jump]);
    assert_eq!(status, 2, "{stdout}{stderr}");
    assert!(
        stderr.starts_with(
            "bpl-xref: case: 1 of 1 sites whose flow or table a limit cut short (limit "
        ),
        "{stderr}"
    );
    let (status, stdout, stderr) = told(&file, &["fingerprint", "{file}", &start]);
    assert_eq!(status, 2, "{stdout}{stderr}");
    assert!(stdout.contains(": partial: flow quota "), "{stdout}");
    assert!(
        stderr.starts_with("bpl-xref: fingerprint: 1 of 1 functions without a digest"),
        "{stderr}"
    );
}

/// What a command looks for may be in the bytes that the file lost. Its
/// answer is the same as that of the whole file.
#[test]
fn a_file_that_is_cut_ends_every_command_with_2() {
    let mut probe = probe();
    // A section that nothing refers to, at the end of the file.
    probe.package.more_sections = 1;
    let mut data = with_forms(probe.package.clone(), &[Some(FORM)]);
    let whole = File::new("before-the-cut", &data);
    data.pop();
    let cut = File::new("cut", &data);
    let warning = format!(
        "bpl-xref: {}: the file ends before the bytes that its sections declare",
        cut.display()
    );
    let absent = ABSENT.iter().map(|&(args, _)| args.to_vec());
    for args in probe.commands().into_iter().chain(absent) {
        let (status, answer, stderr) = told(&whole, &args);
        assert!(!stderr.contains(&warning), "{args:?} {stderr}");
        let expected = i32::from(answer.is_empty());
        assert_eq!(status, expected, "{args:?} {stderr}");
        let (status, stdout, stderr) = told(&cut, &args);
        // `vcall` also says that the cut section may have classes.
        let stdout = stdout.replace("(unseen-classes, ", "(");
        assert_eq!((status, stdout), (2, answer), "{args:?} {stderr}");
        let lines = stderr.lines().filter(|&line| line == warning).count();
        assert_eq!(lines, 1, "{args:?} {stderr}");
    }
    // Without relocations, `flags` refuses a range that is not in the file.
    probe.package.fixed = true;
    let mut data = with_forms(probe.package.clone(), &[Some(FORM)]);
    let whole = File::new("outside", &data);
    data.pop();
    let ends = [&whole, &File::new("outside-the-cut", &data)]
        .map(|file| told(file, &["flags", "{file}", "70000000", "70000010"]).0);
    assert_eq!(ends, [1, 2]);
    // The path of the file may be one that `--with` gives.
    let path = cut.to_str().unwrap();
    let args = ["vcall", "{file}", &probe.call, "--with", path];
    let (status, _, stderr) = told(&whole, &args);
    assert_eq!((status, stderr.trim_end()), (2, warning.as_str()));
}

/// The tables of a file of `--with` count as those of the first one.
#[test]
fn a_table_of_another_file_that_is_read_in_part_ends_vcall_with_2() {
    let probe = probe();
    let first = File::new("first", &probe.package.build());
    for damaged in [false, true] {
        let mut package = Package::new("Second.bpl");
        let start = package.method();
        package.export("Start", start);
        package.missing_names = u32::from(damaged);
        let second = File::new("second", &package.build());
        let path = second.to_str().unwrap();
        let args = ["vcall", "{file}", &probe.call, "--with", path];
        let (status, stdout, stderr) = told(&first, &args);
        assert!(!stdout.is_empty(), "{stderr}");
        assert_eq!(status, if damaged { 2 } else { 0 }, "{stderr}");
        assert_eq!(stderr.contains("bpl-xref: exports: partial\n"), damaged);
    }
}

/// A file of `--with` that Windows does not load with the first one is not
/// used, and the answers are those without it.
#[test]
fn a_module_that_lacks_an_imported_symbol_is_left_out_of_vcall() {
    let mut probe = probe();
    probe.package.import("lib.bpl", "Kept");
    probe.package.import("lib.bpl", "Lost\u{1b}");
    probe.package.import("lib.bpl", "Gone");
    let first = File::new("left-first", &probe.package.build());
    let with = |has: &[&str]| {
        let mut library = Package::new("lib.bpl");
        let code = library.method();
        for name in has {
            library.export(name, code);
        }
        File::new("left-library", &library.build())
    };
    let ask = |library: &File| {
        let path = library.to_str().unwrap();
        told(&first, &["vcall", "{file}", &probe.call, "--with", path])
    };
    let alone = told(&first, &["vcall", "{file}", &probe.call]);
    assert_eq!((alone.0, alone.2.as_str()), (0, ""));
    assert_eq!(ask(&with(&["Kept", "Lost\u{1b}", "Gone"])).0, 0);
    let library = with(&["Kept"]);
    let (status, stdout, stderr) = ask(&library);
    assert_eq!((status, &stdout), (2, &alone.1));
    let [module, importer] = [&library, &first].map(|file| file.to_str().unwrap());
    let expected = format!(
        "bpl-xref: vcall: {module} does not export 2 of the symbols that {importer} imports from \
         it, the first one Lost\\x1b, so they cannot be loaded together and {module} was not used\n"
    );
    assert_eq!(stderr, expected);
}

/// A file that was not analysed gives no answer at all.
#[test]
fn a_file_that_is_not_analysed_ends_every_command_with_1() {
    let probe = probe();
    let file = File::new("truncated", &probe.package.build()[..0x100]);
    for args in probe.commands() {
        let (status, stdout, stderr) = told(&file, &args);
        assert_eq!((status, stdout.as_str()), (1, ""), "{args:?} {stderr}");
        assert!(!stderr.is_empty(), "{args:?}");
    }
}

/// The tests of the binary cut each quota of every command. This one ends
/// with the limits that every run has.
#[test]
fn a_quota_that_stops_a_command_ends_it_with_2() {
    // 4,000 resources with the same strings, more than `strings` may read.
    let mut package = Package::new("Strings.bpl");
    let block = package.put(&[1, 0, b'a', 0].repeat(16_000));
    let body = Some((block - BASE, 64_000));
    let data = with_resources(package, 6, &[body; 4_000]);
    let file = File::new("strings-quota", &data);
    let (status, stdout, stderr) = told(&file, &["strings", "{file}"]);
    assert_eq!((status, stdout.as_str()), (2, ""), "{stderr}");
    assert!(stderr.ends_with(" limit exceeded\n"), "{stderr}");
    #[cfg(target_os = "linux")]
    {
        let lost = run(&file, &["strings", "{file}"], Sink::Read, Sink::Full);
        assert_eq!(lost.status, Some(1));
    }
    let left = run(&file, &["strings", "{file}"], Sink::Read, Sink::Closed);
    assert_eq!(left.status, Some(CLOSED_PIPE));
}

/// The reader that left comes first, then what could not be written, then
/// what is missing.
#[test]
fn a_stream_that_fails_decides_the_status_of_an_incomplete_answer() {
    let mut probe = probe();
    probe.package.damaged_relocations = true;
    probe.package.missing_names = 1;
    let slot = probe.lookup + 4;
    probe.package.overwrite(slot, &OUTSIDE.to_le_bytes());
    let file = File::new("streams", &with_forms(probe.package.clone(), &[Some(FORM)]));
    for args in probe.commands() {
        let (status, answer, _) = told(&file, &args);
        assert_eq!(status, 2, "{args:?}");
        let ran = run(&file, &args, Sink::Closed, Sink::Read);
        assert_eq!(
            (ran.status, text(&ran.stderr)),
            (Some(CLOSED_PIPE), String::new()),
            "{args:?}"
        );
        // The answer is written before the reason that is lost.
        let ran = run(&file, &args, Sink::Read, Sink::Closed);
        assert_eq!(
            (ran.status, text(&ran.stdout)),
            (Some(CLOSED_PIPE), answer.clone()),
            "{args:?}"
        );
        #[cfg(target_os = "linux")]
        {
            let ran = run(&file, &args, Sink::Full, Sink::Read);
            assert_eq!(ran.status, Some(1), "{args:?}");
            assert!(text(&ran.stderr).contains("cannot write output"));
            let ran = run(&file, &args, Sink::Read, Sink::Full);
            assert_eq!(
                (ran.status, text(&ran.stdout)),
                (Some(1), answer),
                "{args:?}"
            );
        }
    }
    // One line says all that this answer lacks.
    let form = File::new(
        "one-line",
        &with_forms(self::probe().package, &[Some(DAMAGED_FORM)]),
    );
    let list = ["dfm", "{file}"];
    let (status, _, stderr) = told(&form, &list);
    assert_eq!((status, stderr.lines().count()), (2, 1), "{stderr}");
    let ran = run(&form, &list, Sink::Read, Sink::Closed);
    assert_eq!(ran.status, Some(CLOSED_PIPE));
    #[cfg(target_os = "linux")]
    assert_eq!(run(&form, &list, Sink::Read, Sink::Full).status, Some(1));
    let absent = ["str", "{file}", "absent"];
    assert_eq!(told(&file, &absent).0, 2);
    let ran = run(&file, &absent, Sink::Read, Sink::Closed);
    assert_eq!(ran.status, Some(CLOSED_PIPE));
    #[cfg(target_os = "linux")]
    assert_eq!(run(&file, &absent, Sink::Read, Sink::Full).status, Some(1));
}

/// The limit of a single flow holds in every run, and what it takes from a call is told.
#[test]
fn a_flow_that_a_limit_cuts_ends_vcall_with_2() {
    for tables in [10, 40] {
        let mut package = Package::new("Rounds.bpl");
        let start = package.here();
        package.export("Start", start);
        for _ in 0..tables {
            // cmp ecx, 1; ja to a ret after the table; jmp [ecx*4+table]
            package.put(&[0x83, 0xf9, 1, 0x77, 15, 0xff, 0x24, 0x8d]);
            package.pointer(package.here() + 4);
            package.pointer(package.here() + 9);
            package.pointer(package.here() + 5);
            package.put(&[0xc3]);
        }
        // mov edx, [eax]; call [edx + 4]; ret
        package.put(&[0x8b, 0x10]);
        let call = package.put(&[0xff, 0x52, 4, 0xc3]);
        let file = File::new("rounds", &package.build());
        let (status, stdout, stderr) = told(&file, &["vcall", "{file}", &format!("{call:x}")]);
        let answer = if tables == 10 {
            "evidence: candidate read from "
        } else {
            "no owner was found for this address"
        };
        assert!(stdout.contains(answer), "{stdout}");
        if tables == 10 {
            assert_eq!((status, stderr.as_str()), (0, ""), "{stdout}");
            continue;
        }
        let line = format!(
            "bpl-xref: vcall: 1 of 1 sites not settled by a flow that a limit cut short \
             (limit RecoveryRounds for 1, lowest address 0x{call:08x})\n"
        );
        assert_eq!((status, stderr), (2, line), "{stdout}");
    }
}

/// A call without an owner is counted when a limit cut any start that could hold it, not only the
/// nearest one.
#[test]
fn a_limit_of_a_start_behind_the_nearest_is_told_for_a_call_without_an_owner() {
    for tables in [10, 40] {
        let mut package = Package::new("Behind.bpl");
        let start = package.here();
        package.export("Start", start);
        for _ in 0..tables {
            // cmp ecx, 1; ja to a ret after the table; jmp [ecx*4+table]
            package.put(&[0x83, 0xf9, 1, 0x77, 15, 0xff, 0x24, 0x8d]);
            package.pointer(package.here() + 4);
            package.pointer(package.here() + 9);
            package.pointer(package.here() + 5);
            package.put(&[0xc3]);
        }
        // The nearest start, whose flow is whole and ends before the call.
        let near = package.here();
        package.export("Near", near);
        package.put(&[0xc3]);
        // mov edx, [eax]; call [edx + 4]; ret
        package.put(&[0x8b, 0x10]);
        let call = package.put(&[0xff, 0x52, 4, 0xc3]);
        let file = File::new("behind", &package.build());
        let (status, stdout, stderr) = told(&file, &["vcall", "{file}", &format!("{call:x}")]);
        let unowned = format!("no owner was found for this address (nearest start 0x{near:08x})");
        assert!(stdout.contains(&unowned), "{stdout}");
        if tables == 10 {
            assert_eq!((status, stderr.as_str()), (0, ""), "{stdout}");
            continue;
        }
        let line = format!(
            "bpl-xref: vcall: 1 of 1 sites not settled by a flow that a limit cut short \
             (limit RecoveryRounds for 1, lowest address 0x{call:08x})\n"
        );
        assert_eq!((status, stderr), (2, line), "{stdout}");
    }
}
