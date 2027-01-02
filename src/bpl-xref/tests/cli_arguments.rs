#![forbid(unsafe_code)]

//! Arguments that look like negative numbers. Only `case` takes them as
//! positionals, as argparse does. Every other command answers as it did
//! before `case` existed, which the expected lines below record.

use std::path::Path;
use std::process::Command;

#[path = "support/locate_images.rs"]
mod locate_images;
use locate_images::*;

/// Exit status, stdout and stderr of the binary, with `{file}` in `args`
/// replaced by `file` and `file` in the output replaced by `{file}`.
fn run(file: &Path, args: &[&str]) -> (i32, String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_bpl-xref"))
        .args(args.iter().map(|&arg| {
            if arg == "{file}" {
                file.as_os_str()
            } else {
                arg.as_ref()
            }
        }))
        .output()
        .unwrap();
    let text = |bytes: Vec<u8>| {
        String::from_utf8(bytes)
            .unwrap()
            .replace(file.to_str().unwrap(), "{file}")
    };
    (
        output.status.code().unwrap(),
        text(output.stdout),
        text(output.stderr),
    )
}

/// A small image under a name of its own for `test`.
fn image(test: &str) -> std::path::PathBuf {
    let mut pe = Pe::new();
    pe.export("Dispatch", 0x1100);
    // push ebp; mov ebp, esp; pop ebp; ret
    pe.code(0x1100, &[0x55, 0x8b, 0xec, 0x5d, 0xc3]);
    let path = std::env::temp_dir().join(format!(
        "bpl-cli-arguments-{}-{test}.exe",
        std::process::id()
    ));
    std::fs::write(&path, pe.build()).unwrap();
    path
}

#[test]
fn a_negative_looking_argument_keeps_the_answer_of_every_existing_command() {
    let path = image("existing");
    let unrecognized = |usage: &str, rest: &str| {
        format!("usage: bpl-xref {usage}\nbpl-xref: error: unrecognized arguments: {rest}\n")
    };
    // Error 2 is a missing file on both Linux and Windows, each with its own text.
    let not_found = std::io::Error::from_raw_os_error(2);
    let missing = |value: &str| format!("bpl-xref: {value}: {not_found}\n");
    let flags_pair = "usage: bpl-xref flags [-h] file [start end]\n\
                      bpl-xref: error: flags needs both START and END, or neither\n";
    let flags_hex = "bpl-xref: error: flags: START and END must be hex addresses\n";
    let mut checked = 0;
    for value in ["-40", "-0"] {
        let mut expected: Vec<(Vec<&str>, i32, String)> = Vec::new();
        let strings = "strings [-h] file";
        expected.extend([
            (vec!["strings", value], 1, missing(value)),
            (
                vec!["strings", "{file}", value],
                2,
                unrecognized(strings, value),
            ),
            (
                vec!["strings", value, "{file}"],
                2,
                unrecognized(strings, "{file}"),
            ),
            (
                vec!["strings", "{file}", "x", value],
                2,
                unrecognized(strings, &format!("x {value}")),
            ),
            (
                vec!["strings", "{file}", value, "x"],
                2,
                unrecognized(strings, &format!("{value} x")),
            ),
            (vec!["flags", value], 1, missing(value)),
            (vec!["flags", "{file}", value], 2, flags_pair.to_owned()),
            (vec!["flags", value, "{file}"], 2, flags_pair.to_owned()),
            (
                vec!["flags", "{file}", "401000", value],
                2,
                flags_hex.to_owned(),
            ),
            (
                vec!["flags", "{file}", value, "401000"],
                2,
                flags_hex.to_owned(),
            ),
        ]);
        // These reject the argument wherever it stands.
        for (command, usage, other) in [
            ("str", "str [-h] file string [string ...]", "Dispatch"),
            (
                "dfm",
                "dfm [-h] [--all] [--events] [--json] [--no-geometry] file [form ...]",
                "Form1",
            ),
            ("vmt", "vmt [-h] [--names] file [class ...]", "TObject"),
            ("enum", "enum [-h] file type [type ...]", "TAlign"),
        ] {
            let stderr = unrecognized(usage, value);
            for args in [
                vec![command, value],
                vec![command, "{file}", value],
                vec![command, value, "{file}"],
                vec![command, "{file}", other, value],
                vec![command, "{file}", value, other],
            ] {
                expected.push((args, 2, stderr.clone()));
            }
        }
        for (args, status, stderr) in expected {
            assert_eq!(
                run(&path, &args),
                (status, String::new(), stderr),
                "{args:?}"
            );
            checked += 1;
        }
    }
    std::fs::remove_file(path).unwrap();
    assert_eq!(checked, 60);
}

#[test]
fn case_alone_reads_them_as_addresses() {
    let path = image("case");
    assert_eq!(
        run(&path, &["case", "{file}", "-0"]),
        (0, "-0: no jump at 0x00000000\n".to_owned(), String::new())
    );
    assert_eq!(
        run(&path, &["case", "{file}", "-40"]),
        (
            2,
            String::new(),
            "usage: bpl-xref case [-h] [--without NAME] file addr [addr ...]\n\
             bpl-xref: error: argument addr: invalid hex address: '-40'\n"
                .to_owned()
        )
    );
    std::fs::remove_file(path).unwrap();
}
