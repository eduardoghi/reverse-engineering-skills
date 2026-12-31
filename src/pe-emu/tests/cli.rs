//! The program itself, from its command line.

mod support;

use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Output, Stdio};

use support::*;

fn file(name: &str, data: &[u8]) -> PathBuf {
    let path = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::write(&path, data).expect("the folder of the tests can be written");
    path
}

fn program() -> Command {
    Command::new(env!("CARGO_BIN_EXE_pe-emu"))
}

fn finish(command: &mut Command) -> (i32, String, String) {
    finish_into(command, Stdio::piped())
}

fn finish_into(command: &mut Command, to: impl Into<Stdio>) -> (i32, String, String) {
    let Output {
        status,
        stdout,
        stderr,
    } = command
        .stdin(Stdio::null())
        .stdout(to)
        .output()
        .expect("the program starts");
    let text = |raw| String::from_utf8(raw).expect("UTF-8");
    (status.code().expect("a status"), text(stdout), text(stderr))
}

fn call(path: &PathBuf, args: &str) -> (i32, String, String) {
    finish(
        program()
            .arg("call")
            .arg(path)
            .args(args.split_whitespace()),
    )
}

const ADD: &str = "8b442404 d94010 d80500204000 d95810 c3"; // object->f10 += [0x402000]

#[test]
fn a_call_prints_the_result_and_the_changes() {
    let path = file(
        "changes.exe",
        &pe(&[
            ADD,
            "8b01 c3",
            "d9442404 dc442408 c3",
            "8b442404 8b542408 c3",
        ])
        .build(),
    );
    let set = "--alloc obj=0x20 --set obj+0x10=f32,1.5,1";
    assert_eq!(call(&path, &format!("0x401000 {set}")).0, 2);
    let set = "--alloc obj=0x20 --set obj+0x10=f32=1.5,1 --set 0x402000=f32=0.5 --arg ptr=obj";
    let (status, out, err) = call(&path, &format!("0x401000 {set} --reads"));
    assert_eq!((status, err.as_str()), (0, ""));
    let mut lines = out.lines();
    has(lines.next().unwrap(), "returned 0x");
    assert_eq!(
        lines.collect::<Vec<_>>(),
        [
            "  obj+0x10  0x3fc00000 -> 0x40000000 (1.5 -> 2.0)",
            "  read obj+0x10:4"
        ]
    );

    let (_, out, _) = call(
        &path,
        "0x401040 --alloc a=8 --alloc b=8 --set a=ptr=b+4 --this a",
    );
    has(&out, "returned 0x10201014\n");
    let (_, out, _) = call(&path, "0x401080 --arg f32=0.5 --arg f64=-0x2 --ret f64");
    assert_eq!(out, "returned -1.5\n");
    let two = file("reads.exe", &pe(&["8b4108 0301 034104 c3"]).build());
    let (_, out, _) = call(&two, "0x401000 --alloc a=16 --this a --reads");
    assert_eq!(out, "returned 0x0\n  read a:4 a+0x4:4 a+0x8:4\n");
    for args in ["--arg i64=-2", "--arg i32=-2 --arg u32=0xFFFFFFFF"] {
        for (ret, text) in [
            ("i64", "0xfffffffffffffffe (-2)"),
            ("u64", "0xfffffffffffffffe"),
            ("int", "0xfffffffe"),
            ("i16", "0xfffe (-2)"),
            ("bool", "0xfe"),
        ] {
            let (_, out, _) = call(&path, &format!("0x4010C0 {args} --ret {ret}"));
            assert_eq!(out, format!("returned {text}\n"));
        }
    }
    let wide = file("wide.exe", &pe(&["4889c8 c3"]).x64().build());
    for (arg, text) in [
        ("i32=-2", "0xfffffffffffffffe"),
        ("u32=0xFFFFFFFE", "0xfffffffe"),
        ("u64=0xFFFFFFFFFFFFFFFE", "0xfffffffffffffffe"),
    ] {
        let (_, out, _) = call(&wide, &format!("0x140001000 --arg {arg}"));
        assert_eq!(out, format!("returned {text}\n"));
    }
    let (status, _, err) = call(&wide, "0x140001000 --arg i32=5000000000");
    assert_eq!(status, 2);
    has(&err, "5000000000 doesn't fit in i32");
}

#[test]
fn integers_and_long_lists_have_their_own_format() {
    // rep stosd over 0x30 dwords, after a write of a pointer
    let path = file(
        "stos.exe",
        &pe(&["57 bf10204000 893d00204000 b930000000 b8ffffffff f3ab 5f c3"]).build(),
    );
    let (status, out, _) = call(&path, "0x401000");
    let lines: Vec<_> = out.lines().collect();
    assert_eq!((status, lines.len()), (0, 42));
    assert_eq!(
        lines[..3],
        [
            "returned 0xffffffff",
            "  0x402000  0x0 -> 0x402010",
            "  0x402010  0x0 -> 0xffffffff"
        ]
    );
    assert_eq!(
        lines[41],
        "  and more, only the first 40 changes are listed"
    );
}

#[test]
fn a_fault_is_a_result_and_not_an_error() {
    let path = file("fault.exe", &pe(&["8b4110 c3", "ebfe"]).build());
    let (status, out, err) = call(&path, "0x401000 --this 0x10");
    assert_eq!((status, err.as_str()), (1, ""));
    let text = "fault read of 4 bytes at 0x20 in 0x401000, running 0x401000\n  0x401000  mov eax, [ecx + 0x10]\n  ecx = this\n";
    assert_eq!(out, text);
    let (status, out, _) = call(&path, "0x401040 --max-instructions 5000");
    assert_eq!(status, 1);
    has(
        &out,
        "fault no return after 5000 instructions, running 0x401040, at 0x401040, raise --max-instructions",
    );
    let (status, out, _) = call(
        &path,
        "0x401040 --max-seconds 0.1 --max-instructions 0xFFFFFFFFFFFFFFFF",
    );
    assert_eq!(status, 1);
    has(&out, "raise --max-seconds");
}

#[test]
fn stubs_names_and_the_load_address() {
    let mut pe = pe(&["6a01 6a02 e837000000 40 c3", "c20800", "a100204000 c3"]);
    pe.relocations = vec![0x81];
    let path = file("stubs.exe", &pe.data(0, &[0x2A]).build());
    let names = file(
        "names.txt",
        b"0x401000 main\n0x401040 \xFFhelper\nnothing here\n",
    );
    let named = |args: &str| {
        finish(
            program()
                .arg("call")
                .arg(&path)
                .args(args.split(' '))
                .arg("--names")
                .arg(&names),
        )
    };
    let (status, out, err) = named("0x401000 --stub 0x401040=6");
    assert_eq!((status, err.as_str()), (0, ""));
    assert_eq!(
        out,
        "returned 0x7\n  stub 0x401040 \u{FFFD}helper+0x0 ran 1 times\n"
    );
    // It removes two arguments that nobody pushed
    let (status, out, _) = named("0x401040");
    assert_eq!(status, 1);
    has(
        &out,
        "fault 0x401040 \u{FFFD}helper+0x0 left the stack +8 bytes off",
    );
    let (_, out, _) = call(&path, "0x401000 --stub 0x401040");
    assert_eq!(out, "returned 0x1\n  stub 0x401040 ran 1 times\n");
    let imports = support::pe(&["6a01 ff1500244000 6a02 ff1504244000 c3"])
        .imports("KERNEL32.dll", &["Sleep", "GetTickCount"]);
    let imports = file("imports.exe", &imports.build());
    let stubs = "--stub kernel32.dll!Sleep@4 --stub Kernel32.dll!gettickcount@4=0x10";
    let (_, out, _) = call(&imports, &format!("0x401000 {stubs}"));
    let counts =
        "  stub kernel32.dll!Sleep ran 1 times\n  stub kernel32.dll!GetTickCount ran 1 times\n";
    assert_eq!(out, format!("returned 0x10\n{counts}"));
    let (status, out, _) = call(&imports, "0x401000");
    assert_eq!(status, 1);
    has(
        &out,
        "import kernel32.dll!Sleep was called from 0x401008, give it a value with --stub or a handler with emu.on",
    );
    let (_, out, _) = call(&path, "0x10001080 --base 0x10000000");
    assert_eq!(out, "returned 0x2a\n");
}

#[test]
fn a_name_takes_the_place_of_an_address() {
    let mut pe = pe(&[
        "8b442404 8b00 c3",
        "b807000000 c3",
        "e8bbffffff 40 c3",
        "8b4104 c3",
        "ff542404 c3",
    ]);
    let functions = ["load", "operator+", "outer", "method", "through"];
    let functions = functions.iter().zip((TEXT as u32..).step_by(0x40));
    pe.exports = functions.map(|(name, at)| (at, name.to_string())).collect();
    pe.exports.push((TEXT as u32 + 0x40, "operator!".into()));
    pe.exports.push((DATA as u32 + 0x10, "g_rate".into()));
    let path = file("named.exe", &pe.build());
    for (args, text) in [
        ("operator+", "0x7"),
        ("0x401000+0x40", "0x7"),
        ("load+0x40", "0x7"),
        ("load --set g_rate=u32=5 --arg ptr=g_rate", "0x5"),
        ("load --set g_rate+0x4=u32=6 --arg ptr=g_rate+4", "0x6"),
        ("load --set g_rate=ptr=outer --arg ptr=0x402010", "0x401080"),
        ("method --set g_rate+4=u32=9 --this g_rate", "0x9"),
        (
            "load --alloc a=8 --set a+4=u32=1 --set a=u32=2 --arg ptr=a+4",
            "0x1",
        ),
        (
            "outer --stub operator+=2",
            "0x3\n  stub 0x401040 operator++0x0 ran 1 times",
        ),
        (
            "outer --stub operator!=2",
            "0x3\n  stub 0x401040 operator++0x0 ran 1 times",
        ),
        (
            "outer --stub operator++0x0=2",
            "0x3\n  stub 0x401040 operator++0x0 ran 1 times",
        ),
        (
            "through --alloc f=32 --set f=u8=0xC3 --stub f=5 --arg ptr=f",
            "0x5\n  stub f ran 1 times",
        ),
        (
            "through --alloc f=32 --set f+16=u8=0xC3 --stub f+16=6 --arg ptr=f+16",
            "0x6\n  stub f+0x10 ran 1 times",
        ),
    ] {
        let expected = (0, format!("returned {text}\n"), String::new());
        assert_eq!(call(&path, args), expected, "{args}");
    }
    for (args, part) in [
        ("Load", "no address is called Load"),
        ("load+zz", "no address is called load+zz"),
        ("operator-+4", "no address is called operator-,"),
        ("load --alloc a=8 --arg ptr=a+zz", "zz is not an integer"),
        ("outer --alloc a=8 --stub a+zz", "zz is not an integer"),
        ("outer --alloc a=8 --stub b", "no address is called b,"),
        (
            "outer --alloc operator!=8",
            "operator! is already a name of the file, give another one to the block",
        ),
    ] {
        let (status, _, err) = call(&path, args);
        assert_eq!(status, 2, "{args}");
        has(&err, part);
    }
}

#[test]
fn a_file_of_names_can_have_other_encodings() {
    let path = file("encodings.exe", &pe(&["8b01 c3"]).build());
    let text = "0x401000 m\u{E3}e\n";
    let wide = |order: fn(u16) -> [u8; 2]| -> Vec<u8> {
        let units = "\u{FEFF}".encode_utf16().chain(text.encode_utf16());
        units.flat_map(order).collect()
    };
    let named = |name: &str, data: &[u8]| {
        let names = file(name, data);
        let mut program = program();
        finish(
            program
                .args(["call".as_ref(), path.as_os_str(), "0x401000".as_ref()])
                .arg("--names")
                .arg(&names),
        )
    };
    for (name, data) in [
        ("plain.txt", text.into()),
        ("marked.txt", format!("\u{FEFF}{text}").into_bytes()),
        ("little.txt", wide(u16::to_le_bytes)),
        ("big.txt", wide(u16::to_be_bytes)),
    ] {
        let (status, out, err) = named(name, &data);
        assert_eq!((status, err.as_str()), (1, ""), "{name}");
        has(&out, " in 0x401000 m\u{E3}e+0x0, running");
    }
    // A file without any name in it is a mistake, unless it is empty
    let (status, _, err) = named("none.txt", b"total 0x401000\n");
    assert_eq!(status, 2);
    has(
        &err,
        "none.txt has an address and a name, as in 0x401230 total",
    );
    assert_eq!(named("empty.txt", b" \n").0, 1);
}

#[test]
fn the_control_word_is_an_option() {
    let path = file("fpcw.exe", &pe(&["d9e8 db442404 def9 c3"]).build());
    let (_, out, _) = call(&path, "0x401000 --arg i32=3 --ret f64");
    assert_eq!(out, "returned 0.3333333333333333\n");
    let (_, out, _) = call(&path, "0x401000 --arg i32=3 --ret f64 --fpcw 0x7F");
    assert_eq!(out, "returned 0.3333333432674408\n");
}

#[test]
fn a_wrong_command_line_says_what_is_wrong() {
    let path = file("wrong.exe", &pe(&["c3"]).build());
    for (args, part) in [
        ("", "the address of the function is missing"),
        (
            "zz",
            "no address is called zz, which has to be a number, an export",
        ),
        ("0x401000 5", "unexpected argument \"5\""),
        ("0x401000 --nothing", "invalid option '--nothing'"),
        ("0x401000 --arg", "missing argument for option '--arg'"),
        ("0x401000 --arg i32", "--arg i32 is not TYPE=VALUE"),
        (
            "0x401000 --arg byte=1",
            "there is no type of argument called byte",
        ),
        ("0x401000 --arg u64=-1", "-1 doesn't fit in u64"),
        (
            "0x401000 --arg i64=0x8000000000000000",
            "doesn't fit in i64",
        ),
        ("0x401000 --arg u32=0x100000000", "doesn't fit in u32"),
        ("0x401000 --arg i32=0x80000000", "doesn't fit in i32"),
        ("0x401000 --arg ptr=0x100000000", "doesn't fit in 32 bits"),
        (
            "0x401000 --arg ptr=nothing",
            "no address is called nothing, which has to be a number",
        ),
        ("0x401000 --alloc a", "--alloc a is not NAME=SIZE"),
        ("0x401000 --alloc a=0xFFFFFFFFFFFFFFFF", "raise --heap"),
        (
            "0x401000 --set a=u8",
            "--set u8 is not PLACE=TYPE=VALUE,VALUE...",
        ),
        ("0x401000 --set 0x402000=u8=256", "256 doesn't fit in u8"),
        ("0x401000 --set 0x1=u8=1", "are not all mapped"),
        ("0x401000 --ret void", "there is no result called void"),
        (
            "0x401000 --conv pascal",
            "there is no convention called pascal",
        ),
        ("0x401000 --fpcw 0x10000", "too large for --fpcw"),
        ("0x401000 --base 0x401", "no program is loaded at 0x401"),
        ("0x401000 --max-seconds -1", "-1 is not a number of seconds"),
        ("0x401000 --max-memory 0", "raise --max-memory"),
        (
            "0x401000 --heap 0xFFFFFFFF",
            "doesn't fit next to the image",
        ),
        ("0x401000 --names nothing.txt", "nothing.txt"),
    ] {
        let (status, out, err) = call(&path, args);
        assert_eq!((status, out.as_str()), (2, ""), "{args}, {err}");
        assert!(
            err.starts_with("pe-emu: ") && err.lines().count() == 1,
            "{err}"
        );
        has(&err, part);
    }
    for (args, part) in [
        (&[][..], "a command is missing"),
        (&["start"], "there is no command called start"),
        (&["run", "a", "b"], "run is a command of the launcher"),
        (&["call"], "the file is missing"),
        (&["serve", "a", "0x1"], "unexpected argument"),
        (&["serve", "a", "--this", "1"], "invalid option '--this'"),
        (&["call", "no such file", "1"], "no such file"),
    ] {
        let (status, out, err) = finish(program().args(args));
        assert_eq!((status, out.as_str()), (2, ""), "{args:?}");
        has(&err, part);
    }
    let text = file("text.exe", b"not a program");
    has(&call(&text, "1").2, "MZ signature is missing");
    for args in [&["--help"][..], &["call", "-h"]] {
        let (status, out, _) = finish(program().args(args));
        assert_eq!(status, 0);
        has(&out, "pe-emu serve FILE [options]");
    }
}

#[test]
fn a_session_runs_over_pipes() {
    let path = file("serve.exe", &pe(&["b807000000 c3"]).build());
    let mut child = program()
        .arg("serve")
        .arg(&path)
        .args(["--max-instructions", "1"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let requests = b"{\"op\":\"call\",\"addr\":4198400}\n{\"op\":\"call\",\"addr\":4198400,\"instructions\":2}\n";
    child.stdin.take().unwrap().write_all(requests).unwrap();
    let output = child.wait_with_output().unwrap();
    assert_eq!(output.status.code(), Some(0));
    let text = String::from_utf8(output.stdout).unwrap();
    let lines: Vec<_> = text.lines().collect();
    has(lines[0], "\"protocol\":1");
    has(lines[1], "no return after 0 instructions");
    assert_eq!(lines[2], r#"{"instructions":2,"value":7}"#);

    let (status, out, err) = finish(program().args(["serve", "no such file"]));
    assert_eq!((status, err.as_str()), (2, ""));
    has(&out, "{\"error\":\"");
}

#[test]
fn a_reader_that_stops_early_has_its_own_status() {
    // One function returns and the other faults
    let path = file("closed.exe", &pe(&["c3", "a100000000 c3"]).build());
    let path = path.to_str().expect("a path in UTF-8");
    for args in [
        &["call", path, "0x401000"][..],
        &["call", path, "0x401040"],
        &["serve", path],
        &["--help"],
    ] {
        let (reader, writer) = std::io::pipe().unwrap();
        drop(reader);
        let (status, _, err) = finish_into(program().args(args), writer);
        assert_eq!((status, err.as_str()), (141, ""), "{args:?}");
    }
}

#[test]
#[cfg(unix)]
fn an_output_that_cannot_be_written_is_an_error() {
    // One function returns and the other faults
    let path = file("refused.exe", &pe(&["c3", "a100000000 c3"]).build());
    let path = path.to_str().expect("a path in UTF-8");
    let mut refused = vec![("/dev/null", "Bad file descriptor")];
    if cfg!(target_os = "linux") {
        refused.push(("/dev/full", "No space left on device"));
    }
    for args in [
        &["--help"][..],
        &["call", "-h"],
        &["call", path, "0x401000"],
        &["call", path, "0x401040"],
        &["serve", path],
        &["serve", "no such file"],
    ] {
        for (to, message) in &refused {
            // The first is open only for reading, and the other is full
            let to = std::fs::File::options()
                .read(true)
                .write(*to == "/dev/full")
                .open(to)
                .unwrap();
            let (status, _, err) = finish_into(program().args(args), to);
            assert_eq!(status, 2, "{args:?}");
            has(&err, &format!("pe-emu: {message}"));
        }
    }
}

/// Who closes the output doesn't want it.
#[test]
#[cfg(unix)]
fn a_closed_output_is_not_an_error() {
    let path = file("unwanted.exe", &pe(&["c3"]).build());
    for args in ["--help", "call \"$1\" 0x401000", "serve \"$1\""] {
        let mut shell = Command::new("sh");
        shell.args(["-c", &format!("exec \"$0\" {args} >&-")]);
        shell.arg(env!("CARGO_BIN_EXE_pe-emu")).arg(&path);
        assert_eq!(finish(&mut shell), (0, "".into(), "".into()), "{args}");
    }
}
