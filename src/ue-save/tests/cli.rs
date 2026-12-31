//! What the Python tests of the tool don't reach.
#![allow(clippy::unwrap_used)]

mod common;

use std::fs::{self, File};
use std::io::{Read, Seek, SeekFrom, Write};
use std::process::Stdio;

use common::*;

#[test]
fn command_line() {
    let folder = Folder::new();
    let path = folder.write("a.sav", &save(None, &[int("Score", 42)]));
    let path = path.to_str().unwrap();
    for (args, code, message) in [
        (&["--help"][..], 0, ""),
        (&["--version"], 0, ""),
        (&["props", "-h"], 0, ""),
        (&["props", path, path, "--help"], 2, "unexpected argument"),
        (&["--help", "--nope"], 0, ""),
        (&["--nope", "--help"], 2, "unknown option --nope"),
        (&["props", path, "--depth=2"], 0, ""),
        (&["props", "--depth", "-1", "--", path], 0, ""),
        (&[], 2, "no command given"),
        (&["list", path], 2, "unknown command list"),
        (&["\x1b[2J"], 2, "unknown command \\u001b[2J\n"),
        (&["props"], 2, "props needs a file"),
        (&["props", path, "--depth"], 2, "--depth"),
        (&["props", path, "--depth", "x\n"], 2, "--depth x\\n isn't"),
        (&["props", path, "--dep", "1"], 2, "unknown option --dep"),
        (&["props", path, "-d"], 2, "unknown option -d"),
        (&["unpack", path], 2, "unpack needs a file and an output"),
        (&["unpack", path, "--depth", "1"], 2, "unknown option"),
        (&["props", "no\n.sav"], 1, "ue-save: no\\n.sav: "),
        (&["props", "-"], 1, "ue-save: -: "),
    ] {
        let (found, out, err) = run(command().args(args));
        assert_eq!(found, code, "{args:?}");
        assert_eq!(code == 0, !out.is_empty(), "{args:?}");
        assert!(
            code != 0 && err.contains(message) || err.is_empty(),
            "{err}"
        );
    }
}

#[test]
fn unpack_writes_anywhere_but_over_the_save() {
    let folder = Folder::new();
    let whole = save(None, &[int("Score", 42)]);
    let data = chunks(&whole, 64);
    let path = folder.write("a.sav", &data);
    let unpack = |out: &str| run(command().arg("unpack").args([&path, &folder.path(out)]));

    fs::hard_link(&path, folder.path("link")).unwrap();
    for name in ["a.sav", "link"] {
        let (code, _, err) = unpack(name);
        assert!(code == 1 && err.contains("can't write the output"), "{err}");
        assert_eq!(fs::read(&path).unwrap(), data);
    }

    if cfg!(windows) {
        let nul = run(command().arg("unpack").arg(&path).arg("NUL"));
        assert_eq!(nul.0, 0, "{}", nul.2);
    }

    let (code, _, err) = unpack("none/out");
    assert!(code == 1 && err.contains("can't write the output"), "{err}");

    let (code, out, err) = unpack("new");
    assert!(code == 0 && out.is_empty(), "{err}");
    assert!(err.starts_with(&format!("ue-save: {} bytes of GVAS", whole.len())));
    assert_eq!(fs::read(folder.path("new")).unwrap(), whole);

    // What was there stays when it can't be written.
    let mut old = fs::metadata(folder.path("new")).unwrap().permissions();
    old.set_readonly(true);
    fs::set_permissions(folder.path("new"), old.clone()).unwrap();
    if File::options()
        .write(true)
        .open(folder.path("new"))
        .is_err()
    {
        assert_eq!(unpack("new").0, 1);
    }
    #[allow(clippy::permissions_set_readonly_false)]
    old.set_readonly(false);
    fs::set_permissions(folder.path("new"), old).unwrap();
    assert_eq!(folder.names(), ["a.sav", "link", "new"]);
}

/// Over 16 MiB the data is decompressed again as it is read, with looks ahead that cross blocks.
#[test]
fn a_large_save_reads_the_same_from_chunks() {
    let mut items = 100_000i32.to_le_bytes().to_vec();
    for item in 0..100_000 {
        items.extend(int("Id", item));
        let name = fstring(&format!("item {item}"));
        items.extend(property("Name", "StrProperty", &[], &name));
        items.extend(property("Data", "ObjectProperty", &[], &[0xAB; 100]));
        items.extend(fstring("None"));
    }
    let kind = fstring("StructProperty");
    let whole = save(None, &[property("Items", "ArrayProperty", &kind, &items)]);
    assert!(whole.len() > 20 << 20);
    let folder = Folder::new();
    let plain = folder.write("plain.sav", &whole);
    let packed = folder.write("packed.sav", &chunks(&whole, 100_003));
    for depth in ["0", "1"] {
        let plain = props(&plain, depth);
        assert!(plain.0 == 0 && plain == props(&packed, depth));
    }
    let out = folder.path("out");
    assert_eq!(run(command().arg("unpack").args([&packed, &out])).0, 0);
    assert!(fs::read(&out).unwrap() == whole);
}

/// The listing waits for its reader, which changes a block that was checked and not read yet.
#[test]
fn a_block_that_changes_is_an_error() {
    let text = fstring(&"x".repeat(200));
    let folder = Folder::new();
    let whole = save(
        None,
        &vec![property("P", "StrProperty", &[], &text); 90_000],
    );
    let data = chunks(&whole, 128 << 10);
    let path = folder.write("a.sav", &data);
    let mut child = command()
        .arg("props")
        .arg(&path)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let stdout = child.stdout.as_mut().unwrap();
    stdout.read_exact(&mut [0]).unwrap();
    // The checksum of the last block.
    let mut file = File::options().write(true).open(&path).unwrap();
    file.seek(SeekFrom::End(-1)).unwrap();
    file.write_all(&[data.last().unwrap() ^ 1]).unwrap();
    let output = child.wait_with_output().unwrap();
    let err = String::from_utf8(output.stderr).unwrap();
    assert!(
        output.status.code() == Some(1) && err.contains("the file changed while it was read"),
        "{err}"
    );
}

#[test]
fn nesting_has_a_limit() {
    let mut types = fstring("Kind");
    types.extend([0; 16]);
    let nested = |levels| {
        let mut value = fstring("None");
        for _ in 0..levels {
            value = property("S", "StructProperty", &types, &value);
            value.extend(fstring("None"));
        }
        // save() writes the last None.
        value.truncate(value.len() - fstring("None").len());
        save(None, &[value])
    };
    let folder = Folder::new();
    let (code, out, _) = props(&folder.write("ok.sav", &nested(512)), "1000");
    assert_eq!((code, out.lines().count()), (0, 513));
    let (code, _, err) = props(&folder.write("deep.sav", &nested(513)), "1000");
    assert!(code == 1 && err.contains("nested too deep"), "{err}");
}

#[test]
fn a_long_text_or_name_is_not_read() {
    let folder = Folder::new();
    let text = fstring(&"a".repeat(16 << 20));
    let list = [
        &5i32.to_le_bytes()[..],
        &fstring(&"\x01".repeat(1 << 20)).repeat(5),
    ]
    .concat();
    let whole = save(
        None,
        &[
            property("Text", "StrProperty", &[], &text),
            property("List", "ArrayProperty", &fstring("StrProperty"), &list),
            int("Score", 42),
        ],
    );
    let (code, out, err) = props(&folder.write("text.sav", &whole), "0");
    let message = ": the listing is incomplete, with 2 of its values unreadable\n";
    assert!(code == 1 && err.ends_with(message), "{err}");
    assert!(out.contains("(unreadable: the text at"));
    assert!(out.contains("(unreadable: the texts take more than 16777216 bytes)"));
    assert!(out.ends_with("Score\tIntProperty\t4 bytes\t42\n") && out.len() < 1000);

    let whole = save(None, &[int(&"n".repeat(64 << 10), 1)]);
    let (code, _, err) = props(&folder.write("name.sav", &whole), "0");
    assert!(
        code == 1 && err.contains("past the limit of 65536"),
        "{err}"
    );
}

#[test]
fn compressed_blocks_have_limits() {
    let folder = Folder::new();
    let rows = vec![(Vec::new(), 1); (1 << 20) + 1];
    let (code, _, err) = props(&folder.write("rows.sav", &chunk(&rows, 1)), "0");
    assert!(
        code == 1 && err.contains("more than 1048576 compressed blocks"),
        "{err}"
    );

    // Blocks and tables that don't add up. The first number is the block size.
    let zlib = |size| (chunks(&vec![0; size], size).split_off(48), size as u64);
    let short = (zlib(8).0, 9);
    let (big, wrong) = (zlib(200), save(None, &[]).split_off(1));
    let mut long = chunk(&[zlib(60), zlib(60)], 60);
    long[24] = 100;
    for (data, message) in [
        (
            chunk(&[big], 199),
            "block of 200 bytes at 32 is outside 1 to 199",
        ),
        (long, "doesn't add up to its totals"),
        (
            chunk(&[short], 9),
            "doesn't hold the 9 bytes the table gives",
        ),
        (
            chunks(&wrong, 64),
            "the decompressed data doesn't start with GVAS",
        ),
    ] {
        let path = folder.write("bad.sav", &data);
        let (code, _, err) = run(command().arg("unpack").arg(path).arg(folder.path("out")));
        assert!(code == 1 && err.contains(message), "{err}");
    }

    // A block of 128 MiB and a byte in the file, which has a hole in its place.
    let size = (128u64 << 20) + 1;
    let mut data = chunk(&[(Vec::new(), 1)], 1);
    data[16..24].copy_from_slice(&size.to_le_bytes());
    data[32..40].copy_from_slice(&size.to_le_bytes());
    let path = folder.write("packed.sav", &data);
    let file = File::options().write(true).open(&path).unwrap();
    file.set_len(data.len() as u64 + size).unwrap();
    let (code, _, err) = props(&path, "0");
    assert!(
        code == 1 && err.contains("past the limit of 134217728"),
        "{err}"
    );
}

#[test]
fn bytes_after_a_value_are_counted() {
    let texts = [&1i32.to_le_bytes()[..], &fstring("a"), b"xyz"].concat();
    let whole = save(
        None,
        &[
            property("Long", "IntProperty", &[], &[1, 0, 0, 0, 9, 9]),
            property("Texts", "ArrayProperty", &fstring("NameProperty"), &texts),
            property("Other", "ObjectProperty", &[], &[7; 5]),
        ],
    );
    let folder = Folder::new();
    let (code, out, _) = props(&folder.write("a.sav", &whole), "0");
    assert_eq!(code, 0);
    assert_eq!(
        out.split_once('\n').unwrap().1,
        "Long\tIntProperty\t6 bytes\t1\n  \
         (2 bytes after the value aren't read)\n\
         Texts\tArrayProperty NameProperty\t13 bytes\t1 items ['a']\n  \
         (3 bytes after the value aren't read)\n\
         Other\tObjectProperty\t5 bytes\n"
    );
}

#[test]
fn an_empty_soft_path_has_no_bytes_to_report() {
    let folder = Folder::new();
    let none = fstring("None");
    let old = [&none[..], &[0; 4]].concat();
    let new = [&none[..], &old].concat();
    let array = [&1i32.to_le_bytes()[..], &old].concat();
    let noted = "(4 bytes after the fields aren't read)";
    for (kind, name, value, note) in [
        ("StructProperty", "SoftObjectPath", &old, ""),
        ("StructProperty", "SoftClassPath", &new, ""),
        ("StructProperty", "PlayerData", &old, noted),
        ("ArrayProperty", "StringAssetReference", &array, ""),
        ("ArrayProperty", "PlayerData", &array, noted),
    ] {
        let types = [fstring(name), vec![0; 16]].concat();
        let mut value = value.clone();
        let mut kinds = types.clone();
        if kind == "ArrayProperty" {
            let items = property(
                "Path",
                "StructProperty",
                &types,
                value.split_off(4).as_ref(),
            );
            value.extend(items);
            kinds = fstring("StructProperty");
        }
        let whole = save(None, &[property("Path", kind, &kinds, &value)]);
        let (code, out, _) = props(&folder.write("a.sav", &whole), "1");
        assert!(code == 0 && out.contains(note), "{name}: {out}");
        assert_eq!(out.contains("aren't read"), !note.is_empty(), "{out}");
    }
}

#[test]
fn what_a_listing_shows() {
    let folder = Folder::new();
    let texts = |count: i32| {
        let texts = fstring("a").repeat(count as usize);
        let value = [&count.to_le_bytes()[..], &texts].concat();
        property("Texts", "ArrayProperty", &fstring("StrProperty"), &value)
    };
    let types = [fstring("Vector"), vec![0; 16]].concat();
    let vectors = property("V", "StructProperty", &types, &[0; 25]);
    let vectors = [&2i32.to_le_bytes()[..], &vectors].concat();
    let vectors = property("V", "ArrayProperty", &fstring("StructProperty"), &vectors);
    // One byte more than there is up to the end of the file.
    let mut long = int("Long", 1);
    let size = fstring("Long").len() + fstring("IntProperty").len();
    long[size] = 4 + 9 + 4 + 1;
    for (properties, code, text) in [
        (vec![], 0, "Game.Save\n\n"),
        (vec![texts(16)], 0, "'a', 'a']\n"),
        (vec![texts(17)], 0, "\t17 items\n"),
        (
            vec![vectors],
            1,
            "(unreadable: 2 items of Vector in 25 bytes)\n",
        ),
        (vec![long], 1, "declares 18 bytes at"),
    ] {
        let (found, out, err) = props(&folder.write("a.sav", &save(None, &properties)), "1");
        assert!(found == code && (out + &err).contains(text), "{text}");
    }
    let mut whole = save(None, &[]);
    let format = 4 + 8 + 10 + fstring("branch").len();
    whole[format] = 2;
    let (code, _, err) = props(&folder.write("a.sav", &whole), "0");
    assert!(
        code == 1 && err.contains("custom version format 2 isn't"),
        "{err}"
    );
}

#[test]
fn stops_in_silence_when_the_reader_does() {
    let folder = Folder::new();
    let path = folder.write("a.sav", &save(None, &vec![int("Score", 42); 20_000]));
    let mut child = command()
        .arg("props")
        .arg(path)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdout.take().unwrap().read_exact(&mut [0]).unwrap();
    let output = child.wait_with_output().unwrap();
    assert_eq!(output.status.code(), Some(141));
    assert!(output.stderr.is_empty());
}

#[cfg(target_os = "linux")]
#[test]
fn files_that_are_not_regular() {
    use std::os::unix::ffi::OsStringExt;

    let folder = Folder::new();
    let whole = save(None, &[int("Score", 42)]);
    let path = folder.write("a.sav", &chunks(&whole, 64));
    let full = || File::options().write(true).open("/dev/full").unwrap();

    let mut cat = std::process::Command::new("cat")
        .arg(&path)
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let pipe = cat.stdout.take().unwrap();
    let (code, out, _) = run(command().args(["props", "/dev/stdin"]).stdin(pipe));
    cat.wait().unwrap();
    assert!(code == 0 && out.ends_with("Score\tIntProperty\t4 bytes\t42\n"));

    for (input, message) in [("/dev/zero", "larger than"), ("/", "directory")] {
        let (code, _, err) = run(command().args(["props", input]));
        assert!(code == 1 && err.contains(message), "{err}");
    }

    let (code, _, _) = run(command().arg("unpack").arg(&path).arg("/dev/null"));
    assert_eq!(code, 0);
    let (code, _, err) = run(command().arg("unpack").arg(&path).arg("/dev/full"));
    assert!(code == 1 && err.contains("ue-save: can't write the output: /dev/full: "));

    // A stream that takes nothing gives the usual code, and never a panic.
    let mut child = command()
        .arg("props")
        .arg(&path)
        .stdout(full())
        .spawn()
        .unwrap();
    assert_eq!(child.wait().unwrap().code(), Some(1));
    for (args, code) in [(&["props", "missing"][..], 1), (&["nope"], 2)] {
        let mut child = command().args(args).stderr(full()).spawn().unwrap();
        assert_eq!(child.wait().unwrap().code(), Some(code));
    }

    let name = std::ffi::OsString::from_vec(b"caf\xe9.sav".to_vec());
    let (code, _, err) = run(command().arg("props").arg(name));
    assert!(
        code == 1 && err.starts_with("ue-save: caf\\udce9.sav: "),
        "{err}"
    );
}

/// What a new file would change, such as its other names and its permissions, stays.
#[cfg(unix)]
#[test]
fn unpack_writes_in_the_file_that_is_there() {
    use std::os::unix::fs::{PermissionsExt, symlink};

    let folder = Folder::new();
    let whole = save(None, &[int("Score", 42)]);
    let path = folder.write("a.sav", &whole);
    let out = folder.write("out", &vec![0; 2 * whole.len()]);
    fs::set_permissions(&out, fs::Permissions::from_mode(0o604)).unwrap();
    fs::hard_link(&out, folder.path("other")).unwrap();
    symlink("later", folder.path("link")).unwrap();
    // The folder takes no new files, which the output doesn't need.
    for (name, read, folder_mode) in [("out", "other", 0o500), ("link", "later", 0o700)] {
        fs::set_permissions(folder.path(""), fs::Permissions::from_mode(folder_mode)).unwrap();
        let (code, _, err) = run(command().arg("unpack").args([&path, &folder.path(name)]));
        fs::set_permissions(folder.path(""), fs::Permissions::from_mode(0o700)).unwrap();
        assert_eq!(code, 0, "{err}");
        assert!(fs::read(folder.path(read)).unwrap() == whole);
    }
    assert_eq!(folder.names(), ["a.sav", "later", "link", "other", "out"]);
    let mode = fs::metadata(&out).unwrap().permissions().mode();
    assert_eq!(mode & 0o777, 0o604);
}

/// The first write past the limit of the shell fails, after the file was made.
#[cfg(unix)]
#[test]
fn an_unfinished_new_output_goes_away() {
    let folder = Folder::new();
    let path = folder.write("a.sav", &save(None, &[int("Score", 42)]));
    let script = "trap '' XFSZ; ulimit -f 0; exec \"$0\" unpack \"$@\"";
    let mut shell = std::process::Command::new("sh");
    let (code, _, err) = run(shell
        .args(["-c", script, env!("CARGO_BIN_EXE_ue-save")])
        .args([&path, &folder.path("out")]));
    assert!(code == 1 && err.contains("can't write the output"), "{err}");
    assert_eq!(folder.names(), ["a.sav"]);
}

/// Streams that take nothing, which are a file only open for reading and, where there is one, `/dev/full`.
fn refusing(folder: &Folder) -> Vec<File> {
    let mut streams = vec![File::open(folder.write("read-only", b"")).unwrap()];
    if cfg!(target_os = "linux") {
        streams.push(File::options().write(true).open("/dev/full").unwrap());
    }
    streams
}

#[test]
fn an_output_that_takes_nothing_is_a_failure() {
    let folder = Folder::new();
    let path = folder.write("a.sav", &save(None, &[int("Score", 42)]));
    let path = path.to_str().unwrap();
    for args in [&["props", path][..], &["--help"], &["--version"]] {
        for stdout in refusing(&folder) {
            let (code, _, err) = run(command().args(args).stdout(stdout));
            assert!(
                code == 1 && err.starts_with("ue-save: can't write the output: "),
                "{args:?} {code} {err}"
            );
        }
    }
}

/// What stderr says can be the only sign that something is missing, so 0 doesn't stay when it refuses a message.
#[test]
fn a_message_that_stderr_refuses_is_a_failure() {
    let folder = Folder::new();
    let mut data = chunks(&save(None, &[int("Score", 42)]), 64);
    data.extend([0; 100]);
    let path = folder.write("a.sav", &data);
    let out = folder.path("out");
    let (code, listing, err) = run(command().arg("props").arg(&path));
    assert!(code == 0 && err.contains("aren't read"), "{err}");
    for stderr in refusing(&folder) {
        let props = stderr.try_clone().unwrap();
        let (code, found, _) = run(command().arg("props").arg(&path).stderr(props));
        assert_eq!((code, &found), (1, &listing));
        let (code, _, _) = run(command().arg("unpack").args([&path, &out]).stderr(stderr));
        assert_eq!(code, 1);
    }
    // A stream that the caller closed isn't one that refuses.
    #[cfg(unix)]
    {
        let mut shell = std::process::Command::new("sh");
        shell.args([
            "-c",
            "exec \"$0\" \"$@\" 2>&-",
            env!("CARGO_BIN_EXE_ue-save"),
        ]);
        let (code, found, _) = run(shell.arg("props").arg(&path));
        assert_eq!((code, found), (0, listing));
    }
}
