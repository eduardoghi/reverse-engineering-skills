//! What the Python tests of the tool don't reach.
#![allow(clippy::indexing_slicing, clippy::unwrap_used)]

use std::fs;
use std::path::PathBuf;
use std::process::Command;

/// An empty folder for one test.
fn folder(test: &str) -> PathBuf {
    let path = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(test);
    let _ = fs::remove_dir_all(&path);
    fs::create_dir_all(&path).unwrap();
    path
}

fn tool(args: &[&str], file: &std::path::Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_hsp-unpack"));
    command.args(args).arg(file);
    command
}

fn run(command: &mut Command) -> (Option<i32>, String, String) {
    let done = command.output().unwrap();
    let [out, err] = [done.stdout, done.stderr].map(|text| String::from_utf8(text).unwrap());
    (done.status.code(), out, err)
}

/// A DPMX with these files.
fn archive(files: &[(&str, &[u8])]) -> Vec<u8> {
    let words = [16 + 32 * files.len(), files.len(), 0];
    let mut data = b"DPMX".to_vec();
    data.extend(words.iter().flat_map(|word| (*word as u32).to_le_bytes()));
    let mut offset = 0;
    for (name, content) in files {
        let mut entry = name.as_bytes().to_vec();
        entry.resize(24, 0);
        entry.extend(
            [offset, content.len()]
                .map(|word| (word as u32).to_le_bytes())
                .as_flattened(),
        );
        data.extend(entry);
        offset += content.len();
    }
    data.extend(files.iter().flat_map(|(_, content)| content.iter()));
    data
}

/// A script of HSP 3.6 with this code, this DS and this EXOPT.
fn script(code: &[u8], data: &[u8], options: &[u8]) -> Vec<u8> {
    let mut header = [0; 28];
    header[0] = u32::from_le_bytes(*b"HSP3");
    header[1] = 0x360;
    let mut end = 112;
    for (field, section) in [(4, code), (6, data), (26, options)] {
        header[field] = end;
        header[field + 1] = section.len() as u32;
        end += section.len() as u32;
    }
    header[3] = end;
    let header = header.map(u32::to_le_bytes);
    [header.as_flattened(), code, data, options].concat()
}

#[test]
fn strings_that_overlap_without_end_are_refused() {
    // One long string and a reference to each of its characters.
    let length = 40_000_u32;
    let token = |at: u32| [&[2, 0xa0], &at.to_le_bytes()[..]].concat();
    let code: Vec<_> = (0..length).flat_map(token).collect();
    let data = [vec![b'a'; length as usize], vec![0]].concat();
    let file = folder("overlap").join("a.ax");
    fs::write(&file, script(&code, &data, &[])).unwrap();
    for command in ["script", "disasm"] {
        let (code, out, err) = run(&mut tool(&[command], &file));
        assert_eq!((code, &*out), (Some(2), ""));
        assert!(err.contains("overlaps other strings"), "{err}");
    }
}

#[test]
fn a_double_at_the_end_of_ds_is_not_text() {
    let file = folder("double").join("a.ax");
    fs::write(&file, script(&[3, 0x20, 0, 0], b"abcdefgh", b"")).unwrap();
    let report = "[Imports]\n\n[Text candidates from DS]\n";
    assert_eq!(run(&mut tool(&["script"], &file)).1, report);
}

#[test]
fn a_variable_after_the_last_one_is_marked() {
    let file = folder("variable").join("a.ax");
    let mut data = script(&[1, 0x20, 0, 0, 1, 0x20, 1, 0], b"", b"");
    data[8] = 1;
    fs::write(&file, data).unwrap();
    let listing = run(&mut tool(&["disasm"], &file)).1;
    let marked = listing
        .lines()
        .map(|line| line.contains("(invalid variable index)"));
    assert_eq!(marked.collect::<Vec<_>>(), [false, false, false, true]);
}

#[test]
fn the_instructions_with_problems_are_counted() {
    let file = folder("problems").join("a.ax");
    for (count, noun) in [(1, "instruction"), (2, "instructions")] {
        // A string past the end of DS in each.
        let code = [2, 0x20, 9, 0].repeat(count);
        fs::write(&file, script(&code, b"a\0", b"")).unwrap();
        let (code, out, err) = run(&mut tool(&["disasm"], &file));
        assert_eq!((code, out.lines().count()), (Some(2), 2 + count));
        let marks = format!("{count} {noun} with operand problems and {count} invalid reference");
        assert!(err.contains(&format!("incomplete, with {marks}")), "{err}");
    }
}

#[test]
fn only_a_jump_that_starts_a_statement_has_a_dynamic_target() {
    let file = folder("dynamic").join("a.ax");
    // `stop`, then `goto` and a number, with the flag of a statement and without it.
    for (flag, expected) in [(0x20, true), (0, false)] {
        let code = [0x0f, 0x20, 0x10, 0, 0x0f, flag, 0, 0, 4, 0, 1, 0];
        fs::write(&file, script(&code, b"", b"")).unwrap();
        let listing = run(&mut tool(&["disasm"], &file)).1;
        assert_eq!(listing.contains("(dynamic target)"), expected, "{listing}");
    }
}

#[test]
fn a_conditional_of_either_size_leads_past_its_displacement() {
    let file = folder("conditional").join("a.ax");
    let name = [0x0f, 0x20, 0x10, 0];
    // The operand of 32 bits, and the one of 16, before the words that a false condition skips.
    let wide = [&[0x0b, 0xa0, 0, 0, 0, 0, 2, 0][..], &name, &name].concat();
    let short = [&[0x0b, 0x20, 0, 0, 2, 0][..], &name, &name].concat();
    for (code, target) in [(wide, "CS+0x0000000c"), (short, "CS+0x0000000a")] {
        fs::write(&file, script(&code, b"", b"")).unwrap();
        let listing = run(&mut tool(&["disasm"], &file)).1;
        let line = listing.lines().nth(2).unwrap();
        assert!(
            line.contains(&format!("skip 2 words -> {target}")),
            "{line}"
        );
    }
}

#[test]
fn strings_of_exopt_can_overlap() {
    // They add up to more than the limit, but nothing prints them.
    let length = 40_000_u16;
    let data = [vec![b'a'; length.into()], vec![0]].concat();
    let mut options = [1_u16, length].map(u16::to_le_bytes).concat();
    options.extend((0..u32::from(length)).flat_map(u32::to_le_bytes));
    options.extend([0; 4]);
    let file = folder("exopt").join("a.ax");
    fs::write(&file, script(b"", &data, &options)).unwrap();
    assert_eq!(run(&mut tool(&["script"], &file)).0, Some(0));
}

#[test]
fn the_input_is_never_the_output() {
    let folder = folder("same");
    let file = folder.join("a.dpm");
    let data = archive(&[("b.dpm", b"content"), ("a.dpm", b"other")]);
    fs::write(&file, &data).unwrap();
    fs::hard_link(&file, folder.join("b.dpm")).unwrap();
    let (code, out, _) = run(tool(&["extract"], &file).arg(&folder));
    assert_eq!((code, &*out), (Some(2), ""));
    assert!(fs::read(&file).unwrap() == data);

    let file = folder.join("c.ax");
    let data = script(b"", b"text\0", b"");
    fs::write(&file, &data).unwrap();
    let (code, out, _) = run(tool(&["script"], &file).arg("--dump").arg(&file));
    assert_eq!((code, &*out), (Some(2), ""));
    assert!(fs::read(&file).unwrap() == data);
}

#[test]
fn an_output_that_exists_is_replaced_and_its_other_names_keep_the_old_content() {
    let folder = folder("over");
    let (file, name, other) = (folder.join("a.dpm"), folder.join("b"), folder.join("other"));
    fs::write(&file, archive(&[("b", b"new")])).unwrap();
    fs::write(&name, b"something longer").unwrap();
    fs::hard_link(&name, &other).unwrap();
    assert_eq!(run(tool(&["extract"], &file).arg(&folder)).0, Some(0));
    assert_eq!(fs::read(&name).unwrap(), b"new");
    assert_eq!(fs::read(&other).unwrap(), b"something longer");
}

#[test]
fn a_script_over_the_limit_does_not_stop_the_extraction() {
    let folder = folder("large");
    let file = folder.join("a.dpm");
    let size = (64 << 20) + 1;
    let mut data = archive(&[("a.ax", b""), ("last", b"end")]);
    data[44..48].copy_from_slice(&(size as u32).to_le_bytes());
    fs::write(&file, &data).unwrap();
    let input = fs::File::options().write(true).open(&file).unwrap();
    input.set_len(80 + size).unwrap();
    let (code, out, err) = run(tool(&["extract"], &file).arg(&folder));
    let note = "a.ax is over the limit for a script and was written as stored, as a.ax.scrambled\n";
    assert!(code == Some(2) && out.ends_with(note), "{out}");
    let message = "a.dpm: the extraction is incomplete, with 1 of 2 files written as stored\n";
    assert!(err.ends_with(message), "{err}");
    let written = fs::metadata(folder.join("a.ax.scrambled")).unwrap();
    assert_eq!(written.len(), size);
    assert_eq!(fs::read(folder.join("last")).unwrap(), b"end");
}

#[test]
fn a_script_that_the_program_may_not_read_keeps_its_bytes() {
    let plain = script(&[], &[], &[]);
    let mut last = 0_u8;
    let hidden = plain.iter().map(|value| {
        let step = value.wrapping_sub(last);
        last = *value;
        step ^ 90
    });
    let hidden: Vec<_> = hidden.collect();
    let folder = folder("unconfirmed");
    let (file, files) = (folder.join("a.dpm"), folder.join("files"));
    fs::write(&file, archive(&[("start.ax", &hidden), ("a.ax", &hidden)])).unwrap();
    let (code, out, err) = run(tool(&["extract"], &file).arg(&files));
    assert_eq!(code, Some(2), "{err}");
    assert!(out.contains("a.ax.unconfirmed has what decoding it gives, which isn't confirmed"));
    assert!(
        err.contains("an official runtime would read start.ax in the archive at 0x0 as stored")
    );
    assert!(err.contains("with 1 of 2 files written as stored"));
    for (name, content) in [
        ("start.ax", &plain),
        ("a.ax.scrambled", &hidden),
        ("a.ax.unconfirmed", &plain),
    ] {
        assert!(fs::read(files.join(name)).unwrap() == *content, "{name}");
    }
    assert_eq!(fs::read_dir(&files).unwrap().count(), 3);
}

#[cfg(unix)]
#[test]
fn a_write_that_fails_names_the_output_and_leaves_the_old_file() {
    let folder = folder("full");
    let file = folder.join("a.dpm");
    fs::write(&file, archive(&[("a", b"new"), ("b", &[7; 8192])])).unwrap();
    let out = folder.join("out");
    fs::create_dir(&out).unwrap();
    fs::write(out.join("a"), "old").unwrap();
    fs::write(out.join("b"), "old").unwrap();
    // No file grows past 512 bytes, or past 1024 where the shell counts in KiB, as when the disk
    // is full.
    let mut command = shell("trap '' XFSZ; ulimit -f 1;");
    let (code, listed, err) = run(command.arg("extract").args([&file, &out]));
    let message = "/b: File too large (os error 27)\n";
    assert_eq!((code, &*listed), (Some(2), ""), "{err}");
    let start = "hsp-unpack: can't write the output: ";
    assert!(err.starts_with(start) && err.ends_with(message), "{err}");
    // The complete files stay.
    assert_eq!(fs::read(out.join("a")).unwrap(), b"new");
    assert_eq!(fs::read(out.join("b")).unwrap(), b"old");
    assert_eq!(fs::read_dir(&out).unwrap().count(), 2);
}

/// A link would send the content outside of DIR, and a pipe would hold the tool until it is read.
#[cfg(any(unix, windows))]
#[test]
fn what_is_in_the_output_and_is_not_a_file_is_refused() {
    let folder = folder("refused");
    let file = folder.join("a.dpm");
    fs::write(&file, archive(&[("first", b"new"), ("b", b"content")])).unwrap();
    let outside = folder.join("outside");
    fs::create_dir(&outside).unwrap();
    for case in ["link", "special"] {
        let out = folder.join(case);
        fs::create_dir(&out).unwrap();
        let path = out.join("b");
        #[cfg(unix)]
        let kind = if case == "link" {
            std::os::unix::fs::symlink(outside.join("target"), &path).unwrap();
            "a symbolic link"
        } else {
            let made = Command::new("mkfifo").arg(&path).status();
            assert!(made.unwrap().success());
            "a pipe"
        };
        #[cfg(windows)]
        let kind = if case == "link" {
            let made = Command::new("cmd")
                .args(["/C", "mklink", "/J"])
                .args([&path, &outside])
                .output();
            assert!(made.unwrap().status.success(), "mklink failed");
            "a link to a folder or a junction"
        } else {
            fs::create_dir(&path).unwrap();
            "a folder"
        };
        let (code, listed, err) = run(tool(&["extract"], &file).arg(&out));
        assert_eq!((code, &*listed), (Some(2), ""), "{err}");
        let message = format!("b: {kind} is there, which extract doesn't write over\n");
        assert!(err.ends_with(&message), "{err}");
        assert_eq!(fs::read(out.join("first")).unwrap(), b"new");
        assert_eq!(fs::read_dir(&out).unwrap().count(), 2);
        assert_eq!(fs::read_dir(&outside).unwrap().count(), 0);
    }
}

/// The tool as a shell starts it after `trap`.
#[cfg(unix)]
fn shell(trap: &str) -> Command {
    // A shell can't undo what was ignored when it started, such as SIGINT for what a script starts
    // with &. Not every system has an env that can.
    let env = ["env", "--default-signal=INT,TERM,HUP"];
    let can = Command::new(env[0])
        .args([env[1], "true"])
        .stderr(std::process::Stdio::null())
        .status();
    let is_clean = can.is_ok_and(|status| status.success());
    let mut words = if is_clean { &env[..] } else { &[] }.to_vec();
    words.extend(["sh", "-c"]);
    let mut command = Command::new(words[0]);
    command
        .args(&words[1..])
        .arg(format!("{trap} exec \"$0\" \"$@\""))
        .arg(env!("CARGO_BIN_EXE_hsp-unpack"));
    command
}

/// The size of the large file, which the signals come in the middle of, which is enough for the tool to
/// be still at it when it is stopped.
#[cfg(target_os = "linux")]
const BIG: u64 = 1 << 26;

/// The code of a run, whether it said that it was interrupted, and the files of its output with their
/// sizes.
#[cfg(target_os = "linux")]
type Left = (Option<i32>, bool, Vec<(String, u64)>);

/// Waits for `done`, or returns how the program ended before that. The limit only keeps a program
/// that is stuck from holding the tests forever.
#[cfg(target_os = "linux")]
fn wait_until(
    child: &mut std::process::Child,
    done: impl Fn() -> bool,
) -> Option<std::process::ExitStatus> {
    let start = std::time::Instant::now();
    while !done() {
        if let Some(status) = child.try_wait().unwrap() {
            return Some(status);
        }
        let late = start.elapsed().as_secs() > 120;
        if late {
            child.kill().unwrap();
            child.wait().unwrap();
        }
        assert!(!late, "the program is stuck");
        std::thread::sleep(std::time::Duration::from_millis(1));
    }
    None
}

#[cfg(target_os = "linux")]
fn send(signal: &str, id: u32) {
    let sent = Command::new("kill")
        .args([signal, &id.to_string()])
        .status();
    assert!(sent.unwrap().success());
}

/// Whether every thread of the program is stopped.
#[cfg(target_os = "linux")]
fn is_stopped(id: u32) -> bool {
    let threads = fs::read_dir(format!("/proc/{id}/task")).unwrap();
    threads.into_iter().all(|thread| {
        let state = fs::read_to_string(thread.unwrap().path().join("stat"));
        state.is_ok_and(|state| {
            let state = state.rsplit(") ").next();
            state.is_some_and(|state| state.starts_with('T'))
        })
    })
}

/// A program that doesn't outlive its test, also when the test fails.
#[cfg(target_os = "linux")]
struct Running(std::process::Child);

#[cfg(target_os = "linux")]
impl Drop for Running {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

/// A pipe that takes nothing more until something reads it.
#[cfg(target_os = "linux")]
fn full_pipe() -> (std::io::PipeReader, std::io::PipeWriter) {
    use std::io::Write;
    use std::os::fd::AsRawFd;
    use std::os::unix::fs::OpenOptionsExt;
    // O_NONBLOCK on the processors that CI has.
    const NONBLOCKING: i32 = 0o4000;
    let (read, write) = std::io::pipe().unwrap();
    // A description of its own, so that the one that the program gets still waits.
    let path = format!("/proc/self/fd/{}", write.as_raw_fd());
    let mut options = fs::OpenOptions::new();
    let mut filler = options
        .write(true)
        .custom_flags(NONBLOCKING)
        .open(path)
        .unwrap();
    for size in [4096, 1] {
        let full = loop {
            if let Err(error) = filler.write(&[b'x'; 4096][..size]) {
                break error;
            }
        };
        assert_eq!(full.kind(), std::io::ErrorKind::WouldBlock);
    }
    (read, write)
}

/// Extracts after `trap` into a folder with files of the user, to which `add` puts more. The
/// program is stopped in the middle of the second file, gets the signals and goes on. With `unread`,
/// its stderr is a pipe that nobody reads.
#[cfg(target_os = "linux")]
// Clippy only lets a test panic.
#[allow(clippy::panic)]
fn signalled(
    test: &str,
    trap: &str,
    signals: &[&str],
    unread: bool,
    add: fn(&std::path::Path) -> Option<Lease>,
) -> Left {
    use std::io::Write;
    use std::os::unix::fs::FileExt;
    let folder = folder(test);
    let file = folder.join("a.dpm");
    // The data of the large file is after that of the others, as zeros that take no disk.
    let data = archive(&[("first", b"text"), ("big", b""), ("last", b"end")]);
    let mut input = fs::File::create(&file).unwrap();
    input.write_all(&data).unwrap();
    let place = [7, BIG as u32].map(u32::to_le_bytes);
    input
        .write_all_at(place.as_flattened(), 16 + 32 + 24)
        .unwrap();
    input.set_len(data.len() as u64 + BIG).unwrap();
    let out = folder.join("out");
    let size = |path: &std::path::Path| fs::metadata(path).map_or(0, |data| data.len());
    for _ in 0..20 {
        let _ = fs::remove_dir_all(&out);
        fs::create_dir(&out).unwrap();
        fs::write(out.join("user.txt"), "mine").unwrap();
        fs::write(out.join("big"), "old").unwrap();
        fs::write(out.join("last"), "old").unwrap();
        let _lease = add(&out);
        let full = unread.then(full_pipe);
        let (reader, stderr) = match full {
            Some((reader, writer)) => (Some(reader), writer.into()),
            None => (None, std::process::Stdio::piped()),
        };
        let mut child = shell(trap)
            .arg("extract")
            .args([&file, &out])
            .stdout(std::process::Stdio::null())
            .stderr(stderr)
            .spawn()
            .unwrap();
        let (first, big) = (out.join("first"), out.join("big"));
        // The file that is being written has a temporary name.
        let written = || {
            let entries = fs::read_dir(&out).unwrap().flatten();
            let parts = entries.filter(|entry| entry.path().extension() == Some("part".as_ref()));
            parts.map(|entry| size(&entry.path())).sum::<u64>()
        };
        if wait_until(&mut child, || first.exists() && written() > 0).is_some() {
            continue;
        }
        let id = child.id();
        send("-STOP", id);
        if wait_until(&mut child, || is_stopped(id)).is_some() {
            continue;
        }
        if size(&big) == BIG || written() > BIG / 2 {
            child.kill().unwrap();
            child.wait().unwrap();
            continue;
        }
        let send_all = || signals.iter().for_each(|signal| send(signal, id));
        send_all();
        send("-CONT", id);
        // When a signal is ignored, the others end the program again after the cleanup, so sending
        // them more than once would end it by one of them.
        let resend = || {
            if trap.is_empty() {
                send_all();
            }
            false
        };
        assert!(wait_until(&mut child, resend).is_some());
        let done = child.wait_with_output().unwrap();
        drop(reader);
        let mut left: Vec<_> = fs::read_dir(&out)
            .unwrap()
            .map(|entry| {
                let entry = entry.unwrap();
                let name = entry.file_name().into_string().unwrap();
                (name, entry.metadata().unwrap().len())
            })
            .collect();
        left.sort();
        assert_eq!(fs::read(out.join("user.txt")).unwrap(), b"mine");
        fs::remove_dir_all(&out).unwrap();
        let said = done.stderr == b"hsp-unpack: interrupted\n";
        return (done.status.code(), said, left);
    }
    panic!("the program always ended before it could be stopped");
}

/// What an extraction leaves when it is interrupted in the middle of the second file, and when it
/// isn't interrupted.
#[cfg(target_os = "linux")]
fn expected(is_interrupted: bool) -> Left {
    let files = if is_interrupted {
        vec![("big", 3), ("first", 4), ("last", 3), ("user.txt", 4)]
    } else {
        vec![("big", BIG), ("first", 4), ("last", 3), ("user.txt", 4)]
    };
    let files = files
        .into_iter()
        .map(|(name, size)| (name.to_owned(), size));
    let code = if is_interrupted { 130 } else { 0 };
    (Some(code), is_interrupted, files.collect())
}

#[cfg(target_os = "linux")]
#[test]
fn an_interruption_that_the_caller_does_not_ignore_leaves_no_cut_file() {
    let cases: [(&str, &[&str]); 12] = [
        ("trap '' HUP;", &["-HUP", "-INT"]),
        ("trap '' HUP;", &["-INT", "-TERM"]),
        ("trap '' HUP;", &["-HUP", "-TERM"]),
        ("trap '' INT;", &["-INT", "-TERM"]),
        ("trap '' INT;", &["-INT", "-HUP"]),
        ("trap '' TERM;", &["-TERM", "-INT"]),
        ("trap '' TERM;", &["-TERM", "-HUP"]),
        ("trap '' INT HUP;", &["-INT", "-HUP", "-TERM"]),
        ("", &["-INT"]),
        ("", &["-TERM"]),
        ("", &["-HUP"]),
        ("", &["-INT", "-TERM", "-HUP"]),
    ];
    let done = cases.map(|(trap, signals)| {
        let left = signalled("cut", trap, signals, false, |_| None);
        (trap, signals, left)
    });
    assert_eq!(
        done,
        cases.map(|(trap, signals)| (trap, signals, expected(true)))
    );
}

#[cfg(target_os = "linux")]
#[test]
fn an_interruption_that_the_caller_ignores_changes_nothing() {
    for signal in ["INT", "TERM", "HUP"] {
        let trap = format!("trap '' {signal};");
        let sent = format!("-{signal}");
        let done = signalled("ignored", &trap, &[&sent], false, |_| None);
        assert_eq!(done, expected(false), "{signal}");
    }
}

/// The one signal has come before the tool says that it was interrupted, and nothing takes that.
#[cfg(target_os = "linux")]
#[test]
fn an_interruption_ends_the_program_even_if_nothing_takes_its_message() {
    let done = signalled("unread", "trap '' HUP;", &["-TERM"], true, |_| None);
    let (code, _, files) = expected(true);
    assert_eq!(done, (code, false, files));
}

/// The signals stay held after a file that the tool has to wait for before it replaces it, here one
/// with a lease that is given up when asked.
#[cfg(target_os = "linux")]
#[test]
fn a_file_after_one_that_was_waited_for_is_not_left_cut() {
    let done = signalled("waited", "trap '' HUP;", &["-TERM"], false, |out| {
        fs::write(out.join("first"), "old").unwrap();
        Some(Lease::new(&out.join("first"), true))
    });
    assert_eq!(done, expected(true));
}

/// A read lease on a file, so that who opens it to write waits until this is dropped. Rust has no
/// safe call that takes one.
#[cfg(target_os = "linux")]
struct Lease(Running);

#[cfg(target_os = "linux")]
impl Lease {
    /// With `gives_up`, the lease ends as soon as someone waits for it.
    fn new(path: &std::path::Path, gives_up: bool) -> Self {
        use std::io::BufRead;
        // The kernel sends SIGIO to the holder when someone waits. It can't give a lease while another
        // program has the file open to write, as a test that starts one can for a moment.
        const HOLD: &str = "
import fcntl, os, signal, sys, time
file = os.open(sys.argv[1], os.O_RDONLY)
give_up = lambda *_: fcntl.fcntl(file, fcntl.F_SETLEASE, fcntl.F_UNLCK)
signal.signal(signal.SIGIO, give_up if sys.argv[2:] == ['give up'] else signal.SIG_IGN)
for attempt in range(1000):
    try:
        fcntl.fcntl(file, fcntl.F_SETLEASE, fcntl.F_RDLCK)
        break
    except BlockingIOError:
        time.sleep(0.01)
else:
    sys.exit('no lease')
print(flush=True)
sys.stdin.read()
";
        let mut holder = Command::new("python3");
        holder.args(["-I", "-B", "-c", HOLD]).arg(path);
        if gives_up {
            holder.arg("give up");
        }
        holder
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped());
        let mut holder = Running(holder.spawn().unwrap());
        let mut line = String::new();
        let out = holder.0.stdout.take().unwrap();
        std::io::BufReader::new(out).read_line(&mut line).unwrap();
        assert_eq!(line, "\n", "no lease on {}", path.display());
        Self(holder)
    }
}

#[cfg(target_os = "linux")]
impl Drop for Lease {
    fn drop(&mut self) {
        // The holder ends at the end of its input, and the lease with it.
        drop(self.0.0.stdin.take());
        let _ = self.0.0.wait();
    }
}

/// The signal comes while the last file, which is empty, is being opened, so no check of the copy
/// comes after it. It doesn't come again, and is found when the signals are released.
#[cfg(target_os = "linux")]
#[test]
fn an_interruption_during_the_last_file_is_not_forgotten() {
    use std::io::Read;
    for (trap, code) in [("", 0), ("trap '' HUP;", 130)] {
        let folder = folder("last-file");
        let file = folder.join("a.dpm");
        fs::write(&file, archive(&[("first", b"data"), ("last", b"")])).unwrap();
        let out = folder.join("out");
        fs::create_dir(&out).unwrap();
        fs::write(out.join("last"), "old").unwrap();
        let lease = Lease::new(&out.join("last"), false);
        let mut command = shell(trap);
        command.arg("extract").args([&file, &out]);
        command
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped());
        let mut child = Running(command.spawn().unwrap());
        let wchan = format!("/proc/{}/wchan", child.0.id());
        let is_waiting = || fs::read_to_string(&wchan).is_ok_and(|at| at.contains("break_lease"));
        assert_eq!(wait_until(&mut child.0, is_waiting), None, "{trap}");
        send("-TERM", child.0.id());
        drop(lease);
        let status = wait_until(&mut child.0, || false).unwrap();
        let (mut printed, mut complained) = (String::new(), String::new());
        let pipe = child.0.stdout.as_mut().unwrap();
        pipe.read_to_string(&mut printed).unwrap();
        let pipe = child.0.stderr.as_mut().unwrap();
        pipe.read_to_string(&mut complained).unwrap();
        assert_eq!(status.code(), Some(code), "{trap} {complained}");
        let is_interrupted = code == 130;
        assert_eq!(printed.is_empty(), is_interrupted, "{trap} {printed}");
        let expected = if is_interrupted {
            "hsp-unpack: interrupted\n"
        } else {
            ""
        };
        assert_eq!(complained, expected, "{trap}");
        assert_eq!(fs::read(out.join("first")).unwrap(), b"data");
        assert_eq!(fs::read(out.join("last")).unwrap(), b"");
    }
}

/// Where the program waits for someone to take what it writes.
#[cfg(target_os = "linux")]
#[derive(Clone, Copy, Debug, PartialEq)]
enum Stuck {
    /// At the summary.
    Stdout,
    /// At the warning after the last file.
    Stderr,
}

/// Runs an extraction after `trap` up to where it waits, sends it SIGTERM once, and checks that the
/// signal ends it when `trap` ignores another one. When nothing is ignored, the signal doesn't end
/// it, and it goes on once something reads.
#[cfg(target_os = "linux")]
fn waiting(trap: &str, stuck: Stuck) {
    use std::io::Read;
    use std::os::unix::process::ExitStatusExt;
    let case = format!("{trap} {stuck:?}");
    let folder = folder("waiting");
    let file = folder.join("a.dpm");
    let files: &[(&str, &[u8])] = match stuck {
        Stuck::Stdout => &[("first", b"data"), ("second", b"data")],
        Stuck::Stderr => &[("a", b"data"), ("a", b"data")],
    };
    fs::write(&file, archive(files)).unwrap();
    let out = folder.join("out");
    fs::create_dir(&out).unwrap();
    fs::write(out.join("user.txt"), "mine").unwrap();
    let mut command = shell(trap);
    command.arg("extract").args([&file, &out]);
    command
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null());
    let (mut reader, write) = full_pipe();
    if stuck == Stuck::Stdout {
        command.stdout(write);
    } else {
        command.stderr(write);
    }
    let mut child = Running(command.spawn().unwrap());
    // It keeps the end of the pipe that writes until it is dropped.
    drop(command);
    let wchan = format!("/proc/{}/wchan", child.0.id());
    let is_waiting = || {
        let at = fs::read_to_string(&wchan).unwrap_or_default();
        at.contains("pipe_write")
    };
    assert_eq!(wait_until(&mut child.0, is_waiting), None, "{case}");
    send("-TERM", child.0.id());
    let is_ignoring = !trap.is_empty();
    // The end that reads stays open, on one side or the other, until the program ends.
    let taken = if is_ignoring {
        None
    } else {
        Some(std::thread::spawn(move || {
            let mut taken = Vec::new();
            reader.read_to_end(&mut taken).map(|_| taken)
        }))
    };
    let status = wait_until(&mut child.0, || false).unwrap();
    let ended = (status.code(), status.signal());
    if let Some(taken) = taken {
        assert_eq!(ended, (Some(0), None), "{case}");
        let taken = String::from_utf8(taken.join().unwrap().unwrap()).unwrap();
        let said = taken.trim_start_matches('x');
        match stuck {
            Stuck::Stdout => assert!(said.starts_with("2 files written to "), "{case} {said}"),
            Stuck::Stderr => assert!(said.contains("1 file got another name"), "{case} {said}"),
        }
    } else {
        assert_eq!(ended, (None, Some(15)), "{case}");
    }
    let mut left: Vec<_> = fs::read_dir(&out)
        .unwrap()
        .map(|entry| entry.unwrap().file_name().into_string().unwrap())
        .collect();
    left.sort();
    let expected: &[&str] = match stuck {
        Stuck::Stdout => &["first", "second", "user.txt"],
        Stuck::Stderr => &["a", "a~2", "user.txt"],
    };
    assert_eq!(left, expected, "{case}");
    assert_eq!(fs::read(out.join("user.txt")).unwrap(), b"mine");
}

#[cfg(target_os = "linux")]
#[test]
fn a_program_that_waits_for_a_reader_is_ended_as_without_a_handler() {
    for trap in ["", "trap '' HUP;", "trap '' INT;"] {
        for stuck in [Stuck::Stdout, Stuck::Stderr] {
            waiting(trap, stuck);
        }
    }
}

#[cfg(unix)]
#[test]
fn a_name_that_is_not_utf8_and_a_pipe_are_read() {
    use std::os::unix::ffi::OsStrExt;
    let folder = folder("names");
    let data = archive(&[("b", b"text")]);
    let odd = folder.join(std::ffi::OsStr::from_bytes(b"caf\xe9\x1b.dpm"));
    fs::write(&odd, &data).unwrap();
    assert_eq!(run(&mut tool(&["list"], &odd)).1, "4\tb\n");
    let input = std::process::Stdio::from(fs::File::open(&odd).unwrap());
    let mut cat = Command::new("cat")
        .stdin(input)
        .stdout(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    let mut piped = tool(&["list"], "/dev/stdin".as_ref());
    assert_eq!(run(piped.stdin(cat.stdout.take().unwrap())).1, "4\tb\n");
    cat.wait().unwrap();

    fs::remove_file(&odd).unwrap();
    let missing = run(&mut tool(&["list"], &odd)).2;
    let message = "caf\\udce9\\u001b.dpm: No such file or directory (os error 2)\n";
    assert!(missing.ends_with(message), "{missing}");
    let directory = run(&mut tool(&["list"], &folder)).2;
    assert!(
        directory.ends_with("names: Is a directory (os error 21)\n"),
        "{directory}"
    );
}

/// Streams that take nothing, which are a file only open for reading and, where there is one,
/// `/dev/full`.
fn refusing(folder: &std::path::Path) -> Vec<fs::File> {
    let read_only = folder.join("read-only");
    fs::write(&read_only, b"").unwrap();
    let mut streams = vec![fs::File::open(read_only).unwrap()];
    if cfg!(target_os = "linux") {
        streams.push(fs::File::options().write(true).open("/dev/full").unwrap());
    }
    streams
}

#[test]
fn an_output_that_takes_nothing_is_a_failure() {
    let folder = folder("no-output");
    let file = folder.join("a.dpm");
    fs::write(&file, archive(&[("b", b"content")])).unwrap();
    let file = file.to_str().unwrap();
    for args in [&["list", file][..], &["--help"], &["--version"]] {
        for stdout in refusing(&folder) {
            let mut command = Command::new(env!("CARGO_BIN_EXE_hsp-unpack"));
            let (code, _, err) = run(command.args(args).stdout(stdout));
            assert!(
                code == Some(2) && err.starts_with("hsp-unpack: can't write the output: "),
                "{args:?} {code:?} {err}"
            );
        }
    }
}

/// A warning can be the only sign that something is off, so 0 doesn't stay when stderr refuses it.
#[test]
fn a_warning_that_stderr_refuses_is_a_failure() {
    let folder = folder("no-warning");
    let file = folder.join("a.dpm");
    let data = [archive(&[("b", b"content")]), b"end".to_vec()].concat();
    fs::write(&file, data).unwrap();
    let (code, list, err) = run(&mut tool(&["list"], &file));
    assert!(
        code == Some(0) && err.contains("in none of its files"),
        "{err}"
    );
    for stderr in refusing(&folder) {
        let listed = stderr.try_clone().unwrap();
        let (code, out, _) = run(tool(&["list"], &file).stderr(listed));
        assert_eq!((code, &out), (Some(2), &list));
        let mut extract = tool(&["extract"], &file);
        let (code, _, _) = run(extract.arg(folder.join("files")).stderr(stderr));
        assert_eq!(code, Some(2));
    }
    // A stream that the caller closed isn't one that refuses.
    #[cfg(unix)]
    {
        let mut shell = Command::new("sh");
        shell.args([
            "-c",
            "exec \"$0\" \"$@\" 2>&-",
            env!("CARGO_BIN_EXE_hsp-unpack"),
        ]);
        let (code, out, _) = run(shell.arg("list").arg(&file));
        assert_eq!((code, out), (Some(0), list));
    }
}

/// Runs a program of Windows, which has to work.
#[cfg(windows)]
fn windows(program: &str, path: &std::path::Path, args: &[&str]) {
    let done = Command::new(program).arg(path).args(args).output().unwrap();
    assert!(done.status.success(), "{program} {args:?} failed: {done:?}");
}

/// The temporary file of a restricted file has what the archive holds for it, so another person must
/// not read what a program that was killed left of it.
#[cfg(windows)]
#[test]
fn what_a_kill_leaves_is_as_closed_as_the_file_that_was_there() {
    use std::io::{Read, Write};
    use win_security::accounts::{self, Account};
    // Large enough for the program to be still at it when it is killed.
    const BIG: u64 = 1 << 28;
    if !accounts::are_allowed() {
        return;
    }
    // The other account can't reach the folder where the tests are built.
    let drive = std::env::var("SystemDrive").unwrap();
    let id = std::process::id();
    // It goes away also when the test fails halfway, and the program, which holds it, before it.
    struct Folder(PathBuf);
    impl Drop for Folder {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    struct Running(std::process::Child);
    impl Drop for Running {
        fn drop(&mut self) {
            let _ = self.0.kill();
            let _ = self.0.wait();
        }
    }
    let folder = PathBuf::from(format!(r"{drive}\hsp-unpack-tests-{id}-killed"));
    fs::create_dir(&folder).unwrap();
    let _removed = Folder(folder.clone());
    let own = Command::new("whoami").output().unwrap().stdout;
    let own = String::from_utf8(own).unwrap().trim().to_owned();
    let (all, mine) = (format!("{own}:(OI)(CI)F"), format!("{own}:F"));
    let everyone = "*S-1-1-0:(OI)(CI)(RX)";
    windows(
        "icacls",
        &folder,
        &["/inheritance:r", "/grant:r", &all, everyone],
    );
    let file = folder.join("a.dpm");
    // The data of the only file is zeros that take no disk.
    let mut data = archive(&[("restricted", b"")]);
    data[16 + 28..16 + 32].copy_from_slice(&(BIG as u32).to_le_bytes());
    let mut input = fs::File::create(&file).unwrap();
    input.write_all(&data).unwrap();
    input.set_len(data.len() as u64 + BIG).unwrap();
    drop(input);
    let out = folder.join("out");
    fs::create_dir(&out).unwrap();
    let (restricted, open) = (out.join("restricted"), out.join("open"));
    fs::write(&open, "open").unwrap();

    let temporary = || {
        let entries = fs::read_dir(&out).unwrap().map(|entry| entry.unwrap());
        let mut paths = entries.map(|entry| entry.path());
        paths.find(|path| path.extension().is_some_and(|kind| kind == "part"))
    };
    let size = |path: &PathBuf| fs::metadata(path).map_or(0, |found| found.len());
    // A program that ends before it is seen at work is started again.
    let left = (0..20).find_map(|_| {
        fs::write(&restricted, "old").unwrap();
        windows(
            "icacls",
            &restricted,
            &["/inheritance:r", "/grant:r", &mine],
        );
        let child = tool(&["extract"], &file).arg(&out).spawn().unwrap();
        let mut child = Running(child);
        while child.0.try_wait().unwrap().is_none() {
            if temporary().is_some_and(|path| size(&path) > 0) {
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(1));
        }
        drop(child);
        temporary()
    });
    let left = left.unwrap();

    let reader = Account::create(&format!("hspt-{id:x}-killed")).unwrap();
    let read = |path: &PathBuf| {
        let read = reader.run(|| {
            let mut text = Vec::new();
            fs::File::open(path).and_then(|file| file.take(4).read_to_end(&mut text))
        });
        read.unwrap().map_err(|error| error.raw_os_error())
    };
    // The account reads what it may in the same folder, and 5 is ERROR_ACCESS_DENIED.
    assert_eq!(read(&open), Ok(4), "the open file");
    assert_eq!(read(&restricted), Err(Some(5)), "the old file");
    assert_eq!(read(&left), Err(Some(5)), "{}", left.display());
    // Only its access list keeps it closed, since whoever ran the program reads it.
    assert!(size(&left) > 0 && fs::File::open(&left).is_ok());
    assert_eq!(fs::read(&restricted).unwrap(), b"old");
}

/// A volume in a virtual disk, which is taken away when this is dropped.
#[cfg(windows)]
struct Volume {
    root: PathBuf,
    disk: PathBuf,
}

#[cfg(windows)]
impl Volume {
    fn new(folder: &std::path::Path, kind: &str) -> Self {
        let disk = folder.join(format!("{kind}.vhdx"));
        // A drive without a disk in it gives another error than one that isn't there.
        let letter = ('D'..='Z').rfind(|letter| {
            let root = format!(r"{letter}:\");
            fs::exists(root).is_ok_and(|exists| !exists)
        });
        let letter = letter.unwrap();
        diskpart(&disk, "create", "maximum=300 type=expandable").unwrap();
        // From here on the disk is detached even if the volume isn't made.
        let volume = Self {
            root: PathBuf::from(format!(r"{letter}:\")),
            disk,
        };
        let steps = format!(
            "attach vdisk\ncreate partition primary\nformat fs={kind} quick\nassign letter={letter}"
        );
        diskpart(&volume.disk, "select", &format!("\n{steps}")).unwrap();
        volume
    }
}

#[cfg(windows)]
impl Drop for Volume {
    fn drop(&mut self) {
        let _ = diskpart(&self.disk, "select", "\ndetach vdisk");
    }
}

/// Runs a command of `diskpart` for a virtual disk, with what follows it.
#[cfg(windows)]
fn diskpart(disk: &std::path::Path, command: &str, rest: &str) -> Result<(), String> {
    let script = disk.with_extension("txt");
    let text = format!("{command} vdisk file=\"{}\" {rest}\n", disk.display());
    fs::write(&script, text).unwrap();
    let done = Command::new("diskpart").arg("/s").arg(&script).output();
    let done = done.unwrap();
    if done.status.success() {
        Ok(())
    } else {
        Err(String::from_utf8_lossy(&done.stdout).into_owned())
    }
}

/// These have no reparse points, no named streams and no renaming over a file that is open, and tell an
/// access list that they don't hold.
#[cfg(windows)]
#[test]
fn fat_and_exfat_get_new_files_and_keep_what_they_hold_of_a_replaced_one() {
    use std::os::windows::fs::{FileTimesExt, MetadataExt};
    use std::time::{Duration, SystemTime};
    // It changes the machine, as the accounts of other tests do.
    if !win_security::accounts::are_allowed() {
        return;
    }
    let folder = folder("volumes");
    let input = folder.join("a.dpm");
    fs::write(&input, archive(&[("b", b"new")])).unwrap();
    for kind in ["fat32", "exfat"] {
        let volume = Volume::new(&folder, kind);
        let out = volume.root.join("out");
        fs::create_dir(&out).unwrap();
        let file = out.join("b");
        let extract = || run(tool(&["extract"], &input).arg(&out));
        assert_eq!(extract().0, Some(0), "{kind}");
        assert_eq!(fs::read(&file).unwrap(), b"new", "{kind}");

        fs::write(&file, "old").unwrap();
        let when = SystemTime::UNIX_EPOCH + Duration::from_secs(1_000_000_000);
        let opened = fs::File::options().write(true).open(&file).unwrap();
        opened
            .set_times(fs::FileTimes::new().set_created(when))
            .unwrap();
        drop(opened);
        windows("attrib", "+H".as_ref(), &["+S", file.to_str().unwrap()]);
        let created = fs::metadata(&file).unwrap().creation_time();
        let (code, _, err) = extract();
        assert_eq!(code, Some(0), "{kind}: {err}");
        assert_eq!(fs::read(&file).unwrap(), b"new", "{kind}");
        let found = fs::metadata(&file).unwrap();
        assert_eq!(found.creation_time(), created, "{kind}");
        assert_eq!(found.file_attributes() & 0x6, 0x6, "{kind}");
        windows("attrib", "-H".as_ref(), &["-S", file.to_str().unwrap()]);

        fs::write(&file, "old").unwrap();
        let held = fs::File::open(&file).unwrap();
        assert_eq!(extract().0, Some(2), "{kind}");
        drop(held);
        windows("attrib", "+R".as_ref(), &[file.to_str().unwrap()]);
        assert_eq!(extract().0, Some(2), "{kind}");
        assert_eq!(fs::read(&file).unwrap(), b"old", "{kind}");
        let left = fs::read_dir(&out).unwrap().map(|entry| entry.unwrap());
        assert_eq!(left.map(|entry| entry.path()).collect::<Vec<_>>(), [file]);
    }
}
