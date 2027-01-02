//! What the Python tests don't reach. The limits, the messages, and an output that can't be written.

// The helpers aren't tests, so clippy.toml doesn't cover them.
#![allow(clippy::indexing_slicing, clippy::unwrap_used)]

use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const MAGIC: &[u8; 16] = b"\xef\xbe\xad\xdeNullsoftInst";

fn command<S: AsRef<OsStr>>(args: &[S]) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_nsis-script"));
    command.args(args);
    command
}

/// The exit code, stdout and stderr.
fn run<S: AsRef<OsStr>>(args: &[S]) -> (Option<i32>, String, String) {
    let output = command(args).output().unwrap();
    let text = |bytes| String::from_utf8(bytes).unwrap();
    let (stdout, stderr) = (text(output.stdout), text(output.stderr));
    (output.status.code(), stdout, stderr)
}

/// Writes a file in a folder of the test that calls this, since the tests run at the same time.
fn write(name: &str, data: &[u8]) -> PathBuf {
    let thread = std::thread::current();
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join(thread.name().unwrap());
    std::fs::create_dir_all(&folder).unwrap();
    let path = folder.join(name);
    std::fs::write(&path, data).unwrap();
    path
}

/// The end of the message about a file that is refused.
fn refusal(name: &str, data: &[u8]) -> String {
    let (code, stdout, stderr) = run(&[write(name, data)]);
    assert_eq!((code, stdout.as_str()), (Some(2), ""), "{name}");
    let (_, message) = stderr.split_once(&format!("{name}: ")).unwrap();
    message.trim_end().to_owned()
}

/// A header with these instructions and a text of one character at offset 1.
fn header(entries: &[[i32; 7]], letter: u16) -> Vec<u8> {
    let mut header = vec![0; 300];
    header[108..148].fill(0xff);
    let strings = 300 + 28 * entries.len() as u32;
    let blocks = [
        (300, 0),
        (300, 0),
        (300, entries.len() as u32),
        (strings, 0),
        (strings + 6, 0),
    ];
    for (block, (at, count)) in header[4..].chunks_mut(8).zip(blocks) {
        block[..4].copy_from_slice(&u32::to_le_bytes(at));
        block[4..].copy_from_slice(&count.to_le_bytes());
    }
    header.extend(
        entries
            .as_flattened()
            .iter()
            .flat_map(|field| field.to_le_bytes()),
    );
    header.extend([0, letter, 0].into_iter().flat_map(u16::to_le_bytes));
    header
}

/// The code of an installer that reads one stream of deflate, or a block for each file, with nothing but what the program looks
/// for in it.
fn code(solid: bool) -> Vec<u8> {
    let lengths = [
        3u16, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99,
        115, 131, 163, 195, 227, 258,
    ];
    let texts = ["verifying installer: %d%%", "unpacking data: %d%%"];
    let texts = texts.iter().take(1 + usize::from(solid));
    let units = lengths
        .into_iter()
        .chain(texts.flat_map(|text| text.encode_utf16()));
    let marks: Vec<u8> = units.flat_map(u16::to_le_bytes).collect();
    // The headers of a program laid out as the NSIS compiler writes it, with the marks in its .text.
    let mut code = vec![0; 0x600];
    let mut put = |at: usize, value: &[u8]| code[at..at + value.len()].copy_from_slice(value);
    put(0, b"MZ");
    put(0x3c, &[64]);
    put(64, b"PE\0\0\x4c\x01\x05\0");
    // The size of the optional header, the characteristics and the number of a program of 32 bits.
    put(84, &[0xe0, 0, 2, 0, 0x0b, 1]);
    // The alignments in memory and in the file.
    put(120, &0x1000u32.to_le_bytes());
    put(124, &0x200u32.to_le_bytes());
    let names: [&[u8]; 5] = [b".text", b".rdata", b".data", b".ndata", b".rsrc"];
    for (index, name) in (0u32..).zip(names) {
        let at = 312 + 40 * index as usize;
        put(at, name);
        // The size in memory, the address and the flags. Only the first section runs, and it alone has data.
        put(at + 8, &1u32.to_le_bytes());
        put(at + 12, &(0x1000 * (index + 1)).to_le_bytes());
        put(at + 36, &0x4000_0040u32.to_le_bytes());
    }
    put(320, &(marks.len() as u32).to_le_bytes());
    put(328, &0x200u32.to_le_bytes());
    put(332, &0x400u32.to_le_bytes());
    put(348, &0x6000_0020u32.to_le_bytes());
    put(0x400, &marks);
    code
}

/// An installer with this code, whose first header gives this size and comes before the data.
fn installer(code: &[u8], size: usize, data: &[u8]) -> Vec<u8> {
    let mut file = code.to_vec();
    file.extend([0; 4]);
    file.extend(MAGIC);
    file.extend((size as u32).to_le_bytes());
    file.extend((data.len() as u32 + 28).to_le_bytes());
    file.extend(data);
    file
}

fn stored(header: &[u8]) -> Vec<u8> {
    let size = (header.len() as u32).to_le_bytes();
    installer(&code(false), header.len(), &[&size, header].concat())
}

/// Bytes as a block of deflate that isn't compressed.
fn stored_block(data: &[u8]) -> Vec<u8> {
    let length = data.len() as u16;
    let (length, check) = (length.to_le_bytes(), (!length).to_le_bytes());
    [&[0], &length[..], &check, data].concat()
}

const UNREADABLE: &str =
    "the header is corrupt, or only the installer can unpack it, so this may be a decoy";
const EXEC: [i32; 7] = [41, 1, 0, 0, 0, 0, 0];
const RETURN: [i32; 7] = [1, 0, 0, 0, 0, 0, 0];

#[test]
fn help_and_version_go_to_stdout() {
    let (code, stdout, stderr) = run(&["--help"]);
    assert_eq!((code, stderr.as_str()), (Some(0), ""));
    assert!(stdout.starts_with("usage: nsis-script [-h] [--version] [--strings] file\n"));
    let version = concat!("nsis-script ", env!("CARGO_PKG_VERSION"), " (Rust)\n");
    let expected = (Some(0), version.to_owned(), String::new());
    assert_eq!(run(&["--version"]), expected);
}

#[test]
fn a_wrong_command_line_shows_the_usage() {
    let (code, stdout, stderr) = run(&["file", "-\x1b[2J"]);
    assert_eq!((code, stdout.as_str()), (Some(2), ""));
    let expected = "usage: nsis-script [-h] [--version] [--strings] file\n\
                    nsis-script: error: unrecognized argument: -\\u001b[2J\n";
    assert_eq!(stderr, expected);
}

#[test]
fn a_script_is_printed() {
    let path = write("script", &stored(&header(&[EXEC, RETURN], 0x1b)));
    let actions = "Exec\t\\u001b\n\n[Instructions]\n1\tExec\n1\tReturn\n";
    assert_eq!(run(&[&path]), (Some(0), actions.to_owned(), String::new()));
    let strings = format!("{actions}\n[Strings]\n1\t\\u001b\n");
    let found = run(&[OsStr::new("--strings"), path.as_os_str()]);
    assert_eq!(found, (Some(0), strings, String::new()));
}

#[test]
fn a_doubt_about_the_script_ends_the_output_too() {
    // The first function goes past the last instruction.
    let mut open = header(&[EXEC, EXEC], 97);
    open[108..112].fill(0);
    let (code, stdout, stderr) = run(&[write("open", &stored(&open))]);
    let (_, doubt) = stderr.trim_end().split_once("open: ").unwrap();
    assert!(doubt.starts_with("the installer reaches instructions"));
    assert!(stdout.ends_with(&format!("\n[{doubt}]\n")), "{stdout}");
    assert_eq!(code, Some(2));
}

#[test]
fn code_that_is_not_the_usual_one_is_a_doubt_too() {
    let header = header(&[EXEC, RETURN], 97);
    let size = (header.len() as u32).to_le_bytes();
    let packed = installer(&[0; 512], header.len(), &[&size, &header[..]].concat());
    let (code, stdout, stderr) = run(&[write("packed", &packed)]);
    let (_, doubt) = stderr.trim_end().split_once("packed: ").unwrap();
    assert!(doubt.starts_with("the code of this installer is packed"));
    assert!(stdout.starts_with("Exec\ta\n") && stdout.ends_with(&format!("\n[{doubt}]\n")));
    assert_eq!(code, Some(2));
}

#[test]
fn a_header_of_the_wrong_size_is_refused() {
    let plain = stored(&header(&[EXEC, RETURN], 97));
    assert_eq!(
        refusal("cut", &plain[..plain.len() - 1]),
        "the first header declares more data than the file holds, so the installer refuses it"
    );
    for (size, expected) in [
        (0, "header size makes no sense"),
        (
            (1 << 26) + 1,
            "the header has 67108865 bytes, more than the 67108864 that this reads",
        ),
    ] {
        let odd = installer(&code(false), size, &plain[540..]);
        assert_eq!(refusal("odd", &odd), expected);
    }
}

#[test]
fn data_that_gives_too_little_stops() {
    let header = header(&[EXEC, RETURN], 97);
    // Empty blocks of deflate before the header, up to the limit for one of this size.
    let after = |blocks: usize| {
        let data = [stored_block(&[]).repeat(blocks), stored_block(&header)].concat();
        let size = (data.len() as u32 | 1 << 31).to_le_bytes();
        installer(&code(false), header.len(), &[&size, &data[..]].concat())
    };
    let most = ((1 << 16) + 2 * header.len() - header.len() - 5) / 5;
    assert_eq!(run(&[write("most", &after(most))]).0, Some(0));
    assert_eq!(refusal("more", &after(most + 1)), UNREADABLE);
}

#[test]
fn a_solid_installer_that_reads_its_own_output_is_refused() {
    // A block that ends one byte before a piece of what the installer reads does, after a piece of output.
    let mut header = header(&[EXEC, RETURN], 97);
    header.resize(60_000, 0);
    let size = 60_000u32.to_le_bytes();
    let data = |first: usize| {
        let whole = [&size, &header[..]].concat();
        let (first, second) = whole.split_at(first);
        installer(
            &code(true),
            60_000,
            &[stored_block(first), stored_block(second)].concat(),
        )
    };
    let piece = 3 * (1 << 14) - 5;
    assert_eq!(run(&[write("whole", &data(piece))]).0, Some(0));
    assert_eq!(refusal("before", &data(piece - 1)), UNREADABLE);
}

#[test]
fn a_file_over_the_limit_is_refused() {
    let path = write("large", b"");
    let file = std::fs::File::options().write(true).open(&path).unwrap();
    file.set_len(1 << 32).unwrap();
    let (code, _, stderr) = run(&[&path]);
    std::fs::remove_file(&path).unwrap();
    assert_eq!(code, Some(2));
    assert!(stderr.ends_with("large: larger than 4294967295 bytes, which an installer can't be\n"));
}

#[test]
fn code_past_what_is_looked_at_is_refused() {
    let header = header(&[EXEC, RETURN], 97);
    let size = (header.len() as u32).to_le_bytes();
    let data = [&size, &header[..]].concat();
    let limit = 1 << 24;
    // The header can be far past the code, which is then looked at whole.
    let mut far = code(false);
    far.resize(limit + 512, 0);
    let (status, stdout, stderr) = run(&[write("far", &installer(&far, header.len(), &data))]);
    assert_eq!((status, stderr.as_str()), (Some(0), ""));
    assert!(stdout.starts_with("Exec\ta\n"));
    // The section of the code ends a sector past the limit, and then at it. Its size and its offset are in its header.
    let at = code(false)
        .windows(8)
        .position(|name| name == b".text\0\0\0")
        .unwrap();
    let length = u32::from_le_bytes(far[at + 16..at + 20].try_into().unwrap()) as usize;
    let marks = far[0x400..0x400 + length].to_vec();
    for (end, status) in [(limit, Some(0)), (limit + 0x200, Some(2))] {
        let mut moved = far.clone();
        let from = end - length;
        moved[at + 20..at + 24].copy_from_slice(&(from as u32).to_le_bytes());
        // The marks would be outside the code where they were.
        moved[0x400..0x400 + length].fill(0);
        moved[from..end].copy_from_slice(&marks);
        let file = installer(&moved, header.len(), &data);
        if status == Some(0) {
            assert_eq!(run(&[write("at", &file)]).0, status);
        } else {
            assert_eq!(
                refusal("past", &file),
                "the code of this installer isn't all before its data and in the first 16777216 bytes of the file, \
                 which is all that this looks at"
            );
        }
    }
}

#[test]
fn deflate_blocks_are_read_up_to_their_bound() {
    // 16,384 blocks before the one that completes the header, and one more for each 64 bytes of it. A short header
    // reaches the bound on the compressed data first.
    let mut header = header(&[EXEC, RETURN], 97);
    header.resize(1 << 15, 0);
    let whole = [&(header.len() as u32).to_le_bytes(), &header[..]].concat();
    let most = (1 << 14) + header.len() / 64;
    for (empty, status) in [(most, Some(0)), (most + 1, Some(2))] {
        let mut data = stored_block(&[]).repeat(empty);
        data.extend(stored_block(&whole));
        let end = data.len() - stored_block(&whole).len();
        data[end] = 1;
        let file = installer(&code(true), header.len(), &data);
        if status == Some(0) {
            assert_eq!(run(&[write("blocks", &file)]).0, status);
        } else {
            assert_eq!(refusal("more-blocks", &file), UNREADABLE);
        }
    }
}

#[test]
fn a_folder_is_refused() {
    let (code, _, stderr) = run(&[Path::new(env!("CARGO_TARGET_TMPDIR"))]);
    assert_eq!(code, Some(2));
    assert!(stderr.ends_with(": not a regular file\n"));
}

#[test]
fn a_reader_that_stops_early_is_not_an_error() {
    // Far more than a pipe holds, so the program is still writing when the reader goes away.
    let path = write("pipe", &stored(&header(&[EXEC; 1 << 17], 97)));
    let mut command = command(&[path]);
    command.stdout(Stdio::piped()).stderr(Stdio::null());
    let mut child = command.spawn().unwrap();
    drop(child.stdout.take());
    assert_eq!(child.wait().unwrap().code(), Some(141));
}

#[cfg(target_os = "linux")]
#[test]
fn a_stream_that_takes_nothing_gives_an_exit_code() {
    let full = || {
        std::fs::File::options()
            .write(true)
            .open("/dev/full")
            .unwrap()
    };
    let script = write("full", &stored(&header(&[EXEC, RETURN], 97)));
    for argument in [
        script.as_os_str(),
        OsStr::new("--help"),
        OsStr::new("--version"),
    ] {
        let output = command(&[argument]).stdout(full()).output().unwrap();
        assert_eq!(output.status.code(), Some(2), "{argument:?}");
        let expected =
            b"nsis-script: can't write the output: No space left on device (os error 28)\n";
        assert_eq!(output.stderr, expected, "{argument:?}");
    }
    let status = command(&["absent"]).stderr(full()).status().unwrap();
    assert_eq!(status.code(), Some(2));
}

/// Runs with a limit on the memory that the program can ask for, in MiB.
#[cfg(target_os = "linux")]
fn within(memory: usize, file: &Path) -> std::process::Output {
    let mut shell = Command::new("sh");
    let limit = format!("ulimit -v {} && exec \"$0\" \"$1\"", memory << 10);
    shell.args(["-c", &limit, env!("CARGO_BIN_EXE_nsis-script")]);
    shell.arg(file).output().unwrap()
}

/// The last line of the output with that limit. Going over it leaves none.
#[cfg(target_os = "linux")]
fn run_within(memory: usize, file: &Path) -> String {
    let text = String::from_utf8(within(memory, file).stdout).unwrap();
    text.lines().last().unwrap_or_default().to_owned()
}

#[cfg(target_os = "linux")]
#[test]
fn compressed_data_is_not_kept_in_memory() {
    // A header of 24 MiB, and after it as much of the file as is read of the data for one of this size.
    let mut header = header(&[EXEC, RETURN], 97);
    header.resize(24 << 20, 0);
    let whole = [&(header.len() as u32).to_le_bytes(), &header[..]].concat();
    let blocks: Vec<u8> = whole.chunks(0xffff).flat_map(stored_block).collect();
    let path = write("large", &installer(&code(true), header.len(), &blocks));
    let file = std::fs::File::options().write(true).open(&path).unwrap();
    file.set_len(128 << 20).unwrap();
    let ends = [16, 48].map(|memory| run_within(memory, &path));
    std::fs::remove_file(&path).unwrap();
    assert_eq!(ends, ["", "1\tReturn"]);
}

#[cfg(target_os = "linux")]
#[test]
fn too_little_memory_is_not_a_corrupt_header() {
    // LZMA that gives zeros for as long as it has zeros, with a dictionary as long as the header.
    let size = 24 << 20;
    let mut data = vec![0; 1 << 20];
    data[..5].copy_from_slice(&[93, 0, 0, 128, 1]);
    let packed = (data.len() as u32 | 1 << 31).to_le_bytes();
    let path = write(
        "zeros",
        &installer(&[0; 512], size, &[&packed, &data[..]].concat()),
    );
    let messages = [40, 200].map(|memory| {
        let output = within(memory, &path);
        assert_eq!(output.status.code(), Some(2));
        String::from_utf8(output.stderr).unwrap()
    });
    std::fs::remove_file(&path).unwrap();
    assert!(messages[0].contains("allocation"), "{}", messages[0]);
    assert!(messages[1].contains("ANSI"), "{}", messages[1]);
}

#[cfg(target_os = "linux")]
#[test]
fn a_call_with_many_parameters_is_not_kept_in_memory() {
    // Each instruction pushes the same text and the last one is a call that takes them all. The first text is longer than the
    // installer uses, and the parameters don't fit in the output. The ones with the others do, one in 4 bytes for each
    // character and one that takes less than anything kept for each parameter.
    let letter = [97, 0];
    let face = [0x3d, 0xd8, 0, 0xde];
    for (name, count, text, least, most) in [
        ("long", 400_000, letter.repeat(1100), 8, 96),
        ("short", 100_000, face.repeat(62), 4, 20),
        ("letter", 400_000, Vec::new(), 8, 28),
    ] {
        let mut entries = vec![[31, 1, 0, 0, 0, 0, 0]; count];
        entries.extend([[44, 1, 1, 0, 0, 0, 0], RETURN]);
        let mut header = header(&entries, 97);
        let place = header.len() - 2;
        header.splice(place..place, text);
        let end = (header.len() as u32).to_le_bytes();
        header[36..40].copy_from_slice(&end);
        let path = write(name, &stored(&header));
        let ends = [least, most].map(|memory| run_within(memory, &path));
        std::fs::remove_file(&path).unwrap();
        assert_eq!(ends, ["", "1\tReturn"], "{name}");
    }
}

#[cfg(target_os = "linux")]
#[test]
fn a_pipe_is_refused_without_waiting_for_its_writer() {
    let path = write("fifo", b"");
    std::fs::remove_file(&path).unwrap();
    assert!(
        Command::new("mkfifo")
            .arg(&path)
            .status()
            .unwrap()
            .success()
    );
    let (code, _, stderr) = run(&[&path]);
    std::fs::remove_file(&path).unwrap();
    assert_eq!(code, Some(2));
    assert!(stderr.ends_with("fifo: not a regular file\n"));
}

#[cfg(target_os = "linux")]
#[test]
fn names_are_escaped_in_messages() {
    use std::os::unix::ffi::OsStrExt;

    let name = OsStr::from_bytes(b"caf\xe9\x1b.exe");
    let path = write("x", b"").with_file_name(name);
    std::fs::write(&path, [0; 8]).unwrap();
    let (code, _, stderr) = run(&[&path]);
    std::fs::remove_file(&path).unwrap();
    assert_eq!(code, Some(2));
    assert!(stderr.ends_with("caf\\udce9\\u001b.exe: no NSIS header found\n"));
}

#[test]
fn an_output_that_is_only_for_reading_is_an_error() {
    let script = write("script", &stored(&header(&[EXEC, RETURN], 97)));
    let read_only = write("read-only", b"");
    for argument in [script.as_os_str(), "--help".as_ref(), "--version".as_ref()] {
        let stdout = std::fs::File::open(&read_only).unwrap();
        let output = command(&[argument]).stdout(stdout).output().unwrap();
        assert_eq!(output.status.code(), Some(2), "{argument:?}");
        let message = b"nsis-script: can't write the output: ";
        assert!(output.stderr.starts_with(message), "{argument:?}");
    }
}
