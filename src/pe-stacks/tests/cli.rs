//! The command line, with recordings and DLLs written here. The recordings follow the documentation of the kernel,
//! `perf.data-file-format.txt` and `perf_event.h`.
#![cfg(target_os = "linux")]
// clippy.toml only frees the functions marked as tests, and the ones that build the files are part of them.
#![allow(clippy::indexing_slicing, clippy::unwrap_used)]

use std::fs::{self, File};
use std::io::Write;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

const BASE: u32 = 0x1000_0000;
const CODE: u32 = 0x1000;
const SECOND: u64 = 1_000_000_000;

const IP: u64 = 1 << 0;
const TID: u64 = 1 << 1;
const TIME: u64 = 1 << 2;
const READ: u64 = 1 << 4;
const CALLCHAIN: u64 = 1 << 5;
const CPU: u64 = 1 << 7;
const PERIOD: u64 = 1 << 8;
const RAW: u64 = 1 << 10;
const BRANCH_STACK: u64 = 1 << 11;
const REGS_USER: u64 = 1 << 12;
const STACK_USER: u64 = 1 << 13;
const IDENTIFIER: u64 = 1 << 16;
const PLAIN: u64 = IP | TID | TIME | PERIOD | REGS_USER | STACK_USER;

/// A folder that goes away with the test.
struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> Folder {
        let path =
            Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{name}-{}", std::process::id()));
        fs::create_dir_all(&path).unwrap();
        Folder(path)
    }

    fn write(&self, name: &str, content: impl AsRef<[u8]>) -> String {
        let path = self.0.join(name);
        fs::write(&path, content).unwrap();
        path.to_str().unwrap().to_string()
    }

    /// The maps of a process with the image at `BASE`.
    fn maps(&self, image: &[u8]) -> String {
        let image = self.write("hot.dll", image);
        self.write("maps", line(BASE, &image))
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn line(base: u32, path: &str) -> String {
    format!(
        "{base:08x}-{:08x} r--p 00000000 08:01 12   {path}\n",
        u64::from(base) + 0x1000
    )
}

fn tool() -> Command {
    Command::new(env!("CARGO_BIN_EXE_pe-stacks"))
}

fn run(args: &[&str]) -> Output {
    tool().args(args).output().unwrap()
}

/// Runs the tool and returns stdout and stderr, after checking the exit code.
fn expect(code: i32, args: &[&str]) -> (String, String) {
    let done = run(args);
    let (out, err) = (
        String::from_utf8(done.stdout).unwrap(),
        String::from_utf8(done.stderr).unwrap(),
    );
    assert_eq!(done.status.code(), Some(code), "{out}{err}");
    assert!(err.lines().all(|l| l.starts_with("pe-stacks: ")), "{err}");
    (out, err)
}

fn fails(args: &[&str], message: &str) {
    let (out, err) = expect(1, args);
    assert_eq!(out, "");
    assert!(err.contains(message), "{err}");
}

fn put(data: &mut [u8], at: usize, value: u32) {
    data[at..at + 4].copy_from_slice(&value.to_le_bytes());
}

/// A PE32 image with the code at `CODE` and then the exports, each address with an ordinal from 1 on and each name with the
/// index of its address.
fn image(code: &[u8], addresses: &[u32], names: &[(&[u8], u16)]) -> Vec<u8> {
    let start = CODE + (code.len() as u32).next_multiple_of(0x1000);
    let tables = [40, 4 * addresses.len(), 4 * names.len(), 2 * names.len()];
    let mut place = start;
    let [_, functions, pointers, ordinals] = tables.map(|size| {
        place += size as u32;
        place - size as u32
    });
    let mut exports = vec![0; 40];
    let fields = [
        (16, 1),
        (20, addresses.len() as u32),
        (24, names.len() as u32),
        (28, functions),
        (32, pointers),
        (36, ordinals),
    ];
    fields
        .iter()
        .for_each(|&(at, value)| put(&mut exports, at, value));
    exports.extend(addresses.iter().flat_map(|a| a.to_le_bytes()));
    for (name, _) in names {
        exports.extend(place.to_le_bytes());
        place += name.len() as u32 + 1;
    }
    exports.extend(names.iter().flat_map(|(_, index)| index.to_le_bytes()));
    names
        .iter()
        .for_each(|(name, _)| exports.extend([name, &b"\0"[..]].concat()));

    let mut out = vec![0; 0x400];
    out[..2].copy_from_slice(b"MZ");
    put(&mut out, 0x3c, 0x80);
    out[0x80..0x84].copy_from_slice(b"PE\0\0");
    put(&mut out, 0x84, 0x2_014c);
    put(&mut out, 0x94, 0xe0);
    put(&mut out, 0x98, 0x10b);
    let optional = [
        (32, 0x1000),
        (36, 0x200),
        (92, 16),
        (96, start),
        (100, exports.len() as u32),
    ];
    optional
        .iter()
        .for_each(|&(at, value)| put(&mut out, 0x98 + at, value));
    let data = 0x400 + (code.len() as u32).next_multiple_of(0x200);
    for (i, (size, rva, at, flags)) in [
        (code.len(), CODE, 0x400, 0x6000_0020),
        (exports.len(), start, data, 0x4000_0040),
    ]
    .into_iter()
    .enumerate()
    {
        let header = 0x178 + 40 * i;
        let fields = [
            (8, size as u32),
            (12, rva),
            (16, size as u32),
            (20, at),
            (36, flags),
        ];
        fields
            .iter()
            .for_each(|&(field, value)| put(&mut out, header + field, value));
    }
    out.extend(code);
    out.resize(data as usize, 0);
    out.extend(exports);
    out
}

/// Return addresses and an instruction pointer in the code of `hot_dll`.
const AFTER_REL32: u32 = BASE + CODE + 8;
const AFTER_EAX: u32 = BASE + CODE + 0x22;
const AFTER_ABS: u32 = BASE + CODE + 0x2f;
const RUNNING: u32 = BASE + CODE + 0x41;

/// `outer` calls `middle`, which calls `hot_leaf` through each form of call, and shapes that only look like a call.
fn hot_code() -> Vec<u8> {
    let mut code = vec![0xcc; 0x200];
    let parts: [(usize, &[u8]); 9] = [
        (0x00, b"\x55\x8b\xec\xe8\x18\0\0\0"),
        (0x20, b"\xff\xd0"),
        (0x22, b"\xff\x50\x10"),
        (0x25, b"\xff\x54\x24\x08"),
        (0x29, b"\xff\x15\0\x11\0\x10"),
        (0x2f, b"\xff\x94\x81\x40\0\0\0"),
        (0x50, b"\xe8\0\0\xef\xff\xc3"),
        (0x58, b"\xff\x59\xc3"),
        (0x60, b"\xe8\0\0\0\x07"),
    ];
    parts
        .iter()
        .for_each(|(at, bytes)| code[*at..at + bytes.len()].copy_from_slice(bytes));
    code
}

fn hot_dll() -> Vec<u8> {
    let addresses = [CODE + 0x40, CODE + 0x20, CODE];
    image(
        &hot_code(),
        &addresses,
        &[(b"hot_leaf", 0), (b"middle", 1), (b"outer", 2)],
    )
}

fn record(kind: u32, body: &[u8]) -> Vec<u8> {
    let size = u16::try_from(8 + body.len()).unwrap();
    [&kind.to_le_bytes()[..], &[0, 0], &size.to_le_bytes(), body].concat()
}

fn words(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}

/// A sample whose stack holds the words, with every field of `kind` in its place.
fn sample_of(kind: u64, id: u64, time: u64, ip: u64, stack: &[u32]) -> Vec<u8> {
    let mut stack: Vec<u8> = stack.iter().flat_map(|w| w.to_le_bytes()).collect();
    let used = stack.len() as u64;
    stack.resize(stack.len().next_multiple_of(8), 0);
    let fields = [
        (IDENTIFIER, words(&[id])),
        (IP, words(&[ip])),
        (TID, words(&[1])),
        (TIME, words(&[time])),
        (CPU, words(&[3])),
        (PERIOD, words(&[1])),
        // A group of two members, with the time enabled and the identifiers.
        (READ, words(&[2, 7, 1, 2, 3, 4])),
        (CALLCHAIN, words(&[2, 1, 2])),
        (RAW, b"\x04\0\0\0rawd".to_vec()),
        (BRANCH_STACK, words(&[1, 0, 1, 2, 3])),
        (REGS_USER, words(&[2, 0xaa])),
        (
            STACK_USER,
            [words(&[stack.len() as u64]), stack, words(&[used])].concat(),
        ),
    ];
    let body = fields.into_iter().filter(|(bit, _)| kind & bit != 0);
    record(9, &body.flat_map(|(_, bytes)| bytes).collect::<Vec<u8>>())
}

fn sample(time: u64, ip: u32, stack: &[u32]) -> Vec<u8> {
    sample_of(PLAIN, 0, time, ip.into(), stack)
}

fn one() -> Vec<u8> {
    sample(5 * SECOND, RUNNING, &[AFTER_EAX, 0x1234_5678, AFTER_REL32])
}

/// A perf.data with the events, each the kind of its samples and its identifier.
fn recording_of(events: &[(u64, u64)], data: &[u8]) -> Vec<u8> {
    let ids = 104;
    let attrs = ids + 8 * events.len() as u64;
    let start = attrs + 144 * events.len() as u64;
    let mut out = b"PERFILE2".to_vec();
    out.extend(words(&[
        104,
        144,
        attrs,
        144 * events.len() as u64,
        start,
        data.len() as u64,
    ]));
    out.resize(ids as usize, 0);
    events
        .iter()
        .for_each(|(_, id)| out.extend(id.to_le_bytes()));
    for (i, &(kind, _)) in events.iter().enumerate() {
        // The size of the attribute, the kind and format of the samples, the branches and one register.
        out.extend(words(&[
            128 << 32,
            0,
            0,
            kind,
            8 | 4 | 1,
            0,
            0,
            0,
            0,
            1 << 17,
            1,
            0,
            0,
            0,
            0,
            0,
        ]));
        out.extend(words(&[ids + 8 * i as u64, 8]));
    }
    out.extend(data);
    out
}

fn recording(data: &[u8]) -> Vec<u8> {
    recording_of(&[(PLAIN, 0)], data)
}

/// The recording of a file with a section for each feature, after the table that perf puts behind the data.
fn with_sections(mut recording: Vec<u8>, sections: &[(usize, &[u8])]) -> Vec<u8> {
    let mut at = recording.len() as u64 + 16 * sections.len() as u64;
    for &(bit, bytes) in sections {
        recording[72 + bit / 8] |= 1 << (bit % 8);
        recording.extend(words(&[at, bytes.len() as u64]));
        at += bytes.len() as u64;
    }
    sections
        .iter()
        .for_each(|(_, bytes)| recording.extend(*bytes));
    recording
}

/// The recording as perf writes it to a pipe, where each event is a record, among others of perf, and the data ends with the
/// mark of a finished pass.
fn piped(events: &[(u64, u64)], data: &[u8]) -> Vec<u8> {
    let file = recording_of(events, b"");
    let attributes = file[104 + 8 * events.len()..].chunks(144);
    let mut out = [b"PERFILE2", &words(&[16])[..], &record(80, &[0; 24])].concat();
    for (attribute, (_, id)) in attributes.zip(events) {
        out.extend(record(64, &[&attribute[..128], &id.to_le_bytes()].concat()));
    }
    // What follows the size of the tracing data is padded.
    out.extend(
        [
            &record(66, &[5, 0, 0, 0]),
            &[0xff; 8][..],
            data,
            &record(68, b""),
        ]
        .concat(),
    );
    out
}

/// The recording as it is while perf still writes it.
fn unfinished(mut recording: Vec<u8>) -> Vec<u8> {
    recording[48..56].fill(0);
    recording
}

/// The report of the recording on `hot_dll`.
fn report(folder: &Folder, recording: &[u8], options: &[&str]) -> String {
    let (maps, data) = (
        folder.maps(&hot_dll()),
        folder.write("perf.data", recording),
    );
    let (out, err) = expect(0, &[&["--maps", &maps, &data], options].concat());
    assert_eq!(err, "");
    out
}

const UNFINISHED: &str = "perf didn't finish this recording, so samples after its end are missing";
const ENDS_IN_SAMPLE: &str = "the input ends in a sample, which an ordinary perf record doesn't do when it ends, so it may be cut. Recording to a file with -o settles it";
const CUT_FILE: &str =
    "the file is cut, since it ends before all that its header declares, though its data is whole";

const DEEPEST: &str = "ip hot.dll!hot_leaf+1  <  hot.dll!middle+2  <  hot.dll!outer+8\n";

#[test]
fn report_of_one_sample() {
    let folder = Folder::new("one");
    let expected = format!(
        "\
1 samples of 32-bit code

samples per second: 5:1

names are the export at or before each address, and name+... is code past its start, which can
be another function without an export

running code, from the instruction pointer:
     1 100.0%  hot.dll!hot_leaf+...

code on the stack, from return-address candidates (inclusive):
  2 functions found in every sample are hidden, --all lists them

innermost frames, deepest first (ip is where the sample ran, the rest are candidates):
     1  {DEEPEST}"
    );
    assert_eq!(report(&folder, &recording(&one()), &[]), expected);
}

#[test]
fn a_word_is_a_candidate_only_right_after_a_call() {
    let folder = Folder::new("calls");
    let code = BASE + CODE;
    let calls = [0x08, 0x22, 0x25, 0x29, 0x2f, 0x36];
    // Inside a call, after a call to an address out of the code, after FF /3, and after a call that leaves the image.
    let others = [0x24, 0x55, 0x5a, 0x65];
    let stack: Vec<u32> = calls
        .iter()
        .chain(&others)
        .map(|offset| code + offset)
        .collect();
    let out = report(
        &folder,
        &recording(&sample(SECOND, 0, &stack)),
        &["--depth", "99"],
    );
    let expected = "outer+8 < middle+2 < middle+5 < middle+9 < middle+f < middle+16"
        .replace(" < ", "  <  hot.dll!");
    assert!(
        out.ends_with(&format!("     1  hot.dll!{expected}\n")),
        "{out}"
    );
}

#[test]
fn ties_are_listed_by_time_and_then_from_the_top_of_the_stack() {
    let folder = Folder::new("ties");
    let later = sample(2 * SECOND, 0x1000, &[AFTER_REL32]);
    let sooner = sample(SECOND, 0x1000, &[AFTER_EAX, AFTER_ABS]);
    let out = report(&folder, &recording(&[later, sooner].concat()), &["--all"]);
    let areas = "     1  50.0%  hot.dll!middle+...\n     1  50.0%  hot.dll!outer+...\n";
    assert!(out.contains(areas), "{out}");
    assert!(
        out.ends_with("     1  hot.dll!middle+2  <  hot.dll!middle+f\n     1  hot.dll!outer+8\n"),
        "{out}"
    );
}

#[test]
fn options_choose_the_samples_and_what_is_shown() {
    let folder = Folder::new("options");
    let stack = [AFTER_EAX, AFTER_REL32];
    let data = recording(
        &[
            sample(SECOND, RUNNING, &stack),
            sample(9 * SECOND, 0, &stack),
        ]
        .concat(),
    );
    let out = report(
        &folder,
        &data,
        &[
            "--from", "2", "--to=10", "--depth", "1", "--module", "hot.dll", "--top", "1", "--all",
        ],
    );
    assert!(
        out.starts_with("1 samples of 32-bit code\n\nsamples per second: 9:1\n"),
        "{out}"
    );
    assert!(
        out.contains("(inclusive):\n     1 100.0%  hot.dll!middle+...\n\n"),
        "{out}"
    );
    assert!(
        out.ends_with("candidates):\n     1  hot.dll!middle+2\n"),
        "{out}"
    );
    // The second one is only the start of a name, and the maps have no image of either.
    let maps = folder.maps(&hot_dll());
    let path = folder.write("perf.data", &data);
    for module in ["other.dll", "hot.d"] {
        let (out, err) = expect(1, &["--maps", &maps, "--module", module, &path]);
        assert!(out.ends_with("     2  (none)\n"), "{out}");
        let why = "since none of the images whose code was read has that name";
        assert!(err.contains(why), "{err}");
    }
}

#[test]
fn the_first_wrong_argument_or_request_for_help_decides() {
    for args in [
        &[][..],
        &["perf.data"],
        &["--maps", "maps"],
        &["perf.data", "1", "2", "--help"],
        &["perf.data", "1", "--nope", "--help"],
        &["perf.data", "1", "--mod", "a.dll"],
        &["perf.data", "1", "--all=1"],
        &["perf.data", "1", "--top"],
        &["perf.data", "1", "--top", "-1"],
        &["perf.data", "1", "--from=x"],
        &["perf.data", "1", "-\u{1b}[2J"],
    ] {
        let done = run(args);
        assert_eq!(
            (done.status.code(), done.stdout.len()),
            (Some(2), 0),
            "{args:?}"
        );
        assert!(done.stderr.starts_with(b"usage: pe-stacks"), "{args:?}");
        assert!(!done.stderr.contains(&0x1b), "{args:?}");
    }
    assert!(
        expect(0, &["--help", "--nope"])
            .0
            .contains("The exit code is 0")
    );
    assert_eq!(
        expect(0, &["--version"]).0,
        concat!("pe-stacks ", env!("CARGO_PKG_VERSION"), " (Rust)\n")
    );
    fails(
        &["--maps=no-maps", "--", "--all"],
        "pe-stacks: no-maps: No such file or directory (os error 2)",
    );
    fails(
        &["perf.data", "999999999"],
        "pe-stacks: /proc/999999999/maps: No such file",
    );
}

#[test]
fn a_recording_that_cannot_be_read_is_an_error() {
    let folder = Folder::new("unreadable");
    let maps = folder.maps(&hot_dll());
    let whole = recording(&one());
    let mut wide = whole.clone();
    wide[104 + 8 + 24 + 3] = 2;
    let mut header = whole.clone();
    header[8] = 24;
    // The offset of the events has a bit that the system takes for a sign.
    let mut offset = whole.clone();
    offset[24 + 7] = 0x80;
    let pipe = piped(&[(PLAIN, 0)], b"");
    let damaged_pipe = [piped(&[], &one()), one()].concat();
    let mut folder_of_files = whole.clone();
    folder_of_files[75] = 1;
    let auxtrace = record(71, &words(&[1000, 0, 0, 0, 0]));
    let events = recording_of(&vec![(PLAIN, 0); (1 << 20) / 144 + 1], &one());
    // The identifiers of the second event are in the zeros after the data.
    let kind = PLAIN | IDENTIFIER;
    let first = sample_of(kind, 1, SECOND, RUNNING.into(), &[]);
    let mut ids = recording_of(&[(kind, 1), (IP | IDENTIFIER, 2)], &first);
    let place = words(&[ids.len() as u64, (1 << 23) + 8]);
    let at = 104 + 16 + 144 + 128;
    ids[at..at + 16].copy_from_slice(&place);
    ids.resize(ids.len() + (1 << 23) + 8, 0);
    let not_told_apart = recording_of(&[(PLAIN, 1), (PLAIN | CPU, 2)], &one());
    let mut without_ids = recording_of(&[(kind, 1), (kind | CPU, 2)], &first);
    for event in 0..2 {
        without_ids[104 + 16 + 144 * event + 136..][..8].fill(0);
    }
    for (content, message) in [
        (Vec::new(), "empty recording"),
        (b"PERFFILE".repeat(20), "not a perf.data file"),
        (
            whole[..whole.len() - 20].to_vec(),
            "damaged or incomplete recording",
        ),
        (
            recording(&[one(), one()[..20].to_vec()].concat()),
            "damaged or incomplete recording",
        ),
        (
            recording(&[b"\x09\0\0\0\0\0\x04\0".to_vec(), one()].concat()),
            "damaged or incomplete recording",
        ),
        (
            recording(&[one(), auxtrace].concat()),
            "damaged or incomplete recording",
        ),
        (wide, "fields that this version doesn't know"),
        (header, "damaged or incomplete recording"),
        (offset, "damaged or incomplete recording"),
        (pipe, "the recording has no sample"),
        (damaged_pipe, "damaged or incomplete recording"),
        (folder_of_files, "--threads"),
        (events, "damaged or incomplete recording"),
        (ids, "damaged or incomplete recording"),
        (not_told_apart, "nothing tells them apart"),
        (without_ids, "nothing tells them apart"),
        (recording(&record(68, b"")), "the recording has no sample"),
        (
            recording_of(&[(IP | TIME, 0)], &sample_of(IP | TIME, 0, 1, 1, &[])),
            "Record with --call-graph=dwarf",
        ),
    ] {
        fails(
            &["--maps", &maps, &folder.write("perf.data", content)],
            message,
        );
    }
    // A header of another size, and a record of no type or of an impossible one.
    let mut longer = whole.clone();
    longer[8] = 112;
    let damaged = |kind: u32| {
        let mut sample = one();
        sample[..4].copy_from_slice(&kind.to_le_bytes());
        [one(), sample].concat()
    };
    for content in [
        longer,
        recording(&damaged(0)),
        recording(&damaged(41)),
        recording(&damaged(63)),
        recording(&damaged(255)),
        recording(&damaged(0x0200_0009)),
        unfinished(recording(&damaged(255))),
        piped(&[(PLAIN, 0)], &damaged(255)),
        recording(&record(81, &[&FRAME[..], &blocks(&damaged(255))].concat())),
    ] {
        fails(
            &["--maps", &maps, &folder.write("perf.data", content)],
            "damaged or incomplete recording",
        );
    }
    // A later version of perf can have types that this one doesn't know.
    let later = [one(), record(23, b""), record(31, b""), record(127, b"")].concat();
    report(&folder, &recording(&later), &[]);
    let folder_path = folder.0.to_str().unwrap();
    fails(&["--maps", &maps, folder_path], "not a regular file");
    folder.write("data", b"");
    fails(&["--maps", &maps, folder_path], "--threads");
    fails(
        &["--maps", &maps, "/dev/null"],
        "/dev/null: not a regular file",
    );
    fails(
        &["--maps", &maps, "no\ndata"],
        "no\\ndata: No such file or directory (os error 2)",
    );
}

#[test]
fn an_identifier_of_events_with_different_samples_is_damage() {
    let folder = Folder::new("identifiers");
    let maps = folder.maps(&hot_dll());
    let kind = PLAIN | IDENTIFIER;
    let data = [1, 2]
        .map(|id| sample_of(kind, id, SECOND, RUNNING.into(), &[]))
        .concat();
    // The identifier of the third event was 3. As 1 it would give the first sample to an event without stacks.
    let events = recording_of(&[(kind, 1), (kind, 2), (IP | IDENTIFIER, 1)], &data);
    fails(
        &["--maps", &maps, &folder.write("perf.data", events)],
        "damaged or incomplete recording",
    );
    // Events with the same samples can share one, which hides nothing.
    let shared = [(kind, 1), (kind, 1), (kind, 2), (IP | IDENTIFIER, 3)];
    report(&folder, &recording_of(&shared, &data), &[]);
}

#[test]
fn a_recording_that_perf_did_not_finish_is_read_up_to_the_cut() {
    let folder = Folder::new("unfinished");
    let maps = folder.maps(&hot_dll());
    let two = [one(), one()].concat();
    let whole = unfinished(recording(&two));
    for (cut, samples) in [(0, 2), (3, 1), (one().len() - 4, 1)] {
        let data = folder.write("perf.data", &whole[..whole.len() - cut]);
        let (out, err) = expect(1, &["--maps", &maps, &data]);
        assert!(
            out.starts_with(&format!("{samples} samples of 32-bit code\nperf didn't finish this recording, so samples after its end are missing\n\n")),
            "{out}"
        );
        assert_eq!(
            err,
            format!(
                "pe-stacks: {data}: perf didn't finish this recording, so samples after its end are missing\n"
            )
        );
    }
    // Nothing says where a pipe ends, but it can't be inside a record.
    let whole = piped(&[(PLAIN, 0)], &two);
    let data = folder.write("perf.data", &whole);
    let (out, err) = expect(0, &["--maps", &maps, &data]);
    assert!(!out.contains("finish"), "{out}");
    assert_eq!(err, "");
    // Cut inside the last sample, and right after it, where only the mark is missing.
    for (cut, samples, line) in [(8 + 3, 1, UNFINISHED), (8, 2, ENDS_IN_SAMPLE)] {
        let data = folder.write("perf.data", &whole[..whole.len() - cut]);
        let (out, err) = expect(1, &["--maps", &maps, &data]);
        assert!(
            out.starts_with(&format!("{samples} samples of 32-bit code\n{line}\n")),
            "{out}"
        );
        assert_eq!(err, format!("pe-stacks: {data}: {line}\n"));
    }

    let data = folder.write("perf.data", unfinished(recording(&one()[..50])));
    fails(&["--maps", &maps, &data], "damaged or incomplete recording");
}

#[test]
fn an_image_that_cannot_be_read_is_named_and_left_out() {
    let folder = Folder::new("images");
    let data = folder.write("perf.data", recording(&one()));
    let hot = folder.write("hot.dll", hot_dll());
    let bad = folder.write("bad.exe", [&b"MZ"[..], &[0; 100]].concat());
    let many: String = (0..25)
        .map(|i| line(i << 16, &format!("/nowhere/\u{1b}{i}.DLL")))
        .collect();
    let folder_path = format!("{}/folder.dll", folder.0.display());
    fs::create_dir(&folder_path).unwrap();

    let maps = folder.write("maps", [line(BASE, &hot), many.repeat(2)].concat());
    let (out, err) = expect(0, &["--maps", &maps, &data]);
    assert!(
        out.starts_with(
            "1 samples of 32-bit code\n25 images couldn't be read, so their frames are missing. 0 of the samples ran outside the images read\n\n"
        ),
        "{out}"
    );
    assert!(out.ends_with(DEEPEST), "{out}");
    assert_eq!(
        err,
        "pe-stacks: couldn't read 25 of the 26 images in the maps, so their frames are missing, among them \
         /nowhere/\\u001b0.DLL\n"
    );

    for path in [&bad, &folder_path] {
        let (out, err) = expect(
            1,
            &["--maps", &folder.write("maps", line(BASE, path)), &data],
        );
        assert_eq!(out, "");
        assert!(err.contains("couldn't read 1 of the 1 images"), "{err}");
        assert!(err.contains("maps: no 32-bit PE image with code"), "{err}");
    }
    let other = hot.replace("hot.dll", "hot.so");
    fails(
        &["--maps", &folder.write("maps", line(BASE, &other)), &data],
        "maps: no 32-bit PE image with code",
    );
    let high = line(BASE, &hot).replace("10000000-", "140000000-");
    fails(
        &["--maps", &folder.write("maps", high), &data],
        "The stacks of a 64-bit program can't be read",
    );
}

#[test]
fn a_file_mapped_as_data_is_not_the_image() {
    let folder = Folder::new("data");
    let data = folder.write("perf.data", recording(&one()));
    let hot = folder.write("hot.dll", hot_dll());
    let code = |base: u32| {
        let start = base + CODE;
        format!("{start:08x}-{:08x} r-xp 00000000 00:00 0\n", start + 0x1000)
    };
    let as_data = line(0x10_0000, &hot);
    let as_image = [line(BASE, &hot), code(BASE)].concat();
    let elsewhere = [line(0x2000_0000, &hot), code(0x2000_0000)].concat();
    for lines in [
        [&as_data, &as_image].map(String::as_str).concat(),
        // The loader can map the image twice, once for its resources.
        [&as_data, &as_image, &elsewhere]
            .map(String::as_str)
            .concat(),
        // No line has code in these, and the first one is taken.
        [line(BASE, &hot), line(0x2000_0000, &hot)].concat(),
    ] {
        let maps = folder.write("maps", lines);
        let (out, err) = expect(0, &["--maps", &maps, &data]);
        assert!(out.ends_with(DEEPEST), "{out}");
        assert_eq!(err, "");
    }
    let maps = folder.write("maps", [line(0x2000_0000, &hot), line(BASE, &hot)].concat());
    assert!(expect(0, &["--maps", &maps, &data]).0.ends_with("(none)\n"));
}

/// A packed image, whose second section of code is past the end of the file, and so past the memory where the file is as data.
#[test]
fn code_of_another_image_after_the_data_is_not_taken_for_its_own() {
    let folder = Folder::new("packed");
    let data = folder.write("perf.data", recording(&one()));
    let hot = folder.write("hot.dll", hot_dll());
    let mut packed = hot_dll();
    put(&mut packed, 0x178 + 40 + 8, 0x1000);
    put(&mut packed, 0x178 + 40 + 12, 0x2_1000);
    put(&mut packed, 0x178 + 40 + 36, 0x6000_0020);
    let packed = folder.write("packed.dll", packed);
    let code = |start: u32| format!("{start:08x}-{:08x} r-xp 0 00:00 0\n", start + 0x1000);
    let maps = [
        line(BASE - 0x2_0000, &packed),
        line(BASE, &hot),
        code(BASE + CODE),
        line(0x2000_0000, &packed),
        code(0x2000_0000 + CODE),
    ];
    let maps = folder.write("maps", maps.concat());
    let (out, _) = expect(0, &["--maps", &maps, &data]);
    assert!(out.ends_with(DEEPEST), "{out}");

    // Without NX, code can run in the data too. The packed file is larger than its headers.
    let mut file = fs::read(&packed).unwrap();
    file.resize(0x1800, 0);
    folder.write("packed.dll", file);
    let whole = |base: u32| {
        format!(
            "{base:08x}-{:08x} r-xp 00000000 08:01 12   {packed}\n",
            base + 0x2000
        )
    };
    let image = [line(0x20_0000, &packed), code(0x20_0000 + CODE)].concat();
    let maps = [
        image,
        whole(BASE - 0x2_0000),
        line(BASE, &hot),
        code(BASE + CODE),
    ];
    let maps = folder.write("maps", maps.concat());
    let (out, _) = expect(0, &["--maps", &maps, &data]);
    assert!(out.ends_with(DEEPEST), "{out}");
}

#[test]
fn every_field_before_the_stack_is_passed_over() {
    let folder = Folder::new("fields");
    let every = PLAIN | CPU | READ | CALLCHAIN | RAW | BRANCH_STACK;
    let stack = [AFTER_EAX, AFTER_REL32];
    let data = sample_of(every, 0, SECOND, RUNNING.into(), &stack);
    assert!(report(&folder, &recording_of(&[(every, 0)], &data), &[]).ends_with(DEEPEST));

    let kinds = [
        (PLAIN | IDENTIFIER, 11),
        (every | IDENTIFIER, 12),
        (IP | IDENTIFIER, 13),
    ];
    let data = kinds
        .map(|(kind, id)| sample_of(kind, id, SECOND, RUNNING.into(), &stack))
        .concat();
    let out = report(&folder, &recording_of(&kinds, &data), &[]);
    assert!(out.ends_with(&format!("     2  {DEEPEST}")), "{out}");
    let from_pipe = report(&folder, &piped(&kinds, &data), &[]);
    assert_eq!(from_pipe.replacen(&pipe_line(3), "\n\n", 1), out);
}

#[test]
fn what_the_counts_leave_out_is_said() {
    let folder = Folder::new("left-out");
    let wide = sample_of(PLAIN, 0, 6 * SECOND, 0x7ffe_0000_1000, &[AFTER_EAX]);
    // The kernel says how many records it dropped, and perf how many samples. Both count the same losses.
    let lost = [record(2, &words(&[1, 5])), record(13, &words(&[7]))].concat();
    let out = report(
        &folder,
        &recording(&[one(), wide.clone(), lost].concat()),
        &[],
    );
    let expected = "1 samples of 32-bit code\n1 samples of 64-bit code left out\n7 samples lost while recording, so the counts are partial\n";
    assert!(out.starts_with(expected), "{out}");

    // A process that was ending has no number, and only the samples in the report count.
    let of_process = |process: u32, seconds| {
        let mut sample = sample(seconds * SECOND, RUNNING, &[]);
        put(&mut sample, 16, process);
        sample
    };
    let data = [of_process(1, 1), of_process(u32::MAX, 2), of_process(9, 3)].concat();
    let out = report(&folder, &recording(&data), &[]);
    let expected = "3 samples of 32-bit code\nsamples of 2 processes, and the names come from the maps of one, so frames of the others can be wrong\n\n";
    assert!(out.starts_with(expected), "{out}");
    let out = report(&folder, &recording(&data), &["--to", "3"]);
    assert!(out.starts_with("2 samples of 32-bit code\n\n"), "{out}");

    let (maps, data) = (
        folder.maps(&hot_dll()),
        folder.write("perf.data", recording(&[one(), wide].concat())),
    );
    for from in ["6", "100", "nan"] {
        fails(
            &["--maps", &maps, &data, "--from", from],
            "none of the 2 samples is of 32-bit code in the time asked for",
        );
    }
}

#[test]
fn a_frame_has_the_name_of_the_export_at_or_before_it() {
    let folder = Folder::new("names");
    let data = folder.write(
        "perf.data",
        recording(
            &[
                sample(SECOND, RUNNING, &[]),
                sample(SECOND, BASE + CODE + 0x90, &[]),
            ]
            .concat(),
        ),
    );
    let frames = |addresses: &[u32], names: &[(&[u8], u16)]| {
        let maps = folder.maps(&image(&hot_code(), addresses, names));
        let (out, _) = expect(0, &["--maps", &maps, &data]);
        out.lines()
            .rev()
            .take(2)
            .map(|l| l[11..].to_string())
            .collect::<Vec<_>>()
    };
    // Many functions that the linker merged come before the one with an ordinal of its own.
    let merged = [&[CODE][..], &[CODE + 0x10; 300], &[0, CODE + 0x90]].concat();
    assert_eq!(frames(&merged, &[]), ["hot.dll!#303+0", "hot.dll!#2+31"]);
    assert_eq!(
        frames(
            &[CODE + 0x90, CODE + 0x40, CODE + 0x40],
            &[(b"mi\x1b\xe9le", 1), (b"", 0)]
        ),
        ["hot.dll!#1+0", "hot.dll!mi\\u001béle+1"]
    );
    assert_eq!(
        frames(&[CODE + 0x91], &[(b"after", 0), (b"past the table", 9)]),
        ["hot.dll!hot.dll+1090", "hot.dll!hot.dll+1041"]
    );
}

#[test]
fn only_code_at_the_start_of_an_export_counts_as_it() {
    let folder = Folder::new("areas");
    let leaf = BASE + CODE + 0x40;
    let data = [
        sample(SECOND, leaf, &[]),
        sample(2 * SECOND, leaf + 0x30, &[]),
    ];
    let out = report(&folder, &recording(&data.concat()), &[]);
    let running = "     1  50.0%  hot.dll!hot_leaf\n     1  50.0%  hot.dll!hot_leaf+...\n";
    assert!(out.contains(running), "{out}");
}

#[test]
fn sections_are_read_as_the_loader_maps_them() {
    const SECTIONS: usize = 0x178;
    let folder = Folder::new("loader");
    let place = BASE + CODE + 0x52;
    let data = folder.write("perf.data", recording(&sample(SECOND, RUNNING, &[place])));
    let report = |dll: &[u8]| expect(0, &["--maps", &folder.maps(dll), &data]).0;
    let dll = image(&hot_code(), &[CODE], &[(b"first", 0)]);
    let whole = report(&dll);
    assert!(whole.contains("hot.dll!first+"), "{whole}");

    // The data goes up to the end of its sector, and the rest of the section is zero.
    let mut short = dll.clone();
    put(&mut short, SECTIONS + 40 + 8, 0x1000);
    put(&mut short, SECTIONS + 40 + 16, 1);
    let at = u32::from_le_bytes(*short[SECTIONS + 40 + 20..].first_chunk().unwrap()) as usize;
    let start = u32::from_le_bytes(*short[SECTIONS + 40 + 12..].first_chunk().unwrap());
    put(&mut short, at + 36, start + 0x800);
    assert_eq!(report(&short), whole);

    // The start of the data is rounded down to a sector.
    let mut inside = dll.clone();
    put(&mut inside, SECTIONS + 40 + 20, at as u32 + 0x10);
    assert_eq!(report(&inside), whole);

    // With an alignment below a page the file is in memory as it is.
    let mut flat = dll.clone();
    put(&mut flat, 0x98 + 32, 0x200);
    flat[at..].fill(0);
    flat.resize(start as usize, 0);
    flat.extend(&dll[at..]);
    assert_eq!(report(&flat), whole);

    // And its sections don't end where their data is said to end.
    put(&mut flat, SECTIONS + 40 + 16, 0);
    assert_eq!(report(&flat), whole);

    // Without a virtual size, a section has the size of its data.
    let mut unsized_code = dll.clone();
    put(&mut unsized_code, SECTIONS + 8, 0);
    assert_eq!(report(&unsized_code), whole);

    // A section that starts at zero in the file is zero in memory, not the start of the file.
    let mut empty = dll;
    put(&mut empty, SECTIONS + 20, 0);
    let without = report(&empty);
    empty[0x50..0x52].copy_from_slice(b"\xff\xd0");
    assert_eq!(report(&empty), without);
}

#[test]
fn a_section_that_claims_to_pass_4_gb_still_reports() {
    let folder = Folder::new("4gb");
    let mut dll = hot_dll();
    put(&mut dll, 0x178 + 8, 0xfffc_0200);
    let (maps, data) = (
        folder.maps(&dll),
        folder.write("perf.data", recording(&one())),
    );
    assert!(expect(0, &["--maps", &maps, &data]).0.ends_with(DEEPEST));
}

#[test]
fn an_output_that_cannot_be_written_gives_its_code() {
    let folder = Folder::new("output");
    let (maps, data) = (
        folder.maps(&hot_dll()),
        folder.write("perf.data", recording(&one())),
    );
    let output = |out: Stdio| {
        let done = tool()
            .args(["--maps", &maps, &data])
            .stdout(out)
            .stderr(Stdio::piped())
            .output()
            .unwrap();
        (done.status.code(), String::from_utf8(done.stderr).unwrap())
    };
    let (reader, writer) = std::io::pipe().unwrap();
    drop(reader);
    assert_eq!(output(writer.into()), (Some(141), String::new()));
    let full = File::options().write(true).open("/dev/full").unwrap();
    let message = "pe-stacks: can't write the output: No space left on device (os error 28)\n";
    assert_eq!(output(full.into()), (Some(1), message.to_string()));
    let closed = Command::new("/bin/sh")
        .args([
            "-c",
            "exec \"$@\" >&- 2>&-",
            "sh",
            env!("CARGO_BIN_EXE_pe-stacks"),
            "--maps",
            &maps,
            &data,
        ])
        .status();
    assert_eq!(closed.unwrap().code(), Some(0));
}

/// Zstd blocks without compression, which any encoder may write.
fn blocks(data: &[u8]) -> Vec<u8> {
    let block = |part: &[u8]| [&(part.len() as u32 * 8).to_le_bytes()[..3], part].concat();
    data.chunks(1000).flat_map(block).collect()
}

/// The header of a zstd frame with a window of 512 KB and neither size nor checksum, as perf writes it.
const FRAME: [u8; 6] = [0x28, 0xb5, 0x2f, 0xfd, 0, 0x48];

const LIBZSTD_1: &str = concat!(
    "28b52ffd00480c0500d405090000000000500041100010000000000100ca9a3b02aa0822100010081000109435775ed0",
    "b2286beef2052a01bca065863ba150d6dc1a711802e40b54aea68f7841cb42dc06030c7742d6117ea0acb96a47f534e2",
    "3004fe7c6cc817a81a0001e750808e042851800e05e850800e05e848801205e850800e05e848801205e850800e05e848",
    "801205e850800e0574a6b0c04cc220b3952c3ab33b930f190803",
);
const LIBZSTD_2: &str = concat!(
    "74030024040992b2e35c4d1f0526e85af08296ba1dd284b80d064e534918ee84e288c0ac23fc76be37074059730af4ae",
    "d48eea9e29260868c461325f9dfcf9d8c6941409902f501510003947a244d1a1e85074244a141d8a0e4547a244d1a1e8",
    "5074283a12258a0e4587a22351a2e88057",
);

#[test]
fn compressed_records_are_read_wherever_they_are_split() {
    let folder = Folder::new("compressed");
    let inner: Vec<u8> = (1..=40)
        .flat_map(|i| sample(i * SECOND, RUNNING, &[AFTER_EAX, AFTER_REL32]))
        .collect();
    let stream = [&FRAME[..], &blocks(&inner)].concat();
    for size in [7, 1003, 4000] {
        let mut data = Vec::new();
        for (i, part) in stream.chunks(size).enumerate() {
            data.extend(record(68, b""));
            // perf from version 6.16 on pads the part and says its size.
            let padded = [words(&[part.len() as u64]), part.to_vec(), vec![0; 5]].concat();
            data.extend(if i % 2 == 0 {
                record(81, part)
            } else {
                record(83, &padded)
            });
        }
        let out = report(&folder, &recording(&data), &[]);
        assert!(out.ends_with(&format!("    40  {DEEPEST}")), "{size} {out}");
        let from_pipe = report(&folder, &piped(&[(PLAIN, 0)], &data), &[]);
        assert_eq!(from_pipe.replacen(&pipe_line(40), "\n\n", 1), out);
    }

    // The same samples as libzstd 1.6.0 compresses them, flushed after twenty and after all.
    let real = [LIBZSTD_1, LIBZSTD_2].map(|part| {
        let byte = |at| u8::from_str_radix(&part[at..at + 2], 16).unwrap();
        record(
            81,
            &(0..part.len()).step_by(2).map(byte).collect::<Vec<u8>>(),
        )
    });
    let out = report(&folder, &recording(&real.concat()), &[]);
    assert!(out.ends_with(&format!("    40  {DEEPEST}")), "{out}");

    let maps = folder.maps(&hot_dll());
    // The last record says that its part has a byte, which it doesn't.
    let short = recording(&[real.concat(), record(83, &words(&[1]))].concat());
    fails(
        &["--maps", &maps, &folder.write("perf.data", short)],
        "damaged or incomplete recording",
    );

    let cut = record(81, &stream[..stream.len() - 1500]);
    fails(
        &["--maps", &maps, &folder.write("perf.data", recording(&cut))],
        "damaged or incomplete recording",
    );
    let (out, err) = expect(
        1,
        &[
            "--maps",
            &maps,
            &folder.write("perf.data", unfinished(recording(&cut))),
        ],
    );
    let whole = (stream.len() - 1500) / 1003 * 1000 / sample(0, 0, &[0, 0]).len();
    assert!(
        out.starts_with(&format!("{whole} samples of 32-bit code\n")),
        "{out}"
    );
    assert!(err.contains("perf didn't finish this recording"), "{err}");
}

/// Runs the tool on `-` with `input` in standard input, written in pieces.
fn from_stdin(maps: &str, input: &[u8]) -> Output {
    let mut child = tool()
        .args(["--maps", maps, "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    std::thread::scope(|scope| {
        // The tool can refuse the input before the end of it.
        scope.spawn(move || {
            input
                .chunks(1000)
                .try_for_each(|part| stdin.write_all(part))
        });
        child.wait_with_output().unwrap()
    })
}

#[test]
fn standard_input_takes_what_perf_writes_to_a_pipe() {
    let folder = Folder::new("stdin");
    let maps = folder.maps(&hot_dll());
    let each = sample(SECOND, RUNNING, &[AFTER_EAX, AFTER_REL32]);
    let many = each.repeat(3000);
    let whole = piped(&[(PLAIN, 0)], &many);
    let done = from_stdin(&maps, &whole);
    let (out, err) = (
        String::from_utf8(done.stdout).unwrap(),
        String::from_utf8(done.stderr).unwrap(),
    );
    assert_eq!((done.status.code(), err.as_str()), (Some(0), ""), "{out}");
    assert_eq!(out, report(&folder, &whole, &[]));

    // Cut inside a record, and between two records.
    for (cut, samples, line) in [
        (8 + 3, 2999, UNFINISHED),
        (8, 3000, ENDS_IN_SAMPLE),
        (8 + each.len(), 2999, ENDS_IN_SAMPLE),
    ] {
        let done = from_stdin(&maps, &whole[..whole.len() - cut]);
        let out = String::from_utf8(done.stdout).unwrap();
        assert_eq!(done.status.code(), Some(1), "{cut}");
        assert!(
            out.starts_with(&format!("{samples} samples of 32-bit code\n{line}\n")),
            "{out}"
        );
        assert_eq!(
            String::from_utf8_lossy(&done.stderr),
            format!("pe-stacks: -: {line}\n")
        );
    }

    for (input, message) in [
        (&b""[..], "empty recording"),
        (&whole[..5], "not a perf.data file"),
        (&whole[..12], "damaged or incomplete recording"),
        (&whole[..16], "damaged or incomplete recording"),
        (&whole[..60], "damaged or incomplete recording"),
        (&recording(&one()), "Give the path of this file"),
    ] {
        let done = from_stdin(&maps, input);
        let err = String::from_utf8(done.stderr).unwrap();
        assert_eq!(
            (done.status.code(), done.stdout.len()),
            (Some(1), 0),
            "{err}"
        );
        assert!(
            err.starts_with("pe-stacks: -: ") && err.contains(message),
            "{err}"
        );
    }
}

/// The tool on a recording in each way that it can be given: by its path, as standard input that is the file, and as
/// standard input that is a pipe.
fn given(folder: &Folder, maps: &str, recording: &[u8]) -> [Output; 3] {
    let path = folder.write("perf.data", recording);
    let by_path = tool().args(["--maps", maps, &path]).output().unwrap();
    let redirected = tool()
        .args(["--maps", maps, "-"])
        .stdin(File::open(&path).unwrap())
        .output()
        .unwrap();
    [by_path, redirected, from_stdin(maps, recording)]
}

fn pipe_line(samples: usize) -> String {
    format!(
        "\nthe input ended after {samples} samples, and a recording in the format of a pipe doesn't say whether it is complete\n\n"
    )
}

#[test]
fn a_pipe_cut_at_any_byte_is_never_reported_as_complete() {
    let folder = Folder::new("cuts");
    let maps = folder.maps(&hot_dll());
    let sample = sample(SECOND, RUNNING, &[AFTER_EAX]);
    // Every kind of record that perf writes among samples, each after one, and the mark of a finished pass.
    let mut records = Vec::new();
    for (kind, body) in [
        (3, &[0; 16][..]),
        (68, &[]),
        (2, &[0; 16]),
        (10, &[0; 72]),
        (4, &[0; 24]),
        (7, &[0; 24]),
        (5, &[0; 24]),
        (68, &[]),
        (13, &[0; 8]),
    ] {
        records.extend([(9, sample.clone()), (kind, record(kind, body))]);
    }
    let whole = piped(&[(PLAIN, 0)], b"");
    let mut whole = whole[..whole.len() - 8].to_vec();
    let start = whole.len();
    // Where each record ends, its kind and how many samples there are up to it.
    let mut ends = vec![(start, 0, 0)];
    for (kind, bytes) in &records {
        whole.extend(bytes);
        let samples = ends.last().unwrap().2 + usize::from(*kind == 9);
        ends.push((whole.len(), *kind, samples));
    }
    for length in 0..=whole.len() {
        let read = ends.iter().rev().find(|end| end.0 <= length);
        let (samples, complete, in_sample) =
            read.map_or((0, false, false), |&(end, kind, samples)| {
                let whole = end == length;
                (samples, whole && kind != 9, whole && kind == 9)
            });
        for done in given(&folder, &maps, &whole[..length]) {
            let out = String::from_utf8(done.stdout).unwrap();
            let err = String::from_utf8(done.stderr).unwrap();
            if samples == 0 {
                assert_eq!(
                    (done.status.code(), out.as_str()),
                    (Some(1), ""),
                    "{length} {err}"
                );
                continue;
            }
            // Status 0 says that what came was read, and the line that this isn't the whole recording for sure.
            assert_eq!(
                done.status.code(),
                Some(i32::from(!complete)),
                "{length} {err}"
            );
            assert!(
                out.starts_with(&format!("{samples} samples of 32-bit code\n")),
                "{length} {out}"
            );
            assert!(out.contains(&pipe_line(samples)), "{length} {out}");
            assert_eq!(out.matches("the input ended").count(), 1, "{length} {out}");
            for (line, expected) in [
                (UNFINISHED, !complete && !in_sample),
                (ENDS_IN_SAMPLE, in_sample),
            ] {
                assert_eq!(err.contains(line), expected, "{length} {err}");
                assert_eq!(out.contains(line), expected, "{length} {out}");
            }
        }
    }
    // A compressed block ends as samples do, whatever it holds, and the mark after it as any mark.
    let block = record(81, &[&FRAME[..], &blocks(&sample)].concat());
    for (data, code) in [(block.clone(), 1), ([block, record(68, b"")].concat(), 0)] {
        let recording = [&whole[..start], &data].concat();
        for done in given(&folder, &maps, &recording) {
            let out = String::from_utf8(done.stdout).unwrap();
            assert_eq!(done.status.code(), Some(code), "{out}");
            assert!(out.contains(&pipe_line(1)), "{out}");
        }
    }
}

#[test]
fn a_file_says_where_it_ends_and_has_no_line_about_it() {
    let folder = Folder::new("file-cuts");
    let maps = folder.maps(&hot_dll());
    let data = [one(), record(68, b""), one()].concat();
    let events = recording(&data);
    let data_end = events.len();
    // Features in two words of the header, one of them without bytes.
    let whole = with_sections(events, &[(2, b"ids"), (12, b""), (70, b"last")]);
    for length in 0..=whole.len() {
        let [by_path, redirected, pipe] = given(&folder, &maps, &whole[..length]);
        let out = String::from_utf8(by_path.stdout).unwrap();
        let err = String::from_utf8(by_path.stderr).unwrap();
        assert!(!out.contains("the input end"), "{out}");
        if length == whole.len() {
            assert_eq!(
                (by_path.status.code(), err.as_str()),
                (Some(0), ""),
                "{out}"
            );
        } else if length < data_end {
            assert_eq!(
                (by_path.status.code(), out.as_str()),
                (Some(1), ""),
                "{length} {err}"
            );
        } else {
            assert_eq!(by_path.status.code(), Some(1), "{length} {err}");
            assert!(
                out.starts_with(&format!("2 samples of 32-bit code\n{CUT_FILE}\n")),
                "{length} {out}"
            );
            assert!(err.ends_with(&format!(": {CUT_FILE}\n")), "{length} {err}");
        }
        // Standard input takes no file that perf wrote, whole or not.
        for done in [redirected, pipe] {
            assert_eq!(
                (done.status.code(), done.stdout.len()),
                (Some(1), 0),
                "{length}"
            );
        }
    }

    // A section without bytes can be nowhere, and perf leaves unused room in the table.
    let mut nowhere = with_sections(recording(&data), &[(2, b""), (12, b"kept")]);
    nowhere[data_end..data_end + 8].fill(0);
    nowhere.extend([0; 16]);
    report(&folder, &nowhere, &[]);

    // Sections that the header places past the end, also with a sum that doesn't fit in the field.
    let mut past = whole.clone();
    past[data_end..data_end + 16].copy_from_slice(&words(&[u64::MAX, 2]));
    let mut types = recording(&data);
    types[56..72].copy_from_slice(&words(&[data_end as u64, 1]));
    for cut in [past, types] {
        let (out, _) = expect(1, &["--maps", &maps, &folder.write("perf.data", &cut)]);
        assert!(out.contains(CUT_FILE), "{out}");
    }

    // A file that perf didn't finish says so in its header, and has nothing after the data.
    let killed = unfinished(recording(&data));
    let (out, _) = expect(
        1,
        &[
            "--maps",
            &maps,
            &folder.write("perf.data", &killed[..killed.len() - 5]),
        ],
    );
    assert!(
        out.contains("perf didn't finish") && !out.contains("the input ended"),
        "{out}"
    );
}

/// An image where every other address follows a call, with one long name before all of them.
fn many_calls(name: &[u8]) -> Vec<u8> {
    image(&b"\xff\xd0".repeat((1 << 20) + 9), &[CODE], &[(name, 0)])
}

/// Samples that share the return addresses out, `each` to a sample.
fn samples_of(kind: u64, addresses: u32, each: usize) -> Vec<u8> {
    let addresses: Vec<u32> = (1..=addresses).map(|i| BASE + CODE + 2 * i).collect();
    addresses
        .chunks(each)
        .flat_map(|stack| sample_of(kind, 0, SECOND, 0, stack))
        .collect()
}

/// Samples with 8,000 return addresses each, every one a path of its own.
fn long_paths(samples: u32) -> Vec<u8> {
    let stack = |i| {
        (i + 1..i + 8001)
            .map(|n| BASE + CODE + 2 * n)
            .collect::<Vec<u32>>()
    };
    let all = (0..samples).flat_map(|i| sample(SECOND, 0, &stack(i)));
    recording(&all.collect::<Vec<u8>>())
}

#[test]
fn the_maps_and_the_images_have_limits() {
    let folder = Folder::new("limits-of-images");
    let data = folder.write("perf.data", recording(&one()));
    let maps = folder.write("maps", "");
    File::options()
        .write(true)
        .open(&maps)
        .unwrap()
        .set_len((1 << 26) + 1)
        .unwrap();
    fails(
        &["--maps", &maps, &data],
        "maps: larger than 67108864 bytes",
    );

    let lines: String = (0..4097)
        .map(|i| line(i << 16, &format!("/nowhere/{i}.dll")))
        .collect();
    fails(
        &["--maps", &folder.write("maps", lines), &data],
        "maps: more than 4096 PE images",
    );

    let long = line(BASE, &format!("/{}.dll", "\u{1b}".repeat(4096)));
    fails(
        &["--maps", &folder.write("maps", long), &data],
        "maps: a path longer than 4096 bytes",
    );

    // The table of the sections goes on through the rest of the file.
    let mut sections = hot_dll();
    sections.resize(0x178 + 40 * 513, 0);
    sections[0x86..0x88].copy_from_slice(&512u16.to_le_bytes());
    expect(0, &["--maps", &folder.maps(&sections), &data]);
    sections[0x86..0x88].copy_from_slice(&513u16.to_le_bytes());
    let (out, err) = expect(1, &["--maps", &folder.maps(&sections), &data]);
    assert_eq!(out, "");
    assert!(err.contains("couldn't read 1 of the 1 images"), "{err}");

    let exports: Vec<u32> = (0..(1 << 20) + 1).map(|i| CODE + i).collect();
    let maps = folder.maps(&image(&hot_code(), &exports, &[]));
    let (out, _) = expect(0, &["--maps", &maps, &data]);
    assert!(
        out.ends_with(
            "ip hot.dll!hot.dll+1041  <  hot.dll!hot.dll+1022  <  hot.dll!hot.dll+1008\n"
        ),
        "{out}"
    );

    let exports: Vec<u32> = (0..1 << 20).map(|i| CODE + i).collect();
    let hot = folder.write("hot.dll", image(&hot_code(), &exports, &[]));
    let mut lines = String::new();
    for i in 0..5 {
        let link = hot.replace("hot.dll", &format!("{i}.dll"));
        symlink(&hot, &link).unwrap();
        lines += &line(i << 16, &link);
    }
    fails(
        &["--maps", &folder.write("maps", lines), &data],
        "maps: more than 4194304 exports in the PE images",
    );
}

#[test]
fn the_counts_have_limits() {
    let folder = Folder::new("limits-of-counts");
    let maps = folder.maps(&many_calls(b"a"));
    let refused = |maps: &str, data: Vec<u8>, message: &str| {
        let data = folder.write("perf.data", data);
        fails(&["--maps", maps, &data], message);
    };
    refused(
        &maps,
        recording(&samples_of(PLAIN, (1 << 20) + 8, 8000)),
        "perf.data: too many different frames",
    );
    let kind = TIME | STACK_USER;
    let seconds: Vec<u8> = (0..=1 << 20)
        .flat_map(|i| sample_of(kind, 0, i * SECOND, 0, &[]))
        .collect();
    refused(
        &maps,
        recording_of(&[(kind, 0)], &seconds),
        "samples in too many different seconds",
    );
    let kind = TID | STACK_USER;
    let mut processes = sample_of(kind, 0, 0, 0, &[]).repeat((1 << 20) + 1);
    let size = processes.len() / ((1 << 20) + 1);
    (0..=1 << 20).for_each(|i| put(&mut processes, size * i as usize + 8, i));
    refused(
        &maps,
        recording_of(&[(kind, 0)], &processes),
        "samples of too many different processes",
    );
    // Pairs of 1,025 return addresses, each pair another path.
    let address = |i: u32| BASE + CODE + 8 + 2 * i;
    let paths: Vec<u8> = (0..1025 * 1025)
        .flat_map(|i| sample_of(STACK_USER, 0, 0, 0, &[address(i / 1025), address(i % 1025)]))
        .collect();
    refused(
        &maps,
        recording_of(&[(STACK_USER, 0)], &paths),
        "too many different paths, use a smaller --depth",
    );
    let data = folder.write("perf.data", long_paths((1 << 24) / 8000 + 1));
    fails(
        &["--maps", &maps, &data, "--depth", "8000"],
        "too many different paths, use a smaller --depth",
    );
    let maps = folder.maps(&many_calls(&[b'a'; 4095]));
    refused(
        &maps,
        recording(&samples_of(PLAIN, 33_000, 8000)),
        "too many different frames",
    );
}

#[test]
fn the_report_has_a_limit() {
    let folder = Folder::new("limit-of-report");
    let maps = folder.maps(&many_calls(&[b'a'; 4095]));
    // Each frame has 4 KB of text, so each path has 32 MB.
    let data = folder.write("perf.data", long_paths(40));
    let args = ["--maps", &maps, &data, "--depth", "8000", "--top", "40"];
    fails(&args, "the report passes 1 GiB");
}

#[test]
fn an_output_that_is_only_for_reading_is_an_error() {
    let folder = Folder::new("read-only");
    let maps = folder.maps(&hot_dll());
    let data = folder.write("perf.data", recording(&one()));
    let read_only = folder.write("read-only", b"");
    for args in [&["--maps", &maps, &data][..], &["--help"], &["--version"]] {
        let stdout = File::open(&read_only).unwrap();
        let done = tool().args(args).stdout(stdout).output().unwrap();
        assert_eq!(done.status.code(), Some(1), "{args:?}");
        let message = b"pe-stacks: can't write the output: ";
        assert!(done.stderr.starts_with(message), "{args:?}");
    }
}

/// The line about the images left out goes with the report, so 0 doesn't stay when stderr refuses it.
#[test]
fn a_message_that_stderr_refuses_is_a_failure() {
    let folder = Folder::new("lost");
    let image = folder.write("hot.dll", hot_dll());
    let gone = format!("{image}.gone.dll");
    let maps = folder.write("maps", line(BASE, &image) + &line(2 * BASE, &gone));
    let args = [
        "--maps",
        &maps,
        &folder.write("perf.data", recording(&one())),
    ];
    let (out, err) = expect(0, &args);
    assert!(err.contains("couldn't read 1 of the 2 images"), "{err}");
    let full = File::options().write(true).open("/dev/full").unwrap();
    let done = tool().args(args).stderr(full).output().unwrap();
    assert_eq!(
        (done.status.code(), done.stdout),
        (Some(1), out.into_bytes())
    );
    // A stream that the caller closed isn't one that refuses.
    let mut shell = Command::new("sh");
    shell.args([
        "-c",
        "exec \"$0\" \"$@\" 2>&-",
        env!("CARGO_BIN_EXE_pe-stacks"),
    ]);
    assert_eq!(shell.args(args).output().unwrap().status.code(), Some(0));
}
