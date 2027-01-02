//! Installers that no compiler makes, built here in format 6.4.2 without compression, and read by the executable.

// The helpers aren't tests, so clippy.toml doesn't cover them.
#![allow(clippy::indexing_slicing, clippy::unwrap_used)]

use std::ffi::OsStr;
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};

use sha2::Digest as _;

/// How the chunks are compressed, by the number that the metadata has for it.
#[derive(Clone, Copy, PartialEq)]
enum Method {
    Stored = 0,
    Bzip2 = 2,
    Lzma = 3,
    Lzma2 = 4,
}

#[derive(Clone)]
struct File {
    name: String,
    /// Where the chunk is, and where the file is inside it.
    chunk: u32,
    start: u64,
    size: u64,
    chunk_size: u64,
    /// Whether it is another entry for the data of the file before it.
    repeated: bool,
    /// Whether Setup installs it with a wrong hash.
    unchecked: bool,
    encrypted: bool,
    method: Method,
    /// SHA-256 of its content.
    digest: [u8; 32],
}

fn file(name: &str, chunk: u32, size: u64) -> File {
    File {
        name: name.to_owned(),
        chunk,
        start: 0,
        size,
        chunk_size: size,
        repeated: false,
        unchecked: false,
        encrypted: false,
        method: Method::Stored,
        digest: [0; 32],
    }
}

fn checked(data: &[u8]) -> Vec<u8> {
    [&crc32fast::hash(data).to_le_bytes(), data].concat()
}

fn block(data: &[u8]) -> Vec<u8> {
    let pieces: Vec<u8> = data.chunks(4096).flat_map(checked).collect();
    let head = [&(pieces.len() as u32).to_le_bytes()[..], &[0]].concat();
    [checked(&head), pieces].concat()
}

/// Both blocks of metadata, behind the ID of their format.
fn stored(data: &[u8], locations: &[u8]) -> Vec<u8> {
    let mut id = b"Inno Setup Setup Data (6.4.2)".to_vec();
    id.resize(64, 0);
    [id, block(data), block(locations)].concat()
}

/// The metadata of an installer.
fn setup(files: &[File]) -> Vec<u8> {
    let count = (files.len() as i32).to_le_bytes();
    let mut fixed = [0; 177];
    // The counts of the files and of their locations.
    fixed[7 * 4..8 * 4].copy_from_slice(&count);
    fixed[8 * 4..9 * 4].copy_from_slice(&count);
    // The password is "a", with a salt and a nonce of zeros and one iteration.
    fixed[94..98].copy_from_slice(b"\x60\x66\x5A\x52");
    fixed[114] = 1;
    if let Some(file) = files.iter().find(|file| file.method != Method::Stored) {
        fixed[160] = file.method as u8;
    }
    let mut data = vec![0; 4 * (33 + 4)];
    data.extend(fixed);
    let mut locations = Vec::new();
    for (index, file) in files.iter().enumerate() {
        let name: Vec<u8> = file
            .name
            .encode_utf16()
            .flat_map(u16::to_le_bytes)
            .collect();
        data.extend([0; 4]); // the source
        data.extend((name.len() as u32).to_le_bytes());
        data.extend(name);
        data.extend([0; 4 * 8 + 20]);
        data.extend((index as u32 - u32::from(file.repeated)).to_le_bytes());
        data.extend([0; 40 - 24]);
        data.extend([u8::from(file.unchecked) << 7, 0, 0]);
        let start = locations.len();
        locations.extend([0; 8]); // slices
        locations.extend(file.chunk.to_le_bytes());
        for number in [file.start, file.size, file.chunk_size] {
            locations.extend(number.to_le_bytes());
        }
        locations.extend(file.digest);
        locations.resize(start + 87, 0);
        let is_compressed = file.method != Method::Stored;
        locations[start + 84] = u8::from(file.encrypted) << 6 | u8::from(is_compressed) << 7;
    }
    data.extend([0; 8]); // no wizard images
    if files.iter().any(|file| file.method == Method::Bzip2) {
        data.extend([0; 4]); // an empty DLL that decompresses
    }
    stored(&data, &locations)
}

/// The offset table of an installer whose metadata and data start at these positions.
fn table(setup: usize, data: usize) -> Vec<u8> {
    let mut table = b"rDlPtS\xcd\xe6\xd7\x7b\x0b\x2a\x02\0\0\0".to_vec();
    table.resize(40, 0);
    table.extend((setup as u64).to_le_bytes());
    table.extend((data as u64).to_le_bytes());
    table.resize(60, 0);
    let check = crc32fast::hash(&table);
    table.extend(check.to_le_bytes());
    table
}

/// Puts a size for the whole installer in the table at this position.
fn announce(mut data: Vec<u8>, at: usize, total: usize) -> Vec<u8> {
    data[at + 16..at + 24].copy_from_slice(&(total as u64).to_le_bytes());
    let check = crc32fast::hash(&data[at..at + 60]);
    data[at + 60..at + 64].copy_from_slice(&check.to_le_bytes());
    data
}

/// A file without PE headers. The chunks are what comes after `zlb`, each at the position that its files have.
fn installer(files: &[File], chunks: &[u8]) -> Vec<u8> {
    let setup = setup(files);
    let whole = [table(64, 64 + setup.len()), setup, chunks.to_vec()].concat();
    let size = whole.len();
    announce(whole, 0, size)
}

/// A program with its table in resource 11111, which is in the section at 0x1000. The section at 0x2000 holds the other
/// data directories, which are relocations and thread-local storage.
fn program(wide: bool, relocations: &[u8], tls_index: u32) -> Vec<u8> {
    program_with(&[], &[], wide, relocations, tls_index)
}

/// The same, with files and their chunks at the end.
fn program_with(
    files: &[File],
    chunks: &[u8],
    wide: bool,
    relocations: &[u8],
    tls_index: u32,
) -> Vec<u8> {
    const RESOURCES: usize = 0x400;
    const OTHER: usize = 0x600;
    let base = 0x40_0000;
    let mut data = vec![0; 0x800];
    let mut put = |at: usize, raw: &[u8]| data[at..at + raw.len()].copy_from_slice(raw);
    let word = |number: usize| (number as u32).to_le_bytes();
    let extra = if wide { 16 } else { 0 };
    put(0, b"MZ");
    put(0x3C, &word(0x40));
    put(0x40, b"PE\0\0\x4C\x01\x02\0");
    put(0x54, &[224 + extra as u8, 0]);
    put(0x58, if wide { b"\x0B\x02" } else { b"\x0B\x01" });
    put(0x40 + if wide { 48 } else { 52 }, &word(base));
    put(0x40 + 56, &word(0x1000));
    put(0x40 + 60, &word(0x200));
    let directories = 0x40 + 120 + extra;
    put(directories - 4, &word(16));
    put(directories + 8 * 2, &[word(0x1000), word(0x200)].concat());
    if !relocations.is_empty() {
        let place = [word(0x2000), word(relocations.len())];
        put(directories + 8 * 5, &place.concat());
        put(OTHER, relocations);
    }
    if tls_index != 0 {
        put(directories + 8 * 9, &[word(0x2100), word(24)].concat());
        let index = base + tls_index as usize;
        put(OTHER + 0x100 + if wide { 16 } else { 8 }, &word(index));
    }
    for (index, (start, at)) in [(0x1000, RESOURCES), (0x2000, OTHER)]
        .into_iter()
        .enumerate()
    {
        let section = [word(0x200), word(start), word(0x200), word(at)];
        put(0x40 + 24 + 224 + extra + 40 * index + 8, &section.concat());
    }
    // One entry in each level of the directory, by type, name and language.
    for (level, (number, next)) in [(10, 0x8000_0018), (11111, 0x8000_0030), (0, 0x48)]
        .into_iter()
        .enumerate()
    {
        let entry = [vec![0, 0, 1, 0], word(number).to_vec(), word(next).to_vec()];
        put(RESOURCES + 0x18 * level + 12, &entry.concat());
    }
    put(RESOURCES + 0x48, &[word(0x1100), word(64)].concat());
    let setup = setup(files);
    put(RESOURCES + 0x100, &table(0x800, 0x800 + setup.len()));
    let whole = [data, setup, chunks.to_vec()].concat();
    let size = whole.len();
    announce(whole, RESOURCES + 0x100, size)
}

/// A folder of its own for each test, removed at the end.
struct Folder(PathBuf);

impl Folder {
    fn new(test: &str) -> Self {
        let name = format!("inno-unpack-{test}-{}", std::process::id());
        let path = std::env::temp_dir().join(name);
        fs::create_dir(&path).unwrap();
        Folder(path)
    }

    fn write(&self, name: &str, data: &[u8]) -> PathBuf {
        let path = self.0.join(name);
        fs::write(&path, data).unwrap();
        path
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run(args: &[&OsStr]) -> Output {
    let tool = env!("CARGO_BIN_EXE_inno-unpack");
    Command::new(tool).args(args).output().unwrap()
}

/// Runs a command on an installer and returns the exit code, stdout and the last line of stderr.
fn read(folder: &Folder, command: &str, data: &[u8]) -> (Option<i32>, String, String) {
    let path = folder.write("setup.exe", data);
    let target = folder.0.join("out");
    let mut args = vec![command.as_ref(), path.as_os_str()];
    if command == "extract" {
        args.push(target.as_os_str());
    }
    let output = run(&args);
    let text = |raw: Vec<u8>| String::from_utf8(raw).unwrap();
    let last = text(output.stderr).lines().last().map(str::to_owned);
    let message = last
        .unwrap_or_default()
        .replace(&path.display().to_string(), "FILE");
    (output.status.code(), text(output.stdout), message)
}

#[test]
fn chunks_that_overlap_are_read() {
    let folder = Folder::new("overlap");
    // They have no digest to match.
    let files = [file("a", 0, 8), file("b", 8, 4)].map(|file| File {
        unchecked: true,
        ..file
    });
    let data = installer(&files, b"zlb\x1a\x07\x07\x07\x07zlb\x1a\x09\x09\x09\x09");
    assert_eq!(read(&folder, "extract", &data).0, Some(1));
    let written = |name| fs::read(folder.0.join("out").join(name)).unwrap();
    assert_eq!(written("a"), b"\x07\x07\x07\x07zlb\x1a");
    assert_eq!(written("b"), [9; 4]);
}

#[test]
fn a_file_without_encryption_is_read_with_and_without_the_password() {
    let folder = Folder::new("plain");
    let files = [file("a", 0, 4), file("b", 8, 4)].map(|file| File {
        encrypted: file.name == "a",
        unchecked: true,
        ..file
    });
    let data = installer(&files, b"zlb\x1a\xab\x53\xba\xf8zlb\x1a\x09\x09\x09\x09");
    let written = |name| fs::read(folder.0.join("out").join(name)).ok();
    assert_eq!(read(&folder, "extract", &data).0, Some(1));
    assert_eq!([written("a"), written("b")], [None, Some(vec![9; 4])]);
    let [path, out] = ["setup.exe", "out"].map(|name| folder.0.join(name));
    let [command, option, password] = ["extract", "--password", "a"].map(OsStr::new);
    let output = run(&[command, path.as_ref(), out.as_ref(), option, password]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        [written("a"), written("b")],
        [7, 9].map(|byte| Some(vec![byte; 4]))
    );
}

#[test]
fn a_chunk_shorter_than_its_file_is_an_error() {
    let folder = Folder::new("short");
    let short = File {
        chunk_size: 7,
        ..file("a", 0, 8)
    };
    let data = installer(&[short], b"zlb\x1a\x07\x07\x07\x07\x07\x07\x07\x07");
    let (code, _, message) = read(&folder, "extract", &data);
    assert_eq!(code, Some(2));
    assert_eq!(
        message,
        "inno-unpack: 1 files can't be read and weren't written, the first one because a chunk ends before the files it \
         holds"
    );
}

#[test]
fn data_that_files_share_has_a_limit() {
    let folder = Folder::new("shared");
    const LIMIT: u64 = 1 << 32;
    let sized = |name, chunk, chunk_size| File {
        chunk_size,
        ..file(name, chunk, 1)
    };
    for (more, refused) in [(0, false), (1, true)] {
        // The last byte of a chunk, twice.
        let last = File {
            start: LIMIT - 1 + more,
            ..file("last", 0, 1)
        };
        // Two chunks inside another, each with its size and the byte that its file has.
        let inside = [sized("a", 12, 1), sized("b", 50, LIMIT - 3 + more)];
        // The first byte of a chunk, twice.
        let first = sized("first", 0, LIMIT + more);
        for files in [
            vec![last.clone(), last],
            vec![first.clone(), first],
            [&[sized("around", 0, 100)], &inside[..]].concat(),
        ] {
            let (code, _, message) = read(&folder, "extract", &installer(&files, b"zlb\x1a"));
            assert_eq!(code, Some(2));
            assert_eq!(message.contains("overlap"), refused, "{message}");
            assert_eq!(fs::read_dir(folder.0.join("out")).unwrap().count(), 0);
        }
    }
}

#[test]
fn files_that_disagree_on_their_chunk_are_refused() {
    let folder = Folder::new("disagree");
    let chunk = [b"zlb\x1a", &[7; 8][..]].concat();
    let whole = file("a", 0, 8);
    let shorter = File {
        size: 4,
        ..file("b", 0, 8)
    };
    let other = file("b", 0, 4);
    for (second, code) in [(shorter, 1), (other, 2)] {
        let data = installer(&[whole.clone(), second], &chunk);
        let result = read(&folder, "extract", &data);
        assert_eq!(result.0, Some(code));
        let refused = result.2.ends_with("don't agree on how it is stored");
        assert_eq!(refused, code == 2, "{}", result.2);
    }
}

#[test]
fn one_entry_that_setup_does_not_check_is_enough_to_keep_a_file() {
    let folder = Folder::new("unchecked");
    let first = file("a", 0, 8);
    let data = |unchecked| {
        let second = File {
            repeated: true,
            unchecked,
            ..first.clone()
        };
        installer(
            &[first.clone(), second],
            b"zlb\x1a\x07\x07\x07\x07\x07\x07\x07\x07",
        )
    };
    let out = folder.0.join("out");
    assert_eq!(read(&folder, "extract", &data(false)).0, Some(1));
    assert_eq!(fs::read_dir(&out).unwrap().count(), 0);
    assert_eq!(read(&folder, "extract", &data(true)).0, Some(1));
    assert_eq!(fs::read(out.join("a")).unwrap(), [7; 8]);
}

#[test]
fn the_installer_is_not_replaced_by_one_of_its_files() {
    let folder = Folder::new("itself");
    let data = installer(&[file("setup.exe", 0, 0)], b"zlb\x1a");
    let path = folder.write("setup.exe", &data);
    let output = run(&["extract".as_ref(), path.as_os_str(), folder.0.as_os_str()]);
    assert_eq!(output.status.code(), Some(2));
    let message = String::from_utf8(output.stderr).unwrap();
    assert!(
        message.contains("destination is the installer itself"),
        "{message}"
    );
    assert_eq!(fs::read(&path).unwrap(), data);
}

#[test]
fn a_destination_longer_than_any_path_is_refused() {
    let folder = Folder::new("long");
    let chunk = b"zlb\x1a";
    let read = |size| {
        let files = [file(&"/".repeat(size), 0, 0)];
        read(&folder, "extract", &installer(&files, chunk))
    };
    assert_eq!(read(0x7FFF).0, Some(1));
    let message = "inno-unpack: FILE: a destination of 32768 characters is longer than any path";
    let refused = (Some(2), String::new(), message.to_owned());
    assert_eq!(read(0x8000), refused);
}

#[test]
fn more_entries_than_an_installer_has_are_refused() {
    let folder = Folder::new("entries");
    // Languages, which info counts, messages, which are only checked, and the locations of the files.
    for (kind, limit) in [(0, 1 << 20), (1, 1 << 24), (8, 1 << 20)] {
        for (count, refused) in [(limit, false), (limit + 1, true)] {
            let mut data = vec![0; 4 * (33 + 4) + count];
            let at = 4 * (33 + 4) + 4 * kind;
            data[at..at + 4].copy_from_slice(&(count as u32).to_le_bytes());
            let data = [table(64, 0), stored(&data, &[])].concat();
            let (code, _, message) = read(&folder, "info", &data);
            // The entries aren't there, so the other count is an error as well.
            assert_eq!(code, Some(2));
            let end = format!("{count} entries are more than an installer has");
            assert_eq!(message.ends_with(&end), refused, "{message}");
        }
    }
}

#[test]
fn locations_that_are_not_the_ones_announced_are_refused() {
    let folder = Folder::new("locations");
    let mut data = vec![0; 4 * (33 + 4) + 177 + 8];
    data[4 * (33 + 4) + 4 * 8] = 1;
    for (size, expected) in [(87, Some(0)), (0, Some(2)), (88, Some(2))] {
        let data = [table(64, 0), stored(&data, &vec![0; size])].concat();
        let (code, _, message) = read(&folder, "info", &data);
        assert_eq!(code, expected, "{message}");
        let refused = message.contains("bytes of file locations for 1 entries");
        assert_eq!(refused, size != 87, "{message}");
    }
}

#[test]
fn info_names_only_some_of_the_tables_that_are_not_used() {
    let folder = Folder::new("tables");
    let shown = |count| {
        let data = installer(&[], &table(0, 0).repeat(count));
        let (code, out, _) = read(&folder, "info", &data);
        assert_eq!(code, Some(0));
        let mut lines = out.lines().filter(|line| line.starts_with("offset table"));
        (lines.clone().count(), lines.next_back().unwrap().to_owned())
    };
    let (count, last) = shown(20);
    assert_eq!(count, 20);
    assert!(last.contains("another one at"), "{last}");
    let (count, last) = shown(21);
    assert_eq!(count, 21);
    assert!(
        last.contains("21 that this installer doesn't use"),
        "{last}"
    );
}

#[test]
fn a_program_that_windows_changes_before_its_loader_runs_is_refused() {
    let folder = Folder::new("loader");
    let relocations = |page: u32, entries: &[u16]| {
        let size = 8 + 2 * entries.len() as u32;
        let mut raw = [page.to_le_bytes(), size.to_le_bytes()].concat();
        raw.extend(entries.iter().flat_map(|entry| entry.to_le_bytes()));
        raw
    };
    const WRITES: &str = "it writes over the resources when it loads the program";
    const UNUSUAL: &str = "the relocations are unusual";
    let mut cut = relocations(0x2000, &[0, 0]);
    cut[4] = 13;
    for (relocations, tls_index, problem) in [
        (vec![], 0, ""),
        (relocations(0x2000, &[0x3010, 0xA020, 0]), 0x2180, ""),
        // The entry that fills the block up writes nothing.
        (relocations(0x1000, &[0, 0]), 0, ""),
        (relocations(0x1000, &[0x3000]), 0, WRITES),
        (relocations(0x1000, &[0x31FF]), 0, WRITES),
        (relocations(0x1000, &[0x3200]), 0, ""),
        // One of 8 bytes that starts before the section.
        (relocations(0, &[0xAFFB]), 0, WRITES),
        (relocations(0, &[0x3FFB]), 0, ""),
        (cut, 0, UNUSUAL),
        (vec![0; 8], 0, UNUSUAL),
        (vec![], 0x1100, WRITES),
    ] {
        for wide in [false, true] {
            let data = program(wide, &relocations, tls_index);
            let (code, _, message) = read(&folder, "list", &data);
            let expected = if problem.is_empty() { Some(0) } else { Some(2) };
            assert_eq!(code, expected, "{relocations:x?} {tls_index:#x} {message}");
            assert!(message.ends_with(problem), "{message}");
        }
    }
    // The size of the relocations, past what this tool reads.
    let mut data = program(false, &relocations(0x2000, &[0, 0]), 0);
    data[0xE4..0xE8].copy_from_slice(&((1_u32 << 24) + 1).to_le_bytes());
    let (code, _, message) = read(&folder, "list", &data);
    assert_eq!(code, Some(2));
    assert!(message.ends_with(UNUSUAL), "{message}");
    // The last level of the resource directory in the other section, where the check above wouldn't look.
    let mut data = program(false, &[], 0);
    data.copy_within(0x430..0x448, 0x700);
    data[0x42C..0x430].copy_from_slice(&0x8000_1100_u32.to_le_bytes());
    let (code, _, message) = read(&folder, "list", &data);
    assert_eq!(code, Some(2));
    assert!(message.ends_with("of its section"), "{message}");
}

#[test]
fn an_error_after_the_first_line_is_in_the_output_too() {
    let folder = Folder::new("cut-short");
    let setup = setup(&[]);
    let mut table = table(64, 0);
    // The engine is after the metadata, and the table has another size and checksum for it.
    table[24..32].copy_from_slice(&(64 + setup.len() as u64).to_le_bytes());
    let check = crc32fast::hash(&table[..60]);
    table[60..].copy_from_slice(&check.to_le_bytes());
    let path = folder.write("setup.exe", &[table, setup, block(b"engine")].concat());
    let target = folder.0.join("engine.exe");
    let output = run(&["engine".as_ref(), path.as_os_str(), target.as_os_str()]);
    assert_eq!(output.status.code(), Some(2));
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.starts_with("size\t6 of 0 expected\n"), "{text}");
    let last = text.lines().last().unwrap();
    assert!(last.starts_with("incomplete\t"), "{last}");
    assert!(last.ends_with("nothing was written"), "{last}");
    assert!(!target.exists());
}

#[test]
fn a_program_that_windows_may_read_in_another_way_is_refused() {
    let folder = Folder::new("another-way");
    let good = program(false, &[], 0);
    assert_eq!(read(&folder, "list", &good).0, Some(0));
    for (at, number, problem) in [
        // The first section goes past the start of the second.
        (0x140, 0x1001_u32, "the sections have an unusual layout"),
        // Windows would read it from the start of that sector.
        (0x14C, 0x401, "the sections have an unusual layout"),
        // A type whose low 16 bits are the ones of the table.
        (0x410, 0x1_000A, "the resource directory isn't sorted"),
    ] {
        let mut data = good.clone();
        data[at..at + 4].copy_from_slice(&number.to_le_bytes());
        let (code, _, message) = read(&folder, "list", &data);
        assert_eq!(code, Some(2));
        assert!(message.ends_with(problem), "{message}");
    }
    // Without resource 11111. A table with a wrong checksum isn't taken for the one of a modified build.
    let mut data = good;
    data[0x428..0x42C].copy_from_slice(&11112_u32.to_le_bytes());
    for problem in [
        "and Windows wouldn't use the one at 0x500",
        "this isn't an Inno Setup 5.1.5 or newer installer",
    ] {
        let (code, _, message) = read(&folder, "list", &data);
        assert_eq!(code, Some(2));
        assert!(message.ends_with(problem), "{message}");
        data[0x53C] ^= 1;
    }
}

#[cfg(target_os = "linux")]
#[test]
fn a_message_that_is_lost_is_not_a_success() {
    let folder = Folder::new("lost-message");
    let whole = installer(&[], b"data");
    let size = whole.len();
    let path = folder.write("setup.exe", &announce(whole, 0, size + 1));
    for (stderr, expected) in [("/dev/null", 0), ("/dev/full", 2)] {
        let stderr = fs::File::options().write(true).open(stderr).unwrap();
        let mut list = Command::new(env!("CARGO_BIN_EXE_inno-unpack"));
        let status = list.arg("list").arg(&path).stderr(stderr).status().unwrap();
        assert_eq!(status.code(), Some(expected));
    }
}

/// The failure is told in one line, and the folder that `extract` filled stays.
#[cfg(unix)]
#[test]
fn an_output_that_is_only_open_for_reading_is_not_a_success() {
    let folder = Folder::new("output-for-reading");
    let files = [File {
        unchecked: true,
        ..file("a", 0, 4)
    }];
    let path = folder.write("setup.exe", &installer(&files, b"zlb\x1adata"));
    let (setup, out) = (path.as_os_str(), folder.0.join("out"));
    let word = OsStr::new;
    for args in [
        &[word("--help")][..],
        &[word("--version")],
        &[word("info"), setup],
        &[word("list"), setup],
        &[word("extract"), setup, out.as_os_str()],
    ] {
        let mut tool = Command::new(env!("CARGO_BIN_EXE_inno-unpack"));
        let stdout = fs::File::open("/dev/null").unwrap();
        let output = tool.args(args).stdout(stdout).output().unwrap();
        let message = String::from_utf8(output.stderr).unwrap();
        assert_eq!(output.status.code(), Some(2), "{args:?} {message}");
        assert_eq!(
            message.matches("can't write the output").count(),
            1,
            "{message}"
        );
    }
    assert_eq!(fs::read(out.join("a")).unwrap(), b"data");
}

/// The version in Python has no `--version`, so this is what tells which of the two runs.
#[test]
fn version_names_the_rust_version() {
    let mut tool = Command::new(env!("CARGO_BIN_EXE_inno-unpack"));
    let output = tool.arg("--version").output().unwrap();
    let expected = concat!("inno-unpack ", env!("CARGO_PKG_VERSION"), " (Rust)\n");
    assert_eq!(output.stdout, expected.as_bytes());
    assert_eq!((output.status.code(), output.stderr), (Some(0), Vec::new()));
}

/// Who closes stdout doesn't want the output, so that isn't an error.
#[cfg(unix)]
#[test]
fn an_output_that_was_closed_is_a_success() {
    let folder = Folder::new("output-closed");
    let path = folder.write("setup.exe", &installer(&[], b"data"));
    let mut shell = Command::new("sh");
    shell.args([
        "-c",
        "exec \"$0\" list \"$1\" >&-",
        env!("CARGO_BIN_EXE_inno-unpack"),
    ]);
    assert_eq!(shell.arg(&path).status().unwrap().code(), Some(0));
}

/// Waits for the program to end, or for something else before that. The limit only keeps a program that is stuck from
/// holding the tests forever.
#[cfg(unix)]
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
        std::thread::sleep(std::time::Duration::from_millis(5));
    }
    None
}

/// What goes before a command so that it starts with no interruption ignored. A signal that the caller ignores stays
/// ignored in the program, as a script does to SIGINT for what it starts with &. Not every system has an env that can
/// undo that.
#[cfg(unix)]
fn default_signals() -> &'static [&'static str] {
    const ENV: &[&str] = &["env", "--default-signal=INT,TERM,HUP"];
    let can = Command::new(ENV[0])
        .args([ENV[1], "true"])
        .stderr(std::process::Stdio::null())
        .status();
    if can.is_ok_and(|status| status.success()) {
        ENV
    } else {
        &[]
    }
}

#[cfg(unix)]
#[test]
fn an_interruption_leaves_only_complete_files() {
    let folder = Folder::new("interrupted");
    // Two files are at the end of a chunk of 1 TiB of zeros, and need all of it. That takes many minutes, so the
    // tool is still at work when the signal comes, however late a busy machine sends it.
    let far = File {
        start: 1 << 40,
        chunk_size: (1 << 40) + 2,
        ..file("far", 12, 1)
    };
    let near = file("near", 0, 8);
    let chunk = b"zlb\x1a\x07\x07\x07\x07\x07\x07\x07\x07zlb\x1a";
    let files = [
        near,
        far.clone(),
        File {
            name: "farther".to_owned(),
            start: (1 << 40) + 1,
            ..far
        },
    ];
    // A file without PE headers would be read whole before anything is extracted.
    let path = folder.write("setup.exe", &program_with(&files, chunk, false, &[], 0));
    let size = fs::metadata(&path).unwrap().len() + (1 << 40) + 2;
    let sparse = fs::File::options().write(true).open(&path).unwrap();
    sparse.set_len(size).unwrap();
    for signal in ["-INT", "-TERM"] {
        let out = folder.0.join(signal);
        let mut command = default_signals().to_vec();
        command.extend([env!("CARGO_BIN_EXE_inno-unpack"), "extract"]);
        let mut child = Command::new(command[0])
            .args(&command[1..])
            .args([&path, &out])
            .stderr(std::process::Stdio::null())
            .spawn()
            .unwrap();
        // The handler is there before the output directory.
        let ended = wait_until(&mut child, || out.exists());
        assert_eq!(ended, None);
        let id = child.id().to_string();
        let killed = Command::new("kill").args([signal, &id]).status().unwrap();
        assert!(killed.success());
        let ended = wait_until(&mut child, || false).unwrap();
        assert_eq!(ended.code(), Some(130));
        assert_eq!(fs::read_dir(&out).unwrap().count(), 0);
    }
}

/// The size of the file that is being written when the signals come, which is enough for the tool to be still at it when
/// it is stopped.
#[cfg(target_os = "linux")]
const BIG: u64 = 1 << 26;

/// The code of a run, whether it said that it was interrupted, and the files of its output with their sizes.
#[cfg(target_os = "linux")]
type Left = (Option<i32>, bool, Vec<(String, u64)>);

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

/// The files under a folder, with their sizes.
#[cfg(target_os = "linux")]
fn files_in(folder: &std::path::Path, under: &str, found: &mut Vec<(String, u64)>) {
    for entry in fs::read_dir(folder.join(under)).unwrap() {
        let entry = entry.unwrap();
        let name = format!("{under}{}", entry.file_name().into_string().unwrap());
        if entry.file_type().unwrap().is_dir() {
            files_in(folder, &format!("{name}/"), found);
        } else {
            found.push((name, entry.metadata().unwrap().len()));
        }
    }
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

/// The tool as a shell starts it after `trap`.
#[cfg(target_os = "linux")]
fn shell(trap: &str) -> Command {
    let mut words = default_signals().to_vec();
    words.extend(["sh", "-c"]);
    let mut command = Command::new(words[0]);
    command
        .args(&words[1..])
        .arg(format!("{trap} exec \"$0\" \"$@\""))
        .arg(env!("CARGO_BIN_EXE_inno-unpack"));
    command
}

/// Extracts after `trap` into a folder that holds files of the user and the temporary folder of another run. The program
/// is stopped in the middle of the second file, gets the signals and goes on. With `unread`, its stderr is a pipe that
/// nobody reads.
#[cfg(target_os = "linux")]
// Clippy only lets a test panic.
#[allow(clippy::panic)]
fn signalled(test: &str, trap: &str, signals: &[&str], unread: bool) -> Left {
    let folder = Folder::new(test);
    // The second file is a chunk of zeros that takes no disk. Nobody checks the hashes of these files.
    let files = [file("first", 0, 8), file("big", 12, BIG)].map(|file| File {
        unchecked: true,
        ..file
    });
    let chunks = b"zlb\x1a\x07\x07\x07\x07\x07\x07\x07\x07zlb\x1a";
    // A file without PE headers would be read whole before anything is extracted.
    let path = folder.write("setup.exe", &program_with(&files, chunks, false, &[], 0));
    let sparse = fs::File::options().write(true).open(&path).unwrap();
    sparse
        .set_len(sparse.metadata().unwrap().len() + BIG)
        .unwrap();
    let out = folder.0.join("out");
    // Whether the first file had its name and the size of the second one, each time that it was too late.
    let mut tries = Vec::new();
    for _ in 0..20 {
        let _ = fs::remove_dir_all(&out);
        fs::create_dir_all(out.join(".inno-unpack-0-0")).unwrap();
        fs::write(out.join(".inno-unpack-0-0/1"), "other").unwrap();
        fs::write(out.join("user.txt"), "mine").unwrap();
        fs::write(out.join("big"), "old").unwrap();
        let full = unread.then(full_pipe);
        let (reader, stderr) = match full {
            Some((reader, writer)) => (Some(reader), writer.into()),
            None => (None, std::process::Stdio::piped()),
        };
        let mut child = shell(trap)
            .arg("extract")
            .args([&path, &out])
            .stdout(std::process::Stdio::null())
            .stderr(stderr)
            .spawn()
            .unwrap();
        let id = child.id();
        let staged = out.join(format!(".inno-unpack-{id}-0/1"));
        let size = || fs::metadata(&staged).map_or(0, |data| data.len());
        // It runs in short steps until the first file has its name and the second one is on the way. While it is
        // stopped, a slow disk can finish the first file and the second one doesn't grow.
        let start = std::time::Instant::now();
        let is_ready = loop {
            send("-STOP", id);
            if wait_until(&mut child, || is_stopped(id)).is_some() {
                break false;
            }
            let has_first = out.join("first").exists();
            if size() > BIG / 2 {
                child.kill().unwrap();
                child.wait().unwrap();
                tries.push((has_first, size()));
                break false;
            }
            if has_first && size() > 0 {
                break true;
            }
            let late = start.elapsed().as_secs() > 120;
            if late {
                child.kill().unwrap();
                child.wait().unwrap();
            }
            assert!(!late, "the program is stuck");
            send("-CONT", id);
        };
        if !is_ready {
            continue;
        }
        let send_all = || signals.iter().for_each(|signal| send(signal, id));
        send_all();
        send_all();
        send("-CONT", id);
        // When a signal is ignored, the others end the program again after the cleanup, so sending them again once it
        // goes on could end it by one of them.
        let resend = || {
            if trap.is_empty() {
                send_all();
            }
            false
        };
        assert!(wait_until(&mut child, resend).is_some());
        let done = child.wait_with_output().unwrap();
        drop(reader);
        let mut left = Vec::new();
        files_in(&out, "", &mut left);
        left.sort();
        for (name, content) in [
            (".inno-unpack-0-0/1", &b"other"[..]),
            ("first", &[7; 8]),
            ("user.txt", b"mine"),
        ] {
            assert_eq!(fs::read(out.join(name)).unwrap(), content, "{name}");
        }
        if left.iter().any(|(name, size)| name == "big" && *size == 3) {
            assert_eq!(fs::read(out.join("big")).unwrap(), b"old");
        }
        fs::remove_dir_all(&out).unwrap();
        let said = done.stderr.ends_with(b"inno-unpack: interrupted\n");
        if said {
            // The file that was published before the signal is still told, and before the interruption.
            let err = String::from_utf8(done.stderr).unwrap();
            let lines: Vec<_> = err.lines().collect();
            assert_eq!(lines.len(), 2, "{err}");
            assert!(
                lines[0].starts_with(KEPT) && lines[0].ends_with("/first"),
                "{err}"
            );
        }
        return (done.status.code(), said, left);
    }
    panic!("the program was never stopped in time: {tries:?}");
}

#[cfg(unix)]
const KEPT: &str = "inno-unpack: hash mismatch, kept because Setup doesn't check it\t";

/// What an extraction leaves when it is interrupted in the middle of the second file, and when it isn't interrupted.
#[cfg(target_os = "linux")]
fn expected(is_interrupted: bool) -> Left {
    let big = if is_interrupted { 3 } else { BIG };
    let files = [
        (".inno-unpack-0-0/1", 5),
        ("big", big),
        ("first", 8),
        ("user.txt", 4),
    ];
    let files = files.map(|(name, size)| (name.to_owned(), size));
    // A file with a hash that Setup doesn't check ends the run with 1.
    let code = if is_interrupted { 130 } else { 1 };
    (Some(code), is_interrupted, files.into())
}

#[cfg(target_os = "linux")]
#[test]
fn an_interruption_that_the_caller_does_not_ignore_cleans_up() {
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
    let done = cases.map(|(trap, signals)| (trap, signals, signalled("cut", trap, signals, false)));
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
        let done = signalled("ignored", &trap, &[&format!("-{signal}")], false);
        assert_eq!(done, expected(false), "{signal}");
    }
}

/// The one signal has come before the tool says which files have a wrong hash and that it was interrupted, and nothing
/// takes those lines. The temporary folder is gone before them.
#[cfg(target_os = "linux")]
#[test]
fn an_interruption_ends_the_program_even_if_nothing_takes_its_messages() {
    let done = signalled("unread", "trap '' HUP;", &["-TERM"], true);
    let (code, _, files) = expected(true);
    assert_eq!(done, (code, false, files));
}

/// Two files with a wrong hash, one that Setup doesn't check and one that it does.
#[cfg(target_os = "linux")]
fn two_wrong_hashes() -> Vec<u8> {
    let files = [file("first", 0, 4), file("second", 8, 4)];
    let [first, second] = files;
    let first = File {
        unchecked: true,
        ..first
    };
    // A file without PE headers would add a line of its own to stderr.
    program_with(&[first, second], b"zlb\x1adatazlb\x1amore", false, &[], 0)
}

/// The names in a folder.
fn names_in(folder: &std::path::Path) -> Vec<String> {
    let entries = fs::read_dir(folder).unwrap();
    let mut names: Vec<_> = entries
        .map(|entry| entry.unwrap().file_name().into_string().unwrap())
        .collect();
    names.sort();
    names
}

/// The lines that say what became of the two files, in the order of the installer.
#[cfg(target_os = "linux")]
fn tells_both(said: &str) -> bool {
    let lines: Vec<_> = said.lines().collect();
    let removed = "inno-unpack: hash mismatch, removed\t";
    matches!(lines[..], [first, second]
        if first.starts_with(KEPT) && first.ends_with("/first")
            && second.starts_with(removed) && second.ends_with("/second"))
}

/// Runs an extraction after `trap` up to where it waits for someone to read, its summary or its lines about the files.
/// The temporary folder is gone by then. Sends it SIGTERM once and checks that the signal ends it when `trap` ignores
/// another one. When nothing is ignored, the signal doesn't end it, and it goes on once something reads.
#[cfg(target_os = "linux")]
fn waiting(trap: &str, on_stdout: bool) {
    use std::io::Read;
    use std::os::unix::process::ExitStatusExt;
    let case = format!("{trap} stdout={on_stdout}");
    let folder = Folder::new("waiting");
    let path = folder.write("setup.exe", &two_wrong_hashes());
    let out = folder.0.join("out");
    fs::create_dir(&out).unwrap();
    fs::write(out.join("user.txt"), "mine").unwrap();
    let (mut reader, writer) = full_pipe();
    let mut command = shell(trap);
    command.arg("extract").args([&path, &out]);
    command
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null());
    if on_stdout {
        command.stdout(writer);
    } else {
        command.stderr(writer);
    }
    let mut child = Running(command.spawn().unwrap());
    // It keeps the end of the pipe that writes until it is dropped.
    drop(command);
    let wchan = format!("/proc/{}/wchan", child.0.id());
    let is_waiting = || fs::read_to_string(&wchan).is_ok_and(|at| at.contains("pipe_write"));
    assert_eq!(wait_until(&mut child.0, is_waiting), None, "{case}");
    assert_eq!(names_in(&out), ["first", "user.txt"], "{case}");
    send("-TERM", child.0.id());
    // The end that reads stays open, on one side or the other, until the program ends.
    let taken = if !trap.is_empty() {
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
        assert_eq!(ended, (Some(1), None), "{case}");
        let taken = String::from_utf8(taken.join().unwrap().unwrap()).unwrap();
        let said = taken.trim_start_matches('x');
        if on_stdout {
            assert!(said.starts_with("1 files written to "), "{case} {said}");
        } else {
            assert!(tells_both(said), "{case} {said}");
        }
    } else {
        assert_eq!(ended, (None, Some(15)), "{case}");
    }
    assert_eq!(names_in(&out), ["first", "user.txt"], "{case}");
    assert_eq!(fs::read(out.join("first")).unwrap(), b"data");
    assert_eq!(fs::read(out.join("user.txt")).unwrap(), b"mine");
}

#[cfg(target_os = "linux")]
#[test]
fn a_program_that_waits_for_a_reader_is_ended_as_without_a_handler() {
    for trap in ["", "trap '' HUP;", "trap '' INT;"] {
        for on_stdout in [true, false] {
            waiting(trap, on_stdout);
        }
    }
}

/// The temporary folder can't be made, and the message about that waits for a reader. The signals were already held for
/// the folder, so this way out has to release them too.
#[cfg(target_os = "linux")]
#[test]
fn a_program_without_a_temporary_folder_is_ended_while_it_says_so() {
    use std::io::Read;
    use std::os::unix::fs::PermissionsExt;
    use std::os::unix::process::ExitStatusExt;
    let folder = Folder::new("no-staging");
    let path = folder.write("setup.exe", &two_wrong_hashes());
    let out = folder.0.join("out");
    fs::create_dir(&out).unwrap();
    fs::set_permissions(&out, fs::Permissions::from_mode(0o500)).unwrap();
    if fs::create_dir(out.join("probe")).is_ok() {
        eprintln!("skipped, this user writes to a folder that is only for reading");
        return;
    }
    for trap in ["", "trap '' HUP;"] {
        let (mut reader, writer) = full_pipe();
        let mut command = shell(trap);
        command.arg("extract").args([&path, &out]);
        command.stdout(std::process::Stdio::null()).stderr(writer);
        let mut child = Running(command.spawn().unwrap());
        // It keeps the end of the pipe that writes until it is dropped.
        drop(command);
        let wchan = format!("/proc/{}/wchan", child.0.id());
        let is_waiting = || fs::read_to_string(&wchan).is_ok_and(|at| at.contains("pipe_write"));
        assert_eq!(wait_until(&mut child.0, is_waiting), None, "{trap}");
        send("-TERM", child.0.id());
        // The end that reads stays open, on one side or the other, until the program ends.
        let taken = if !trap.is_empty() {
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
            assert_eq!(ended, (Some(2), None), "{trap}");
            let taken = String::from_utf8(taken.join().unwrap().unwrap()).unwrap();
            let said = taken.trim_start_matches('x');
            assert!(said.contains("/out: Permission denied"), "{said}");
        } else {
            assert_eq!(ended, (None, Some(15)), "{trap}");
        }
        assert!(names_in(&out).is_empty(), "{trap}");
    }
}

/// The lines about the files come out after the temporary folder is gone, also when the extraction ends in an error.
#[cfg(unix)]
#[test]
fn files_with_a_wrong_hash_are_told_when_the_extraction_fails() {
    let folder = Folder::new("told-on-failure");
    // The second file is larger than what the shell lets the program write.
    let files = [file("first", 0, 4), file("big", 8, 1 << 20)].map(|file| File {
        unchecked: true,
        ..file
    });
    let mut chunks = b"zlb\x1adatazlb\x1a".to_vec();
    chunks.resize(chunks.len() + (1 << 20), 7);
    let path = folder.write("setup.exe", &program_with(&files, &chunks, false, &[], 0));
    let out = folder.0.join("out");
    let mut shell = Command::new("sh");
    shell.args([
        "-c",
        "trap '' XFSZ; ulimit -f 64; exec \"$0\" extract \"$1\" \"$2\"",
        env!("CARGO_BIN_EXE_inno-unpack"),
    ]);
    let output = shell.arg(&path).arg(&out).output().unwrap();
    let err = String::from_utf8(output.stderr).unwrap();
    assert_eq!(output.status.code(), Some(2), "{err}");
    let lines: Vec<_> = err.lines().collect();
    assert_eq!(lines.len(), 2, "{err}");
    assert!(
        lines[0].starts_with(KEPT) && lines[0].ends_with("/first"),
        "{err}"
    );
    assert!(lines[1].contains("/.inno-unpack-"), "{err}");
    assert_eq!(names_in(&out), ["first"]);
}

/// The lines about the files are still part of what makes a success.
#[cfg(target_os = "linux")]
#[test]
fn a_line_about_a_file_that_is_lost_is_not_a_success() {
    let folder = Folder::new("lost-line");
    let path = folder.write("setup.exe", &two_wrong_hashes());
    for (stderr, expected) in [("/dev/null", 1), ("/dev/full", 2)] {
        let out = folder.0.join(expected.to_string());
        let stderr = fs::File::options().write(true).open(stderr).unwrap();
        let mut extract = Command::new(env!("CARGO_BIN_EXE_inno-unpack"));
        extract.arg("extract").args([&path, &out]).stderr(stderr);
        let status = extract.stdout(std::process::Stdio::null()).status();
        assert_eq!(status.unwrap().code(), Some(expected));
        assert_eq!(names_in(&out), ["first"]);
    }
}

#[test]
fn a_file_that_was_cut_short_is_still_listed() {
    let folder = Folder::new("smaller-than-announced");
    let whole = installer(&[], b"data");
    let size = whole.len();
    for (total, cut) in [(size - 1, false), (size, false), (size + 1, true)] {
        let data = announce(whole.clone(), 0, total);
        let (code, _, message) = read(&folder, "list", &data);
        assert_eq!(code, Some(0), "{message}");
        let expected = format!("it has {size} of {total} bytes");
        assert_eq!(message.contains(&expected), cut, "{message}");
    }
}

#[test]
fn data_without_an_entry_is_counted() {
    let folder = Folder::new("unused");
    let first = file("a", 0, 0);
    // The second entry is for the data of the first one, so nothing uses its own.
    let second = File {
        repeated: true,
        ..first.clone()
    };
    let unused = |what| {
        format!(
            "inno-unpack: 1 stored files belong to no entry, so Setup doesn't install them and they aren't {what}"
        )
    };
    for (files, expected) in [
        ([first.clone(), first.clone()], false),
        ([first, second], true),
    ] {
        let data = installer(&files, b"zlb\x1a");
        let (code, _, message) = read(&folder, "list", &data);
        assert_eq!((code, message == unused("listed")), (Some(0), expected));
        // The files have no digest to match.
        let (code, _, message) = read(&folder, "extract", &data);
        assert_eq!((code, message == unused("written")), (Some(1), expected));
    }
}

#[test]
fn damage_does_not_hide_the_other_chunks() {
    let folder = Folder::new("damage");
    let names = [("a", 0), ("b", 0), ("c", 1), ("d", 8), ("e", 200)];
    let files = names.map(|(name, chunk)| File {
        unchecked: true,
        ..file(name, chunk, 4)
    });
    // The second chunk doesn't have its mark and the last one is past the end of the file.
    let data = installer(&files, b"zlb\x1a\x07\x07\x07\x07zlb\x1a\x09\x09\x09\x09");
    let (code, out, message) = read(&folder, "extract", &data);
    assert_eq!(code, Some(2));
    assert!(out.ends_with(", 0 skipped, 3 failed, 3 kept with a wrong hash, 2 unreadable\n"));
    assert!(message.contains("2 files can't be read"), "{message}");
    assert!(message.contains("because no chunk at"), "{message}");
    let written = |name| fs::read(folder.0.join("out").join(name)).ok();
    let read = ["a", "b", "c", "d", "e"].map(written);
    let [first, second] = [7, 9].map(|byte| Some(vec![byte; 4]));
    assert_eq!(read, [first.clone(), first, None, second, None]);
}

#[test]
fn what_was_added_after_the_end_is_counted() {
    let folder = Folder::new("added");
    let added = |data: &[u8], expected: Option<(usize, usize)>| {
        for command in ["info", "list", "extract"] {
            let (code, _, message) = read(&folder, command, data);
            assert_eq!(code, Some(0), "{message}");
            let line = expected.map(|(count, from)| {
                format!(
                    "inno-unpack: {count} bytes come after the end of the installer, from {from:#x} on. \
                     They aren't part of it or of its signature, and they aren't shown"
                )
            });
            let said = message.contains("after the end").then_some(message);
            assert_eq!(said, line);
        }
    };
    let whole = program(false, &[], 0);
    let end = whole.len();
    let signed = |before: &[u8], signature: &[u8], after: &[u8]| {
        let mut data = [&whole, before].concat();
        let place = [data.len() as u32, signature.len() as u32].map(u32::to_le_bytes);
        // The fifth data directory.
        data[0x40 + 152..0x40 + 160].copy_from_slice(&place.concat());
        [&data, signature, after].concat()
    };
    let certificate = |raw: &[u8]| {
        let size = (8 + raw.len()) as u32;
        let mut entry = [&size.to_le_bytes()[..], b"\0\x02\x02\0", raw].concat();
        entry.resize(entry.len().next_multiple_of(8), 0);
        entry
    };
    let signature = certificate(&[b"\x30\x82\x01\x2d", &[b's'; 301][..]].concat());
    let align = end.next_multiple_of(8) - end;
    let start = end + align;
    let zeros = vec![0; align];
    added(&whole, None);
    added(&[&whole[..], &[0; 7]].concat(), None);
    added(&[&whole[..], b"\x01"].concat(), Some((1, end)));
    added(&[&whole[..], &[0; 8]].concat(), Some((8, end)));
    added(&signed(&zeros, &signature, b""), None);
    added(&signed(&zeros, &signature.repeat(2), b""), None);
    let place = start + signature.len();
    added(&signed(&zeros, &signature, b"payload"), Some((7, place)));
    added(&signed(&[1; 64], &signature, b""), Some((64, end)));
    added(&signed(&[1; 64], &signature, b"payload"), Some((71, end)));
    // Something else in the place of a signature, or inside its table.
    added(&signed(&zeros, &[7; 64], b""), Some((align + 64, end)));
    let stuffed = certificate(&[b"\x30\x82\x01\x2d", &[b's'; 301][..], &[7; 64]].concat());
    added(
        &signed(&zeros, &stuffed, b""),
        Some((stuffed.len() - 313, start + 313)),
    );
}

#[test]
fn damaged_data_does_not_hide_the_other_chunks() {
    let folder = Folder::new("damaged-data");
    // The compressed data of the first chunk is damaged and its mark is whole.
    let damaged = |name| File {
        method: Method::Lzma2,
        ..file(name, 0, 4)
    };
    let files = [
        damaged("a"),
        damaged("b"),
        File {
            unchecked: true,
            ..file("c", 8, 4)
        },
    ];
    let data = installer(&files, b"zlb\x1a\x18\x03\x03\x03zlb\x1a\x09\x09\x09\x09");
    let (code, out, message) = read(&folder, "extract", &data);
    assert_eq!(code, Some(2), "{message}");
    assert!(
        out.ends_with(", 1 kept with a wrong hash, 2 unreadable\n"),
        "{out}"
    );
    assert_eq!(fs::read(folder.0.join("out/c")).unwrap(), [9; 4]);
}

#[test]
fn a_name_that_the_system_refuses_does_not_hide_the_others() {
    let folder = Folder::new("refused-names");
    let long = "a".repeat(300);
    let files = [&long, "folder", "folder/file", "last"].map(|name| File {
        unchecked: true,
        ..file(name, 0, 4)
    });
    let (code, out, message) = read(
        &folder,
        "extract",
        &installer(&files, b"zlb\x1a\x07\x07\x07\x07"),
    );
    assert_eq!(code, Some(2), "{message}");
    assert!(
        out.contains("2 files written") && out.ends_with(", 2 unwritable\n"),
        "{out}"
    );
    let expected = "2 files can't be written under their names, the first one because";
    assert!(message.contains(expected), "{message}");
    let mut names: Vec<_> = fs::read_dir(folder.0.join("out"))
        .unwrap()
        .map(|entry| entry.unwrap().file_name())
        .collect();
    names.sort();
    assert_eq!(names, ["folder", "last"]);
}

#[test]
fn a_file_that_was_already_there_is_told_apart() {
    let folder = Folder::new("older");
    fs::create_dir(folder.0.join("out")).unwrap();
    fs::write(folder.0.join("out/a"), b"old").unwrap();
    // The file has no digest to match.
    let data = installer(&[file("a", 0, 4)], b"zlb\x1a\x07\x07\x07\x07");
    let (code, _, message) = read(&folder, "extract", &data);
    let expected = "1 files that weren't written have the name of one that was already there";
    assert_eq!(code, Some(1));
    assert!(message.contains(expected), "{message}");
    assert_eq!(fs::read(folder.0.join("out/a")).unwrap(), b"old");
}

#[test]
fn the_size_of_a_file_does_not_hide_what_was_added() {
    let folder = Folder::new("inflated");
    let files = [File {
        chunk_size: 1 << 30,
        ..file("a", 0, 4)
    }];
    let whole = installer(&files, b"zlb\x1a\x07\x07\x07\x07");
    // With an engine that can be read, the size in the table doesn't hide it either.
    let mut with_engine = [&whole[..], &block(b"engine")].concat();
    with_engine[24..32].copy_from_slice(&(whole.len() as u64).to_le_bytes());
    let end = with_engine.len();
    for (data, end) in [
        (whole.clone(), whole.len()),
        (announce(with_engine, 0, end + 7), end),
    ] {
        let (code, _, message) = read(&folder, "list", &[&data[..], b"payload"].concat());
        assert_eq!(code, Some(0), "{message}");
        let expected = format!("7 bytes come after the end of the installer, from {end:#x} on");
        assert!(message.contains(&expected), "{message}");
    }
}

const TEXTS: [&str; 2] = ["first ", "second "];

/// Two files in one chunk, with these texts 20 times each, and maybe a file of 5 bytes where the data ends and an empty
/// one after it.
fn two_texts(method: Method, chunk: &[u8], has_more: bool) -> Vec<u8> {
    let files = two_texts_files(method, chunk, has_more);
    installer(&files, &[b"zlb\x1a", chunk].concat())
}

fn two_texts_files(method: Method, chunk: &[u8], has_more: bool) -> Vec<File> {
    let mut start = 0;
    let texts = TEXTS.map(|text| {
        let content = text.repeat(20);
        let file = File {
            start,
            size: content.len() as u64,
            chunk_size: chunk.len() as u64,
            method,
            digest: sha2::Sha256::digest(&content).into(),
            ..file(text.trim(), 0, 0)
        };
        start += file.size;
        file
    });
    let mut files = texts.to_vec();
    if has_more {
        files.extend(
            [("more", 0, 5), ("empty", 5, 0)].map(|(name, after, size)| File {
                name: name.to_owned(),
                start: start + after,
                size,
                digest: sha2::Sha256::digest([]).into(),
                ..texts[0].clone()
            }),
        );
    }
    files
}

/// Extracts it and returns the exit code, which of the files came out right, and what was said. A file that came out wrong
/// fails the test.
fn extract_texts(folder: &Folder, data: &[u8]) -> (Option<i32>, [bool; 2], String) {
    let (code, out, message) = read(folder, "extract", data);
    let target = folder.0.join("out");
    let found = TEXTS.map(|text| {
        let content = fs::read_to_string(target.join(text.trim())).ok();
        content
            .inspect(|content| assert_eq!(*content, text.repeat(20)))
            .is_some()
    });
    fs::remove_dir_all(target).unwrap();
    (code, found, out + &message)
}

#[rustfmt::skip]
const LZMA: &[u8] = &[
    0x5D, 0x00, 0x00, 0x10, 0x00, 0x00, 0x33, 0x1A, 0x4A, 0xAC, 0x0C, 0x72, 0xC3, 0x58, 0x8B, 0x91, 0x40, 0x10, 0x27,
    0x73, 0x42, 0x69, 0x42, 0x5D, 0xE0, 0x4B, 0xB7, 0xFF, 0xFE, 0x97, 0x00, 0x00,
];
/// The same in one block of LZMA2.
#[rustfmt::skip]
const LZMA2: &[u8] = &[
    0x16, 0xE0, 0x01, 0x03, 0x00, 0x15, 0x5D, 0x00, 0x33, 0x1A, 0x4A, 0xAC, 0x0C, 0x72, 0xC3, 0x58, 0x8B, 0x91, 0x40,
    0x10, 0x27, 0x73, 0x42, 0x69, 0x42, 0x5A, 0x96, 0xCA, 0xE0, 0x00,
];

#[test]
fn the_files_before_the_end_of_a_cut_chunk_are_read() {
    let folder = Folder::new("cut-chunk");
    for (method, chunk, cut) in [(Method::Lzma, LZMA, 18), (Method::Lzma2, LZMA2, 24)] {
        let (code, found, said) = extract_texts(&folder, &two_texts(method, chunk, false));
        assert_eq!((code, found), (Some(0), [true, true]), "{said}");
        let (code, found, said) = extract_texts(&folder, &two_texts(method, &chunk[..cut], false));
        assert_eq!((code, found), (Some(2), [true, false]), "{said}");
        assert!(
            said.contains("1 files written") && said.contains(", 1 unreadable\n"),
            "{said}"
        );
        assert!(
            said.contains("because a chunk ends before the files it holds"),
            "{said}"
        );
    }
}

#[test]
fn damage_after_the_last_byte_of_a_file_does_not_hide_it() {
    let folder = Folder::new("damaged-end");
    let mut damaged = LZMA2.to_vec();
    damaged[LZMA2.len() - 2] ^= 1;
    for (method, chunk) in [(Method::Lzma, &LZMA[..25]), (Method::Lzma2, &damaged)] {
        let (code, found, said) = extract_texts(&folder, &two_texts(method, chunk, false));
        // Both match, but Setup can't install from this.
        assert_eq!((code, found), (Some(2), [true, true]), "{said}");
        assert!(said.contains("2 files written"), "{said}");
        let doubt =
            "1 files are in damaged data, although they match their hash, the first one because ";
        assert!(said.contains(doubt), "{said}");
        // Nothing after the damage is read, which an empty file doesn't need.
        let (code, found, said) = extract_texts(&folder, &two_texts(method, chunk, true));
        assert_eq!((code, found), (Some(2), [true, true]), "{said}");
        assert!(said.contains("3 files written"), "{said}");
        assert!(said.contains(" 0 failed, 1 unreadable"), "{said}");
    }
}

/// The hashes of the other files weren't checked, so nothing is said about them.
#[test]
fn an_empty_file_that_was_asked_for_in_damaged_data_is_not_a_success() {
    let folder = Folder::new("only-empty");
    let target = folder.0.join("out");
    let extract = |data: &[u8]| {
        let path = folder.write("setup.exe", data);
        let output = run(&[
            "extract".as_ref(),
            path.as_os_str(),
            target.as_os_str(),
            "--only".as_ref(),
            "*empty".as_ref(),
        ]);
        let said = String::from_utf8([output.stdout, output.stderr].concat()).unwrap();
        let left = names_in(&target);
        fs::remove_dir_all(&target).unwrap();
        (output.status.code(), left, said)
    };
    for (method, chunk) in [(Method::Lzma, &LZMA[..18]), (Method::Lzma2, &LZMA2[..24])] {
        let cut = two_texts(method, chunk, true);
        let (code, left, said) = extract(&cut);
        assert_eq!(
            (code, &left[..]),
            (Some(2), &["empty".to_owned()][..]),
            "{said}"
        );
        assert!(
            said.contains(
                "1 files are in damaged data, although they match their hash, the first one because a chunk ends \
                 before the files it holds"
            ),
            "{said}"
        );
        // No chunk there, and a file whose hash isn't the one of an empty file.
        let mut without_chunk = cut.clone();
        let at = cut.len() - chunk.len() - 1;
        without_chunk[at] ^= 1;
        let mut files = two_texts_files(method, chunk, true);
        files.last_mut().unwrap().digest = [7; 32];
        let other_hash = installer(&files, &[b"zlb\x1a", chunk].concat());
        for data in [without_chunk, other_hash] {
            let (code, left, said) = extract(&data);
            assert_eq!((code, left.len()), (Some(2), 0), "{said}");
            assert!(said.contains(", 1 unreadable"), "{said}");
        }
    }
}

/// A block takes many calls of the decoder, and a cut loses only the blocks that it reaches.
#[test]
fn bzip2_blocks_larger_than_a_read_are_whole() {
    use std::io::Read as _;

    let folder = Folder::new("bzip2");
    // Every second byte doesn't compress, and there are no long runs, so a block holds 900 kB.
    let contents = [1, 2, 3].map(|seed: u32| {
        (0..350_000 / 32)
            .flat_map(|index: u32| {
                sha2::Sha256::digest([seed.to_le_bytes(), index.to_le_bytes()].concat())
            })
            .flat_map(|noise| [noise, seed as u8])
            .collect::<Vec<u8>>()
    });
    let mut stream = Vec::new();
    bzip2::read::BzEncoder::new(&contents.concat()[..], bzip2::Compression::best())
        .read_to_end(&mut stream)
        .unwrap();
    for (size, code, whole) in [
        (stream.len(), 0, 3),
        (stream.len() - 10, 0, 3),
        (stream.len() / 2, 2, 1),
    ] {
        let mut start = 0;
        let files = ["a", "b", "c"].map(|name| {
            let content = &contents[usize::from(name.as_bytes()[0] - b'a')];
            let file = File {
                start,
                chunk_size: size as u64,
                method: Method::Bzip2,
                digest: sha2::Sha256::digest(content).into(),
                ..file(name, 0, content.len() as u64)
            };
            start += file.size;
            file
        });
        let data = installer(&files, &[b"zlb\x1a", &stream[..size]].concat());
        let (found, out, message) = read(&folder, "extract", &data);
        assert_eq!(found, Some(code), "{size} {out} {message}");
        let target = folder.0.join("out");
        assert_eq!(names_in(&target), ["a", "b", "c"][..whole], "{size}");
        for (name, content) in ["a", "b", "c"].iter().zip(&contents).take(whole) {
            assert!(
                fs::read(target.join(name)).unwrap() == *content,
                "{size} {name}"
            );
        }
        fs::remove_dir_all(target).unwrap();
    }
}

#[test]
fn a_file_of_zeros_that_was_not_read_is_not_written() {
    let folder = Folder::new("zeros");
    let file = File {
        size: 260,
        chunk_size: 100,
        digest: sha2::Sha256::digest([0; 260]).into(),
        ..file("a", 0, 0)
    };
    let data = installer(&[file], &[&b"zlb\x1a"[..], &[0; 100]].concat());
    let (code, out, _) = read(&folder, "extract", &data);
    assert_eq!(
        (code, out.contains(" 0 failed, 1 unreadable")),
        (Some(2), true),
        "{out}"
    );
}

#[test]
fn nothing_made_up_is_kept_for_a_file_that_setup_does_not_check() {
    let folder = Folder::new("made-up");
    let data = |chunk: &[u8]| {
        let file = File {
            // The decoder checks a block when it gave all of it, and this isn't all.
            size: 250,
            chunk_size: chunk.len() as u64,
            method: Method::Lzma2,
            unchecked: true,
            ..file("a", 0, 0)
        };
        installer(&[file], &[b"zlb\x1a", chunk].concat())
    };
    let (code, out, _) = read(&folder, "extract", &data(LZMA2));
    assert_eq!(
        (code, out.contains("1 kept with a wrong hash")),
        (Some(1), true),
        "{out}"
    );
    fs::remove_dir_all(folder.0.join("out")).unwrap();
    // The decoder gives all the bytes, because it takes others for the ones that were cut.
    let (code, out, _) = read(&folder, "extract", &data(&LZMA2[..27]));
    assert_eq!(
        (code, out.contains(" 0 failed, 1 unreadable")),
        (Some(2), true),
        "{out}"
    );
    assert!(!folder.0.join("out/a").exists());
}

/// An installer with this many files of this size, each in a chunk of its own, that Setup installs without checking. Their
/// hashes don't match, so a run that extracts them all ends with 1.
#[cfg(target_os = "linux")]
fn many(count: u32, size: usize) -> Vec<u8> {
    let chunk = [&b"zlb\x1a"[..], &vec![7; size]].concat();
    let files: Vec<_> = (0..count)
        .map(|number| File {
            unchecked: true,
            ..file(
                &number.to_string(),
                number * chunk.len() as u32,
                size as u64,
            )
        })
        .collect();
    // A file without PE headers would be read whole, which takes memory of its own.
    program_with(&files, &chunk.repeat(count as usize), false, &[], 0)
}

/// Extracts under a limit that the words before the program set, and returns the exit code, the last line of stderr and
/// what is in the output.
#[cfg(target_os = "linux")]
fn extract_under(
    test: &str,
    limit: &[&str],
    data: &[u8],
    threads: &str,
) -> (Option<i32>, String, Vec<String>) {
    let folder = Folder::new(test);
    let path = folder.write("setup.exe", data);
    let out = folder.0.join("out");
    let output = Command::new(limit[0])
        .args(&limit[1..])
        .arg(env!("CARGO_BIN_EXE_inno-unpack"))
        .args(["extract".as_ref(), path.as_os_str(), out.as_os_str()])
        .args(["--threads", threads])
        .output()
        .unwrap();
    let said = String::from_utf8_lossy(&output.stderr);
    let last = said.lines().last().unwrap_or_default().to_owned();
    // The program can end before it creates the output.
    let left = if out.exists() {
        names_in(&out)
    } else {
        Vec::new()
    };
    (output.status.code(), last, left)
}

/// Words that run a program after `ulimit`. The descriptors that the tests may hand down are closed, so that a limit on
/// them means the same everywhere.
#[cfg(target_os = "linux")]
fn ulimit(limit: &str) -> [String; 3] {
    let script =
        format!("exec 3>&- 4>&- 5>&- 6>&- 7>&- 8>&- 9>&-; ulimit {limit} && exec \"$0\" \"$@\"");
    ["sh".to_owned(), "-c".to_owned(), script]
}

#[cfg(target_os = "linux")]
#[test]
fn a_file_past_the_size_limit_is_an_error_that_leaves_no_temporary_folder() {
    let limit = ulimit("-f 8");
    let limit: Vec<&str> = limit.iter().map(String::as_str).collect();
    let data = many(4, 1 << 16);
    let (code, message, left) = extract_under("file-size", &limit, &data, "4");
    assert_eq!(code, Some(2), "{message}");
    assert!(message.contains("File too large"), "{message}");
    assert_eq!(left, [""; 0]);
}

#[cfg(target_os = "linux")]
#[test]
fn threads_that_cannot_start_leave_the_work_to_the_program() {
    let limit = ["prlimit", "--nproc=1"];
    let data = many(8, 8);
    let (code, message, left) = extract_under("processes", &limit, &data, "4");
    assert_eq!(code, Some(1), "{message}");
    assert_eq!(left.len(), 8);
}

#[cfg(target_os = "linux")]
#[test]
fn descriptors_that_threads_run_out_of_are_enough_for_one() {
    // The output, the installer and one file at a time.
    let limit = ulimit("-n 6");
    let limit: Vec<&str> = limit.iter().map(String::as_str).collect();
    let data = many(64, 1 << 16);
    let (code, message, left) = extract_under("descriptors", &limit, &data, "64");
    assert_eq!(code, Some(1), "{message}");
    assert_eq!(left.len(), 64);
}

#[cfg(target_os = "linux")]
#[test]
fn no_descriptor_for_a_file_leaves_no_temporary_folder() {
    // The installer takes the last ones, so no file can be written.
    let limit = ulimit("-n 5");
    let limit: Vec<&str> = limit.iter().map(String::as_str).collect();
    let data = many(4, 1 << 16);
    let (code, message, left) = extract_under("no-descriptor", &limit, &data, "4");
    assert_eq!(code, Some(2), "{message}");
    assert_eq!(left, Vec::<String>::new(), "{message}");
}

#[cfg(target_os = "linux")]
#[test]
fn a_limit_on_the_address_space_takes_threads_away() {
    let data = many(64, 1 << 16);
    // In KiB. The first leaves no room for a thread, and the second for a few.
    for space in ["-v 200000", "-v 600000"] {
        let limit = ulimit(space);
        let limit: Vec<&str> = limit.iter().map(String::as_str).collect();
        let (code, message, left) = extract_under("space", &limit, &data, "64");
        assert_eq!(code, Some(1), "{space} {message}");
        assert_eq!(left.len(), 64, "{space}");
    }
}

#[cfg(target_os = "linux")]
const NO_MEMORY: &str = "inno-unpack: not enough memory for this installer";

#[cfg(target_os = "linux")]
#[test]
fn memory_that_the_system_refuses_is_not_damage_in_the_installer() {
    const SIZE: usize = 1 << 25;
    // Stored pieces of 64 KiB in LZMA2, after the property for a dictionary of 32 MiB.
    let mut stream = vec![26];
    for index in 0..SIZE >> 16 {
        stream.extend([if index == 0 { 1 } else { 2 }, 0xFF, 0xFF]);
        stream.resize(stream.len() + (1 << 16), 7);
    }
    stream.push(0);
    let files = [File {
        method: Method::Lzma2,
        chunk_size: stream.len() as u64,
        ..file("a", 0, SIZE as u64)
    }];
    let chunks = [&b"zlb\x1a"[..], &stream].concat();
    let data = program_with(&files, &chunks, false, &[], 0);
    let limit = ulimit("-v 30000");
    let limit: Vec<&str> = limit.iter().map(String::as_str).collect();
    let (code, message, left) = extract_under("memory", &limit, &data, "4");
    assert_eq!(code, Some(2), "{message}");
    assert_eq!(message, NO_MEMORY);
    assert_eq!(left, [""; 0]);
}

#[cfg(target_os = "linux")]
#[test]
fn memory_that_bzip2_does_not_get_is_not_damage_in_the_installer() {
    use std::io::Read as _;

    let content = [7; 1 << 16];
    let mut stream = b"zlb\x1a".to_vec();
    bzip2::read::BzEncoder::new(&content[..], bzip2::Compression::best())
        .read_to_end(&mut stream)
        .unwrap();
    let files = [File {
        method: Method::Bzip2,
        chunk_size: stream.len() as u64 - 4,
        digest: sha2::Sha256::digest(content).into(),
        ..file("a", 0, content.len() as u64)
    }];
    let data = installer(&files, &stream);
    // In KiB. The decoder takes 3.6 MB at once, so some of these only leave room for what comes before that.
    let mut refused = 0;
    for space in (1000..=8000).step_by(500) {
        let limit = ulimit(&format!("-d {space}"));
        let limit: Vec<&str> = limit.iter().map(String::as_str).collect();
        let (code, message, _) = extract_under("bzip2-memory", &limit, &data, "1");
        assert!(!message.contains("can't decompress"), "{space} {message}");
        refused += u32::from((code, &*message) == (Some(2), NO_MEMORY));
    }
    assert!(refused > 0);
}

#[cfg(target_os = "linux")]
#[test]
fn memory_that_the_metadata_does_not_get_is_not_damage_in_the_installer() {
    // LZMA that declares a dictionary of 256 MiB. The zeros are about 4 MiB of literals, and the dictionary grows with them.
    let packed = [&[0x5D, 0, 0, 0, 0x10][..], &[0; 100_000]].concat();
    let pieces: Vec<u8> = packed.chunks(4096).flat_map(checked).collect();
    let head = [&(pieces.len() as u32).to_le_bytes()[..], &[1]].concat();
    let block = [checked(&head), pieces].concat();
    let mut setup = stored(&[], &[]);
    setup.splice(64.., block);
    let whole = [table(64, 64 + setup.len()), setup].concat();
    let size = whole.len();
    let data = announce(whole, 0, size);
    let mut refused = 0;
    for space in (1000..=6000).step_by(500) {
        let limit = ulimit(&format!("-d {space}"));
        let limit: Vec<&str> = limit.iter().map(String::as_str).collect();
        let (code, message, _) = extract_under("metadata-memory", &limit, &data, "1");
        assert!(!message.contains("corrupt LZMA"), "{space} {message}");
        refused += u32::from((code, &*message) == (Some(2), NO_MEMORY));
    }
    assert!(refused > 0);
}
