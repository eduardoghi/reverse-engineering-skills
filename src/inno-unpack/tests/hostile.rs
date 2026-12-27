//! Installers that no compiler makes, built here in format 6.4.2 without compression, and read by the executable.

// The helpers aren't tests, so clippy.toml doesn't cover them.
#![allow(clippy::indexing_slicing, clippy::unwrap_used)]

use std::ffi::OsStr;
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};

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

/// The metadata of an installer without files.
fn setup() -> Vec<u8> {
    // The strings, the fixed part and the count of each list of wizard images.
    stored(&[0; 4 * (33 + 4) + 177 + 8], &[])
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

/// A file without PE headers.
fn installer(data: &[u8]) -> Vec<u8> {
    let setup = setup();
    let whole = [table(64, 64 + setup.len()), setup, data.to_vec()].concat();
    let size = whole.len();
    announce(whole, 0, size)
}

/// A program with its table in resource 11111, which is in the section at 0x1000. The section at 0x2000 holds the other
/// data directories, which are relocations and thread-local storage.
fn program(wide: bool, relocations: &[u8], tls_index: u32) -> Vec<u8> {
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
    let setup = setup();
    put(RESOURCES + 0x100, &table(0x800, 0x800 + setup.len()));
    let whole = [data, setup].concat();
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
    let args = [command.as_ref(), path.as_os_str()];
    let output = run(&args);
    let text = |raw: Vec<u8>| String::from_utf8(raw).unwrap();
    let last = text(output.stderr).lines().last().map(str::to_owned);
    let message = last
        .unwrap_or_default()
        .replace(&path.display().to_string(), "FILE");
    (output.status.code(), text(output.stdout), message)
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
        let data = installer(&table(0, 0).repeat(count));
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
    let setup = setup();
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
    let whole = installer(b"data");
    let size = whole.len();
    let path = folder.write("setup.exe", &announce(whole, 0, size + 1));
    for (stderr, expected) in [("/dev/null", 0), ("/dev/full", 2)] {
        let stderr = fs::File::options().write(true).open(stderr).unwrap();
        let mut list = Command::new(env!("CARGO_BIN_EXE_inno-unpack"));
        let status = list.arg("list").arg(&path).stderr(stderr).status().unwrap();
        assert_eq!(status.code(), Some(expected));
    }
}

#[test]
fn a_file_that_was_cut_short_is_still_listed() {
    let folder = Folder::new("smaller-than-announced");
    let whole = installer(b"data");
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
fn what_was_added_after_the_end_is_counted() {
    let folder = Folder::new("added");
    let added = |data: &[u8], expected: Option<(usize, usize)>| {
        for command in ["info", "list"] {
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
