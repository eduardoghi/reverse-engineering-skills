//! The commands `info`, `list` and `actions`.

use sha2::{Digest, Sha256};

use crate::TOOL;
use crate::common::complain;
use crate::cursor::{u8_at, u32_at};
use crate::error::Result;
use crate::output::{Output, hex};
use crate::setup::{Entry, Setup, header, windows_version};
use crate::table::{self, TABLE_ID};

pub const FILE_DEST: usize = 1;
const FILE_SOURCE: usize = 0;
const FILE_REGSERVER: u8 = 1 << 4;
/// foDontCopy and foDontVerifyChecksum, in the third byte of the options.
pub const FILE_DONTVERIFY: u8 = 1 << 7;
const FILE_FLAGS: [(u8, &str); 2] = [
    (1 << 3, "dontcopy"),
    (FILE_DONTVERIFY, "dontverifychecksum"),
];

/// HKA is HKEY_AUTO, which Setup turns into HKLM or HKCU depending on the install mode.
const REGISTRY_ROOTS: [(u32, &str); 6] = [
    (1, "HKA"),
    (0x8000_0000, "HKCR"),
    (0x8000_0001, "HKCU"),
    (0x8000_0002, "HKLM"),
    (0x8000_0003, "HKU"),
    (0x8000_0005, "HKCC"),
];
#[rustfmt::skip]
const REG_TYPES: [&str; 7] =
    ["none", "string", "expandstring", "dword", "binary", "multistring", "qword"];
const DELETE_TYPES: [&str; 3] = ["files", "filesandordirs", "dirifempty"];
/// Offset tables that the installer doesn't use and that get a line of their own.
const NAMED_TABLES: u64 = 20;

/// Shows when an entry applies and which code of the script runs with it. Its Components, Tasks, Languages, Check,
/// AfterInstall and BeforeInstall follow each other from `strings`, and its MinVersion and OnlyBelowVersion are at
/// `versions` in the fixed part.
fn conditions(
    out: &mut Output,
    setup: &Setup,
    entry: &Entry,
    strings: usize,
    versions: usize,
) -> Result<()> {
    #[rustfmt::skip]
    const NAMES: [(usize, &str); 6] = [
        (0, "components"), (1, "tasks"), (2, "languages"), (3, "check"), (5, "beforeinstall"), (4, "afterinstall"),
    ];
    for (index, name) in NAMES {
        out.field_utf16(name, entry.raw(strings + index))?;
    }
    // The compiler copies the limits of the whole installer into each entry, so only different ones are shown.
    let contents = &setup.contents;
    for (name, general, offset) in [
        ("minversion", &contents.min_version, 0),
        ("onlybelowversion", &contents.below_version, 10),
    ] {
        let limit = windows_version(entry.fixed, versions + offset)?;
        if limit != *general {
            out.field(name, if limit.is_empty() { "any" } else { &limit })?;
        }
    }
    Ok(())
}

fn texts(out: &mut Output, entry: &Entry, names: &[(&str, usize)]) -> Result<()> {
    let mut names = names.iter();
    names.try_for_each(|&(name, index)| out.field_utf16(name, entry.raw(index)))
}

fn flag_names(names: &[(u8, &'static str)], options: u8) -> Vec<&'static str> {
    let set = names.iter().filter(|(bit, _)| options & bit != 0);
    set.map(|&(_, name)| name).collect()
}

/// The name of a number, or the number after `prefix` when it has none.
pub fn named(names: &[&str], number: u8, prefix: &str) -> String {
    match names.get(usize::from(number)) {
        Some(name) => (*name).to_owned(),
        None => format!("{prefix}{number}"),
    }
}

pub fn info(setup: &Setup, out: &mut Output) -> Result<()> {
    let (header, contents) = (setup.header()?, &setup.contents);
    let sections = &contents.sections;
    complain_after_end(setup)?;
    out.line(&format!("format\t{}", setup.release.version()))?;
    if setup.release.modified {
        out.line("build\tmodified, XXH32 checksums instead of CRC32")?;
    }
    if setup.source.bytes(setup.table.pos, TABLE_ID.len())? != TABLE_ID {
        out.line(
            "offset table\tthe ID was changed, which no compiler does and other tools may trip on",
        )?;
    }
    let mut unused = 0;
    table::search(&setup.source, |table| {
        if table.pos != setup.table.pos && table.checksum.is_some() {
            unused += 1;
            if unused <= NAMED_TABLES {
                out.line(&format!(
                    "offset table\tanother one at {:#x}, which this installer doesn't use",
                    table.pos
                ))?;
            }
        }
        Ok(())
    })?;
    if unused > NAMED_TABLES {
        out.line(&format!(
            "offset table\t{unused} that this installer doesn't use, and only the first {NAMED_TABLES} are named"
        ))?;
    }
    for (name, index) in [
        ("app\t", header::APP_NAME),
        ("version\t", header::APP_VERSION),
        ("publisher\t", header::APP_PUBLISHER),
        ("app id\t", header::APP_ID),
    ] {
        out.text(name)?;
        out.utf16(header.raw(index))?;
        out.end_line()?;
    }
    out.line(&format!("compression\t{}", contents.compression.name()))?;
    out.line(&format!("encryption\t{}", setup.encryption.name()))?;
    let embedded = match setup.table.data_offset {
        0 => "no, it is in setup-1.bin",
        _ => "yes",
    };
    out.line(&format!("embedded data\t{embedded}"))?;
    out.text("languages\t")?;
    for (index, language) in sections.languages.entries(setup).enumerate() {
        out.text(if index > 0 { ", " } else { "" })?;
        out.utf16(language?.raw(0))?;
    }
    out.end_line()?;
    let (mut bytes, mut chunks) = (0u128, Vec::new());
    for location in setup.locations() {
        let location = location?;
        bytes += u128::from(location.size);
        chunks.push((location.first_slice, location.start_offset));
    }
    let stored = chunks.len();
    chunks.sort_unstable();
    chunks.dedup();
    let entries = sections.files.len();
    let (install, uninstall) = (sections.run.len(), sections.uninstall_run.len());
    out.line(&format!(
        "files\t{entries} entries, {stored} stored, {bytes} bytes"
    ))?;
    out.line(&format!("chunks\t{}", chunks.len()))?;
    out.line(&format!(
        "run\t{install} on install, {uninstall} on uninstall"
    ))?;
    out.line(&format!("registry\t{}", sections.registry.len()))?;
    out.line(&format!("code\t{} bytes", setup.code()?.len()))?;
    for (name, data) in setup.libraries() {
        let (size, hash) = (data.len(), hex(&Sha256::digest(data)));
        out.line(&format!("setup loads\t{name}, {size} bytes, sha256:{hash}"))?;
    }
    for (name, version) in [
        ("min version", &contents.min_version),
        ("only below version", &contents.below_version),
    ] {
        if !version.is_empty() {
            out.line(&format!("{name}\tWindows {version}"))?;
        }
    }
    Ok(())
}

/// Whether the file is the uninstaller, which Setup makes from itself.
pub fn is_uninstaller(entry: &Entry) -> bool {
    entry.fixed.last() == Some(&1)
}

/// Says how much data no entry uses, since it is in the installer and what the command shows doesn't have it.
pub fn complain_unused(setup: &Setup, what: &str) {
    if setup.unused > 0 {
        complain(
            TOOL,
            &format!(
                "{} stored files belong to no entry, so Setup doesn't install them and they aren't {what}",
                setup.unused
            ),
        );
    }
}

pub fn complain_after_end(setup: &Setup) -> Result<()> {
    if let Some((count, first)) = setup.after_end()? {
        complain(
            TOOL,
            &format!(
                "{count} bytes come after the end of the installer, from {first:#x} on. \
                 They aren't part of it or of its signature, and they aren't shown"
            ),
        );
    }
    Ok(())
}

pub fn list(setup: &Setup, out: &mut Output) -> Result<()> {
    complain_after_end(setup)?;
    complain_unused(setup, "listed");
    for entry in setup.contents.sections.files.entries(setup) {
        let entry = entry?;
        let location = setup.file_location(&entry)?;
        let external = location.is_none() && !is_uninstaller(&entry);
        if let Some(index) = location {
            let location = setup.location(index)?;
            let (kind, digest) = (location.digest_kind.name(), hex(&location.digest));
            out.text(&format!("{}\t{kind}:{digest}", location.size))?;
        } else {
            out.text(if external {
                "-\texternal"
            } else {
                "-\tuninstaller"
            })?;
        }
        if !entry.raw(FILE_DEST).is_empty() {
            out.column()?;
            out.utf16(entry.raw(FILE_DEST))?;
        }
        if external {
            out.field_utf16("source", entry.raw(FILE_SOURCE))?;
        }
        conditions(out, setup, &entry, 4, 33 * setup.release.layout.file.ansi)?;
        let flags = flag_names(&FILE_FLAGS, setup.file_options(&entry, 2)?);
        out.field("flags", &flags.join(" "))?;
        out.end_line()?;
    }
    Ok(())
}

fn run_line(out: &mut Output, setup: &Setup, entry: &Entry) -> Result<()> {
    const FLAGS: [(u8, &str); 2] = [(1, "shellexec"), (4, "postinstall")];
    const NOWAIT: u8 = 1;
    let at = if setup.release.layout.run.fixed == 28 {
        26
    } else {
        25
    };
    let mut flags = flag_names(&FLAGS, u8_at(entry.fixed, at)?);
    if u8_at(entry.fixed, 24)? == NOWAIT {
        flags.push("nowait");
    }
    let names = [("name", 0), ("params", 1), ("workingdir", 2), ("verb", 5)];
    texts(out, entry, &names)?;
    out.field("flags", &flags.join(" "))?;
    conditions(out, setup, entry, 7, 0)?;
    // From 7.0 on, the procedure that gets the output of the program.
    out.field_utf16("onlog", entry.raw(13))
}

fn registry_line(out: &mut Output, setup: &Setup, entry: &Entry) -> Result<()> {
    const FLAGS: [(u8, &str); 2] = [(1 << 6, "deletekey"), (1 << 7, "deletevalue")];
    let number = u32_at(entry.fixed, 20)?;
    let root = REGISTRY_ROOTS.iter().find(|(root, _)| *root == number);
    let root = root.map_or_else(|| format!("{number:#x}"), |(_, name)| (*name).to_owned());
    let options = u8_at(entry.fixed, entry.fixed.len().saturating_sub(2))?;
    out.field("root", &root)?;
    texts(out, entry, &[("subkey", 0), ("name", 1)])?;
    out.field("type", &named(&REG_TYPES, u8_at(entry.fixed, 26)?, ""))?;
    texts(out, entry, &[("data", 2)])?;
    out.field("flags", &flag_names(&FLAGS, options).join(" "))?;
    conditions(out, setup, entry, 3, 0)
}

fn ini_line(out: &mut Output, setup: &Setup, entry: &Entry) -> Result<()> {
    let names = [("file", 0), ("section", 1), ("key", 2), ("value", 3)];
    texts(out, entry, &names)?;
    conditions(out, setup, entry, 4, 0)
}

fn dir_line(out: &mut Output, setup: &Setup, entry: &Entry) -> Result<()> {
    texts(out, entry, &[("name", 0)])?;
    // The attributes come before the versions.
    conditions(out, setup, entry, 1, 4)
}

fn delete_line(out: &mut Output, setup: &Setup, entry: &Entry) -> Result<()> {
    texts(out, entry, &[("name", 0)])?;
    out.field("type", &named(&DELETE_TYPES, u8_at(entry.fixed, 20)?, ""))?;
    conditions(out, setup, entry, 1, 0)
}

fn icon_line(out: &mut Output, setup: &Setup, entry: &Entry) -> Result<()> {
    texts(out, entry, &[("name", 0), ("target", 1), ("params", 2)])?;
    // From 6.1 on, the class ID of the toast activator comes before the versions.
    let is_long = setup.release.layout.icon.fixed == 48;
    conditions(out, setup, entry, 6, if is_long { 16 } else { 0 })
}

pub fn actions(setup: &Setup, out: &mut Output) -> Result<()> {
    type Line = fn(&mut Output, &Setup, &Entry) -> Result<()>;
    let sections = &setup.contents.sections;
    for (title, section, line) in [
        ("Run", &sections.run, run_line as Line),
        ("UninstallRun", &sections.uninstall_run, run_line),
        ("Registry", &sections.registry, registry_line),
        ("Ini", &sections.ini, ini_line),
        ("Dirs", &sections.dirs, dir_line),
        ("InstallDelete", &sections.install_delete, delete_line),
        ("UninstallDelete", &sections.uninstall_delete, delete_line),
        ("Icons", &sections.icons, icon_line),
    ] {
        out.section(title, section.entries(setup), |out, entry| {
            line(out, setup, &entry)
        })?;
    }
    let is_registered = |entry: &Entry| Ok(setup.file_options(entry, 0)? & FILE_REGSERVER != 0);
    let is_external =
        |entry: &Entry| Ok(setup.file_location(entry)?.is_none() && !is_uninstaller(entry));
    out.section(
        "RegisterServer",
        files(setup, is_registered),
        |out, entry| texts(out, &entry, &[("dest", FILE_DEST)]),
    )?;
    out.section("External", files(setup, is_external), |out, entry| {
        texts(out, &entry, &[("source", FILE_SOURCE), ("dest", FILE_DEST)])
    })
}

/// The file entries that pass the test.
fn files<'a>(
    setup: &'a Setup,
    test: impl Fn(&Entry) -> Result<bool>,
) -> impl Iterator<Item = Result<Entry<'a>>> {
    let entries = setup.contents.sections.files.entries(setup);
    entries.filter_map(move |entry| {
        entry
            .and_then(|entry| Ok(test(&entry)?.then_some(entry)))
            .transpose()
    })
}
