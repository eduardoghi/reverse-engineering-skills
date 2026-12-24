//! The command `extract`. Files are published one at a time and only when they are complete.

use std::collections::{HashMap, HashSet};
use std::ffi::OsStr;
use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use sha2::Digest as _;

use crate::TOOL;
use crate::chunk::{Opened, Place, corrupt};
use crate::common::{complain, escape};
use crate::destination::{
    Names, Root, STAGING, glob, loses_name, normalized, safe_relative, shown,
};
use crate::error::{Error, Result, at, fail, shorten};
use crate::filter;
use crate::layout::Method;
use crate::output::{Output, fold, utf16};
use crate::report::{
    FILE_DEST, FILE_DONTVERIFY, complain_after_end, complain_unused, is_uninstaller,
};
use crate::setup::{Digest, Location, Setup};

/// The compiler filters files in pieces of this size.
const PIECE: usize = 1 << 16;
/// Bytes that may be read or decompressed again because files or chunks overlap, which no compiler makes them do.
const MAX_REPEATED: u64 = 1 << 32;
/// The longest path of Windows, in UTF-16 units.
const MAX_PATH: usize = 0x7FFF;

static INTERRUPTED: AtomicBool = AtomicBool::new(false);

fn stop_when_interrupted() -> Result<()> {
    if INTERRUPTED.load(Ordering::Relaxed) {
        return Err(Error::Interrupted);
    }
    Ok(())
}

struct Target {
    /// Under the output.
    path: Arc<Path>,
    /// Setup doesn't check the hash of this entry, so a file with a wrong one gets installed.
    unchecked: bool,
    /// Another file has the same destination, so this one got a number.
    numbered: bool,
    /// The destination isn't safe, so the path is another one, apart from the constants.
    changed: bool,
}

/// The data of a file and where it goes.
struct Job {
    /// Place in the order in which files are published, which also names the incomplete file.
    order: usize,
    location: Location,
    targets: Vec<Target>,
}

/// What will be written, and what was asked for and won't be.
struct Plan<'a> {
    jobs: Vec<Job>,
    /// Files that Setup takes from outside the installer.
    external: usize,
    /// Patterns that no file matches.
    unmatched: Vec<&'a str>,
}

struct Chunk<'a> {
    place: Place,
    jobs: &'a [Job],
}

/// The data whose hash Setup ignores for some entry. It looks at the entry it is installing, and two entries can share the
/// data.
fn unchecked_data(setup: &Setup) -> Result<HashSet<usize>> {
    let mut found = HashSet::new();
    for entry in setup.contents.sections.files.entries(setup) {
        let entry = entry?;
        if setup.file_options(&entry, 2)? & FILE_DONTVERIFY != 0 {
            found.extend(setup.file_location(&entry)?);
        }
    }
    Ok(found)
}

/// Decides what goes where, in the order of the data, before anything is written.
fn plan<'a>(setup: &Setup, root: &mut Root, only: &'a [String]) -> Result<Plan<'a>> {
    let folded = |name: &str| {
        let name = fold(name);
        if cfg!(windows) {
            name.replace('/', "\\")
        } else {
            name
        }
    };
    // Half of a pair stays what it is, because no pattern can ask for it.
    let folded_units = |raw: &[u8]| {
        let mut units: Vec<u32> = Vec::new();
        for char in utf16(raw) {
            match char {
                Ok(char) => {
                    units.extend(folded(char.encode_utf8(&mut [0; 4])).chars().map(u32::from))
                }
                Err(unit) => units.push(unit.into()),
            }
        }
        units
    };
    let mut patterns: Vec<(&str, Vec<char>, bool)> = Vec::new();
    for only in only {
        if patterns.iter().all(|(known, ..)| known != only) {
            patterns.push((only, folded(only).chars().collect(), false));
        }
    }
    let mut external = 0;
    let unchecked_data = unchecked_data(setup)?;
    let mut names = Names::default();
    let mut sizes: HashMap<Arc<Path>, u64> = HashMap::new();
    let mut jobs: Vec<Job> = Vec::new();
    let mut job_of: HashMap<usize, usize> = HashMap::new();
    let mut target_of: HashMap<(usize, Arc<Path>), usize> = HashMap::new();
    for entry in setup.contents.sections.files.entries(setup) {
        let entry = entry?;
        let index = setup.file_location(&entry)?;
        if index.is_none() && is_uninstaller(&entry) {
            continue;
        }
        let length = entry.raw(FILE_DEST).len() / 2;
        if index.is_some() && length > MAX_PATH {
            return fail(format!(
                "a destination of {length} characters is longer than any path"
            ));
        }
        let destination = entry.text(FILE_DEST);
        if !patterns.is_empty() {
            let name = folded_units(entry.raw(FILE_DEST));
            let mut selected = false;
            for (_, pattern, matched) in &mut patterns {
                if glob(pattern, &name) {
                    (selected, *matched) = (true, true);
                }
            }
            if !selected {
                continue;
            }
        }
        let Some(index) = index else {
            external += 1;
            continue;
        };
        let location = setup.location(index)?;
        let mut identity = location.digest.clone();
        if unchecked_data.contains(&index) {
            // A digest that Setup ignores says nothing, so it can't tell that two files are the same.
            identity.extend(index.to_le_bytes());
        }
        let plain: Arc<Path> = safe_relative(&destination).into();
        let path = names.unique(plain.clone(), &identity);
        let numbered = path != plain;
        let changed =
            loses_name(&destination) || utf16(entry.raw(FILE_DEST)).any(|char| char.is_err());
        if let Some(why) = root.refusal(&path) {
            let destination = shorten(escape(&destination));
            return fail(format!("destination {why}: {destination}"));
        }
        let size = sizes.entry(normalized(&path)).or_default();
        *size = location.size.max(*size);
        let unchecked = setup.file_options(&entry, 2)? & FILE_DONTVERIFY != 0;
        let job = *job_of.entry(index).or_insert(jobs.len());
        if job == jobs.len() {
            jobs.push(Job {
                order: 0,
                location,
                targets: Vec::new(),
            });
        }
        let Some(Job { targets, .. }) = jobs.get_mut(job) else {
            continue;
        };
        let target = *target_of
            .entry((index, path.clone()))
            .or_insert(targets.len());
        match targets.get_mut(target) {
            Some(target) => {
                target.unchecked |= unchecked;
                target.numbered |= numbered;
                target.changed |= changed;
            }
            None => targets.push(Target {
                path,
                unchecked,
                numbered,
                changed,
            }),
        }
    }
    let needed: u128 = sizes.values().map(|size| u128::from(*size)).sum();
    let available = fs4::available_space(&root.path).map_err(at(&root.path))?;
    if needed > available.into() {
        return fail(format!(
            "the files claim {needed} bytes and {available} are free"
        ));
    }
    jobs.sort_by_key(|job| (job.location.start_offset, job.location.chunk_suboffset));
    for (order, job) in jobs.iter_mut().enumerate() {
        job.order = order;
    }
    let unmatched = patterns.into_iter().filter(|(.., matched)| !matched);
    Ok(Plan {
        jobs,
        external,
        unmatched: unmatched.map(|(only, ..)| only).collect(),
    })
}

/// Groups the files, which are in the order of the data, by the chunk that holds them.
fn chunks<'a>(setup: &Setup, jobs: &'a [Job]) -> Result<Vec<Chunk<'a>>> {
    let start = |job: &Job| job.location.start_offset;
    let mut chunks = Vec::new();
    // Where the data of the chunks so far ends, and how much of it is read again.
    let (mut end, mut repeated) = (0, 0u64);
    for jobs in jobs.chunk_by(|a, b| start(a) == start(b)) {
        let Some(first) = jobs.first().map(|job| &job.location) else {
            continue;
        };
        let stored = |file: &Location| {
            let slices = (file.first_slice, file.last_slice);
            let kind = (file.encrypted, file.compressed);
            (slices, kind, file.compressed_size)
        };
        if jobs
            .iter()
            .any(|job| stored(&job.location) != stored(first))
        {
            // Setup would go by the first file it installs. The compiler writes the same in all of them.
            return fail(format!(
                "the files of the chunk at {:#x} don't agree on how it is stored",
                first.start_offset
            ));
        }
        let (mut position, mut total) = (0, 0);
        for Job { location: file, .. } in jobs {
            if file.chunk_suboffset < position {
                // The chunk is read again from its start. Its data can be larger than what it gives.
                repeated = repeated.saturating_add(position.max(first.compressed_size));
            }
            position = file.chunk_suboffset.saturating_add(file.size);
            total = position.max(total);
        }
        let place = Place {
            pos: setup.table.data_offset.saturating_add(first.start_offset),
            compressed_size: first.compressed_size,
            method: if first.compressed {
                setup.contents.compression
            } else {
                Method::Stored
            },
            total,
        };
        if place.pos < end {
            let size = place.compressed_size.saturating_add(total);
            repeated = repeated.saturating_add(size);
        }
        if repeated > MAX_REPEATED {
            // Data that many files share would let a small installer ask for endless work.
            return fail("too much of the data is shared by files that overlap");
        }
        end = place.end().max(end);
        chunks.push(Chunk { place, jobs });
    }
    Ok(chunks)
}

/// What became of the data of a file. When there is a file, it is in the staging folder and named after its order.
enum Outcome {
    Complete {
        matches: bool,
    },
    Locked,
    /// The data can't be read, for this reason.
    Damaged(Arc<str>),
}

/// What extract did with the files it was asked for.
pub enum Extracted {
    Everything,
    /// Some were skipped or have a wrong hash, or none was found.
    NotAll,
    /// Some can't be read or can't be written.
    Damaged,
}

/// Creates a folder of our own for files that aren't complete, so nothing else has to be cleaned.
fn staging_folder(root: &Path) -> io::Result<PathBuf> {
    for number in 0..1000 {
        let path = root.join(format!("{STAGING}{}-{number}", std::process::id()));
        match fs::create_dir(&path) {
            Ok(()) => return Ok(path),
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
            Err(error) => return Err(error),
        }
    }
    Err(io::Error::other("it is full of temporary directories"))
}

/// Moves a file inside the output directory, where a folder can be another file system. A link at the target is replaced
/// and not followed.
fn move_file(source: &Path, target: &Path) -> io::Result<()> {
    match fs::rename(source, target) {
        Err(error) if error.kind() == io::ErrorKind::CrossesDevices => copy_file(source, target),
        result => result,
    }
}

/// Moves a file by copying it, so that the target still never has a part of it.
fn copy_file(source: &Path, target: &Path) -> io::Result<()> {
    let staging = staging_folder(target.parent().unwrap_or(target))?;
    let copy = staging.join("copy");
    let done = fs::copy(source, &copy).and_then(|_| fs::rename(&copy, target));
    let cleaned = fs::remove_dir_all(&staging);
    done.and(cleaned)?;
    fs::remove_file(source)
}

/// Whether the system doesn't take the name of a file, unlike when the disk is full.
fn is_about_the_name(error: &io::Error) -> bool {
    use io::ErrorKind::*;
    matches!(
        error.kind(),
        InvalidFilename
            | NotADirectory
            | IsADirectory
            | AlreadyExists
            | DirectoryNotEmpty
            | NotFound
            | InvalidInput
            | PermissionDenied
    )
}

/// Gives the complete files their names, in order.
struct Publisher<'a> {
    staging: &'a Path,
    root: &'a Path,
    folders: HashSet<PathBuf>,
    written: HashSet<Arc<Path>>,
    numbered: HashSet<Arc<Path>>,
    changed: HashSet<Arc<Path>>,
    skipped: usize,
    failed: usize,
    kept: usize,
    damaged: usize,
    /// Why the first damaged file can't be read.
    reason: Option<Arc<str>>,
    unwritable: usize,
    /// Why the first of them can't be written.
    refusal: Option<String>,
}

impl<'a> Publisher<'a> {
    fn new(staging: &'a Path) -> Self {
        Publisher {
            staging,
            root: staging.parent().unwrap_or(staging),
            folders: HashSet::new(),
            written: HashSet::new(),
            numbered: HashSet::new(),
            changed: HashSet::new(),
            skipped: 0,
            failed: 0,
            kept: 0,
            damaged: 0,
            reason: None,
            unwritable: 0,
            refusal: None,
        }
    }

    fn publish(&mut self, job: &Job, outcome: &Outcome) -> Result<()> {
        let root = self.root;
        let report = |what, target: &Target| {
            complain(
                TOOL,
                &format!("{what}\t{}", shown(&root.join(&target.path))),
            );
        };
        let matches = match outcome {
            Outcome::Complete { matches } => *matches,
            Outcome::Locked => {
                self.skipped += job.targets.len();
                return Ok(());
            }
            Outcome::Damaged(reason) => {
                self.damaged += job.targets.len();
                self.reason.get_or_insert_with(|| reason.clone());
                return Ok(());
            }
        };
        let (kept, removed): (Vec<_>, Vec<_>) = job
            .targets
            .iter()
            .partition(|target| matches || target.unchecked);
        let kept = self.place(&self.staging.join(job.order.to_string()), &kept)?;
        if !matches {
            self.failed += 1;
            self.kept += kept.len();
            for target in kept {
                report("hash mismatch, kept because Setup doesn't check it", target);
            }
            for target in removed {
                report("hash mismatch, removed", target);
            }
        }
        Ok(())
    }

    /// Publishes a file under each of its names and returns the ones that the system takes.
    fn place<'t>(&mut self, staged: &Path, targets: &[&'t Target]) -> Result<Vec<&'t Target>> {
        let mut placed = Vec::new();
        let mut moved = false;
        // Each name gets a file of its own, so that changing one of them later doesn't change the others.
        let copy = self.staging.join("copy");
        let mut left = targets.len();
        for target in targets {
            stop_when_interrupted()?;
            left -= 1;
            let source = if left > 0 {
                fs::copy(staged, &copy).map_err(at(&self.root.join(&target.path)))?;
                &copy
            } else {
                staged
            };
            match self.rename(source, target) {
                Ok(()) => {
                    placed.push(*target);
                    moved = left == 0;
                }
                Err(error) if is_about_the_name(&error) => {
                    self.unwritable += 1;
                    self.refusal.get_or_insert_with(|| {
                        let text = error.to_string();
                        let end = text.find(" (os error").unwrap_or(text.len());
                        text.get(..end).unwrap_or_default().to_owned()
                    });
                }
                Err(error) => return Err(at(&self.root.join(&target.path))(error)),
            }
        }
        if !moved {
            fs::remove_file(staged).map_err(at(staged))?;
        }
        Ok(placed)
    }

    /// Replaces what is at the target without following it.
    fn rename(&mut self, staged: &Path, target: &Target) -> io::Result<()> {
        let path = &target.path;
        let folder = path.parent().unwrap_or(path);
        if !self.folders.contains(folder) {
            fs::create_dir_all(self.root.join(folder))?;
            self.folders.insert(folder.to_owned());
        }
        move_file(staged, &self.root.join(path))?;
        self.written.insert(normalized(path));
        if target.numbered {
            self.numbered.insert(normalized(path));
        }
        if target.changed {
            self.changed.insert(normalized(path));
        }
        Ok(())
    }

    /// Says what isn't in the output or has another name there, once for each kind.
    fn complain(&self, setup: &Setup, plan: &Plan, all: bool) -> Result<()> {
        let say = |count: usize, message: &str| {
            if count > 0 {
                complain(TOOL, &format!("{count} {message}"));
            }
        };
        if !plan.unmatched.is_empty() {
            let shown: Vec<_> = plan.unmatched.iter().map(|only| escape(only)).collect();
            complain(TOOL, &format!("no file matches {}", shown.join(", ")));
        }
        say(
            plan.external,
            "entries have no data in the installer, since Setup downloads or copies those files. \
             list shows them as external",
        );
        if all {
            complain_unused(setup, "written");
            complain_after_end(setup)?;
        }
        say(
            self.numbered.len(),
            "files got a number after their name, because another file has the same one. \
             list shows the original one",
        );
        say(
            self.changed.len(),
            "files got another name, because theirs isn't safe. list shows the original one",
        );
        say(
            self.skipped,
            if setup.is_unlockable() {
                "encrypted files skipped, --password decrypts them"
            } else {
                "encrypted files skipped, they use ARC4 and need innoextract"
            },
        );
        if let Some(reason) = &self.reason {
            say(
                self.damaged,
                &format!("files can't be read and weren't written, the first one because {reason}"),
            );
        }
        if let Some(refusal) = &self.refusal {
            say(
                self.unwritable,
                &format!(
                    "files can't be written under their names, the first one because {refusal}"
                ),
            );
        }
        let targets = plan.jobs.iter().flat_map(|job| &job.targets);
        let older: HashSet<&Path> = targets
            .map(|target| &*target.path)
            .filter(|path| {
                let place = self.root.join(path);
                !self.written.contains(&normalized(&Arc::from(*path)))
                    && (place.is_file() || place.is_symlink())
            })
            .collect();
        say(
            older.len(),
            "files that weren't written have the name of one that was already there, which was left as it was",
        );
        Ok(())
    }
}

enum Hasher {
    Sha1(sha1::Sha1),
    Sha256(sha2::Sha256),
    Xxh128(Box<xxhash_rust::xxh3::Xxh3>),
}

impl Hasher {
    fn new(kind: Digest) -> Self {
        match kind {
            Digest::Sha1 => Hasher::Sha1(sha1::Sha1::new()),
            Digest::Sha256 => Hasher::Sha256(sha2::Sha256::new()),
            Digest::Xxh128 => Hasher::Xxh128(Box::default()),
        }
    }

    fn update(&mut self, data: &[u8]) {
        match self {
            Hasher::Sha1(hasher) => hasher.update(data),
            Hasher::Sha256(hasher) => hasher.update(data),
            Hasher::Xxh128(hasher) => hasher.update(data),
        }
    }

    fn matches(self, digest: &[u8]) -> bool {
        match self {
            Hasher::Sha1(hasher) => hasher.finalize().as_slice() == digest,
            Hasher::Sha256(hasher) => hasher.finalize().as_slice() == digest,
            Hasher::Xxh128(hasher) => hasher.digest128().to_be_bytes() == digest,
        }
    }
}

/// Reads the files of a chunk one after the other.
struct Reader<'a> {
    setup: &'a Setup,
    staging: &'a Path,
    chunk: &'a Chunk<'a>,
    decoder: Option<Box<dyn Read + 'a>>,
    /// How much of the chunk the decoder has given.
    position: u64,
    /// Why the rest of the chunk can't be read. The other chunks still can.
    damage: Option<Arc<str>>,
}

impl Reader<'_> {
    fn read(&mut self, block: &mut [u8], job: &Job) -> Result<()> {
        stop_when_interrupted()?;
        if self.decoder.is_none() {
            let cipher = self.setup.chunk_cipher(&job.location);
            let source = &self.setup.source;
            self.decoder = Some(Opened::new(source, &self.chunk.place, cipher)?.start()?);
        }
        if let Some(decoder) = &mut self.decoder {
            decoder.read_exact(block).map_err(corrupt)?;
        }
        self.position += block.len() as u64;
        Ok(())
    }

    /// Goes to where the data of a file starts.
    fn seek(&mut self, block: &mut [u8], job: &Job) -> Result<()> {
        let target = job.location.chunk_suboffset;
        if target < self.position {
            self.decoder = None;
            self.position = 0;
        }
        while self.position < target {
            self.read(first(block, target - self.position), job)?;
        }
        Ok(())
    }

    fn extract(&mut self, job: &Job) -> Result<Outcome> {
        if job.location.encrypted && !self.setup.is_unlocked() {
            return Ok(Outcome::Locked);
        }
        if let Some(reason) = &self.damage {
            return Ok(Outcome::Damaged(reason.clone()));
        }
        match self.write(job) {
            Err(Error::Installer(reason)) => {
                let reason: Arc<str> = reason.into();
                self.damage = Some(reason.clone());
                self.decoder = None;
                // What came out of it only takes space.
                let _ = fs::remove_file(self.staging.join(job.order.to_string()));
                Ok(Outcome::Damaged(reason))
            }
            result => result,
        }
    }

    /// Writes a file under a temporary name, restoring its bytes, and checks its hash.
    fn write(&mut self, job: &Job) -> Result<Outcome> {
        let file = &job.location;
        let mut block = vec![0; PIECE];
        self.seek(&mut block, job)?;
        let path = self.staging.join(job.order.to_string());
        let mut output = File::create_new(&path).map_err(at(&path))?;
        let mut hasher = Hasher::new(file.digest_kind);
        let mut address = 0u32;
        let mut left = file.size;
        // Even an empty file needs a chunk that can be read.
        loop {
            let piece = first(&mut block, left);
            self.read(piece, job)?;
            if file.call_filter {
                filter::undo(piece, address);
                address = address.wrapping_add(piece.len() as u32);
            }
            hasher.update(piece);
            output.write_all(piece).map_err(at(&path))?;
            left -= piece.len() as u64;
            if left == 0 {
                let matches = hasher.matches(&file.digest);
                return Ok(Outcome::Complete { matches });
            }
        }
    }
}

/// The start of a block, no longer than what is left to read.
fn first(block: &mut [u8], left: u64) -> &mut [u8] {
    let size = usize::try_from(left).map_or(block.len(), |left| left.min(block.len()));
    block.get_mut(..size).unwrap_or_default()
}

/// Extracts the files in order, up to the first error.
fn run(setup: &Setup, staging: &Path, chunks: &[Chunk], publisher: &mut Publisher) -> Result<()> {
    for chunk in chunks {
        let mut reader = Reader {
            setup,
            staging,
            chunk,
            decoder: None,
            position: 0,
            damage: None,
        };
        for job in chunk.jobs {
            let outcome = reader.extract(job)?;
            stop_when_interrupted()?;
            publisher.publish(job, &outcome)?;
        }
    }
    Ok(())
}

/// Extracts the files that match one of the patterns, or all of them.
pub fn extract(
    setup: &Setup,
    installer: &OsStr,
    folder: &OsStr,
    only: &[String],
    out: &mut Output,
) -> Result<Extracted> {
    if setup.table.data_offset == 0 {
        return fail("the data isn't inside the EXE, this needs setup-1.bin");
    }
    // Without a handler, an interruption would leave the temporary directory behind.
    let _ = ctrlc::try_set_handler(|| INTERRUPTED.store(true, Ordering::Relaxed));
    let mut root = Root::create(Path::new(folder), Path::new(installer)).map_err(at(folder))?;
    let plan = plan(setup, &mut root, only)?;
    let chunks = chunks(setup, &plan.jobs)?;
    let staging = staging_folder(&root.path).map_err(at(&root.path))?;
    let mut publisher = Publisher::new(&staging);
    let done = run(setup, &staging, &chunks, &mut publisher);
    let cleaned = fs::remove_dir_all(&staging).map_err(at(&staging));
    done.and(cleaned)?;
    publisher.complain(setup, &plan, only.is_empty())?;
    let (written, root) = (publisher.written.len(), shown(&root.path));
    let (skipped, failed) = (publisher.skipped, publisher.failed);
    let more = |count, what| match count {
        0 => String::new(),
        _ => format!(", {count} {what}"),
    };
    let kept = more(publisher.kept, "kept with a wrong hash");
    let damaged = more(publisher.damaged, "unreadable");
    let unwritable = more(publisher.unwritable, "unwritable");
    out.line(&format!(
        "{written} files written to {root}, {skipped} skipped, {failed} failed{kept}{damaged}{unwritable}"
    ))?;
    let found = only.is_empty() || only.iter().any(|only| !plan.unmatched.contains(&&**only));
    Ok(if publisher.damaged > 0 || publisher.unwritable > 0 {
        Extracted::Damaged
    } else if skipped == 0 && failed == 0 && found {
        Extracted::Everything
    } else {
        Extracted::NotAll
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(target_os = "linux")]
    #[test]
    fn a_folder_can_be_another_file_system() {
        use std::os::unix::fs::MetadataExt;
        let shared = Path::new("/dev/shm");
        let device = |path: &Path| fs::metadata(path).map(|data| data.dev()).ok();
        if device(shared).is_none_or(|other| Some(other) == device(&std::env::temp_dir())) {
            eprintln!("skipped, /dev/shm isn't another file system here");
            return;
        }
        let name = format!("inno-unpack-device-{}", std::process::id());
        let staging = std::env::temp_dir().join(&name);
        let root = shared.join(&name);
        fs::create_dir_all(&staging).unwrap();
        fs::create_dir_all(root.join("app")).unwrap();
        fs::write(root.join("app/b"), "old").unwrap();
        let targets = ["app/a", "app/b"].map(|path| Target {
            path: Path::new(path).into(),
            unchecked: false,
            numbered: false,
            changed: false,
        });
        let staged = staging.join("0");
        fs::write(&staged, "new").unwrap();
        let mut publisher = Publisher {
            root: &root,
            ..Publisher::new(&staging)
        };
        let placed = publisher.place(&staged, &targets.each_ref()).unwrap();
        assert_eq!((placed.len(), publisher.unwritable), (2, 0));
        for name in ["app/a", "app/b"] {
            assert_eq!(fs::read(root.join(name)).unwrap(), b"new");
        }
        // Nothing incomplete is left on either side.
        assert_eq!(fs::read_dir(root.join("app")).unwrap().count(), 2);
        assert_eq!(fs::read_dir(&staging).unwrap().count(), 0);
        fs::remove_dir_all(&root).unwrap();
        fs::remove_dir_all(&staging).unwrap();
    }

    #[test]
    fn a_file_is_copied_to_another_file_system() {
        let name = format!("inno-unpack-copy-{}", std::process::id());
        let root = std::env::temp_dir().join(name);
        let folder = root.join("folder");
        fs::create_dir_all(&folder).unwrap();
        let (source, target) = (root.join("source"), folder.join("target"));
        for old in [None, Some("old")] {
            if let Some(old) = old {
                fs::write(&target, old).unwrap();
            }
            fs::write(&source, "new").unwrap();
            copy_file(&source, &target).unwrap();
            assert_eq!(fs::read(&target).unwrap(), b"new");
            assert!(!source.exists());
            assert_eq!(fs::read_dir(&folder).unwrap().count(), 1);
        }
        // What fails leaves the source and no temporary folder.
        fs::write(&source, "new").unwrap();
        fs::remove_file(&target).unwrap();
        fs::create_dir(&target).unwrap();
        assert!(copy_file(&source, &target).is_err());
        assert!(source.exists());
        assert_eq!(fs::read_dir(&folder).unwrap().count(), 1);
        fs::remove_dir_all(&root).unwrap();
    }
}
