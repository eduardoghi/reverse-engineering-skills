//! The command `extract`. Chunks are decompressed at the same time on several threads, but files are published in the
//! order of the installer, one at a time. An interruption therefore leaves the same files that a single thread would have
//! left up to there. So does a failure to write or to get memory, because what failed with several threads is done again
//! by one. A chunk that can't be read doesn't stop the others.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::ffi::OsStr;
use std::fs::{self, File};
use std::io::{self, Write};
use std::iter;
use std::num::NonZero;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError, mpsc};
use std::thread;
use std::time::Duration;

use chacha20::XChaCha20;
use sha2::Digest as _;

use crate::TOOL;
use crate::chunk::{Decoder, ENDS_EARLY, Opened, Place};
use crate::common::{complain, escape};
use crate::destination::{Names, Root, STAGING, loses_name, normalized, safe_relative, shown};
use crate::error::{Error, Result, at, fail, shorten};
use crate::filter;
use crate::glob::{Folded, Glob};
use crate::interrupt::{self, Hold};
use crate::layout::Method;
use crate::limits;
use crate::output::{Output, utf16};
use crate::report::{
    FILE_DEST, FILE_DONTVERIFY, complain_after_end, complain_unused, is_uninstaller,
};
use crate::setup::{Digest, Location, Setup};
use crate::source::Source;

pub const MAX_THREADS: usize = 64;
/// The largest dictionary for each thread when their number isn't asked for. The first takes any, and the others together
/// add up to 20 MiB, so more threads never take much more memory than one. A thread can keep the memory of the largest
/// dictionary that it had, which a limit on the ones in use wouldn't count. More threads rarely help, because a solid
/// installer has a single chunk.
const SHARES: [u64; 4] = [u64::MAX, 1 << 23, 1 << 23, 1 << 22];
/// The compiler filters files in pieces of this size.
const PIECE: usize = 1 << 16;
/// Bytes that may be read or decompressed again because files or chunks overlap, which no compiler makes them do.
const MAX_REPEATED: u64 = 1 << 32;
/// Dictionaries that may be in memory at once. A single larger one still gets its turn, alone.
const MEMORY: u64 = 1 << 28;
/// The longest path of Windows, in UTF-16 units.
const MAX_PATH: usize = 0x7FFF;

/// Folders of a destination, one inside the other. Windows takes longer to create each one the deeper it is, so the time
/// would grow with the square of their number.
const MAX_FOLDERS: usize = 256;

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
    /// Place in the order in which files are published.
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
    let mut patterns: Vec<(&str, Glob, bool)> = Vec::new();
    for only in only {
        if patterns.iter().all(|(known, ..)| known != only) {
            patterns.push((only, Glob::new(only), false));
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
        if !patterns.is_empty() {
            let name = Folded::new(entry.raw(FILE_DEST));
            let mut selected = false;
            for (_, pattern, matched) in &mut patterns {
                if pattern.matches(name) {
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
        let destination = entry.text(FILE_DEST);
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
        /// Why the data after it can't be read, when it matches although the decoder went past the end or failed.
        doubt: Option<Arc<str>>,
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
///
/// It says nothing while it does, because a write to stderr can wait for as long as nothing reads it, and the staging
/// folder is still there.
struct Publisher<'a> {
    staging: &'a Path,
    root: &'a Path,
    folders: HashSet<PathBuf>,
    /// How many jobs, from the first one, need nothing else.
    published: usize,
    written: HashSet<Arc<Path>>,
    numbered: HashSet<Arc<Path>>,
    changed: HashSet<Arc<Path>>,
    /// The names that have a file with a wrong hash, or would have had it, in order, and whether it was kept. The plan
    /// holds the names, so this stays small however many there are.
    mismatched: Vec<(&'a Target, bool)>,
    skipped: usize,
    failed: usize,
    kept: usize,
    damaged: usize,
    /// Why the first damaged file can't be read.
    reason: Option<Arc<str>>,
    /// Why the data after the last file that matches can't be read, in the first chunk where it is so.
    doubt: Option<Arc<str>>,
    /// The files that match their hash in such data.
    doubtful: usize,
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
            published: 0,
            written: HashSet::new(),
            numbered: HashSet::new(),
            changed: HashSet::new(),
            mismatched: Vec::new(),
            skipped: 0,
            failed: 0,
            kept: 0,
            damaged: 0,
            reason: None,
            doubt: None,
            doubtful: 0,
            unwritable: 0,
            refusal: None,
        }
    }

    fn publish(&mut self, job: &'a Job, outcome: &Outcome) -> Result<()> {
        self.add(job, outcome)?;
        self.published = job.order + 1;
        Ok(())
    }

    fn add(&mut self, job: &'a Job, outcome: &Outcome) -> Result<()> {
        let is_doubtful = matches!(outcome, Outcome::Complete { doubt: Some(_), .. });
        let matches = match outcome {
            Outcome::Complete { matches, doubt } => {
                if let Some(doubt) = doubt {
                    self.doubt.get_or_insert_with(|| doubt.clone());
                }
                *matches
            }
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
        if is_doubtful {
            self.doubtful += job.targets.len();
        }
        if !matches {
            self.failed += 1;
            self.kept += kept.len();
            let kept = kept.into_iter().map(|target| (target, true));
            let removed = removed.into_iter().map(|target| (target, false));
            self.mismatched.extend(kept.chain(removed));
        }
        Ok(())
    }

    /// Says which files have a wrong hash, one line each, in the order in which they were published.
    fn report_mismatches(&self) {
        for &(target, kept) in &self.mismatched {
            let what = if kept {
                "hash mismatch, kept because Setup doesn't check it"
            } else {
                "hash mismatch, removed"
            };
            let path = shown(&self.root.join(&target.path));
            complain(TOOL, &format!("{what}\t{path}"));
        }
    }

    /// Publishes a file under each of its names and returns the ones that the system takes.
    fn place<'t>(&mut self, staged: &Path, targets: &[&'t Target]) -> Result<Vec<&'t Target>> {
        let mut placed = Vec::new();
        let mut moved = false;
        // Counted at the end, since a failure on a later name has the whole job done again.
        let mut refused = 0;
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
                    refused += 1;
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
        self.unwritable += refused;
        Ok(placed)
    }

    /// Replaces what is at the target without following it.
    fn rename(&mut self, staged: &Path, target: &Target) -> io::Result<()> {
        let path = &target.path;
        let folder = path.parent().unwrap_or(path);
        if !self.folders.contains(folder) {
            if folder.components().count() > MAX_FOLDERS {
                let reason = format!("it's inside more than {MAX_FOLDERS} folders");
                return Err(io::Error::new(io::ErrorKind::InvalidFilename, reason));
            }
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
        if let (0, Some(doubt)) = (self.damaged, &self.doubt) {
            say(
                self.doubtful,
                &format!(
                    "files are in damaged data, although they match their hash, the first one because {doubt}"
                ),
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

/// Limits the memory of the dictionaries in use at the same time.
struct Gate {
    left: Mutex<u64>,
    freed: Condvar,
}

/// The right to a part of that memory, given back when this is dropped.
struct Pass<'a>(&'a Gate, u64);

impl Gate {
    fn new() -> Self {
        Gate {
            left: Mutex::new(MEMORY),
            freed: Condvar::new(),
        }
    }

    fn left(&self) -> MutexGuard<'_, u64> {
        self.left.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn enter(&self, memory: u64, check: impl Fn() -> Result<()>) -> Result<Pass<'_>> {
        let memory = memory.min(MEMORY);
        let mut left = self.left();
        while *left < memory {
            check()?;
            let waited = self.freed.wait_timeout(left, Duration::from_millis(100));
            left = waited.unwrap_or_else(PoisonError::into_inner).0;
        }
        *left -= memory;
        Ok(Pass(self, memory))
    }
}

impl Drop for Pass<'_> {
    fn drop(&mut self) {
        *self.0.left() += self.1;
        self.0.freed.notify_all();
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

/// Chunks that can go to any thread that takes dictionaries this large.
struct Queue<'a> {
    share: u64,
    chunks: Vec<&'a Chunk<'a>>,
    next: AtomicUsize,
}

/// Puts each chunk in the queue of the smallest share where the memory of its decoder fits. They go from the largest share,
/// which has to fit everything, to the smallest.
fn queues<'a>(
    source: &Source,
    chunks: &'a [Chunk<'a>],
    cipher: impl Fn(&Location) -> Option<XChaCha20>,
    shares: &[u64],
) -> Vec<Queue<'a>> {
    let memory = |chunk: &Chunk| {
        let cipher = chunk.jobs.first().and_then(|job| cipher(&job.location));
        // What is wrong with it is said when it is extracted.
        Opened::new(source, &chunk.place, cipher).map_or(0, |opened| opened.memory())
    };
    let mut queues: Vec<Queue> = Vec::new();
    for &share in shares {
        if queues.last().is_none_or(|last| last.share != share) {
            queues.push(Queue {
                share,
                chunks: Vec::new(),
                next: AtomicUsize::new(0),
            });
        }
    }
    for chunk in chunks {
        // A single thread takes them all.
        let memory = if shares.len() > 1 { memory(chunk) } else { 0 };
        if let Some(queue) = queues.iter_mut().rfind(|queue| queue.share >= memory) {
            queue.chunks.push(chunk);
        }
    }
    queues.retain(|queue| !queue.chunks.is_empty());
    queues
}

/// Takes the chunks that fit in a share until there are none left. The ones that fewer threads can take go first.
fn take<'q, 'a>(queues: &'q [Queue<'a>], share: u64) -> impl Iterator<Item = &'a Chunk<'a>> + 'q {
    let queues = queues.iter().filter(move |queue| queue.share <= share);
    queues.flat_map(|queue| {
        iter::from_fn(|| {
            let next = queue.next.fetch_add(1, Ordering::Relaxed);
            queue.chunks.get(next).copied()
        })
    })
}

/// What the threads share.
struct Pool<'a> {
    setup: &'a Setup,
    staging: &'a Path,
    chunks: &'a [Chunk<'a>],
    queues: Vec<Queue<'a>>,
    /// The earliest file that failed. Work on later ones is useless.
    stop: AtomicUsize,
    gate: Gate,
}

impl<'a> Pool<'a> {
    fn check(&self, order: usize) -> Result<()> {
        // An earlier error is the one that gets reported.
        if order > self.stop.load(Ordering::Relaxed) {
            return Err(Error::Interrupted);
        }
        stop_when_interrupted()
    }

    /// Extracts on several threads and publishes on this one.
    fn share(&self, shares: &[u64], jobs: &'a [Job], publisher: &mut Publisher<'a>) -> Result<()> {
        thread::scope(|scope| {
            let (sender, results) = mpsc::channel();
            for &share in shares {
                if self.queues.iter().all(|queue| queue.share > share) {
                    continue;
                }
                let sender = sender.clone();
                // With fewer threads than asked for, the ones that started do the work that fits in their share, and
                // what is left goes to this thread.
                let _ =
                    thread::Builder::new().spawn_scoped(scope, move || self.work(share, &sender));
            }
            drop(sender);
            let done = publish(jobs, &results, publisher);
            // After an error, what the threads still do is useless.
            self.stop.store(0, Ordering::Relaxed);
            done
        })
    }

    /// Extracts and publishes on this thread the files that weren't published yet, one at a time.
    fn alone(&self, publisher: &mut Publisher<'a>) -> Result<()> {
        let chunks: &'a [Chunk<'a>] = self.chunks;
        for chunk in chunks {
            let mut reader = Reader::new(self, chunk);
            for job in chunk.jobs {
                if job.order >= publisher.published {
                    let outcome = reader.extract(job)?;
                    stop_when_interrupted()?;
                    publisher.publish(job, &outcome)?;
                }
            }
        }
        Ok(())
    }

    /// Takes away what the threads left, and goes on without them. They may be why it failed, since the files that they
    /// prepare fill the disk, and they take descriptors and memory.
    fn again_alone(&self, publisher: &mut Publisher<'a>) -> Result<()> {
        stop_when_interrupted()?;
        fs::remove_dir_all(self.staging).map_err(at(self.staging))?;
        fs::create_dir(self.staging).map_err(at(self.staging))?;
        self.stop.store(usize::MAX, Ordering::Relaxed);
        self.alone(publisher)
    }

    /// Extracts the chunks that fit in this share, and sends what became of each file.
    fn work(&self, share: u64, results: &mpsc::Sender<(usize, Result<Outcome>)>) {
        for chunk in take(&self.queues, share) {
            let mut reader = Reader::new(self, chunk);
            for job in chunk.jobs {
                let result = reader.extract(job);
                let failed = result.is_err();
                if failed {
                    self.stop.fetch_min(job.order, Ordering::Relaxed);
                }
                if results.send((job.order, result)).is_err() || failed {
                    return;
                }
            }
        }
    }
}

/// Reads the files of a chunk one after the other.
struct Reader<'a> {
    pool: &'a Pool<'a>,
    chunk: &'a Chunk<'a>,
    decoder: Option<(Decoder<'a>, Pass<'a>)>,
    has_started: bool,
    /// How much of the chunk the decoder has given.
    position: u64,
    /// Why the rest of the chunk can't be read. The other chunks still can.
    damage: Option<Arc<str>>,
}

impl<'a> Reader<'a> {
    fn new(pool: &'a Pool<'a>, chunk: &'a Chunk<'a>) -> Self {
        Reader {
            pool,
            chunk,
            decoder: None,
            has_started: false,
            position: 0,
            damage: None,
        }
    }

    fn read(&mut self, block: &mut [u8], job: &Job) -> Result<()> {
        self.pool.check(job.order)?;
        if self.decoder.is_none() {
            let setup = self.pool.setup;
            let cipher = setup.chunk_cipher(&job.location);
            let opened = Opened::new(&setup.source, &self.chunk.place, cipher)?;
            let gate = &self.pool.gate;
            let pass = gate.enter(opened.memory(), || self.pool.check(job.order))?;
            self.decoder = Some((opened.start()?, pass));
            self.has_started = true;
        }
        if let Some((decoder, _)) = &mut self.decoder {
            decoder.read_exact(block)?;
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
        if job.location.encrypted && !self.pool.setup.is_unlocked() {
            return Ok(Outcome::Locked);
        }
        let path = self.pool.staging.join(job.order.to_string());
        let reason = if let Some(reason) = &self.damage {
            reason.clone()
        } else {
            match self.write(job, &path) {
                Err(Error::Installer(reason)) => {
                    let reason: Arc<str> = reason.into();
                    self.damage = Some(reason.clone());
                    self.decoder = None;
                    // What came out of it only takes space.
                    let _ = fs::remove_file(&path);
                    reason
                }
                result => return result,
            }
        };
        let file = &job.location;
        // An empty file needs none of the data that can't be read, only a chunk that is one.
        if self.has_started && file.size == 0 && Hasher::new(file.digest_kind).matches(&file.digest)
        {
            File::create_new(&path).map_err(at(&path))?;
            return Ok(Outcome::Complete {
                matches: true,
                doubt: Some(reason),
            });
        }
        Ok(Outcome::Damaged(reason))
    }

    /// Writes a file under a temporary name, restoring its bytes, and checks its hash.
    fn write(&mut self, job: &Job, path: &Path) -> Result<Outcome> {
        let file = &job.location;
        let mut block = vec![0; PIECE];
        self.seek(&mut block, job)?;
        let mut output = File::create_new(path).map_err(at(path))?;
        let mut hasher = Hasher::new(file.digest_kind);
        let mut address = 0u32;
        let mut left = file.size;
        // Even an empty file needs a chunk that can be read.
        loop {
            let piece = first(&mut block, left);
            let is_last = left == piece.len() as u64;
            if is_last {
                // The zeros of a new block would pass for the end of a file of zeros that the decoder never gave.
                piece.fill(0xAA);
            }
            let failure = match self.read(piece, job) {
                // The end of the file can be there all the same.
                Err(Error::Installer(reason)) if is_last && self.decoder.is_some() => Some(reason),
                result => result.map(|()| None)?,
            };
            if file.call_filter {
                filter::undo(piece, address);
                address = address.wrapping_add(piece.len() as u32);
            }
            hasher.update(piece);
            output.write_all(piece).map_err(at(path))?;
            left -= piece.len() as u64;
            if left == 0 {
                let matches = hasher.matches(&file.digest);
                let has_failed = failure.is_some();
                let decoder = self.decoder.as_ref();
                let is_past_end = decoder.is_some_and(|(decoder, _)| decoder.is_past_end());
                let doubt = failure.or_else(|| is_past_end.then(|| ENDS_EARLY.to_owned()));
                if let Some(reason) = &doubt
                    && !matches
                {
                    // Setup ignores the hash of some files, but it installs none that it can't read.
                    return fail(reason);
                }
                let doubt = doubt.map(Arc::from);
                if has_failed {
                    self.damage = doubt.clone();
                    self.decoder = None;
                }
                return Ok(Outcome::Complete { matches, doubt });
            }
        }
    }
}

/// The start of a block, no longer than what is left to read.
fn first(block: &mut [u8], left: u64) -> &mut [u8] {
    let size = usize::try_from(left).map_or(block.len(), |left| left.min(block.len()));
    block.get_mut(..size).unwrap_or_default()
}

type Results = mpsc::Receiver<(usize, Result<Outcome>)>;

/// Publishes the files in order while other threads finish them in any other, up to the first error.
fn publish<'a>(jobs: &'a [Job], results: &Results, publisher: &mut Publisher<'a>) -> Result<()> {
    // Finished files that wait for an earlier one.
    let mut waiting = BTreeMap::new();
    for job in jobs {
        let result = loop {
            if let Some(result) = waiting.remove(&job.order) {
                break result;
            }
            match results.recv() {
                Ok((order, result)) => waiting.insert(order, result),
                Err(_) => return Err(Error::Other("can't start a thread".to_owned())),
            };
        };
        stop_when_interrupted()?;
        publisher.publish(job, &result?)?;
    }
    Ok(())
}

/// Lets the signals end the program again, once nothing is left incomplete. A failure of the work stands. A signal that
/// came while they were held interrupts a work that didn't fail, since it doesn't come again.
fn release(held: &Hold, done: Result<()>) -> Result<()> {
    let was_signalled = held.release();
    done?;
    if was_signalled {
        return Err(Error::Interrupted);
    }
    Ok(())
}

/// Extracts the files that match one of the patterns, or all of them.
pub fn extract(
    setup: &Setup,
    installer: &OsStr,
    folder: &OsStr,
    only: &[String],
    threads: Option<usize>,
    out: &mut Output,
) -> Result<Extracted> {
    if setup.table.data_offset == 0 {
        return fail("the data isn't inside the EXE, this needs setup-1.bin");
    }
    // Without a handler, an interruption would leave the temporary directory behind.
    interrupt::listen(&INTERRUPTED);
    let mut shares = threads.map_or(SHARES.to_vec(), |threads| vec![u64::MAX; threads]);
    if threads.is_none() {
        shares.truncate(thread::available_parallelism().map_or(1, NonZero::get));
    }
    let mut root = Root::create(Path::new(folder), Path::new(installer)).map_err(at(folder))?;
    let plan = plan(setup, &mut root, only)?;
    let chunks = chunks(setup, &plan.jobs)?;
    shares.truncate(limits::threads(shares.len().min(chunks.len()), MEMORY));
    // Until the staging folder is gone, a signal doesn't end the program by itself.
    let held = Hold::new(&INTERRUPTED);
    let staging = staging_folder(&root.path).map_err(at(&root.path))?;
    let pool = Pool {
        setup,
        staging: &staging,
        chunks: &chunks,
        queues: queues(
            &setup.source,
            &chunks,
            |location| setup.chunk_cipher(location),
            &shares,
        ),
        stop: AtomicUsize::new(usize::MAX),
        gate: Gate::new(),
    };
    let mut publisher = Publisher::new(&staging);
    let done = if !shares.is_empty() {
        match pool.share(&shares, &plan.jobs, &mut publisher) {
            // Only what fails again, with one thread, is a failure.
            Err(Error::Other(_)) => pool.again_alone(&mut publisher),
            done => done,
        }
    } else {
        pool.alone(&mut publisher)
    };
    // An empty folder goes without a free descriptor, which remove_dir_all needs.
    let cleaned = fs::remove_dir(&staging)
        .or_else(|_| fs::remove_dir_all(&staging))
        .map_err(at(&staging));
    // What is left to say can wait for a reader, so a signal ends that too.
    let end = release(&held, done.and(cleaned));
    publisher.report_mismatches();
    end?;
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
    let is_damaged = publisher.damaged > 0 || publisher.doubt.is_some();
    Ok(if is_damaged || publisher.unwritable > 0 {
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
    use crate::source::with_file;

    /// Runs itself again after a shell that ignores SIGHUP, since a test can't do that to itself.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_signal_that_came_while_held_interrupts_a_work_that_did_not_fail() {
        const CHILD: &str = "END_AFTER_A_SIGNAL";
        const EXPECTED: i32 = 3;
        if std::env::var_os(CHILD).is_some() {
            interrupt::listen(&INTERRUPTED);
            let held = Hold::new(&INTERRUPTED);
            let before = release(&held, Ok(()));
            held.again();
            signal_hook::low_level::raise(signal_hook::consts::SIGTERM).unwrap();
            let failed = release(&held, Err(Error::Other("full".to_owned())));
            let whole = release(&held, Ok(()));
            let is_expected = matches!(
                (before, failed, whole),
                (Ok(()), Err(Error::Other(_)), Err(Error::Interrupted))
            );
            std::process::exit(if is_expected { EXPECTED } else { 1 });
        }
        let name = "a_signal_that_came_while_held_interrupts_a_work_that_did_not_fail";
        // The name of this test without the one of the crate, as the harness takes it.
        let path = module_path!().split_once("::").map_or("", |(_, path)| path);
        let status = std::process::Command::new("sh")
            .args(["-c", "trap '' HUP; exec \"$0\" \"$@\""])
            .arg(std::env::current_exe().unwrap())
            .args(["--exact", &format!("{path}::{name}")])
            .env(CHILD, "")
            .stdout(std::process::Stdio::null())
            .status()
            .unwrap();
        assert_eq!(status.code(), Some(EXPECTED));
    }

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

    /// A job that fails is done again, so the names that it was refused until then must not be counted.
    #[cfg(unix)]
    #[test]
    fn a_job_that_fails_counts_no_refused_name() {
        let name = format!("inno-unpack-refused-{}", std::process::id());
        let root = std::env::temp_dir().join(name);
        fs::create_dir_all(&root).unwrap();
        std::os::unix::fs::symlink("loop", root.join("loop")).unwrap();
        let staging = staging_folder(&root).unwrap();
        // The system takes neither the first name nor the second, and only the first is about the name.
        let targets = [&"a".repeat(300), "loop/x/b", "c"].map(|path| Target {
            path: Path::new(path).into(),
            unchecked: false,
            numbered: false,
            changed: false,
        });
        let staged = staging.join("0");
        fs::write(&staged, "new").unwrap();
        let mut publisher = Publisher::new(&staging);
        assert!(publisher.place(&staged, &targets.each_ref()).is_err());
        assert_eq!(publisher.unwritable, 0);
        fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn only_one_thread_takes_large_dictionaries() {
        const MIB: u64 = 1 << 20;
        let sizes = [64, 0, 8, 4, 32, 9, 6, 64, 1].map(|size| size * MIB);
        // LZMA that declares each dictionary, or data that needs none.
        let data: Vec<u8> = sizes
            .iter()
            .flat_map(|&size| [b"zlb\x1a\x5D", &(size as u32).to_le_bytes()[..]].concat())
            .collect();
        let mut pos = 0;
        let chunks = sizes.map(|size| {
            let place = Place {
                pos,
                compressed_size: 5,
                method: if size > 0 {
                    Method::Lzma
                } else {
                    Method::Stored
                },
                total: u64::MAX,
            };
            pos = place.end();
            Chunk { place, jobs: &[] }
        });
        // What a thread with the second share takes, and then one with the first.
        let taken = |shares: &[u64], first: u64, second: u64| {
            let queues = with_file(&data, |source| queues(source, &chunks, |_| None, shares));
            [first, second].map(|share| {
                let chunks = take(&queues, share).map(|chunk| {
                    let index = chunks.iter().position(|other| std::ptr::eq(chunk, other));
                    sizes[index.unwrap()] / MIB
                });
                chunks.collect::<Vec<_>>()
            })
        };
        let all = sizes.map(|size| size / MIB).to_vec();
        assert_eq!(
            taken(&SHARES, SHARES[3], SHARES[0]),
            [vec![0, 4, 1], vec![64, 32, 9, 64, 8, 6]]
        );
        assert_eq!(
            taken(&SHARES, SHARES[1], SHARES[0]),
            [vec![8, 6, 0, 4, 1], vec![64, 32, 9, 64]]
        );
        assert_eq!(taken(&SHARES[..1], u64::MAX, 0), [all.clone(), vec![]]);
        // The number of threads that was asked for shares everything.
        assert_eq!(taken(&[u64::MAX; 3], u64::MAX, u64::MAX), [all, vec![]]);
        assert!(SHARES[1..].iter().sum::<u64>() <= 20 * MIB);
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

    #[test]
    fn files_are_published_in_order_up_to_the_first_error() {
        let name = format!("inno-unpack-publish-{}", std::process::id());
        let root = std::env::temp_dir().join(name);
        fs::create_dir_all(&root).unwrap();
        let staging = staging_folder(&root).unwrap();
        let jobs: Vec<Job> = ["a/0", "a/1", "b/2", "b/3"]
            .into_iter()
            .enumerate()
            .map(|(order, name)| {
                fs::write(staging.join(order.to_string()), name).unwrap();
                let location = Location {
                    first_slice: 0,
                    last_slice: 0,
                    start_offset: 0,
                    chunk_suboffset: 0,
                    size: 3,
                    compressed_size: 3,
                    digest: Vec::new(),
                    digest_kind: Digest::Sha256,
                    call_filter: false,
                    encrypted: false,
                    compressed: false,
                };
                Job {
                    order,
                    location,
                    targets: vec![Target {
                        path: Path::new(name).into(),
                        unchecked: false,
                        numbered: false,
                        changed: false,
                    }],
                }
            })
            .collect();
        let complete = || {
            Ok(Outcome::Complete {
                matches: true,
                doubt: None,
            })
        };
        let (sender, results) = mpsc::channel();
        sender.send((3, complete())).unwrap();
        sender.send((1, complete())).unwrap();
        sender
            .send((2, Err(Error::Other("broken".to_owned()))))
            .unwrap();
        sender.send((0, complete())).unwrap();
        let mut publisher = Publisher::new(&staging);
        let error = publish(&jobs, &results, &mut publisher).unwrap_err();
        assert!(matches!(error, Error::Other(message) if message == "broken"));
        assert_eq!(fs::read(root.join("a/0")).unwrap(), b"a/0");
        assert_eq!(fs::read(root.join("a/1")).unwrap(), b"a/1");
        assert!(!root.join("b").exists());
        assert_eq!(publisher.written.len(), 2);
        fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn a_dictionary_larger_than_the_budget_waits_for_its_turn() {
        let gate = Gate::new();
        let small = gate.enter(1, || Ok(())).unwrap();
        assert!(gate.enter(u64::MAX, || Err(Error::Interrupted)).is_err());
        drop(small);
        assert!(gate.enter(u64::MAX, || Err(Error::Interrupted)).is_ok());
    }
}
