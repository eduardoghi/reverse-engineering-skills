//! The command `extract`. Chunks are decompressed at the same time on several threads, but files are published in the
//! order of the installer, one at a time. An error or an interruption therefore leaves the same files that a single thread
//! would have left up to there.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::ffi::OsStr;
use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError, mpsc};
use std::thread;
use std::time::Duration;

use sha2::Digest as _;

use crate::TOOL;
use crate::chunk::{Opened, Place, corrupt};
use crate::common::{complain, escape};
use crate::destination::{Names, Root, STAGING, glob, normalized, safe_relative, shown};
use crate::error::{Error, Result, at, fail, shorten};
use crate::filter;
use crate::layout::Method;
use crate::output::{Output, fold};
use crate::report::{FILE_DEST, FILE_DONTVERIFY};
use crate::setup::{Digest, Location, Setup};

pub const MAX_THREADS: usize = 64;
/// More of them rarely help, because a solid installer has a single chunk.
const THREADS: usize = 4;
/// The compiler filters files in pieces of this size.
const PIECE: usize = 1 << 16;
/// Bytes that may be read or decompressed again because files or chunks overlap, which no compiler makes them do.
const MAX_REPEATED: u64 = 1 << 32;
/// Dictionaries that may be in memory at once. A single larger one still gets its turn, alone.
const MEMORY: u64 = 1 << 28;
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
}

/// The data of a file and where it goes.
struct Job {
    /// Place in the order in which files are published.
    order: usize,
    location: Location,
    targets: Vec<Target>,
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
fn plan(setup: &Setup, root: &mut Root, only: &[String]) -> Result<Vec<Job>> {
    let folded = |name: &str| {
        let name = fold(name);
        if cfg!(windows) {
            name.replace('/', "\\")
        } else {
            name
        }
    };
    let only: Vec<Vec<char>> = only
        .iter()
        .map(|only| folded(only).chars().collect())
        .collect();
    let unchecked_data = unchecked_data(setup)?;
    let mut names = Names::default();
    let mut sizes: HashMap<Arc<Path>, u64> = HashMap::new();
    let mut jobs: Vec<Job> = Vec::new();
    let mut job_of: HashMap<usize, usize> = HashMap::new();
    let mut target_of: HashMap<(usize, Arc<Path>), usize> = HashMap::new();
    for entry in setup.contents.sections.files.entries(setup) {
        let entry = entry?;
        let Some(index) = setup.file_location(&entry)? else {
            continue;
        };
        let length = entry.raw(FILE_DEST).len() / 2;
        if length > MAX_PATH {
            return fail(format!(
                "a destination of {length} characters is longer than any path"
            ));
        }
        let destination = entry.text(FILE_DEST);
        if !only.is_empty() {
            let name = folded(&destination);
            if !only.iter().any(|pattern| glob(pattern, &name)) {
                continue;
            }
        }
        let location = setup.location(index)?;
        let mut identity = location.digest.clone();
        if unchecked_data.contains(&index) {
            // A digest that Setup ignores says nothing, so it can't tell that two files are the same.
            identity.extend(index.to_le_bytes());
        }
        let path = names.unique(safe_relative(&destination).into(), &identity);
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
            Some(target) => target.unchecked |= unchecked,
            None => targets.push(Target { path, unchecked }),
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
    Ok(jobs)
}

/// Groups the files, which are in the order of the data, by the chunk that holds them.
fn chunks<'a>(setup: &Setup, jobs: &'a [Job]) -> Result<Vec<Chunk<'a>>> {
    let start = |job: &Job| job.location.start_offset;
    let mut chunks = Vec::new();
    // Where the data of the chunks so far ends, and how much of it is read again.
    let (mut end, mut repeated) = (0, 0u64);
    for jobs in jobs.chunk_by(|a, b| start(a) == start(b)) {
        let Some(Job {
            location: first, ..
        }) = jobs.first()
        else {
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
    Complete { matches: bool },
    Locked,
}

/// Creates a folder of our own for files that aren't complete, so nothing else has to be cleaned.
fn staging_folder(root: &Path) -> Result<PathBuf> {
    for number in 0..1000 {
        let path = root.join(format!("{STAGING}{}-{number}", std::process::id()));
        match fs::create_dir(&path) {
            Ok(()) => return Ok(path),
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
            Err(error) => return Err(at(&path)(error)),
        }
    }
    fail("the output directory is full of temporary directories")
}

/// Gives the complete files their names, in order.
struct Publisher<'a> {
    staging: &'a Path,
    root: &'a Path,
    folders: HashSet<PathBuf>,
    written: HashSet<Arc<Path>>,
    skipped: usize,
    failed: usize,
    kept: usize,
}

impl<'a> Publisher<'a> {
    fn new(staging: &'a Path) -> Self {
        Publisher {
            staging,
            root: staging.parent().unwrap_or(staging),
            folders: HashSet::new(),
            written: HashSet::new(),
            skipped: 0,
            failed: 0,
            kept: 0,
        }
    }

    fn publish(&mut self, job: &Job, outcome: &Outcome) -> Result<()> {
        let staged = self.staging.join(job.order.to_string());
        match outcome {
            Outcome::Complete { matches: true } => {
                let targets: Vec<_> = job.targets.iter().map(|target| &target.path).collect();
                self.place(&staged, &targets)
            }
            Outcome::Complete { matches: false } => {
                self.failed += 1;
                let (kept, removed): (Vec<_>, Vec<_>) =
                    job.targets.iter().partition(|target| target.unchecked);
                let kept: Vec<_> = kept.iter().map(|target| &target.path).collect();
                self.place(&staged, &kept)?;
                self.kept += kept.len();
                for path in kept {
                    let path = shown(&self.root.join(path));
                    complain(
                        TOOL,
                        &format!("hash mismatch, kept because Setup doesn't check it\t{path}"),
                    );
                }
                if let Some(target) = removed.first() {
                    let path = shown(&self.root.join(&target.path));
                    complain(TOOL, &format!("hash mismatch, removed\t{path}"));
                }
                Ok(())
            }
            Outcome::Locked => {
                self.skipped += 1;
                let target = job.targets.first();
                let path = target.map(|target| shown(&self.root.join(&target.path)));
                complain(
                    TOOL,
                    &format!("encrypted, skipped\t{}", path.unwrap_or_default()),
                );
                Ok(())
            }
        }
    }

    /// Publishes a file under each of its names, or removes it when it has none.
    fn place(&mut self, staged: &Path, targets: &[&Arc<Path>]) -> Result<()> {
        let Some((last, others)) = targets.split_last() else {
            return fs::remove_file(staged).map_err(at(staged));
        };
        // Each name gets a file of its own, so that changing one of them later doesn't change the others.
        let copy = self.staging.join("copy");
        for target in others {
            stop_when_interrupted()?;
            fs::copy(staged, &copy).map_err(at(&self.root.join(target)))?;
            self.rename(&copy, target)?;
        }
        self.rename(staged, last)
    }

    /// Replaces what is at the target without following it.
    fn rename(&mut self, staged: &Path, path: &Arc<Path>) -> Result<()> {
        let folder = path.parent().unwrap_or(path);
        if !self.folders.contains(folder) {
            let made = self.root.join(folder);
            fs::create_dir_all(&made).map_err(at(&made))?;
            self.folders.insert(folder.to_owned());
        }
        let target = self.root.join(path);
        fs::rename(staged, &target).map_err(at(&target))?;
        self.written.insert(normalized(path));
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

/// What the threads share.
struct Pool<'a> {
    setup: &'a Setup,
    staging: &'a Path,
    chunks: &'a [Chunk<'a>],
    next: AtomicUsize,
    /// The earliest file that failed. Work on later ones is useless.
    stop: AtomicUsize,
    gate: Gate,
}

impl Pool<'_> {
    fn check(&self, order: usize) -> Result<()> {
        // An earlier error is the one that gets reported.
        if order > self.stop.load(Ordering::Relaxed) {
            return Err(Error::Interrupted);
        }
        stop_when_interrupted()
    }

    /// Takes chunks until there are none left, and sends what became of each file.
    fn work(&self, results: &mpsc::Sender<(usize, Result<Outcome>)>) {
        while let Some(chunk) = self.chunks.get(self.next.fetch_add(1, Ordering::Relaxed)) {
            let mut reader = Reader {
                pool: self,
                chunk,
                decoder: None,
                position: 0,
            };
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
    decoder: Option<(Box<dyn Read + 'a>, Pass<'a>)>,
    /// How much of the chunk the decoder has given.
    position: u64,
}

impl Reader<'_> {
    fn read(&mut self, block: &mut [u8], job: &Job) -> Result<()> {
        self.pool.check(job.order)?;
        if self.decoder.is_none() {
            let setup = self.pool.setup;
            let cipher = if job.location.encrypted {
                setup.chunk_cipher(job.location.first_slice, job.location.start_offset)
            } else {
                None
            };
            let opened = Opened::new(&setup.source, &self.chunk.place, cipher)?;
            let gate = &self.pool.gate;
            let pass = gate.enter(opened.memory(), || self.pool.check(job.order))?;
            self.decoder = Some((opened.start()?, pass));
        }
        if let Some((decoder, _)) = &mut self.decoder {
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

    /// Writes a file under a temporary name, restoring its bytes, and checks its hash.
    fn extract(&mut self, job: &Job) -> Result<Outcome> {
        let file = &job.location;
        if file.encrypted && !self.pool.setup.is_unlocked() {
            return Ok(Outcome::Locked);
        }
        let mut block = vec![0; PIECE];
        self.seek(&mut block, job)?;
        let path = self.pool.staging.join(job.order.to_string());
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

type Results = mpsc::Receiver<(usize, Result<Outcome>)>;

/// Publishes the files in order while other threads finish them in any other, up to the first error.
fn publish(jobs: &[Job], results: &Results, publisher: &mut Publisher) -> Result<()> {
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

/// Extracts the files that match one of the patterns, or all of them, and returns whether every one was written.
pub fn extract(
    setup: &Setup,
    installer: &OsStr,
    folder: &OsStr,
    only: &[String],
    threads: Option<usize>,
    out: &mut Output,
) -> Result<bool> {
    if setup.table.data_offset == 0 {
        return fail("the data isn't inside the EXE, this needs setup-1.bin");
    }
    // Without a handler, an interruption would leave the temporary directory behind.
    let _ = ctrlc::try_set_handler(|| INTERRUPTED.store(true, Ordering::Relaxed));
    let threads = threads.unwrap_or_else(|| {
        let available = thread::available_parallelism();
        available.map_or(1, |count| count.get().min(THREADS))
    });
    let mut root = Root::create(Path::new(folder), Path::new(installer)).map_err(at(folder))?;
    let jobs = plan(setup, &mut root, only)?;
    let chunks = chunks(setup, &jobs)?;
    let staging = staging_folder(&root.path)?;
    let pool = Pool {
        setup,
        staging: &staging,
        chunks: &chunks,
        next: AtomicUsize::new(0),
        stop: AtomicUsize::new(usize::MAX),
        gate: Gate::new(),
    };
    let mut publisher = Publisher::new(&staging);
    let done = thread::scope(|scope| {
        let (sender, results) = mpsc::channel();
        for _ in 0..threads.min(chunks.len()) {
            let (sender, pool) = (sender.clone(), &pool);
            // With fewer threads than asked for, the ones that started do all the work.
            let _ = thread::Builder::new().spawn_scoped(scope, move || pool.work(&sender));
        }
        drop(sender);
        let done = publish(&jobs, &results, &mut publisher);
        // After an error, what the threads still do is useless.
        pool.stop.store(0, Ordering::Relaxed);
        done
    });
    let cleaned = fs::remove_dir_all(&staging).map_err(at(&staging));
    done.and(cleaned)?;
    let Publisher {
        written,
        skipped,
        failed,
        kept,
        ..
    } = publisher;
    let (written, root) = (written.len(), shown(&root.path));
    let kept = match kept {
        0 => String::new(),
        kept => format!(", {kept} kept with a wrong hash"),
    };
    out.line(&format!(
        "{written} files written to {root}, {skipped} skipped, {failed} failed{kept}"
    ))?;
    Ok(skipped == 0 && failed == 0)
}

#[cfg(test)]
mod tests {
    use super::*;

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
                    }],
                }
            })
            .collect();
        let complete = || Ok(Outcome::Complete { matches: true });
        let (sender, results) = mpsc::channel();
        sender.send((3, complete())).unwrap();
        sender.send((1, complete())).unwrap();
        sender.send((2, fail("broken"))).unwrap();
        sender.send((0, complete())).unwrap();
        let mut publisher = Publisher::new(&staging);
        let error = publish(&jobs, &results, &mut publisher).unwrap_err();
        assert!(matches!(error, Error::Installer(message) if message == "broken"));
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
