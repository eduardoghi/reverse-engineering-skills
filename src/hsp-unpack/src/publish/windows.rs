//! DIR and every folder on the way to it are held open without `FILE_SHARE_DELETE`, from the root
//! down, so none of them can be renamed, deleted or replaced by a junction while files are written.
//! A file is also held open inside DIR, which keeps it from being empty, since Windows can turn an
//! empty folder into a junction. Files are then written by the path without links that this holds.
//!
//! A file is replaced with `ReplaceFileW`, which keeps its access list, creation time and named
//! streams, but not its owner. Windows doesn't promise that it is atomic, so it always gets a
//! backup name, and the old file goes back to its name when it fails.
//!
//! The temporary file has the access list that DIR gives a new file until `ReplaceFileW`, which can
//! let more people read it than the old file did.
//!
//! A volume where Windows doesn't tell the final path of a folder, as some RAM disks and network
//! shares, isn't written to.

use std::cell::Cell;
use std::fs::{self, File, OpenOptions};
use std::io;
use std::os::windows::fs::{FileTypeExt, MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};

use winsafe::guard::CloseHandleGuard;
use winsafe::{HFILE, MoveFileEx, ReplaceFile, co};

use super::{changed, create_free};

const SHARE_READ_AND_WRITE: u32 = 0x1 | 0x2;
const FLAG_DELETE_ON_CLOSE: u32 = 0x0400_0000;
const FLAG_BACKUP_SEMANTICS: u32 = 0x0200_0000;
const FLAG_OPEN_REPARSE_POINT: u32 = 0x0020_0000;
const GENERIC_WRITE: u32 = 0x4000_0000;
const DELETE: u32 = 0x0001_0000;
const ATTRIBUTE_REPARSE_POINT: u32 = 0x400;
/// The hidden, system and not content indexed attributes, which the new file is created with.
const KEPT_ATTRIBUTES: u32 = 0x2 | 0x4 | 0x2000;

pub struct Folder {
    /// DIR without links.
    path: PathBuf,
    /// The file that keeps DIR from being empty, which goes away when it is closed.
    _guard: File,
    /// DIR and the folders above it.
    _held: Vec<File>,
}

/// The regular file that is replaced.
pub struct Old {
    /// What Windows told about it before anything was written.
    found: Found,
    /// Open without asking for anything, which `ReplaceFileW` allows, so no other file gets its
    /// identity while the new one is written.
    held: CloseHandleGuard<HFILE>,
}

/// Which file one is, and what changes when it is written to.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Found {
    /// The volume and the index.
    identity: (u32, u64),
    size: u64,
    written: (u32, u32),
    attributes: u32,
}

impl Folder {
    pub fn open(path: &Path, next: &Cell<u32>) -> io::Result<Self> {
        Self::lock(fs::canonicalize(path)?, next)
    }

    /// Holds the folder at `path`, which has no links, and the folders above it.
    fn lock(path: PathBuf, next: &Cell<u32>) -> io::Result<Self> {
        let mut on_the_way: Vec<_> = path.ancestors().collect();
        on_the_way.reverse();
        // Each one is looked at once the one above can't change.
        let held = on_the_way
            .into_iter()
            .map(|folder| hold(folder, folder == path))
            .collect::<io::Result<_>>()?;
        let guard = create_guard(&path, next)?;
        // Nothing on the way can change from here on, so this tells whether it did before.
        if fs::canonicalize(&path)? != path {
            return Err(moved_on_the_way());
        }
        Ok(Self {
            path,
            _guard: guard,
            _held: held,
        })
    }

    /// The folder that is written to is held, so its path still leads to it.
    pub fn check_place(&self, _: &Path) -> io::Result<()> {
        Ok(())
    }

    pub fn existing(&self, name: &str, _: &Path) -> io::Result<Option<Old>> {
        let path = self.path.join(name);
        let found = match fs::symlink_metadata(&path) {
            Ok(found) => found,
            Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(error) => return Err(error),
        };
        check_is_file(&found)?;
        // A reparse point that isn't a link is a file like any other when it can be followed, as
        // one of OneDrive. A socket or an app alias can't.
        if found.file_attributes() & ATTRIBUTE_REPARSE_POINT != 0 {
            check_is_file(&fs::metadata(&path)?)?;
        }
        // Without sharing, Windows refuses a file that is open, as the input is, and as a program
        // that runs.
        let file = OpenOptions::new()
            .write(true)
            .share_mode(0)
            .custom_flags(FLAG_OPEN_REPARSE_POINT)
            .open(&path)?;
        let found = file.metadata()?;
        check_is_file(&found)?;
        drop(file);
        let (found, held) = look(&path)?;
        Ok(Some(Old { found, held }))
    }

    pub fn create(&self, name: &str, old: Option<&Old>) -> io::Result<File> {
        let mut options = OpenOptions::new();
        options.write(true).create_new(true).share_mode(0);
        let attributes = old.map_or(0, |old| old.found.attributes & KEPT_ATTRIBUTES);
        if attributes != 0 {
            options.attributes(attributes);
        }
        options.open(self.path.join(name))
    }

    pub fn commit(
        &self,
        file: File,
        temporary: &str,
        name: &str,
        old: Option<Old>,
        next: &Cell<u32>,
    ) -> io::Result<()> {
        drop(file);
        let Some(old) = old else {
            return self.place_new(temporary, name);
        };
        let path = self.path.join(name);
        let is_unchanged = match fs::symlink_metadata(&path) {
            Ok(now) => now.is_file() && look(&path)?.0 == old.found,
            Err(error) if error.kind() == io::ErrorKind::NotFound => false,
            Err(error) => return Err(error),
        };
        if !is_unchanged {
            return Err(changed());
        }
        self.replace(temporary, name, old, next)
    }

    fn place_new(&self, temporary: &str, name: &str) -> io::Result<()> {
        let (from, to) = (self.path.join(temporary), self.path.join(name));
        move_new(&from, &to).map_err(|error| {
            if error.kind() == io::ErrorKind::AlreadyExists {
                changed()
            } else {
                error
            }
        })
    }

    fn replace(&self, temporary: &str, name: &str, old: Old, next: &Cell<u32>) -> io::Result<()> {
        // `ReplaceFileW` would take over a backup that exists, so its name has to be free.
        let (backup, ()) = create_free(next, "old", |backup| {
            match fs::symlink_metadata(self.path.join(backup)) {
                Ok(_) => Err(io::ErrorKind::AlreadyExists.into()),
                Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(()),
                Err(error) => Err(error),
            }
        })?;
        let (from, to, aside) = (
            self.path.join(temporary),
            self.path.join(name),
            self.path.join(&backup),
        );
        let flags = co::REPLACEFILE::default();
        match ReplaceFile(text(&to)?, text(&from)?, Some(text(&aside)?), flags) {
            Ok(()) => discard(&aside, old),
            Err(error) => Err(put_back(&aside, &to, system_error(error))),
        }
    }

    pub fn remove(&self, name: &str) -> io::Result<()> {
        fs::remove_file(self.path.join(name))
    }
}

/// Holds a folder open. While it is, nobody can rename or delete it.
fn hold(path: &Path, is_output: bool) -> io::Result<File> {
    let mut options = OpenOptions::new();
    options
        .share_mode(SHARE_READ_AND_WRITE)
        .custom_flags(FLAG_BACKUP_SEMANTICS | FLAG_OPEN_REPARSE_POINT);
    // Windows only keeps others away from what is opened to be read or written. Someone who can't
    // list a folder above DIR still holds it, and then what is held below it keeps it in place. Any
    // other failure, as of a folder that someone has open to delete, isn't got around.
    let file = match options.clone().read(true).open(path) {
        Err(error) if !is_output && error.kind() == io::ErrorKind::PermissionDenied => {
            options.access_mode(0).open(path)
        }
        opened => opened,
    }?;
    if !file.metadata()?.is_dir() {
        return Err(moved_on_the_way());
    }
    Ok(file)
}

fn moved_on_the_way() -> io::Error {
    io::Error::other("a folder on the way to DIR became a link or a file")
}

/// Makes a file in the folder, which keeps it from being empty and goes away when it is closed.
fn create_guard(folder: &Path, next: &Cell<u32>) -> io::Result<File> {
    let (_, guard) = create_free(next, "lock", |name| {
        OpenOptions::new()
            .write(true)
            .create_new(true)
            .access_mode(GENERIC_WRITE | DELETE)
            .share_mode(0)
            .custom_flags(FLAG_DELETE_ON_CLOSE)
            .open(folder.join(name))
    })?;
    Ok(guard)
}

/// Removes the backup of a file that was replaced, if it is that file.
fn discard(backup: &Path, old: Old) -> io::Result<()> {
    // Read again from the old file, since FAT can change the index of a file that is renamed.
    let is_old = tell(&old.held)
        .and_then(|now| look(backup).map(|(found, _)| found.identity == now.identity));
    // Let go of it, so that its name can be removed.
    drop(old);
    let (kind, why) = match is_old {
        Ok(true) => match fs::remove_file(backup) {
            Ok(()) => return Ok(()),
            Err(error) => (error.kind(), format!("it can't be removed: {error}")),
        },
        Ok(false) => (io::ErrorKind::Other, "it isn't the old file".to_owned()),
        Err(error) => (error.kind(), format!("it can't be looked at: {error}")),
    };
    let message = format!(
        "the new file is in place, but {} stays, since {why}",
        name_of(backup)
    );
    Err(io::Error::new(kind, message))
}

/// `ReplaceFileW` can fail with the old file already under the backup name. It gets its own name
/// back, unless another file took it, and then the error says where it is.
fn put_back(backup: &Path, to: &Path, failed: io::Error) -> io::Error {
    let is_absent =
        fs::symlink_metadata(backup).is_err_and(|error| error.kind() == io::ErrorKind::NotFound);
    if is_absent || move_new(backup, to).is_ok() {
        return failed;
    }
    let message = format!("{failed}. The old file is now {}", name_of(backup));
    io::Error::new(failed.kind(), message)
}

/// Renames a file to a name that is free.
fn move_new(from: &Path, to: &Path) -> io::Result<()> {
    // Without the flag that replaces, a name that is taken is refused.
    let flags = co::MOVEFILE::default();
    MoveFileEx(text(from)?, Some(text(to)?), flags).map_err(system_error)
}

fn name_of(path: &Path) -> String {
    let name = path.file_name().unwrap_or_default();
    name.to_string_lossy().into_owned()
}

fn check_is_file(found: &fs::Metadata) -> io::Result<()> {
    let kind = if found.file_type().is_symlink_dir() {
        "a link to a folder or a junction"
    } else if found.is_symlink() {
        "a symbolic link"
    } else if found.is_dir() {
        "a folder"
    } else if found.is_file() {
        return Ok(());
    } else {
        "something that isn't a file"
    };
    let message = format!("{kind} is there, which extract doesn't write over");
    Err(io::Error::other(message))
}

/// What Windows tells about a file, without following a link, and the handle that told it.
fn look(path: &Path) -> io::Result<(Found, CloseHandleGuard<HFILE>)> {
    let share = co::FILE_SHARE::READ | co::FILE_SHARE::WRITE | co::FILE_SHARE::DELETE;
    let (file, _) = HFILE::CreateFile(
        text(path)?,
        co::GENERIC::default(),
        Some(share),
        None,
        co::DISPOSITION::OPEN_EXISTING,
        co::FILE_ATTRIBUTE::NORMAL,
        Some(co::FILE_FLAG::OPEN_REPARSE_POINT | co::FILE_FLAG::BACKUP_SEMANTICS),
        None,
        None,
    )
    .map_err(system_error)?;
    Ok((tell(&file)?, file))
}

/// What Windows tells about an open file.
fn tell(file: &HFILE) -> io::Result<Found> {
    let found = file.GetFileInformationByHandle().map_err(system_error)?;
    Ok(Found {
        identity: (found.dwVolumeSerialNumber, found.nFileIndex()),
        size: found.nFileSize(),
        written: (
            found.ftLastWriteTime.dwLowDateTime,
            found.ftLastWriteTime.dwHighDateTime,
        ),
        attributes: found.dwFileAttributes.raw(),
    })
}

/// The calls of `winsafe` take a path as text.
fn text(path: &Path) -> io::Result<&str> {
    path.to_str()
        .ok_or_else(|| io::Error::other("the path isn't valid Unicode, so it can't be replaced"))
}

fn system_error(error: co::ERROR) -> io::Error {
    io::Error::from_raw_os_error(error.raw() as i32)
}

/// These only run on Windows. They check what the module says that the handles and `ReplaceFileW`
/// do, which its documentation alone doesn't prove.
#[cfg(test)]
mod tests {
    use std::io::Write;
    use std::os::windows::fs::{FileTimesExt, symlink_file};
    use std::process::{Command, Stdio};
    use std::time::{Duration, SystemTime};

    use super::*;
    use crate::publish::Folder as Output;

    /// A folder of one test, with an input and an output folder, which is removed at the end.
    struct Scratch {
        root: PathBuf,
        input: PathBuf,
        out: PathBuf,
    }

    impl Scratch {
        fn new(test: &str) -> Self {
            let name = format!("publish-{}-{test}", std::process::id());
            let root = std::env::temp_dir().join(name);
            let (input, out) = (root.join("input"), root.join("parent").join("out"));
            fs::create_dir_all(&out).unwrap();
            fs::write(&input, "input").unwrap();
            Self { root, input, out }
        }

        fn publish_with(
            &self,
            name: &str,
            fill: impl FnOnce(&File) -> io::Result<()>,
        ) -> io::Result<()> {
            let output = Output::open(&self.out)?;
            output.publish(name, &self.input, |error| error, fill)
        }

        fn publish(&self, name: &str, text: &str) -> io::Result<()> {
            self.publish_with(name, |mut file| file.write_all(text.as_bytes()))
        }

        fn old(&self, name: &str) -> PathBuf {
            let path = self.out.join(name);
            fs::write(&path, "old").unwrap();
            path
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.root);
        }
    }

    fn names(folder: &Path) -> Vec<String> {
        let entries = fs::read_dir(folder).unwrap();
        let mut names: Vec<_> = entries
            .map(|entry| entry.unwrap().file_name().into_string().unwrap())
            .collect();
        names.sort();
        names
    }

    fn text_of(path: &Path) -> String {
        fs::read_to_string(path).unwrap()
    }

    fn error(done: io::Result<()>) -> String {
        done.unwrap_err().to_string()
    }

    /// Runs a program of Windows and returns what it printed.
    fn run(program: &str, args: &[&std::ffi::OsStr]) -> String {
        let done = Command::new(program).args(args).output().unwrap();
        let out = String::from_utf8_lossy(&done.stdout).into_owned();
        assert!(done.status.success(), "{program} failed: {out}");
        out
    }

    fn junction(link: &Path, target: &Path) {
        let args = ["/C", "mklink", "/J"].map(std::ffi::OsStr::new);
        let paths = [link.as_os_str(), target.as_os_str()];
        run("cmd", &[&args[..], &paths].concat());
    }

    fn link(path: &Path, target: &Path) {
        symlink_file(target, path).unwrap_or_else(|error| {
            panic!("making a symbolic link needs developer mode or an administrator: {error}")
        });
    }

    #[test]
    fn the_folder_and_those_above_can_not_be_moved_while_it_is_open() {
        let scratch = Scratch::new("held");
        let parent = scratch.root.join("parent");
        let output = Output::open(&scratch.out).unwrap();
        for folder in [&scratch.out, &parent, &scratch.root] {
            let moved = folder.with_extension("moved");
            let done = fs::rename(folder, &moved);
            assert!(done.is_err(), "{} was moved while held", folder.display());
        }
        let held = names(&scratch.out);
        assert!(held.len() == 1 && held[0].ends_with(".lock"), "{held:?}");
        let guard = scratch.out.join(&held[0]);
        assert!(fs::remove_file(&guard).is_err(), "the guard was removed");
        assert!(fs::remove_dir(&scratch.out).is_err(), "DIR was removed");
        drop(output);
        assert_eq!(names(&scratch.out), [""; 0]);
        fs::rename(&parent, parent.with_extension("moved")).unwrap();
    }

    #[test]
    fn a_held_folder_can_not_be_renamed_even_when_it_is_empty() {
        let scratch = Scratch::new("hold");
        let moved = scratch.root.join("moved");
        let held = hold(&scratch.out, true).unwrap();
        assert!(
            fs::rename(&scratch.out, &moved).is_err(),
            "moved while held"
        );
        drop(held);
        fs::rename(&scratch.out, &moved).unwrap();
    }

    #[test]
    fn the_guard_alone_keeps_the_folder_from_being_empty_and_from_moving() {
        let scratch = Scratch::new("guard");
        let moved = scratch.root.join("moved");
        let guard = create_guard(&scratch.out, &Cell::new(0)).unwrap();
        let held = names(&scratch.out);
        assert!(held.len() == 1 && held[0].ends_with(".lock"), "{held:?}");
        let removed = fs::remove_file(scratch.out.join(&held[0]));
        assert!(removed.is_err(), "the guard was removed");
        assert!(
            fs::rename(&scratch.out, &moved).is_err(),
            "moved while held"
        );
        drop(guard);
        assert_eq!(names(&scratch.out), [""; 0]);
        fs::rename(&scratch.out, &moved).unwrap();
    }

    /// Someone who has DIR open to delete it can, so there is nothing to hold.
    #[test]
    fn a_folder_that_another_has_open_to_delete_is_refused() {
        let scratch = Scratch::new("deleting");
        let _other = OpenOptions::new()
            .access_mode(DELETE)
            .share_mode(SHARE_READ_AND_WRITE | 0x4)
            .custom_flags(FLAG_BACKUP_SEMANTICS)
            .open(&scratch.out)
            .unwrap();
        // 32 is ERROR_SHARING_VIOLATION.
        let done = Output::open(&scratch.out).map(drop);
        assert_eq!(done.unwrap_err().raw_os_error(), Some(32));
        assert_eq!(names(&scratch.out), [""; 0]);
    }

    /// A path that no longer is the one of the folder, here only by its letters, is what the second
    /// look at it refuses.
    #[test]
    fn a_path_that_is_not_the_final_one_once_it_is_held_is_refused() {
        let scratch = Scratch::new("final");
        let path = fs::canonicalize(&scratch.out).unwrap();
        let other = PathBuf::from(path.to_str().unwrap().to_uppercase());
        assert_ne!(other, path);
        let done = super::Folder::lock(other, &Cell::new(0)).map(drop);
        assert_eq!(error(done), moved_on_the_way().to_string());
        super::Folder::lock(path, &Cell::new(0)).unwrap();
    }

    #[test]
    fn a_junction_on_the_way_that_is_swapped_does_not_send_the_file_elsewhere() {
        let scratch = Scratch::new("swap");
        let elsewhere = scratch.root.join("elsewhere");
        fs::create_dir(&elsewhere).unwrap();
        fs::write(elsewhere.join("name"), "victim").unwrap();
        let way = scratch.root.join("way");
        junction(&way, &scratch.out);
        let output = Output::open(&way).unwrap();
        output
            .publish(
                "name",
                &scratch.input,
                |error| error,
                |mut file| {
                    fs::remove_dir(&way)?;
                    junction(&way, &elsewhere);
                    file.write_all(b"new")
                },
            )
            .unwrap();
        drop(output);
        assert_eq!(names(&scratch.out), ["name"]);
        assert_eq!(text_of(&scratch.out.join("name")), "new");
        assert_eq!(names(&elsewhere), ["name"]);
        assert_eq!(text_of(&elsewhere.join("name")), "victim");
    }

    #[test]
    fn only_a_regular_file_is_replaced() {
        let scratch = Scratch::new("kinds");
        let outside = scratch.root.join("outside");
        fs::write(&outside, "outside").unwrap();
        let other = scratch.root.join("other");
        fs::create_dir(&other).unwrap();
        junction(&scratch.out.join("junction"), &other);
        link(&scratch.out.join("symbolic"), &outside);
        link(&scratch.out.join("dangling"), &scratch.root.join("nothing"));
        fs::create_dir(scratch.out.join("folder")).unwrap();
        for (name, kind) in [
            ("junction", "a link to a folder or a junction"),
            ("symbolic", "a symbolic link"),
            ("dangling", "a symbolic link"),
            ("folder", "a folder"),
        ] {
            let done = scratch.publish_with(name, |_| panic!("{name} was written"));
            let message = format!("{kind} is there, which extract doesn't write over");
            assert_eq!(error(done), message, "{name}");
        }
        assert_eq!(text_of(&outside), "outside");
        assert_eq!(names(&other), [""; 0]);
        assert!(!scratch.root.join("nothing").exists());
        assert_eq!(names(&scratch.out).len(), 4);
    }

    #[test]
    fn what_can_not_be_written_over_is_refused() {
        let scratch = Scratch::new("refused");
        let read_only = scratch.old("read-only");
        run("attrib", &["+R".as_ref(), read_only.as_os_str()]);
        let done = scratch.publish("read-only", "new");
        assert_eq!(done.unwrap_err().raw_os_error(), Some(5), "read only");
        assert_eq!(text_of(&read_only), "old");
        run("attrib", &["-R".as_ref(), read_only.as_os_str()]);

        // 32 is ERROR_SHARING_VIOLATION.
        let open = scratch.old("open");
        let held = File::open(&open).unwrap();
        let done = scratch.publish("open", "new");
        assert_eq!(done.unwrap_err().raw_os_error(), Some(32), "open");
        drop(held);
        assert_eq!(text_of(&open), "old");

        let running = scratch.out.join("running.exe");
        fs::copy(r"C:\Windows\System32\PING.EXE", &running).unwrap();
        let mut child = Command::new(&running)
            .args(["-n", "60", "127.0.0.1"])
            .stdout(Stdio::null())
            .spawn()
            .unwrap();
        let done = scratch.publish("running.exe", "new");
        child.kill().unwrap();
        child.wait().unwrap();
        assert!(done.is_err(), "a program that runs was replaced");

        // The input is open while it is read, under each of its names.
        fs::hard_link(&scratch.input, scratch.out.join("linked")).unwrap();
        let held = File::open(&scratch.input).unwrap();
        let done = scratch.publish("linked", "new");
        assert_eq!(done.unwrap_err().raw_os_error(), Some(32), "the input");
        drop(held);
        assert_eq!(text_of(&scratch.input), "input");
        assert_eq!(names(&scratch.out).len(), 4);
    }

    #[test]
    fn the_other_names_of_a_replaced_file_keep_the_old_content() {
        let scratch = Scratch::new("hard");
        let old = scratch.old("old");
        let other = scratch.root.join("other");
        fs::hard_link(&old, &other).unwrap();
        scratch.publish("old", "new").unwrap();
        assert_eq!((&*text_of(&old), &*text_of(&other)), ("new", "old"));
    }

    #[test]
    fn a_failure_leaves_the_old_file_and_nothing_else() {
        let scratch = Scratch::new("failure");
        let old = scratch.old("old");
        for name in ["old", "new"] {
            let done = scratch.publish_with(name, |mut file| {
                file.write_all(b"half")?;
                Err(io::Error::other("the input ended"))
            });
            assert_eq!(error(done), "the input ended");
        }
        // A handle that doesn't let the file be renamed makes `ReplaceFileW` fail.
        let mut held = None;
        let done = scratch.publish_with("old", |mut file| {
            let mut options = OpenOptions::new();
            options.read(true).share_mode(SHARE_READ_AND_WRITE);
            held = Some(options.open(&old)?);
            file.write_all(b"new")
        });
        assert!(done.is_err(), "a file that can't be renamed was replaced");
        drop(held);
        assert_eq!(text_of(&old), "old");
        assert_eq!(names(&scratch.out), ["old"]);
    }

    #[test]
    fn a_destination_that_changes_while_written_is_left_alone() {
        let scratch = Scratch::new("changes");
        let new = scratch.out.join("new");
        let done = scratch.publish_with("new", |_| fs::write(&new, "someone"));
        let changed = changed().to_string();
        assert_eq!(error(done), changed);
        assert_eq!(text_of(&new), "someone");

        let old = scratch.old("old");
        let done = scratch.publish_with("old", |_| {
            fs::rename(&old, scratch.root.join("aside"))?;
            fs::write(&old, "someone")
        });
        assert_eq!(error(done), changed);
        assert_eq!(text_of(&old), "someone");

        let gone = scratch.old("gone");
        let done = scratch.publish_with("gone", |_| {
            fs::rename(&gone, scratch.root.join("gone-aside"))
        });
        assert_eq!(error(done), changed);
        assert!(!gone.exists(), "a removed file was put back");
        assert_eq!(names(&scratch.out), ["new", "old"]);
    }

    #[test]
    fn a_file_that_is_written_to_meanwhile_is_left_alone() {
        let scratch = Scratch::new("written");
        let old = scratch.old("old");
        let done = scratch.publish_with("old", |_| {
            let mut file = OpenOptions::new().append(true).open(&old)?;
            file.write_all(b", and more")
        });
        assert_eq!(error(done), changed().to_string());
        assert_eq!(text_of(&old), "old, and more");

        let done = scratch.publish_with("old", |_| {
            run("attrib", &["+H".as_ref(), old.as_os_str()]);
            Ok(())
        });
        assert_eq!(error(done), changed().to_string());
        assert_eq!(text_of(&old), "old, and more");
        assert_eq!(names(&scratch.out), ["old"]);
    }

    #[test]
    fn a_backup_gets_its_name_back_or_is_named_in_the_error() {
        let scratch = Scratch::new("back");
        let (backup, to) = (scratch.out.join("backup"), scratch.out.join("to"));
        let failed = || io::Error::other("the call failed");

        // The call left everything in place.
        assert_eq!(
            put_back(&backup, &to, failed()).to_string(),
            "the call failed"
        );

        fs::write(&backup, "old").unwrap();
        assert_eq!(
            put_back(&backup, &to, failed()).to_string(),
            "the call failed"
        );
        assert_eq!(names(&scratch.out), ["to"]);
        assert_eq!(text_of(&to), "old");

        fs::write(&backup, "older").unwrap();
        let message = "the call failed. The old file is now backup";
        assert_eq!(put_back(&backup, &to, failed()).to_string(), message);
        assert_eq!((&*text_of(&backup), &*text_of(&to)), ("older", "old"));
    }

    #[test]
    fn only_a_backup_that_is_the_old_file_is_removed() {
        let scratch = Scratch::new("discard");
        let next = Cell::new(0);
        let folder = super::Folder::open(&scratch.out, &next).unwrap();
        let held = |name: &str| folder.existing(name, &scratch.input).unwrap().unwrap();

        let old = scratch.old("old");
        let other = scratch.old("other");
        let message = "the new file is in place, but other stays, since it isn't the old file";
        assert_eq!(error(discard(&other, held("old"))), message);
        assert!(other.exists() && old.exists());

        discard(&old, held("old")).unwrap();
        assert!(!old.exists(), "the backup stayed");
    }

    /// The last look at the destination comes before `ReplaceFileW`, which has its own way to open
    /// it.
    #[test]
    fn a_link_that_comes_at_the_last_moment_is_not_followed() {
        let scratch = Scratch::new("last");
        let outside = scratch.root.join("outside");
        fs::write(&outside, "outside").unwrap();
        let next = Cell::new(0);
        let folder = super::Folder::open(&scratch.out, &next).unwrap();
        let replaced = scratch.old("old");
        let old = folder.existing("old", &scratch.input).unwrap().unwrap();
        fs::rename(&replaced, scratch.root.join("aside")).unwrap();
        let mut old = Some(old);
        for name in ["new", "old"] {
            link(&scratch.out.join(name), &outside);
            let temporary = format!("temporary-{name}");
            fs::write(scratch.out.join(&temporary), "new").unwrap();
            let done = match name {
                "new" => folder.place_new(&temporary, name),
                _ => folder.replace(&temporary, name, old.take().unwrap(), &next),
            };
            assert_eq!(
                text_of(&outside),
                "outside",
                "the target of the link was changed, {done:?}"
            );
            assert!(outside.is_file(), "the target of the link was moved");
            assert!(name == "old" || done.is_err(), "a taken name was given");
        }
    }

    #[test]
    fn a_replaced_file_keeps_what_windows_holds_about_it() {
        let scratch = Scratch::new("kept");
        let old = scratch.old("old");
        let stream = |name: &str| {
            let mut path = old.clone().into_os_string();
            path.push(":");
            path.push(name);
            PathBuf::from(path)
        };
        let zone = "[ZoneTransfer]\r\nZoneId=3\r\n";
        fs::write(stream("Zone.Identifier"), zone).unwrap();
        fs::write(stream("note"), "kept").unwrap();
        let grant = [old.as_os_str(), "/grant".as_ref(), "*S-1-1-0:(R)".as_ref()];
        run("icacls", &grant);
        let long_ago = SystemTime::UNIX_EPOCH + Duration::from_secs(1_000_000_000);
        let times = fs::FileTimes::new().set_created(long_ago);
        let file = OpenOptions::new().write(true).open(&old).unwrap();
        file.set_times(times).unwrap();
        drop(file);
        run("attrib", &["+H".as_ref(), "+S".as_ref(), old.as_os_str()]);
        let access = run("icacls", &[old.as_os_str()]);
        assert!(access.contains("Everyone") || access.contains("(R)"));

        scratch.publish("old", "new").unwrap();

        assert_eq!(text_of(&old), "new");
        let found = fs::metadata(&old).unwrap();
        assert_eq!(found.created().unwrap(), long_ago, "creation time");
        assert_eq!(found.file_attributes() & 0x6, 0x6, "hidden and system");
        assert_eq!(text_of(&stream("Zone.Identifier")), zone);
        assert_eq!(text_of(&stream("note")), "kept");
        assert_eq!(run("icacls", &[old.as_os_str()]), access, "access list");
        assert_eq!(names(&scratch.out), ["old"]);
    }
}
